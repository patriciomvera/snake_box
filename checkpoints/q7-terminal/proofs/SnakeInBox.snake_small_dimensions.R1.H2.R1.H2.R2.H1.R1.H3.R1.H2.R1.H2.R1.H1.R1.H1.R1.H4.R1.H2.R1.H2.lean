import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
def a0 : List Nat := [5100441600,39464374273,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,59379802542093,332092513292302,340888606314511,393665164447760,464033908625425,340889143185426,393665701318675,464034445496340,464035519238165,46981746711,49129230360,62014132249,49129426970,62014328859,62014591004,389272487235614,406864673280031,371679226531872,512417789546529,406866820894754,389272486318115,512419937161252,512422084644901,512417788629030,389274098044967,420060960624680,389274097127465,525614076891178,420060423622699,525613539889196,525617834987565,525613538971694,420063108370479,406868430917680,420062571368497,420062570450994,55572860980,58794086453,63089053750,58794151991,63089119288,63089512505,204529834561595,169343313154108,486040249208893,521224621297726,459650894303295,486039175204928,521223547293761,450852653797442,521227842523203,486039173369924,521223545458757,208928955142214,244112790097991,173741896601672,459651433074761,490438295785546,525622667874379,459651431239756,490437758652493,525622130741326,455251237245007,525626425970768,490437756817489,490441517404242,486042933760083,552014168559700,486042931925077,552014705430614,490440978436183,244119770468440,512434434576473,525629111111770,543221297156187,512434433658972,525628574109789,525628573192286,525630184984671,521231601340512,521231599505505,525629647851618,525629646016611,33021464676,31947067493,31946543206,31945494631,33020809320,33020285033,33019236458,26577834091,26576785516,22281818221,3664450022650534889795930886254,66311589999,67385331824,65774129265,65773604978,65772556403,67385397364,66311000181,66310475894,66309427319,67384742008,67384217721,67383169146,60941766779,60940718204,56645750909,302267762492004626020765822,556419732115583,547622564827264,547622563254401,556418657849474,556418656276611,538822175264900,279308438048901,266113760596102,279307900653703,279307900129416,560817778692233,547623101763722,547623101239435,547623100190860,560817241297037,560817240772750,560817239724175,543220759761040,279309511921809,274910928015506,274910926442643,279308974526612,279308974002325,279308972953750,270508584964247,560818852565144,556420268658841,556420268134554,556420267085979,560818315169948,560818314645661,560818313597086,552017925607583,30506011840789780536712618436202656,295011697808224143180173481,398064284766383,398065358508213,305892473645230301950415032,470623461281977,468433028944063,16950504684325989337030410764894259761806741699,27585315141255268490995351576252612,28883389355891336869634975299932357,345287726633163,111413072076,102286266573,36750057930947762262225,113023029458,102285611219,99063206102,111950074071,102285480152,102286004441,111412809946,3773395998924552176819246731483,696981374102783361978077160749058582122716,101212262622,3733781917667420008022474756319,32470161148251430588641,295005647095979992025796834,297431763849446150641553635,101210689764,2828570663971066085,28558900489821163078034899139006706,3486193907448872443835126157556,3763492480381300689685441286389,2069153403848387370242970064074012760346870,110875087095,94768959736,85080165988320244103218655056420966652,27747505070471363116819264557584638,3763492480381300689674971222271,111412285696,3773395996563080669823899799809,3773395996563116707419160842498,696982703574168056091517481936670884892933,11151728447728343269381986394721140575955849478,3458977827935523079,4179440331810156906986159477000,309521907741522755330183433,309521907741311623594217739,10385811967347694962967165753135373,2466237714718169757560147808526,2972668251002507536,2468265072334999826,3855294611787321619,114097164564,2828570663970148629,379621450422038109478523162,295012731510465797989470491,295011255230437562432753948,2179001770368223919152820293918,20528215269236653302680787537269026,4107722697297137956,295005647204097169408266533,30992789678531565498054730271527208,39195906348,319167042423477278177628461,24795162540335207420206,29517817253581004345647,29517817271173190390064,324003336069812544786796849,30107896891158669955378,30108185121534821667123,30108185147923100733748,3134852824983638326,3711313577287061816,3711348765417247034,26861305980577678692667,31583672463447323906364,31584104822205959606589,31584104822205691007294,27451601799733551108415,32173968282603196322112,32174472690159777059137,32174472690159508328770,353014013965727887467352387,353021097515452191935172932,26566410312165588341061,33649960036470056161606,43388579648772437709128,4143711926126645578,3351060798986621260,4215751927441756494,4215778315720823120,4215778316257694034,129756600832339,116561923379540,129757137703253,129756062912854,402469848453463,411265941475672,398071264022873,411266478346586,402469310533979,411265403556188,27452034198080779260253,391706724319651455163306334,31289353326164871090527,33650680691583862575456,48110946184425621393762,48110946202019418050916,3855534333513404774,4143764709665116520,4143782301851160938,4143782303461773676,48701314078768254816622,4215848693592887664,191337842970993,200133935993202,186939257491827,481643276636532,468448598135157,481643813507446,472846644646263,481642737668472,32174977212080062009721,235322603573626,52243088967314674127228,508035851194749,516831944216958,516832481087871,4215875087778288001,2047375332365407694500056957029581749096835,30992789678531565876379095108882820,2436561010782828160068721873290,295012731618618168333963660,2416739460830457272853517996430,2535609505025602480425011155344,2386981745581888718978416480661,2416732202847744546635873948055,27747505066844585657975389919941016,101211410841,102284431771,2179007820014908451136674861469,104967934366,37635699906033354150304,92082573730,20203696715578226576055978371223973,2416692306082340262381890441638,2466271564641497293737410826664,2466271564641623431916009689513,30830530399283615123786943664918955,393640733708717,3224852227480261039,547623098323376,4060598090105047969224826229169,3773395996563116707417011786162,251482546378110312668205491,113023685044,2416686261453242209024809800117,36750256177291491479990,110337495479,309522645467146318597034427,102821302716,25476885445823421776092824539730373,23762234893601007636937,27894593875670116110797,308312834257907733994901969,102823268819,696982703574227489305465317472948042207701,20284846161028591721209543445680606,3405101791461773791,4233764126655844832,4630230433353634273,297428516934245611226206690,309521907705489559727772131,110339330532,110874169829,2535609509748563508814213517798,102284235239,2337513710559841927693408276970,309522350427347328759075307,114632462828,309517775202462680950510061,37783526058004213338607,114095854064,112486945265,3733781919438559667069225144819,3525797111177821447951516570100,115169595893,169494257635361510844028435956245074422,2069153403604909313643881680776333404279287,26612432974071876165585884099514878,101211869695]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 343622953303738816330544910840607104477530476599397993479603878728191554052647113140641908253417179567465932923642161015314006403392773273844135882888659356711097320639904452940956987589201473815562869685099258560599452234726143542380393488680299680310603559372164992121637298061887589614185941873239480766277026484602959244890433638855334049261639316741635039635540222350243489259407674994989058587785068700661395567573395480893157247173310130577072723454268631060961130785508457886179592342364750080321283013565586284199667505832606437532342479842025354048350378263287361880513540465646401196712311585481259925297732517502540061147290089638618581145600917267180377620881242134705323115653286018924597836639605376635729743972663628491797431497585375238306606001994770678807293754975196844542333328775618774137190805778170441670758247565642081791421209795043993274235097454805664211100335876355856118550512028999979502084075303740611646805654772582289038828593451005385444905470464646300599118756388621302971163232081404880257982742300509333991228262145657076026820991433875242733230373764883332533060426597717184193476609746369543215059836165367486693645163262795599349452653317433241509111212277989244679794261815356589722471513271562152481095549657009304909800421675401159006393316728499724461510816263620182179499307997910598955913004765701622059623561907624125172630098014614105295433138533601574544266718269921998479474549459616555707361159258911280869816664451362836655824442859926013526393145244587034554969736203780615183972498299448991962660168013600236394120386793050089345016523971898738348346246343480105633988210030858737729284648919865960704459355301410137888746935978060023990735948849319103517429104770224406530363775741406998257570118349253410197939602591036277782701647033510090520093740052784287877763752400622029842739048268302735973541265856021749697823048860348263141249102340946937851172680122620632743150666215257152965639434080087143747094620399373259709350650179908986559128814669066032261196006973507993908584691798646504454694854039197828535796473192117803640261800935989923751610677328408447714417388324424544730827659875449812699635619533902439094795446398721782260674449840285924232543370514992953210813953721416001235415068919571816131196649206583841856414117367744508155060795217715396479219206253412656325729045419204533717221783240371149063115761439481635392797234984105449072555927444511663768781702722397933968760040864373870878392746456905862542897227419873820317407581656704581777818327985554514159386590841424385111540372197305079451745464581517677729506294162221354912151305891298502500242258161338055019071263755294993921235446827144552667949625834061989117085028336582732507974523730991999317530311269708252977604635732925175715305247272686837999980139825993705248253276378204676371942823458905242348229702552175289388034621670853554171886959185894004027142736151824895520555263012284420546511719652949561783721052772918911796694573565224115883701369462704698064007818586176417160061085719557407878990747314297119817029800672079155506900895145170188383254587942684626563025098256840475579998095003956456798968981343799605989801645653063432473902262029188825346805898385782721835168871227552601135753416951272981716548220741726414810823540619068506283247487280249151972668720241011299159686664610708177802873356570858209082243135855881428784004420906432481389412616394543978164204162087520044993538718667456982507849390209662790011893159946911591155683331902663889829838854322197034191940421444127363870030392236309321897873745688068864930065733196859303312908995902427747935778280486530042151339705164536916561268730418801736489998929744228408154364533199378587964131174290952250936354535486085597783971349422853095579051190314058785376740152869093408060151721913052333120524369005260399598873587537470902082865111430425534427326422539005280800371455964931017235471998117628783249483720678901518287263528991471388956965095536404326703483622483183389242867701625456083891009030901994384337630439364898616902736592071189734383626463782429508341389125078623371447307740262896618091035342058653541176341011630129154)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3535711512562530955135843832320,2416692303573204730794384953858,20771693319789193640304440762831365,2535592584787088904005767172614,261155133526665655663464967,95841587721,113021456906,309522350427347328489656843,3783299521305122741461758972428,3783298311640982981925326918157,111949287950,2047375332365407694500056957029581750145551,2900663432448315921,2466273990020326953752115188243,30992789678531565876407676505526804,302259202013680962824376853,308312096280054001072411160,1911588588438081488895001268762,2139403405146746744934171709980,301051014243997462827766301,128983229165868832938474230240881707756110817661479,3621230590160048680,2139420336602033732033748537899,15745023092865869587409724491828464783437992500,36750112053307322602038,295011697808224134318658103,128988983128361257219971146301281590271313447621188,2179001774795568617424694121029,308312834257920928134238791,30830500685095895032009041818554953,301051014243997454774669898,110876398155,92084539981,113022505550,91545834063,110338544209,3909566521305731667,3909566521306518100,94768894549,309522350517476503427224150,3333000191993844312,4558164037853516377,115169989211,111948763740,101211345501,309521021829358088429113950,111946928735,111947715175,116243075688,680641835962463888170527536750125757370986,543216461877867,268413411711560621195203181,413470488450011326327755376,309522645665377284733538930,538809288495731,114634429044,102283252341,3367343204000553657863777161848,2139419128709628192471013134974,2828601454055199360,393664624464513,3477168178373071490,3477168178370843267,4630195248981480071,18256080245173125262425025298731657,1916638458125018507984374061391177277510285,94767059598,115170382480,116241896081,4053699299419361938,110873252499,305885389230775280165589653,309521760131528172884660886,4120019207563023184390914052762,547622561387164,305894982708713084797325984,696975390548343466654173791035206272684705,4053730104537191080,102285087402,3377255188124370147898277368491,696981374102783342631869197443093026706094,309521021829358072054551217,116241765042,37340551996459176792756,4269795122701570742,308309292032646041167401656,393664624661177,327668424643260,310727143257196645975888574,91545703104,305885979526554850129711810,2535602258555117275268959965891,30830530399283615339979525578429124,30830500677841897176270915827012293,2535602259293131199588933604039,301054408372735064688071369,309522350427347330101252810,116242682575,2822658046391908618701372396242,20528274693979708235415436524557015,15659604967093457588579049094681305,301058836167914263832040154,301051014117890070554481371,301051013685478532941746909,20284875799048671740443613452079852,2505891698054791874441326793453,115168154350,30830530399284500837703067544490736,2466273990020489103136084234994,2466273985887697764501454623477,35569466286038946714360,2188929472002876404135522210554,114094936827,102283776764,3773371812585659403318149387005,28558900526089675608296515823440638,28558890615315806407566541582209791,15254194488525728526929091183088385,37783417958417406104323,301054408534926234663260933,20771544739177414800245473228100360,3367337155091774904431989625611,4125695326173926156,15659842680596105442085650321675030,18256308055159443653868521228505881,3260977809439724316,3733767407458171298334319973149,309521760131561166825886495,2505891698054629703074910245668,261158970269176840963724069,2060181287704392399250813883176,2535573240645719407059767661354,23123214745060572502395818968093483,305894982168248144163705644,229723652836803212342006573,111947453230,3724005336778040008708385936175,1053661210185349227376045365359784155813661285697819442,2060143812922481758209747194675,76513317684,205375867702510263550828125266090529594,4630261234711532347,3405119383649784636,3050432971794649077610860647229,3387150241382492785279350117182,4486062470865818431,551988664079169,3387186512698874105117072888642,305886717450398385488663364,3405132584231768901,281805747016070815818368521879325119304,1377628528437742151896590535685921410192210,4630248025539613523,301054408372735060392055636,2466237714718043650172706362201,35274390528624593081178,28558900489821458297999871284515675,111411499868,3773395996563116707419159270237,696981374102783342633197795423546388779870,3405119387944751967,3367343204000643734258934485857,2466237714718043645774659851106,301058541290275644221690724,33945288105427861017446,1938453072505084509250413354152988680786792,461828554846755164491027305,305894982708768070848746346,3763492480381300654490599134060,464033369756525,261150115777978264850502511,227301668694507496554763120,301058098532389076026004338,2069121502376488532259658396724028643087219,3763492480381300654490330502004,253902021276796855387788149,276877220307995825177269117,3367337155829698736959615800190,1851340786573205404646491160347910930568063,2228553227175755047148752343937,2505885651211994240328923124615,631625224633317973171051116414000811086729,115706925962,23041728506157336133355975471403915,4630248007016649612,3377240671420984715371491234702,4485992089236018063,2466271568036058467073384289169,301058098586432271553434515,165507141783267514213567019254441710488,30992789678532008598214867998970778,29517763210385475900315,36749247195020614603678,301050276302176912354677664,4179382293777139200836807955361,696981373615767782922593417164850370843556,4630230441943569317,83563917214549372840470090788968896525115799857244948486427569,15745023091536398202709564798879574753651921849,2525669720921750189614031705018,3981527350535787451,94768239548,102823138237,696981374102783336587683127520880899265471,305894244658814945802490817,241813648884704646470439875,2900654636356604869,23762162853617411593159,308313424697861878548534216,309522645521213707139388362,2535607095586705494855033197516,309521317409670403855225805,2069142770024421090913625362110526580724686,275160580959274943605189786606227821520,27585275527173273435013798521607121,696981374102832885625458265680313627579346,85080734133502650473727616095751115732,226643759113131562415362009980934689755,3369037809536078812,20528274693987530789730627412202464,20528235079903912113953252200715236,309518217924320462598312934,25476241661386796118286134603125736,37783490024808610927594,4053593749522486251,2535607091159018465829089350639,4486128434318414833,3763492480381300687475947508723,30830530399284500837685474016793588,30830500685096632955806379701867510,25475914766627096899847910121706487,208709485307637860243006869684588811259,10884026937243248534613395312752691288968795135]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 65514349414773166891076087667233280804070981298022938213569693902289423558067960893214679340516012712943874895182628380238717169894796590432673515564617100432535701783006477013251604080492140243044967924457419092229865005990201104080577420868526183457853732777722049055523559232816171349021224224408645560952612644238072456838936347388659843255303349178838116052256968218013374960948080932183310095223560820522368585336356961273335496392319111235293376848951281569745692803895587776361527586253563097291606663498578299444838941494241150971932908107688807656909489626763017323561202823219599207803985757631345857749097526564013543019890802202536445838200773884683001194043159900727559044435215909982350598689819128968430087627637192214420669656976844873244498709548591170107820377290297215850486684913746054868377160672206496412668967947744599413132536154383257077016919857793709114851940202412722304904153158357144984990073940170292256682143661889329513386868992581738863874058153816309879650371059199392448630897979486286740472139697807083816718724951345663947218596270322087119078249171898584804611434981832287642262517738261375625218894303942500099492428114842569289969615187850335689753740742024091694423591702979480059024460421985248646792124442143145511621763513794054697925413304970290408318286612123844911150307862965961442901811508498771047521086372583847557845180518079574169150417691287789890830781553254778859408123421365586537462212945756223112412074585752269662177757158347131249305761310919881714745365455463859317419481213133198843289284038434175042189469736383513593635839651716640521442088918648974726374422915561333805927266790473926972329852876475313906407494080867445446384540923874780304768189163787624210175030600584135613706459765806213811002634751406355798686193018523592285747030037785626516999634467780193183561302791018030333693634494117376077879610460755667228275974882652279490905487268919173927995739495430391194638158155035689748969965343073968045083024757408112942213450267307688902815709403663169466165394832702724829745366639959041412035079194855037885607513111590851197060262693788823258873098771259252343811625179655349463116948708614594109961639458613394800827993359545537592880318922816291304335483424327988353405364779585778784568474160308746489963827159117794952244924086174062507054323925942634921569413640040859310931632620086551845813346317048521386391145384830893520326128348466692781272014284825168065366643564219441299863564246259424366489977956170122417317273514725661618988798038316151460866675571645065112572754834028066966774215888726605457240234132880177191749714004903990942180524155300310812488493122657844453469642781927325770629516143561786457748011123774237721186038555908544298438107849169973138038102152610803818337761183963634882093308633594357012082176774545762089626639804363479620332641227783599694049457838630029644186604577285446499325314116633003762704716096542797462344811998402536233060008175537692123477243226206033426449122903769443130225087316275439176969475249815106414065211053453266280565661742768311065702415835723262679340479585203017571393322814571744779687593626569834717303120525424303500598689771945144581636342293113654057532643069730482854256455385178906011728012983278642324940362641869825780296505528073929464480108309071823755536805535013091930843459016458618061950847168011103675275035245355010294750795622408857554170956295893334019905584932163791597763513245192214330168175874707191652575275253131417356394743144674281471713291555876134005944930626157016257656122898087014463812902954231923209612221796271007308821688211569353305437086418521288685026892243707208437003993014554495292435648994796422441985641037)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [10884026937243248534613395312752691284942164993,1137490388838973866107058302700786323071342179619050508,30992789678531565876357098164425741,2387020436816935488611519829007,1393964077190173596047091837218573157536786,291385068013400438760281107,199393368086580535796344335724540630038,3119722547176363657377157420057,10304702164991478401066422056653852,93179248945156726300979949278492934031744655037504,69792279033161854935397301016094347665948659029060,2535609509748473419240485950534,3367337155829698741366789116999,2535609509748473419229479867465,37635573774458804376651,23041728506161468240077075444700237,763324407180285253885999581544689934588876222664053846,11419310163534727928392218196675337698314851437,162184477164676966329528653120705008751,7700179592930818284975712998420560121403154125110058292338,51227354421148629341869851631004975380723703634172073015383215,51227354433116864421126325281508619509669097254973419056403650,251480184870609704674923720,37635663831053085709513,20771713134087215055784415351215308,27748544965491805048157392490763470,302259497341747723753034959,37340551996411657491682,51428270743479997838819843187676236007865879743506146632537345,35274444571820121527555,23041728506161468258095874416710920,170161143768255052534732516515558233478,3367345621852282965716307154311,170161873984538946456008863840242537865,11374757671803362417160810786128072834818905541,2738401902590596550,102822352327,696982703330798934589699265315005591983561,15165884363526664913933218418854405305583408591,228897801135689203860513489048775758111270433375741505253080551666577656387042,9857626360453866207686335661676012265173292521,2466258264834041876566613464555,114096772588,5174360963117194696409208404110017364249679342,2436534410725430145578361460207,2535602259293131199588660942321,3458889872374011378,92451085671800065231015809777601997772482497222139,6228774334560884403146227358065423475906962811442879305215]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 269195032908461978997595218504078415132090149722933756329325587138748041485065897865376213542437227991040953526094656996916324978149370705045936509382274219217911084124661798226406150188327217412437347813992464926906195275766267866661404313496667138278842296824635675763269054480320358234414617196979271476732859744166122547371349853438569239969453802651743218785901004944092441138608953252848488995267462384819817085721113479440211489659541611182266884509169033191459383590109913025125884432934302633045174821577682485864706171858623985069279582171814944059442350487640602622258341173002496983419463332251581755094813090609771437657589163743349603799486480603521441902263626458559646976252417067318557559481522675058598264767438442464158742119308463483358353839779588888205775705718443462298594776775723944167885416541085859474461812459516098030127698793671556991720736862811547604950420195468882069120814771939935757667982373119714562277405452886123919235408625019530126776076155319104775585910113486627483067734196678061383329434408709178466782081706030751155307015648749606437230960648441998284478710198792666099675203348883154943533534825632482332441397994610472973886214668268979782448544593187164427097264201098287214839995381251948653603802674378909550041575550099717759050305036141119082106557359950707187708140215160988326348358560121077599053528624358156707853076245661596831003265739825261581981732253651147859243542773768083010410521050888267805105004366665426218087428848455484021444330440426978115698869915099911342147531728039987659487828066551472036005271175470277349692688094661193292020452999850555107154606065620603512607747910028569834676836606145337804980721143100114736754560017720993686956553334112929764893403687774009211534976702120640712855431062568474955411427297963721919834996394991699450042434118614519918388092851507879086575572343301451572248604516632339596516046361898048591283037481767637855380125042639128761325288033121937903194045278813571916179068872918681704526344888536727699899124490606297279006169857353688404568624846179238546561462278030656474987691986224039579756085046303733547338498504262109890528145452756900162782720532537342244354396899470173449313003823751524601394796698759121333479770811393214954755734793025680445377119654748792950398793880000971848979970277033891779629239290226717161352734819077207270920548206876613057612503898766539322318545930883909845868848095771481792551736286544513655456399273508516926254128315249795471345555220131779810637222140690780709821726643065967263049550337669801151372713344750904344212184780748685491871788190308141488198616961590223563824678006808780360438655493059635286681921791048528897580040938749910128713702049619546079028886831465391845686887618169076392333497728445592237471344377020341654778508806377789505457468280323464788117316450485322640637737907339617535528005787725374577006230957949639451203062497555210583414729728868392)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3486192702064917774345849050737,170161711725259698357772349279891396231,4269801720039970442,28558900526089675608296515823441547,4558164054496515727,20771653705711036570010122649638547,23041728506159402222755218484401812,302259497341730127272023702,23041728497696921485452814261458583,3477168185886119656,20771653708129330787032541903132414,124604433789145928289377679669876065947540523718413,309521760131528181208061754,301058983327531287866414913,27747594227541633876106269963261762,1393964741804221002479084519859043618002771,3050424506805154581182138685268,3387157494051966750919270111061,3152895787706750807,302259497341747719458068392,1377620552744614977594467077408466768893867,58441194949686898071468,3603101826064488365,512428528080816,309521760131528181203900338,5040556489931438519799631004124939291076368309,472846644156347,23041728512206245416510369722668990,2535609513438380744113234319300,35274372443847674566598,2505891697021702139907082590151,20771653705708527434285004453877708,20771653705708675008455315686430675,566723506194333974217502570510290903391447550681126403348028415865073567302033249470116838097009792129023]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 24489757536708067636760319424967720956134937662121883185890643658716395530777911379654545689035532624642152110460639207532353382736880688684203462972775909126701175992394856123773891661903400359112809830677396259587843737591275147973528959180748740174250690987937532427258472427023851958928224499862104843081625526798859473396878931932466545406606868377592468293610689968659599785142011609216839080400845810823567609847026037492237347602850294867310572854721414923181160394541189407853262140231235472139586263342486471256380852298955900102806878588441514188038352341525408949579989795040570041484086078959963528040592842994207863943822050644674417035581391322474923144400763062241283486273537508551018125447751082688554438567036556561670124838588350512712699838884791244653446221526892274686258724383158456677300155322875023939424659343272810802189652181382101765923250236352409288327901395964935537657713680040985146912325486067152281038250154912158134846374101982657344593362260762403854017683406995374643413114045017623108312202499007447648903714424860105321596570318499232178102329877253533796342974301295389264894653721373760576062674322014470264891975088217343216077244021468929900178315865272503401905247947140392768236362469938962937325798550367392711222224873373133871155086177796271317634122133773365625504719507992529633585740385703774264180360718941325452328397312012951684512939321338928765494815392628271775649557632715296997132926719554400211979467943606796122063937428925380860773148335156441527047172912087435282693520613074441684516275588810399644068263883231966228038727413011120952990093597454072543690192835504976003977044335695546626321123114703587880488363234674645570778502896808776099236440725170298278331568834922325180537328529290867174357319050285255341807738177030530626843525485466534819570273831686538582858163412962677856879017890469812088405621532808654100573819988088612788295801502662389452637141590058714243594742710124144404494820026911983920627392873668004120064137279484342981127480134097753806109965070809351862866601175600582999520536952066031833900529360026559293403095467042761301431784452493928530933063100834037148242820436564279469192455565474261981135151926874651603285907305553913303789308418516713573888200638995006272037526192821428652002043105854711011441995629136782564903683833456895851348251483225599672569758015343838232279925190167166077849671175463657156011492004037756074632669943939574508384140365784059500415097975078549969129568958680964955385576684125658211368100274480365420504381144810123246503399094375276473199046747778488712968673024293278264806680071825137045247054883969098303815185684976738481267776667097969474123302400119115623270028454943854781440657126406050879510527846583421872214609158140359271977331265579014087439692362252176236253910128663809514091423042254160063078008373716937917779298840413012809602509511574740630755412909188267136256378066807784560165739037489)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5040556489931438519799631004106924892566886433,115707779134,82218789905788782762706350968488053650607573997635,11285467568080964962075900414740935732865144985,11285489356786677784007641040092790576164509855,18466410986466946747511967977772481083840534692,28558900526089675608296530587424933,233954513109726622583165178580992694438,30992789678531565876357098969733287,4594223630059444393,4269832506096916650,766340221563206817309468222900529770442064324549286059,27747218134252147841197,3387150244924393752633693903023,265991427100954327112652977,308311653612226236653705394,261155133526670056931203251,2139353838155034741221621405877,2535609513438380717723344640182,29856974738307892383735692444309687,25475964356764217491943253638813882,3477168185889265851,2179007819424666690570567653564,2525689064472805861821340195006,2535609509748563508813944887487,1388520222635273112263164740024687335872749,2535609513880561791650951239921,2535609513438380735317409569013,2525703571582568847682469271798,20690563683795981453724519863490812,169497097697633707674127224990917892352,272036794086725628999670107,11374757676455985594521953296523455404647782835,1328619227943772035129683944087328678746553,93182014885527433665795384226379136849522322971119,15209739850620408682285936955627833637412149753,308313424697795897379822075,562831061302010957757488398781749099556838303179047176072977848831]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 618375023573688003145689097967773800930174508169533206729665788010816957902028355235892304993109582505329215060523155063409509630275916912220514687073509717356116821429521987481686311021873226146852165445023443802399136710659354412703806985280647684772981483811154197086095998333116960052210569389287956317499992837743738884146674776307761376445334181061602062250832058078523419919791577347811013918001174803373467264304110515093666831480439384243610100912166683308208740841414013729843698686862416233014942233919979818728396218846159524188045049083572418324569704599947749311494489574270030417916239876016189379506406181334997159583938474508631474142959236186593562642637188523589421754075092033328455893242528215987850608322081451609718047872892528114770667416550796895317241775436997371156825311801107718033737671967152164749651829202994515705610957837931090721711322816553203977157257000965222725976686993976648374923255304305859963921591205883358468847872350818076372351074093951477792086539510058723819775768492267729228500175443044142374365028028067907511222177675661547576291613368132624954184874355917171577384208675345936283466230410198889296823275975531511454853681365081142069507068993248354728188391062888383401087730169676768438815845786356922006637687016834358608797693646666596279191620147229069450513638534938365900497834445526290578149733736310367781073233817181433344139055702178471405339801192477762441714436926092183216587798046815944145200271733385553658351628601410870778754775504739454689836781219768353691109136059698584007813283791431143833083430836471415079552980617849972390974463376149898219030418950367169222852128469001347482533883004181279714133871705095874800400840795752326048199361314752182300331596408809949569760617333602349642044945425142263252575940104739644352331623422891881656426373778661622296123949431029084964575865409084268723160089392549959721275949421788811807824826321651448778641777935208927459551027105001306692909008522064244580461772672364668029116713206578045641691865887432334134297226888683514037828288781899881869684589199212840310852480757870958494298386953171429777983731353511531603781816457928611120340038202435041077331495871936840954566221652120112352555836841698140408931881162407511148929847253247055811247792990790517101712103895831764006717805569111715292037477329761663016718150276278905107560220661981058868523226621318725563353720729986239039214592484901071851187219060888421542795459644256834574244741579523496077718759177352611176105314969138173318660174505134207065832829608124985353871930418550270579478230728778676920399988944344825264360787596301742555829061229429800398571913572740319182781639018563336103425797283791844515281407525732367784865100053707054374551770438274961323281119251582235785644503700389358605304371059372105027386834307762465077644292995621971285626042246119900)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [44215598803099344802281912329736067651647956457991,295012731618618159744031240,19797969284462345950088678071245321,24340010744287881665600222415854170,2594321892443200246,1388520222635203666710819136786669966596955,2535607095586705459666366143325,5709649635920062280537047598425715604206918495,20771713134086034446171294494169953,3377255186353266526451082468195,2535609513881156660471224081259,170159439827955186681187678479588301678,573444381059212727131340229850794474435533209339243243492668722048744018303081186244641116154819917781939,230707494201366646568730373554243923173317925020837889499568658470713132981211,6277859095045790323647010270318190165775545429489395669982,230707494214841682584502600781517257257980819751253728703067822478393357638655]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 51565054049074188878742588274665517466277012830597859789791527548353151848349823547071771040865045824570707944066685045294872253800982162946019128467986884538891622484889709337505159754915208580442959585436467756563088621502652410418653195099579885716824096175045808220184103549465272922164026433243255611725999865851997485610644488356318415157622920029056302400847065305800188130441002014105028190136788079564056042506296045291517078339387526867624041485152994139597188430760674987867317219182531323249433456852216278629678396353993469640213120136958739900804063577153557970233110846973510632652139735789536613714814151399761450100272946333495620829053734378126922525961542222176447069974143962058436801630936149544822542557645630165976896073532509715240561493542874937182495427706988293368713777234081583066111344075290622005820127201557957714487546673478054442102668097881772564045337088375259768378500443257574243065381612082772801672473036898545149695572167609695250400382959885502329728747777566169062949713295181977759431106642182971365394344706746649929455197625473102520505248266164653763714760512044998797007520538612746802457781361573998498302938331886453335253813884214823043182166895209986887997413894597503616246425811104103464977990431130337111637215003934447138304387931125717222779687254681539262091738593064190224327507886959343902005465234323462744898069848129199334688559904490613339221623173864993527071034854816013651306699786624082331341791031969258198290259383775264499302857442603690523191711492147377236420469187597084778823709710601210084970882023228614092482844873560575812987411477876423361610004351355067804531052906499072613496389339471325682254617356043169126278947793180798277633089108717110851788585631073892375401449964233907891070927662441522057793487181218810576348350744685909157752312889972898873694580757213764881174892005479385514450083049440554305735421886980658104511578973400723043165583238815059215315207021529681791378427609172370264598342219002160949984129778817886161440851447959192830889566139526705716139299730212273457774242242593109316735000394157513938002843006222645351849504305929054835556430858336471560040168655464008304648699045944921973506802843748667314525760341228817048398896587294849329702184011346166685839485447250757782759248153602573229417442021068031297465917842480472078708624283640758020441190953245603013984082106040370019294341339279531597278183728814479613663641663680055047532016349151670297592301271248082504769832457843601182057410572807649803745571572039231088931015877322548015645143884480578992620550981124383207240583472327826960067967843469917366515263772096643431126503000926744694661500377847296563070699603881841025681492154975807264621104633927835753299684172684430709655333966438141834101318352333436235317816131295151500359285915817489247352652807278560)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11374757663827588863583884715332098914083544233,2476109802223597047312802487467,631625224633337783838457141342288332070061,2003732131537542069766782277191750594862389,11374757663827589150785973829540322690680364406,37635916076618324090234,37635916048028336594333,93182014782075610485497974440807686873631494348286,35434110463]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1794697858403559814867394818160931406882663937138190080988742603805120491388746599809604719475001531671692635666468816275070958573847585925003653224851866676245268010517869907388923161330104938085667471789747153937814427955053709378220055007644668613975243139754454189400260354960208917096569238173075618800655512185999471499411313978587096365389174946255372530538982169513693545154382311512143183362835479827381904676993144693233901373899477584804639006748889625481230323679538750116938802838759104626734234532759269164972998917782512104230774027467719426953649128360144619523659423492093337020871611528733064595002919029223934070519524392467254164749649106766189217662203589297977972666230512461961086509158574715787820951582762356454222564495142131717264398322710063034891568992299946161780566809828575975886717490716804277814544441471257071878070016684353489662749467420786121227668317653612146667855628639798215522883052751822159118186380005778678598734657541978935157715592844245577495290324812484911893185476237006383109950088383229213084178294432403113125567600401979157534157279218275203491257303805745652929387021709085168062572849343948966653567101860075667795885364387922070135605076007937443703284080587774318919418149821911013850358539330028886066747885532819077415419587586780281549600286280987456045892729304712154967963260328404656667319127851282888855121880932927857946127259442333655195948568239419485162019691358672331115273466434762378566654322449283221454918903492423912363891074526401974789618426745649874021425751330040442440969580471885452087296731103791865361526985822567838843805708432544212275996607178106196171663862081894680888074370962342047496018131901324865066791068438939633518034889968986579950798091683375810790281701943231267140590553182607147036747293562894389145555998060021411539603766448752178725652904239489724712857338547527395808779895462642347362488642690371568919599569392437002855348577710466050849435041751082208871728607033517047233139123064629405125255764565744927984423191506188683268450070569792979924175616365597539916731798686684257278821987269436697636723188354767706672901365957557830640863225586917174798856831676734413603035285191755755029080513766089691673615945579853086112579358571858699069170482737270939959255587578465987852159769126575338134474555594234165791326698448424015608798424825605754282845399409227742546131166887657201345906831527578911981768610283182206945737255018496027688281090441921271375631381141185005637961834792543890629461021025131985992185855919735056697779534469816655482423755389630222165956377721385065421753699089433003090027504568250569388888052466255638164555392330445007655045275659719337183864840830823545948485364253196729701909596195702176867210559179470047774636119892)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [143573987109859426783292477270082625035,3260969004756770555,295005056854177621121867523,37635663806857926156064,37635807867068273139489,1393966071762452872272037522319671197081448,20771713134083672740419935598288746,1393966071762383533127007692584784856620910,93182014782075604481597688778181176286423108132757,36011359356102146695070,2228553225847157128276899798943,28272990831202523395643008119694970384766343028015372586844280752469286842,25475914770253874358691797645828028,2228553225847193157073919123390,4697656361980558242276180109949633181872199860261433786421851705454299356561787364233357497142494076976340943,370281917236675045944190789607358473382248862379893996909956603870,8544987153392101593004037199299093739314192049932998113485647121882487302813084674614973692485631]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2338333223158277321700014313130271661086256181352053277048935601631213127331446961047202020911209878773684085504735620269217315178177262831576990619176097520350473569462748649263932557561005202252318748030444151467531100583081714604105078350072824537266455730712387836414771553741217534322195491564602281338833652778491736413739656958044315848872824591362519093582130999042858099902262492573898126916997578666832911345291484947794293044518051487013116594237342136060017776413692627757773360341997213976821341620165000959874857631488590036517223336436300250699952601969893735646084080278765446589104426231006464608181120483406530372184602784098149375266801776574321731900762216113531255326305598295984557369016516281688662002804845547941388749980637016557319181639903509546427196221546672793503716047233672499982598842708093387506914501864927074006772290418098922245892569882517443734085595343058958517103469387159789910413668129761033636869851968979227969219707750468151787780096760452159978496983531192422555042763507297185210294400575731158632889334974215959681556943396740213133062839792803473529479833395017165809006816018461648584385571842250782692991169250025753988121483908122964947157560387385337260883171457666105319201979104079972000285851791987227339694248234898767673738184892581430500013309468108643042316438204743883929473943435287380045693389405767879246877854151628894964781304848093892298307130342757160690269750117598452408255976993325035756431828957578117694079827160476562363277468123300507456465499366294254949747538973086467927350199835828589648568833140684595931999611802312719445261603714580609987892376466958711890791839875201050805331530255849181545875202043750631483645605340599666689463769252900391256948972179563297954825190071106085174610781079616300927902963159360412768775901821610715868319708843850005116751272559055628558076094361500369340575048304470665113168446828301025178459416594508343413852048374868837564608766987441234950372749397630757792828312574720909130633956576281057707219866928120838433763873562080057735011712783274181236376264330188895874635136830694327909371550849962649851516012157742833222384069760053869817938681226818209845815716895511070493268869324847567370609375362311545114252248318358982553005545867891172292294405414926430471988421413487534692309649128560834733416289279977781951440719656381592183057246077067388555962291085950203088668904029885140384575266382766186136175811875775544062720205415969307235861682170814339849586826005667316632596792035291054003477655189539989603169566942309971505758142897800464768167521623486363364886750845349330346683684261885072336542865551077043845752979297626721650107611606994806975918630356994957908069395264321862495691790492422886543406534313643629594549967165467527600)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30830530399283614835536776303386632,41525516543454031741221571468863558953422530574655747078279141074633891868,16772022499487229543104469770582475816322146333,25962752021863695313028309580292127,2535592584787088904004961869856,20771713129248412454085742837112957,2525686645587860679074663112833,3693384937730351234,3377386961038708142478320345222,27585225991437814779633172836819079,27585225991437814761618774327337096,170161873994446093104884662605880500365,5174273840196303125204644886426800130582257807,35569538438201992585360,37635880019229707378834,5709671415985387214280922161650049456648626323,3333000207026233493,295011697790203145453445272,3763492480381300689676313403545,4100212171066924124448875192474,4594197233455866011,3763624253738522689202814820508,218001829662727834747721229707197784221,2416724947079145512409830957224,6277865079163396843243684284651775926533881077902250451113,2535609512847940792173610344620,3405132584229150898,3333061792829808819,37635699906023689298101,1393966071762264641311226637231107669401803,5136289492972309045356083351229801881707133281453982275124572088541449,376352563012112131873286425121265779927740394185897790435339241921975931609383,23071712962654677566352180111400161092381321553512851307760580815648250124015531303233,2738454672705364297,1239234649656232314649227126607506184886287383811465560,1897368297227254362588755827061727055100340804035211579538262904275875449558114815]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 900121188754958897942977419597645876770491457022234677725224055215418413391182821212927957929081912873803083915037150082425857046913209580066557739850118687493451570592029288593328981512876096746171686959198682803229938338926227051814634342442298157374419168797054942390201641395399460063794601734157335704946374332466131637110798763575228319765916121866638559912405264805525646638034489096346697653453552234432055969937855155589396349386475046157064337711018296339524739591067391979914205160336967269144804321286292874555425124213954982484455930832293152686878041233663632105614141866165140934208252921909853004178510236563487608534601087663141161582125104234829183541808553380999264796479491856034238484085616407694270700399639357904366672756120600760064735243615516754684015545024760958108024747186767353925279778697463252576845786420690545390298122536839127776094375905101353895935451489663273963950809364278073952850197947878794750058685848414561025543829531021408725230718848545622020548867051228217671769142497967966011692983069515037388243861958774829808447654339988197210797922424092041690155350388711602486578180880601990004761359928410385140589658249890506120995113313141536544663574908953866591823203090937187134837893922089233112028958476399846082904690381593895387389325774428941942164513146097482359215438957593744165010167338930120060705024021381093728396450954737026525552072677742001881136219306356375616033957527738822784929732869836394073558484926550508579926744900710594393299946566460882161088425521157907209766367177454767403332661386290690250770751900650938544683949008174877859834243428129332142892126651670233837533620220807472195444769700709028439233699053189815597526605943973808682107566667506647669811474617830374873349060363351511684010101673136554731692143020179652782974822804216812511776560851775726533712614968689343329451974083482866317347227113582719086672293454053427619396644462487447088847439797083341142130343049461912150672281273715826970343621662261143194854589621393191113407634660404733726094623297950531830659960468692859787476467559629376428309808609214836751310793808609394092278944008365737344391195081840716419093370728346881404237327088797111998734707553450987473813552624411367844240212327215596818251630250678386421867379894980960304882991210087996121703216051107202732924647071217112546893116625181389205559515003817557750329915563186431586027256786823227733505437339014329373881890737666559795839324947565708999222452999521653703122809617596607084454424153808426735695612914828491562112484548022895798850953215670032430936197974726120228021822369548698491530771788818168662871064293261948606989249138970064142439269682645738379956269616811357409220860966001206165378488660278344827568057810727117167198890742629862402688910754191811296032264709997712377544511100087074833059481243132085558945103980868500355703104978554877)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3169321156518168462776132444817,6277865072220862521832582220350538320965808871398928130841,3242857830970860316,28883300214535773545686455465157405,1137490388571315917745805659114979001291262270352565024,3367337157157936372267916501793,3525801946881099906468215399202,25962752079892577412450061363225391,15543241090886109733187538908608340691382093719466665892235627878440202961998381163391,1268337635835819452232566808430282223188131974682121139432499405997675205217593437043079865428634581027282496205943342107075759744150362003186687]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2203098299971783869443431230780395347018980419633861136116298384955741136172135279224491870097312862172003936885536217155443318113664476040956667914854479846424073911895598975973253196899924294958927104480155293036758147229004324034488760988170850604712661112889684677041248280115835001219039264918767806875053918234145058334218462384663973963423907125140131503975278239020385860165571639751879155606066111849246714369461332771777875796955325260425031309104495759712381036366106618470983395175197516745624578375305398656836273478552192612767415668893182019618950145633663486206414514449749739189908551873437309702404967501169852721697908587056112299664375812841733562801307748364067418346162562372653811467271128852331349239640577954471394122894063639608021184433645280802579058640723654638460184290242097064523616950739130815899615414532789802803541993522585769942481976733471837157730878310278971463401854399061166702658539381736220787209182893480936862255225839556547272028573173013155723823186305795601696813606008653384223605190835118829920718950316474460618117857287763649150292999818744223052040285210733900635261575346778645389248127872611358461774338587319076711224057721799383566684153716024071963374770080445792058496805955488943588732376888268762227978213657482418476415072303757853685594233580651915302594212875042093287440728504519287441893562203743704069150642565618028691692600321973940401626400335858177959079969052804559188493590641578566955877029765672567007195731916387229446558532489015644973044292392361926978810690222670516083355789974310706653058408344453748320077642230903915503234651589790025420958056277727502463422028423379295578763291864072187902344310334126730628116693659044035943878462665764023062068946072818391519656179328330597046970310297193262890719802288410715918015110040373709991909125729525567379196295883679120122157056452452049292707943350347432079264157779265658204423283042265196395609475974928924472868438987141808931389836820654586230574191893617983663510712196448678964866448809137685327113536012015965631059663184362701463858994853931571960936650082218522781665141821923651022832462520185847120282106051478116614586528443572660125828139215788332168095904797439128553396255745192273170343125242672848759924656973778823736822910365677657704213547621578713001593554832287471761141503571906735950661592206487336114393279799301271674136520791733215310991648152734626880950681257029467808373093683655201555009019969507945097549184016397921419673852370263671546815107064901369922187245595280219361840964873565713074039906542007683182249811082400409401866837091533101284456547400898770854412342083124339605033587120459681256586582034135577073616271989518896115128318792718733398037631697146585566607851980)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3763488852275532122107911185461,309521760077484973330572343,1290433822012900027748731151259301368964175,766340951198835757054367650780203348928192841878447329,696981374021653712680776631060793294464243,5517630535910651772382718169798828264806402659116595946744,6179752432896559844318704536020516196050366689178576069886,401548312415724454345087260062239223844749944267595992130574656783,295012141214655439283823888,295012731618552189046367507,16949894967452760922329291900006122343737730327,252568654493521373645191966818897372444,26713858069393738999071,696981374021653712680776631060791145669921,419652679416554426531235227332397667378983515987393163168120939857,733369835175393600529940290974443184804871738035578226,2179001774795802811204803110278,51226986598269193394595772810159718201541060778152376585004542,2139420336602033778215116121599]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 7366714832929814316214187567001291125279569830700199821598168500603892615862948895943698927085233869604009129411716455898246718257381500830237539221113217285152297611977181860547648694830487150141132710630844794875127780569088382229043080837095338767463572429562368770106051298039409935703438338118365593469727472159270074412165563471228714902391539267951386146342180703088603060478215164661100729594961910904754752054193009093633315640540568168649010248808350674194480395413338638387310075309811831636498737577177250534772125703959190273886076902186228266470090720852839151099871952544400137803631069365448360536895855750817148877866274245251552775613679868344950836707405034544598208241601825242907894324401712434453213004992193516375284895445614335671878147090367458064683082436968475555261547164097481381551663085205636243585541043829172035874383017876692311068414230295771686129011054088412294900181161153819980291506245441510581373032182444057148630510203222292964916520876014022574098369500987124583775693652258913751774996893672228135626823085371595730099023991819445694786019746672576071468091421735952792238902535057541249727137452833543770867983314156087372355333839702714660738850702037529114110100362480559360187156562727314366692105965215777534025207085998773251759749959505810306237449477200858777151911408112945504663383612584775349880773794125956729690370634926772743070771541847772779246394035630087402519901677780597527668713435977710905498367504251170030881690476652392079834892454556099386176295628080093686726132108315953755977142198914735409525615993047957370427600608877270081460210461934449214536121266545584947223446055098491250207657159222610491696896852242286861683595645528676057553608128076248168890987947333899386062713548609309379029474323973967259718024263031130046540816930210050941339965942372663376925770605720099986514554764378901490499665091882725652730811011963212231589706120151451918292492303217632911088309327207268284475539955605350496464037286697470489237848287258768645271079693257543999727040969803446756190555746362198895147005035919745948426126809309350277538115432040276987463026007818277977649941259532162752630257833248744589498824010869631545310976240289141454528217275978441184909618024522770458743625559540977927201601287173070306060158311462044283028552238774946801829806151506091793439917222475820909541062490218025862703931250177026187719201314803594363903406003218000270275260230648549063311783287580765720826632078052031236713005080563644394613005930692894457990424558197523277312739658943352330011785724091917538193423717196384595422569701819171263434682529809232615632532720124673856681501794682531928534872614053824530851940779514578458553168719997914802411780040001200980379818575047447970098023968556058995041505671666501949756)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1072655101268941443005573813787960853538312,308309292032646025866487306,3621195402294601249,4120019202840080170389483824697,327668424517179,2684411477176919613,261151591571659518334740030,29856974738309073029393002677151343,538787542869734,6253294262484032396801241798115180631337519852032098936617,6253294259926002987369556208467148365189258633893770798997,20690543876752105810274801710049175,36602664210315654473625,281711595204945775912855452,265987294813891301225670558,20852842751946983498585820564760489,51226986577315279044773309539376997487719759304096822394988500,2069037098021378679838680594260784024791003,18466018935978713276849992267578224481392437222,2085279138141231725093703752285152696627672513088193605153527110267449216985430440289535166269775437576563285660798645475220493281262,15482406690829677972833761953403047099130132249835628190808915891346171028883259369471]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 121776277803690497486670282674789215116499146277596015500681784263772424639898852532093659054291222428168463406221535297539469700091938056942094099498791679695069596256700919943249693774446401399170944376734997253101758511984121569063621500619799618951446869063946883629622340411139504980518845184714236305470707148364059714300026875646696668268845877357432490156190102163049101834723178094147591202792841755197575917440215149197657626378124282761824478818395805531264676321825633460139232250142671244695500091507054104964606303929102770554994973339768583757201504996897335312982750853524302759355897762552309233814110948642153340143328546665440953750935222109336449315858200207586773741179159022079550122840492812744978108299227154830069153285825869569328541773036315546274175777750447040065221804242859012658475674804315779655682866106998735461164027733235242213198047614061992428021419839840561505003309567691562819811354460200458624581541436794705601085411288454522079595980090011248552282184010574502058083628306391557128609210871443588152780767644991441440551238303219275743568261258309891915588321571470912033864845490417801052346562986458820979963361120508041162953554472466007687076781778825893611339532737484376737882599916282708677278550580938164655886300512240131484653349173945354836916910259728521845707299047088975332174964657766479053005785279229303457293685087763798236869052438342731070648644399003876519349062207272852620040495348939386642011577575788899945231328498954508556996652172885217595265068141645151013299322110012977992499145237446271800604667062195525059854412620189709741237654668482218929096478027945009918881831648067689105971400587791753880136860061315914152776159309602567724392364702950550958121769951730598879730095835674478746762435762692613112676397300567149030350068914271677906997543175860432512179047227503221615322374497304103582203095505811498304098461906944225080008071160156902127669464212565660297701255510998460568460101356385712038584696152785125967196408383079424862229468320447572010770546920206949287687568729638031925548951313353427013286277364431820464490128484987613766595360361487956787724307290720386496000045636666651576382470249807923936969524128179193611074517069343173624482225384332956710981509422905934200130140002932300298151706597824115710919307658344462752352548203951700633765192675105274240230320412641642299819043024351352269325786826948541951475468890371922229173515146024253530604115903198149232355173706157002457202540210367595169878040172437986560927013752372755440891382948785121666708835477227256711687308738491859851235802649908412224832405871072744466486375741974297570357537925375279635892761065479083219054368522488297977457004710662796580040195226780079008059982784584564537570921253288859642112219079140898977526301312825897913118188659250697489484797)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [696981374021653712680776576962610640594981,34831632655246777526335,332092512806987,433248119990348,37192869922289237240092,37192617700917553015070,272040188702045547884980511,1252388665944710725471565893497861246724388,93180765891327875194137205048757118823280786647338,3723878398533872701730648795436,208709485307637860243006863087519050031,35569466310229545756976,696981373615767782922593417164850371111219,35434113332,19797870205722820133627166364707126,464029343230263,3909335605877942586,3909313611885717821,3909388382434502976,3909388385120889155,481642735675716,4017487970317314374,2720464469087758665,543190959204683,3909335605876369742,4017688096197519695,3549129003306854737,30108635455094245337427,309521022117658833593444692,538793987549525,4197618765568026968,4197618765567109467,3332927621004274012,3333035391398324574,3909388382436075872,3909388378676406626,261158675986180504375535971,2436561007091605847881825429860,309521317409705596817254757,538793986894183,4269685152475916650,538792913152364,4269863279803902318,4269929250501568880,4269685155698977139,4197601170159839606,4197618762345884025,253900693057180352771139962,3404994012745967997,3404994012746492288,551988125051266,309521021829217316309444997,309521021829358071515523462,20284846005062992234076530401061257,393660598135178,2792522055609624972,3404848873453005198,3404862071351159185,3404848875600488852,3404994012746754454,26861179837974454249881,26861179837989486832028,340889142700445,393665700833694,280499716879306876570184098,297428516934245598341310883,3188794843964254629,1822441184408178196353467165096,3404994014356580779,4629973125887437230,3404994014357367217,4629964329794415028,4629973128034920886,2900529283439929785,2900529283439536572,1584749446703605406305039690176,2900458905031944643,3332927624225499589,3332804475701963206,3404862067592538568,3188689285478361546,2436561009454662877050690349516,3404862069740022223,3333066162691516881,2416674169685748197033971165652,3333066162690599382,3332927624226417113,26612115992504192394536138495109595,4629977526081432030,3404862071350634977,3404994014357563876,3404862071351421415,4629977527156746730,4629977527157008876,4629977526083004911,4629977526082480626,4629977527155173877,4629977527156222456,4629977523933948410,4629977523934996988,543192569817597,543192570931710,552005038713343]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3855537751755367225799001405863972811730174073883928820010855603725612281157367037767777519435837210230684703462983403001455797819885274845242052410351597835456266206332170289197706740312280324868451513124601505961334905964702035581735893878197145559397479172530182867999942518684011038693700671076943018818582940888934872125962665760500216316970280877346405781108594180427096800222545347900257155304537084667736846516818907605141557129405853423059650845566526144613386475931533623995323835458478827638205413169150099363091406395315577998855006841831741882942396120745028113142245361489454511459784658343959436752770993791790741839011798962392799179216596240200573148471790200543779809122271094745604126429128834470204233068073230001785460836536864694613369720959034525138430558152390470370992560491703759898338935437431178475279526898746966040186169019093609021057243114628153971010934586299857664021990617261663309049144954430080929644819773924603463544573169384057362956749183400435158164906230952487074871361926211121461661856181271943548296109241122542688218198312541772981378043040545653576570251958840602975437538396830173453502254084023241853760078645019402062192715441477741303574837570897569304615151790182926331301949634441433891234807803120660753407553165375446416925231883498685512163179137630214959100443530791624807902291897223933011025151355956630661443513678868243295402241630283365225666384147081861050100679486269551630488199415766266430859766012074734673917429279939447978127053898125944645269936376756502564071774816135708599511017212246725653992988419170117921046483824768539258075026040734993015075452642517160844460574033687809351408483893287145951182725733472634345061627318672983058097882577509574026891961934920359608402800551303003226873236401093254235714822792161695688791254911026948708183449053751949056899004437123406102416812447561654688522949520730135787400972883626868781402590934198031469168120752798320103043745607501306759772011219900017838745877484299447161791987445415482515984206943142739880484660518497778699667431194480061257642859654261080615850560232912208170487637957587402261362236052035984727559497318240946152120825578355976180366235808441439151713293442594565776581771676450428405064409446288166198211593018513402500914625989148319683125595736150939096467400752240699426324223379368548472322829336033118621067651310589196641875806475006152123860599090909455427814663021201052540242872025980324189718435052332648948227323293899326668353891559927814722003112255782870819690202842342665511842714098526158051872702649018172887078493648849646164000805869773108707152462106489246397829517366107754796579697284017507731206678993947386950883240387211297065623792983229155936523313572383644852018477436370518892499322123960055385671146147042200039932421665243302225554876473597128647951857911927025831196382717923586521122641075538824177697934677568991765295840514025625083903254205739777206369841409272801731473005579917635598296823989713900005203748101891651501162857026538149215621381493048219800394071308990909310211476698548355458679797286821076084632169573295140153657904907254670743215126514927049893)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [551988661922304,543220756851201,3441027209423038980,222465965343991384744143365,261155133346521670568651270,261155133526670053709982215,295005647204031185825704456,295005647204097173703240201,27747218096864454388234,295005056800169633320151563,37783111678449780795916,309521317409705588227320333,229723652944902799149246990,20771604159083880686265386021038609,309517479982482315373718034,309521907705524752689801747,309521907705524744099867156,309517775202462693835418133,309517775202445088764471830,309517775130387494726543895,37783219778036588030488,309521907741557939702278681,309521907741557948292213274,309513052187373504032680475,309513052259448690256652828,309513052259448694551620125,309513052259431098070608414,309512757039468324679854623,3404994008987871778,4269898481625082403,3981597723841145380,3404994011135355430,3404994011135879720,3404835679313472043,3404848875601013293,3405075402644662830,27893656907024627018288,3441165772315765297,265987294922175630145366578,265991427100947726281353779,212794558642941571084331572,265991427100947728428837429,251482546378114711788464694,34831632582670418061879,30108635455098540698169,267204780931709796950387260,267204780931648221076171327,552017923549760,552013628582465,552013628648002,4630252431102323267,552017923615300,552017921387077,4522104459341277766,4522139643713366599,285334240503034159461444168,4269929250501962313,4269929250499734091,4269929247280343629,516831403190862,4305958048057797200,4233759698275674705,295012584026615990945000018,4269658764196850261,4630221644776745558,4269863279804295768,4269685155697142362,4269863276582677084,4269863279802067550,4269863276580842080,4269911669321378401,4269788524017232482,286545526587043738820192870,4269924866682530407,286549955228785299640724074,286549955228785302861949549,286549955228758911361657456,4269801711714314865,4305962459794516594,3188794838594628213,2540322667446676086,3188794843963337336,2179001769039697793960267754107,2468265085219908221,3765255598414244480,3765220414042155650,2900529273775860356,3765255604856695431,2139341748600321390945778543243,3693261764239567501,2900458905031682704,24794892297952102754962,24794892297939217590932,24794892297952102492822,24795396701117885098648,24795396701105000196762,223678138114639618760288925,281713661005989281802791584,280502669871779273676958369,309520136601859309996354210,251482546053851139497536163,251482546378114710714722980,280502669871783671723469477,2540322671742036646,3693261792425683623,3693261792426207912,3693261768534928042,20810305314711457540782,30107626648762680126128,30107626648766975486642,2540126954376932021,30107626648766975093431,223678138114762764062599866,26861179736819384494781,280502669871783687829596862,280501489100014571170835135,297427631382417280946875072,297428516934219210062244545,297428516826132819005352642,481642737183427,3981663689977637573,3981663682459216583,3981663689975409353,3945494157615573707,3945494137751349965,4017692479480081103,4017692487533472465,4017692487533144787,302259497161586142177209044,285334240503047360043428565,227304030166014491901700822,281713661005971689616747225,281713661005989285024017116,4143749286164998878,4143764709392558815,4215875087505730272,34386910944130993793764,214005550966207418919856871,214005550966101865803590378,33945342142012089969388,3134881389465742062,230931693140413786476227313,230931693140550125918071540,3711348761387051765,288967807336567059718843126,4215751927169657591,269622632606972250363505402,269622632606972247679150845,309520136673969689182350078,309520136673916904034282239,302267762383909433500445440,3134819809297476354,25476885430105614927380589228993284,2416686261009979831313793166086,3188924607005862663,23761586234516103375624,32173914188796843174667,228505427822304281140046608,228505427714204695943621397,22286062947366245018393,19797870205722967851824703669185307,262354761052225875018033952,262351219097215336421567269,3981632903649831719,4629973128036494122,4630239236962790187,3981454775249939244,538793985321773,262354761052225875019606834,32174922995128408386357,262354761052221473750297402,262354760872077488655477567,538792911579969,4413934498418928450,327661982067524,340888605829957,464033908140870,3981659301863238471,3981641709677194056,3981632903652059978,3981632896133638988,4017696910007610189,4017696907860126542,3909584125302156111,3909388385120430930,464035518753619,3981659314748140372,4629946733313403735,4629973121592470361,4629977519638981468,4629964329795464031,4629964325499448162,4629973125888486245,4629973128035969894,3909335602118273896,3909388385118858091,3765255604858530670,3765464512067808112,3765460114021297010,4017688098882202483,3765460118317050741,3765460114019462007,32173914188804359433082,4197726519855426428,4197862859297270654,4269924863460911999,4630212847609850752,4197862857149393794,4197862859296877444,4197862853927250822,4197726517707549576,4197726519855033226,4197854075283450763,4197832090420259724,4197832094176783245,4197792495115185038,4197814485347740559,4197862857148476305,4197862859295959955,4197726517706632085,4197726519854115735,4630212839019916184,4269924880103910297,4269924875272465306,4305962474826902427,4305953663701494684,4450068862515030941,543207871753118,543207871949727,543220755540896,543220756655009,194651372189866627919555494,194651372802360576362195883,310712679785004512639495088,310712679712929322119506869,310712679784986916157434810,269622631183768794732407742,28188912916191249411012,3909531332636322757,3909531339078773702,3332995813542210503,3441165780369025992,3333066177723902922,3333035376365022156,3333035391398718414,3333035376365939664,3405128181887937489,4630107283754331090,4630120480041348051,4630190850398170068,4630120481115089877,265991427100934532141820886,265991426992848141084928983,285334240503047353600977880,285334240394947768404552665,2900529273776122842,2900529283439799259,2900379739120741342,2900529272702118881,2900458903957941220,4630120473598897125,194651372802360575288454122,3441156977833552875,3441139385647508460,3044734649991179245,3296967015181069295,3296967002833038321,2468265085220170738,2468130931916418037,3333066177722985463,3909456565845634040,3693384928871066618,393660597939195,3224940212033039356,402469310049277,3333057393710476286,402469307427839]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 36400259935103219924288284910302760295873267558285642313823491101032182195184042377131503247774273640468638991912697113893310098328518627722237370588808442052224498011455421190903481251130106362794289201632069282323271994478371483654748897127093599515959789713052584789425400863260188845246371885959467949981665025721203482387194280791215738908764124775271968557490925654857315718047675854611727693675419037448765581892814424290927129021483349820427658331342964925383191839597179582357247779457461652055837396265663523406335073099623597352896025530756977140051446517737952496842762780148987686678397376942901208466031894025839281292899020821389813365911613745366602822010855402345312254071689092119243500180802496715769620263426592721166919233983640652912994424510331276813239530444140752951712246192963595491044660275750919790908607972327047217947551153689144082366374121673296247003638662095674626298447212702171460458960966579775403779863804903164735938599194777231446873123244414623873435075052428495889716461337062411674365637213161677006559043217236435842252146873531708464902717182097122833352739970515908260309314456772959357789094109994301965722067909837819202836672177156534631082120351000240170294650869722323043389722045381875679462599287496136988454800005328173921504400153894708513926004937640689589388890507538084636213805011743918543268044620975940484762996227163282087677120541022862980426412893259369967447042399699829424388759721691780020625073261088991578136406570378597444734295956470749751031488834408931737057893002834049132590469926846734413883513383395566325228101246087677150288291784435579709405443501279509022084924179205930104563125546195845028142101116006541373459115402977888875287089421858292364718871980455677716837797753065588031176993464570783722158073486255229465938935297649345761232890161684164049060398259662223474226813104218958780391159865111974773715822753968583651800742231580777284567881695153249037113386638610889408807464887842547328693701684718223829020026393441065828181583182404541551635435931967291619203952000833494653355055592388489879037401796271860285929249208868101647932113908551306449528858479594350437548883391756822717769367482137310286966101482314279284337366119562035050759581792918633833807391971041758215910841123627552379650324338110345178181556894697812818767790609538624494072540257430539519991136033016159684673383905184597511557601397057109470135667923299152410822577789042214916290893511106797455357078210041093236039652411573074063725979759464670407692984276717583201199464719442291600843726558010988958460487400567589840888041314370705219059089106044798131016608383768750919687786726091600973590280211302717245980841800985916155927140525655642146363687025949148175261248211713064712791871664709817944479272532566859502889657797799922768649431970351803583931960483598119164118490117028235129067305022859688938180849421025056805645700895301749570602773728045054908896366810138708730686623856584074736059754145559202550676861621465478276914100314067642526634163294901182806550834676983609125467208390398288143758481479376077208407012868392522415125228216873011492424344757522418097466087271539979693136064819684506539297840401835763026813603528769433599254594562916623175858423429651930673257649656431414222255042361752942701645352973281287638735271215079339305932663470221173543183149593798138789136757646169619361574669813522372557032842367073513700435164999511854261830486931638914916584149403217725898516325929644695723088280109572006571605026947231653777815025874518447858301542751592070242718768034881374171260083363614862838950918794914771825260323476724888453946772530313268243375030797514500635460941777444299537021933041157268939800799473022539035124969961052017390230300444906464357766497876549707614714622576251235583364933800310112836419175889725992232780597464655717481200972803606013)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [402469307624448,309520136673969680592415745,287759176700890805498817538,309519841453954130643528707,508035310169092,3765460118314429446,302267467199971058545208327,37783183744840985619464,3188911412866329609,2972668238117612554,3044796222642990091,3044796200899718156,2972668251002776590,3044796222643252239,3044796222644825104,3044796213784882194,2972595670350179348,4215745300034661398,2337513710559445538330243378200,4215751927169199129,288967807336567059718384666,3333066159469374492,3333035373143796765,252695900208876776013212704,252695900208841591641123875,3044734633616616485,3188920201175378983,3044734620731452457,3188920201173806123,3188920201174723629,3188920188288904239,3188920188289821745,3765464516362775603,3765464505623522357,3765464516363562039,3765464512065973305,3765319387536960570,4197814496086469691,4305900887143361596,4269872090124397629,4017688111767104574,4305962468384451647,4630190855229025344,3765398553447902273,4017666091201014851,4017688109082422340,4017648513778920517,4017666099254078535,4017666099254406217,4522139652303301706,4450082058265373771,3188858635233537100,144901349133823219849134191889670351952,2179005396702870815664835013714,3188933395314912340,3188933395314256982,4630120477893864535,3441156982128520280,3188933382428437594,3188924613448313947,3188933382429355101,3441165778221542494,3441152570391604320,3441152570391800930,3441152553748606052,4161781306925263973,4161763684406013031,4161781306925722728,35274102256442300443753,3441134978205756523,4305931677227494508,4450082049675439213,3441126189897165934,3441134961562561648,4305949251964775538,4305949273708506227,4305958076243979380,4305958061211135093,4305826106662464630,3729365358919298167,4305896488559979640,4305896475406642298,4305949273708047483,12982267467400806311717228552006781,2436561007091750084027724606593,33945288105411482233987,34979170574622059408517,2436527152446596538720227437703,297427630913880183925648521,288960574339203587943443597,261158970269240612908379280,1916636463795692325614072309806430837288081,309521021829217317921041556,2139411874859382312565744086166,2535586537648440792181857594521,227302258882196275537259676,261155132968157723046751389,34388009956585591942303,20284826289905448847676945359842465,222468621639056402794032292,227299897410698060177747112,227304324917506126621846699,253896560878381844193488046,295012731402221048802192561,261153657138559822728277173,2416720103701300881718806064312,309521022027578026697698490,295011993460532464421448892,297429992673582371053251775,178940503226575527728786627,215210638998255837792578759,222468621639056406016044234,2139341748600753815682359766222,261155132806010540784626898,2139339328978659500904604511446,214000090081355298722163929,261148049256180663871876317,27303343091059478244575,280502668286327467560152291,23761730499256014089444,261150115507762287208279269,143567333845580147722294597092966444268,24352170440183073254638,17931472532025100451799034669968628,2060181287704068120257170517238,17526062023222714032383129681833208,2416724939404651450613618486522,227305210361248067991776509,14929438187508089520926071361907968,33945288105393228623106,2179035627817570763241108286725,2535596211121753634608466636040,1393962747637560196879402538445858148461835,78926708878856106284215240544163974282423696993550,19960307770096206695849335431408912,1290497625118956961191865082606757901643026,267204928253599367701540117,69792323650986470628712592311656961430253956902166,28041321078955369508122,287757109908769475543444765,20771623968550035493797628031806751,2535598631334360073257549311265,2535603468218824695829374119202,20771663611648611601989458031815972,261146573588835516111662377,20771623995127216659456479262944559,170161468177813165923924059079623650611,1393954106114065040293544507804626042170679,170161143768267149908631502665356946747,2367204931050850553443844566332,295005056259511152869813565,208704292347160039917571852228042337599,20771544684763355480449786313715015,18466410983133816316427000628489457990424472905,766339125169244630901430603210063214820786202408004939,2535603468218752640433017269580,34536322565486465264974,34536232504485276036432,11419342826653051267887532238575831983011671385,297429992673586770173767004,34977260795473318554974,10571756544974495465731690970282043208414932319,10571228424747192403343619699141473499823615329,2178967919116730649118830898533,4522067079435595110,34684058707055683251562,2535552680641041085551484874094,2179035627816958242905461042546,2535552680641041085551486446966,1393950783449644545547652123200559959682426,2139382852079341359376980782461,265991427100947724402306430,2535567196014765604528758205826,1393962748205616195613820747478534190673286,4449939106989616519,298632867258570470497594762,170160981439526634759410255400004005262,20771623995146403237001125813038481,20771663582629964478425108410543507,309521021757291681923476884,2535603467923100116571523132823,35124870803259837328795,2198842661361722366229431201183,20771604179638571621174652308565410,309517479477901026290970023,2535523666421370264075031686571,295012729672812405223927218,37044827386399963753909,15165454163532204073131578925150573191020293560,309517479982480116350463417,4269801719767412154,35273453658931121892796,2535588959633141468272687066561,309516888839801699788664260,766326697141779715849319266750249755636332452737822151,16949894967448704271987055250708890649181695433,24351954225629182438858,20365975776477002337445484609940941,2069015164136825738992925721650736446189006,34683860315545277476305,32617572777710674947540,261155133094205713235586519,78926708835286670145753175095163826962891646021082,208704292347160039917571845630972571100,33945288105411483807198,332092513103327,340888605994464,233958488471912458624851263858265599461,29856974723800044570442618959867366,281706577618392367849549287,2337443590943013993482053627368,19148654818123022965204587353255404,2535598631332954807236491750895,28558900509164714169729300489088496,35274372424055123095026,28558890615315806407566541313322483,2416744296533735573023362297333,2297877871589615669211180838390,295012731618629163450248695,28558900509164714133691718383447544,3367337155829680722554127003129,17850550866327872476104103329410558,1753126215385803378657633250815]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 14058440611208677152028803559966500057521916254674847078561056866954145893896318299399001576418232491909200861191087762814509437018789258134036130031160928742800263268989334712188593938026889414169045900293454884143438417472109544747301464195317440479333910800413497080099852177055980944185506182587270723705086232458282261734352693119357270329382665138087219482425285945636632006396955908083600602433767003232875432779048175581535958510991432009471289148332554942759412832574302521375218458707351449979802820912039998930227688478222088704368004945866408953258451715795580648004413661808488375883865427663249154700927495010278448345557756565049457488728837659423247696541738198265222385763457828320774008656859569871225202169831760552001431433418396173800805478564644637851494824245775973631376423248949353408057260869079566249642096570412448854146654666819182726170590617229911771882146164994358491085160818506818076614036876916925528079329050707091426338608719301057138713599685785657122263251768874827710869456541976178439306966097806329466067931165729935726445424391860416185727312634264007027230934213424519898119586713111588568024647521417930922794482310715916140295218311058644811756961657558726183209207099284957741775597579930650627721838516168765040223836016157193169402916821681255954652231102310213939872450241496116314137500544416882218043756430794014132912649225513182085432777146413340539732154534705537613436923996016880189634169872082390855087754928139972455610932080935097890007567639783408079865644857957783167596807981943614331078369463773161877743388174324439640635869345147407372624295180576559064144314531287835256297427204362617784428557221940930659614603213581735267647294970664577914687648235015004019294671011293844148378330352556534531428359933997972990501175207924249387232812446124560102224708281163906558927099040645936013592354862487232566400642208290139529220879046798086199728075642913182296807390182865735199477500432181984085297448148309425248363924091481367290205270613702496319322927765217134236362548685098031089006156648254277053412130500312384562838252627457137481799363314316337119795609413812837308458910556333001562725957201590406339543317294843826281768218022635395129773071991093988024750862419103839991415936080891310847850741154927924078713707287960703232469267515828048379348822257367296671004249657342551823074242706420090577222053949631478927165487441500622622523294353718641154992175118085601408475994759929837566058055489638776062899636187919071576972403507437598803131460447999433314558874738229280189592076787602117831802392582283302857533937692606191841828404283142343449011882192229630406744652540852816158540380873008703572514527813172431359813489651884789567815582768757072078710426619653274983994690455711212970455136453264012968692426827058944775973998337429605789869232123710148719345361832626175481862905259355594021554152527461536925889284209609538332289275945649351142563615281497852930438753496724461631716668778294236505639716479005563598742260004348798564642961909193690251821218346916183153697695045223743262576954067227341234825270201401290856520613647234673009830691757770282096279501566096975126289813389687271315559758067148932852666475361468580512543899260884169990837580871517130843953300299316542730168990321696158089789358615753993115449943544549499213812008204531993281119080906293666647438671418310560478143079519838399092084166315578229570162326704925543209732802651249168836484836187090029644481723318512966382436403483208829593810781425685327238849860692201724430813826856579052556058553722036823374814990141690886657292956159027045389417636087203326)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2060125674460034647933258837509,2069153403604909313644324564816467725266438,92082712088,80391734061156949949079413867637843538721332932205,2060145021258005555851467173486,5709671415985387184570361218836958254500556430,3451235226183308774105338701916460200688741541845879049718202729377553,766323777662349509022188151624091960906973532580753231,75730094260761244830822016936976119068847497915735387086270364,315249572007940827473000533174830993507260755257461573653026030784691356577267290000159575057642116152113644073267159,4697613806283777673839539494172513967785231282973235352636817082165404194395332036506277599547602907171663844,28272518972893665477515832341952289821252470294750100235672110508328759295]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 20781833105513198844020107726239253968559858092930103485571582959816948234714362615264601689782349330216268549714184758345336002716160912025558130770845711043784416875755604346982310188319090808723557938628148685371443042230367034048914375667895310985333842285450010741076552585868216238774212625477686153893875031041398762122456838845640173758920094735603560827714631578339317206905843793965759306031532390781064034882925668146124108650072997183603912916519761394756883667048225070029367555973002311087545301207621834054450328791053203025571327008716763469154575140210963576964077595764022260415702180587527725773722413657885712123268999772635457170735403867380876287467920339649073104765840315350029165243527371891748926042551840307928567464478241019463157454369126698040663505557508917360860618502252847695645371362891625993055694132676339601306823414437440796743963481272779258047684549187574803973204515928029277673399097783293002888929937315000957303793069220203200627791937027288201428159266924842828808254923522571101289764394330670335972802499488760771778497113503699464765150640042198290386408347904867876784874394753660347155077528311346013267367475309117326784148794296818117917878793058656224033099406436975990426927379691927663940118599641435069880325540939598433568782741447945864442836149856067384235425948553186005236268006320983344340985849880553153400953971404866601118777044679429485603078098952662801406556045577551365181851695611312162998096383438956954921653269603481469242412854652206823196997593971996092941320058881304118123800922390469124130892244001417344209406040775537691357720564735605377673991014736456551609033797787149760560346185382071324940879477572859688261522174795651639132537225753352151063541886651867449018029091752932752318075523362970483739970913066588646304083547445983496303369788039792197226499928670074166138143780376234588251630910660371930422489881405313910106959906759627118573815009970754796512140711555998704231075370305557536507447828113137244166785852438418480754512579590113796998866495693109198251660591753225123241463089398248996320871032382179105999292945669068305640907110496243691796268324036874094857294823385408711434748797591661052649961308542506300575571842431065675297886735096669968254791466613301786697399543536063762130616854521146420235566971416704641194272662930081030451617723262438041322517123122142758318036845563663473664127424992242235132080833891598020426102498699924322246721091074826492043105803229509574066387033764397118127798666686192669045838386508594910847276369700745292061885546399572032570859922264556980530707756555039101542831961979748499042023181004458520475039558871838134210548344731507022158295056108142308897041319562956678076075874675397989742247784707552482001429278251792573115849793453541703820)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28272518972893664643790365797978182756330482749720237471620349481559109706,3783433712218764044866278076491,8600751939835201032889619040186463,555400644403646428804307893589302266048608,288961460539537057539698786,1916587937562055419904715625452750540615781,28558900489821163078004112544542823,8430378666418597201213182283692141446311850091,5709671415985387214280922161235669910001889403,28558900489821163078019504096719156,227302996751809671010332982,309517479045548845933932856,12008493896337467128834206813794625,1393962748367885433997987246779476648931651,3733781919438559667073521168709,5709671416650406999043755440906961516223017286,8412652143098588672327,84416120135610193865603435252910141772,3783299521305050677263134077268,8385798955420299541721888074350252786235257187,14929616412183102225111127906201957,295012730825764712262676839,20771663611646397596335467165921645,231611788776407318281915769274237528249364045796008320302340975023447274467711,253228318989209752806616308317693292933,1862077027363117149589393518986,227304325025605711818469772,4610189620690503477140161041233108333593862301601511387538,28559227342263588813632045098971539,30992789678531565876379088396988820,11414543470511828497563837727187836570582030270867816506024722963224100803787378012588,114634502573,2188933102911955516578702471598,2436553755900015486608018256303,122302606976210525231227183333777125810,215211524946524076824605108,3763492480381300654491941319094,2535586537500866839592181182903,2416686253778423729694073827769,4209121874843481996410426241466,85080896402660028639841881043818787261,28883300220580992939569960044343742,114633650623,113022579136,102822031809,297427631382437072156176835,2476175091301586310109243388356,309521907561303985727091141,288967364398536516628853190,696978715322273238487904572326184027173320,10571250204812923044729704138868933948190634442,2337511293888632119179957645771,2060145019929479540642561929676,46773226782778588182942700253644522363145855218125,19960208737324494362259564620624349,20365975771641299059039754670256607,2535598632218290407782499496417,3397062224620361103849827086818,1143478891931747131265361611793079270862201455909024230,51427436703690484025041641309448238665954956764401666901160446,2286863679005673373862223882692194651353599]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 14134845670340356098323704413534768244336966266124832581268288386917307668719491544328948427921192173581811149212114629066181178836654034615874889468401306352109292587984866534979552202186863723343014545184204555625148386803476415612745079801122211169459574595849394197342729027916796418316785487413003148638050528212536344844409422071810041382804589609321870138340899237849395415027412580566241849715156813251532660821047408704572863318511328107654322190531572678134768829323142078222561163880169141177515710723044984938108548202352995859690537314388327598006636442400363167410742333812090473072685114626501958536303446793060193584712042486567884590909930466580121928807669369554538772704459609060927240608110178612574679796979381253699693088851327876073632554695760843856225897759307565960230059326757213222194190538027285602986238784999558566678575969990753015635579834952707937554325559002143213565978805376902226988025147826340239890634859113675953905428337916977577505435282036041757945924691315282805408388193299047735426356336645775179669766066529378763874326761581852768246988587446026359071086557800797112807387367145631388904417414639348730681930671564556629739918644192349895203588304724430596206179454853849814322066238453239132491088976150300947524840221367075719365525946208917034209193275328577197472495925435425914433898706173058769561479427204178286211274337734510063938694720070987919307462578812307678293293650313029538694669365123245571992058305215335244577345987219659646574892959222469708091598149794404542059542454618780899762124635395642154736477436668204066986036332290664455979431648382529722307374803724353006423024706134722549208013640281331706331754798188283577172616384662316509513298465560085476809904451244111012932360062903412467196664977549916262744952276344019857429287230546564182220262108864520205441241819915239772580150777778145592466794472912426123488441758976672073125899890535947645430360091970544401013588119300150067611386546850983725659080142999630047030410148919578071204491429189931203198124885330215378634204213514162562064088467101114401688734444601926236553930413405067808084550515909712353601122407230351141414006229859540712923479229268216043561889449810192450534171847187532339392832737090396586242043089210317674898301503606168883562032402285147947361887044563578350482325843624924660971130783194543523023572065001070768590617342566943777694327815089479669307691589833149569593070445742804745288203646301782926818350075603535638037715429681338545313812351335162794970059473787564529467325036793601514344289955255462213531212744422654847248771724893733009876886706170477691945925423152466380610728867616907262885558025241276300348966076516053399982037685952540526077080691380952060672998525792169990526011105198339356898139228798305461884102431449155721700995045618717306083032480521224908372649178419371916098611765584021164972058071750885020297259221188768413567390470867074012734901040271764828679123525416314086771060293521)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2281419161134938358446809888973286359970304,20771049441046023515519247469785603,99064263267,3496097430124626995241842913892,37782823236946188087910,261155131941134673973359209,70912443387369506063940769481474419406884733425327617600008945,263574018381736817709789962,250273620558495683493507852,2535528504485741876639500743447,309521906696472113339314985,26122913731888301880107,661532644794058273957645023182892180106504388343346055,51625999073954581490168142039404174325468607794639208050176929,371193651142377105912941910759466156622413267366065062,20851565066029911825184698850194344,6301992857691677400794371928973657565641470671072703132586,2545354644101683666733601764267,1434150420212738560853596404075357114330660551820292037061906382217299382038577739110688601057,11782297645650594162776261210226841141610002768900449438508770596097742821210836406218118142669823]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 36210615153215750243780187160338807436065682858822658646728586693008622285373245583821506833370791364507381570148323561237360762145265093061050153100612664538058637156449920659642000913557888225288129285135336554028301084930684811595558643969104098255813693014124024108262946780365148498733844300416904745628754704836755520421929437009282388928081887728862840521803588377270458025629417759050145467271614884538605606189369448186347606091503918851253968037711992243106320882100978682801841572015491851275436955995990164692819697126718400791408922411823553518860131757381527869891520435751831663013456947719782840846624055800656190041436435571928886775228159341932865159401618673566013449246894192406359409553562885804017121096004599031531421915509210798026203497188883331087140309708278981099444201217210758760323427996957505898688086151511390874192019254910053779502458343659301045167765270670442034220252107094220281227609718087247507312103320702041861294836011040081919720393674287961541754894756661193240988853947541066426515342107084884823184474455308759283929957027725204621163892482280734584322667252894488694793950115665109243956478391596148434056620444399349072876005951868764518395342014619343014428223890105114877340970581004369595802553617865760346815750918628783829208357668686507753551908201240132083861013163230890569269271465757829420664111378257607823126658695904019675614955371278785473796705242935448908215488986933154702208603349532538469845591590655278686441385610662283422445187340819539718296249131945059739804478229957916044330532747663367239785339959134324860538553573760264091234557319527775988018178956072381340189914668498503983937602874736683829617225057345972546804425901377786732023276175533631015171467984918587160405417572377605189322941535528457528902709162281539776994494402181105809181246304357370170405480242480195051212601194746238314472122192514965770911807909869871872094634979632249911736579304187852947991147486586433798145542399574860242087475861876697152309138868930319742324731693338070777766453111730336933049200108358973463941843605623977747158585249135376250067091849092101382182601413147966451417749821006978577062582246815400898529554105288519300039236787256776365053832614112736985194785319825941587377577814266993770721621271824826479237529552959160444664534491268478923063442558514089690935701787746038458304193768603106192163835067341896011930557647399938280391235014140170474047718245602793726957948889707833840859159379591364348861494951767081376352430456208038918179450700299173520550609786353271426920233525629830041022625586952492751026816674337011848686838805140376280467963365315691264425912581054018705570932554500714518385009905687682910175899336200661537797376828807965626048953157800293320199110258931736047898189194052702648778693916792205782197174253587786872135036)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [45311724992965955311638416840755146072071932064835,288967364488604090190804085,170157735154665437418877463789403124866,19482031767178800018568,227297536119247087384540298,48235263703332458374488178221816482599675437298951,25312241455693525390773397974133380511658666040112647607268668,282921259344760264836658493,253228318989209753544558128860113286462,44193763475736661128391452559142041091294551217060463422059863,843988009397500809119197568887322565293405,3776512047921050794838470911364626473595733571995131491689,26517444988887768097429869543389252463550318285449742233744791,1125505339844492758779790771401122331837159446693033379,1624356273226471383263620117925,4583531587813996556319641203141567856497637308483426287752230055196081,24307782569401979004912613680353074745183354452759212173407739,1465890275757773586184419423740,119857675092986844696168448987409252054060402783743]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 20630657296268123165983525580954617732836584615269539341018570508962949901939422970843957778283572861328161818661781606461602281496778802018796205758908693871453152754709626157613732421620904147287162230977259913091212618319812979257002794299792500182693244706732737983382579296649364912106329498896398808098941402172962540148031749934520175405220826377922270246593574238592758358390873131056050772383849476842590439083640721791610328571080209172937448789873777302932039910818182894380159438546800561443107108743232854284422749965879249942995366006221995894127090970016385748214581531634704318380963877151614741974988120473563297717825837022272474482804379611824716176787971277802296727284845566968773404010989651149951227944934532756905110934909622545487351219069581968578608549034898248910771372500270283186784612273681162615315567659368321886798215255565157269992256616861705584382225200343219703126514812383119122916348493635918018123760249111637874305529739388086729529098705537341249861219330920665236683446350639143600855011729812456713795836826866260896341910143730185498892496655799085946819609308960695046606894111529892233136692253236581539119385732869947207536538705426834041781033860068328315860657684204883840585804375015982910709852365783427763000463419131565384712915340270512789702402903017473315917962467411485916166001234422436169573267041359936802319827917700545872175333228819751690371687559641242136553263959326562501971173036902502044594226843848843903877784667856264695349929227626682717040778775100614643712650005185107499678385550152889393648884675922685584149013729448539030175991798879158550389520352915912869702748280044347424953318255518215627508613915137564679539307235235381816372155357079919909878370498356721873251593676294412301211849491226110277348745754492265091692398964372912441667659386717036751685167679431160347123947531474018623915692907390511591071360467821579334199481899180235670981983461311852061937457062390816488075491394135354743081222512978553214596184569228842232083144048084342740725069278644008554222171649881871906329097126764495951563728962701239964137403279120010320332571007419628690452576575905784638653265665508836086961605380812891125409597622054149057534481607366813829175592762879526979793485688227242349235409254684824727410433275377217606407098049681945444752718487744141972528087400242933295302170373540963316549816116593277598930623746756530244765327546101516794022787753648850012830659343820004566122435636148572908289536629374526911006185333066346867115350802412626152263349110294406102641497227642860101291662414777249368056178009618641856536683333742899337680416632765004674009159061353396890269812769253161202901640598461039789938320799599654530065926002095413437999680277291988978222829107671754670113071138682410666872473)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [28558900489821163078034912023918146,3773388737842498116878146025268,84416120135610191061536125089752266571,42387338957766965291160948237095807737272577144653,2297853678904484611162687846223,44215598764967778122985653216217933807329982658385,377181424733380379596329516486067709872506190250489682,28558900489821163023960917016098643,2188925842863928054217504733013,295009779274655323624322907,116925840668779913040901343556443453996785409242987,309516889110017677432469356,261155132914114527249053549,297427630913871382464182127,16949568225922994958217794577350031076420761459,1862074615857860480610784917426,383166272555397314447653507643321907750108603374745580,386162717848702962700080396144911474154611867585722352,170158709047117440191325819968521385971,57850827002560726185972,3783299521305122719465619830773,347241100808160937986501720036078994213272188919232508,20771326847219848026233908058699775]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 753124204899302230942596585948625105978544180552646859269142741111764542338658715162095439907500213667357517425273401722521552126209052614682664199202718153801056069291644009642876268815559807312110922341832692989420664568628690112368771436060322670002041266844057796332696680958150189144993611671312155714392260243327606113045791709246473710510597794508758045923391541170496723889524243115581482155379397484779101946551812560905888326549166522993116518799094950070925449440022070580530683047472825074220230822086687468599026458281123814272027567017057105201766592040207114024010426528935059549034029800744601132361349839591257802244309655626598778119377264185861644022104374547971342781159720001259132177501536813685578164009189987845268455710953222164906951649445395943795875584153536712300411482356961592034222611859782418982889419141937138381129009634951379045718567998076886135987009353197214639717082735042570165739116213281547338506373719385014240507612669300873038971323295265446583358227537980262223078962412092430215473409887230929716792349024290627922705668069408529804605375460670903733093421148055811845655486982191891063605953170557156271346877582688410627066279085162596681107352350040485960401647081242780407185437308089887483459885248886930223357150409311883467789670265304393922951662171383713685201477124357733461059745135443997383342448105319006949862315117849272921944545492085971092182848618928683514610047222791138196773982675661323954740523563193225913355405435017408403155700378763310190228837043400384130003608881366242567205088709793423849827161841751878229353845906604931353135851822767547028972729638528182543572438280653281608031383912600959094020961568469225200887726845244682350593038095145361523547013468047151648083947629106593524097969463857153898844867565718100921905419787232121763558342144497045273377356649670037707456076965728619704047795002918921813392041993332678928435670945515257554548495296277279973223204417370442380059870461060088506036412412331336179722545829849020337744920638790743152437171375121424029753034460317915472821323672224144303373917541402642985176756726361087246382644011552444804641738318237527562311676025378525098437378815005061785105406753403884595057800581016496255605883783100905124622038642221241249192253634685970583964193128237171366226626518058360471811574495876296814265344602942595659333241730880616497728751697727689557313175645190230762641851646306236959299023807697542953664662243285140598491818751765847410817234596125240217209485850269113570496720411229351807414634797627576335808177689643173687555828934783446127926253700837651378164682050746235271734076458227224028736585892541350616697127473102824288435334750413849445390421334292669594012754644527855885825966760581085940617796783890696995608668862284735029139346845740805358694771713431237)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28558900489821163060016111441393768,28558900489821163078034907997386857,27155877354625513437293,5174235707964847324187026550372462738023233708,1862084287411306759111644625072,28559227343473400076962212332157105,28558900526089675608296515554818243,3138925054500371421181795346004608562984601189080673925382,17850540996659252407963183596747016,28272465020081200243144489778988889541701389874577711911204671847601322262,146231631844632595875175642670782003480,11419250258548051806451735543653071702133881117,2817569505838543427549634021625026416739617861641238971613071157016892,95842646333,9679176835411171119644632212134686800340465986,19229903306032594525466783772096836,135591316833763334302910348138618861919,658863766345693705949001741010332718381414,45311725052878916543903811567836163420316164995469,1023675710514405512932405553099498145331604,27748544975168081707646068865153430,47610541973859074294688137860721351380908155771124088603982316,14929051910315671976280786025200119,27747218061667197401592,2534478547100717743627683325093819323062107145024458502574628538300927]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 5010125209686756290023462783217672856054157214395314003752624451197297105464270436925372893977320705205134047545871128110398646175454646190739408844751027336284301220753066765116894990531962531855715644156152991285991964210582309225029749054630557327300419356536587095487971731215070407431739838722932430329630471983149202706841366901161496273880698089776529728880886014031792197245983586995241845046176273464158744197787020219797777516177226934321925416663354121720570003069672726692479405049422638108139074905563615967573762987712322624164660854336113383174946438070396762452376852916319816785041970418918753618048807877118272780408061139311092859993245457565286371620128823193367451407363617634433992151984490754754505953503024059911356427905583597425253505030543860159749012457110918728660719318696855557124203707394628744369944639829785123207204195645917977962225874548685550897050757828455877743166503160845729846368682529220697978269282537786302729163744552146470807178016676312306030570718355009259138630339650046135353410024816479847525092547545347790390684483926738031888003796599148598648497126870797957968645469222923629948026155201361175094163427621950362300926522022342377765959927393873591690696949184871449013212362202375966396251918635309635965119274780416166661127658943005059383617779656010080832965565026449712284140498359441454309334652512253673012743264101549730789285730082831318222333529730953102847068319555819294262957748097514592572555466945743633044889598283138712717832411714012275790093157119037634953525797653231610225357535211217647376122171103380804717837756233593422684253932729882186862083420511955573301419164726682165192552365064659400451066346640544011820375035573348957607357551838915999953022982062434313740737031924234847690698506770402091241682088254096489676420155309175940980888357359272593766576308161878625399596702981846715951740293128481827260014486270676945721130741132857543557705141249945849102493157369254354824485298082671054203465743202479793850146676759016593443884126590825410487378620140200137174608086228373661717932585971316392016606369205488319340945573815242549312838425863141353110290637177214147457406678380422337337273538454820476708490192055769018818558592044336810639082099698197684537330829734952211015038506392883640024152030999605025070330759801137770095828698606831050124443435851691016728262144453707814910137111291983300415815649627571103101671284480839571133783400509458574207769950330367865260149648911824271647445812991784426709458731445135430074782315840140502517747293876001044649778978237632002604571315056994275589733733658582442676539915926248677439860196136328274129891814347258579163987199623691320526354398553162821643743914716756518959184031928842127583587562181921676096400212139125729763638123060303168819841350397733932049271013091481528670874519581)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [11463263673881595283715845865686753212476832264,20770772142470139824442782507383352,170156112898653103745347337465875020356,288959394504172196780882501,2367161405736433252528250468934,170161143778169461150926210684360342098,170151406745724802009860505818658388569,347241101120523829230417790672012560515814043580676818,30506011840789780536712614140754644,1125484878598530002393701526003538914682619600655235903,106350248156689607299379294258108054361,20771505126306263556753721259866972,93545204495116424505623576088810207711226218953576,3114393153225059583200959375754179766121144360251595209612,18012364437589522808855196717824910,309521317247553995839912848,1393963412008169172878099115097922611329940,83751181530008212172321735553003174811,2070073923553399467178153261984,421299389349075267984132935474863579123764506285719335492242914223,680645161547660337217193428969928625929136,3222098719386412604477616378324034120722278316914329087760522975689676,4197832094177278926,10571832766230843990059566651086837385635740632,309521907597321788165471194,28272721119828483412811275631332398024956468033838334758270781250287057896,1897363772773498360843216809763790326099957806141531730729150927454580869264194559]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 982882862804814353621122215758679483368077660087920668943238343927285100150499551293654212996422706859849348128311407430882061062080761806889017262732032188427014560202722186864945964847394108335010730962251426865937683361947521578540149883228867479313827289045395982914284704384353539928431514041263893799181564181115834609114606622598329714604763009649089469665400378798253209552037759315309269698852986765663838233920581859996547082979850869931197033049820455270610353907167155400387564061685808155107109962071436857112535943426962887473951063443033677000836465282718646655882926160417591704987838514735232256253681432612331940173838984052703570229249647281144911521760726856690421988514899090091684535727784534435514076695433708620465776332837944611488572767562165487280852433738711676224366608522484822866465511184327086778780301286188862366262366533643557998767839283629367763394218883123636349786520912120168764481739252790275401312752379211114479825695365701397106426175034284693891104469180264221877157665885934191572211724369947153264484208339321962399895294471078497679392086663853511460086366391624901668302936649802726410254895825247776809279499523797328096777349183888612457215701036577242265435565394718775977332865534947341713268509247114472401877373445432180026114526649554647165575855039459036269143043683913933248939127555022001046985937445834237755598504828192155451071652927245348226240439412678891048467200322155421091156682851093308304276501585710579262210931332877671970673568752936922687261502964485486593297981895580229285558607924135805744808005979295456806628524868580283954559239338802410256932030154806449971926476364327800059899203123981735888225918063287114064820257747403034040738655718199885522148290930136954030856737004982675354268402220878528476653298896962437365696828150996630045362611018203001686201655316492292857251250562785561654002217370880207701858157956314831160519232851233295256303811236706101679979245881195388810136875920781128388419179469816292815854891901122620119616565587153652364092440503867443667463081596047630145224047882585107743501431010411752995582381839328099602839836334475021460521049542934239423428244669336595746929446889579166050077985545774574314748560161181869370676207287811378578132442777612410688196721681634565476527349197574719195574374820229922960419209482932255425919948994975891780008889907036861664345103482445411751081739697994699992843051208046792872093936705726355707051022012849912612194379719783572409081542715144076352125091250533455946359964755958327399051251749504762246127253376977025906037931685117997302496386301632726723956758400987029681815127237825959330245520375624405076648801963322855645109004052164980389566512088797255651040491982474386679837567034223613882436994863192083583371549097369682945323774836108644229601438519252753895147621388159195600667156)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [29856974733472189069180194777512973,3644784427818549221701916834830,134469569977220532463045815274796621343597138557971,27586226269962689858565979924741281,236621487644028318372981568469512666316,29075095441968912055501,162184964378315542895138662998074637518,309521317193497604560927951,2844599100379331209055582054407307288880700977097988422917,227305210901653616742776071,309521317193286483294436702,28558900489821163023976308568276319,5688997635963559656038861751375629500088668966519076306344,84775302320069925134352934378095560781051101756853,5689174233956457098111538126114287068504755407351278517689,25111349680224824868512931738717741339545006563244052750843348,93546988576486450954930387053509363926747887320534,93547256490364370028778215140838563261353988603351,11195975963372460315880752048850093076843642352,28272842452755937969665396012156555473952312964726733656974763340216188415]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 21840456319363224689598790660387112065116672310063380485453343242316897731078717581333199174397565399819768255586414819284341892530846297792255131865341779688593441327188498908647589316477312872002014422453518612014300059234583746051848960978822295499796245692026323549619374889183693793306426596471235477510963690477637854215470823991248937318289832618828610115524893534607367753879596281704202563176714416918524960257610390265722251892994761730951761804621425934582314293030872102250676379117102404456288907734987734027970599007908116983564783592358551662251230161769729299948999791636128250358486281856312004525227542668071751135263391016274248063212712659063075344057752601260881050234467284011845326963592590947570087359639229356290944774671634507982818368436264359193277105720524486559120844447533932259413849539197634585704858270362318088709542080607008293700524453761064581342304887911397170969295831991362516993063049454516214760649068106293737386015982626682251503819283934829975371089210338697496162997769044437039880597748029704774163432641568857243179961133916193169205151347714527432579771158152233591223202106922453269846697416969187554659392507929561718668163949993628444813299406594452159804191310433769821863197585442146145208357345896744330709995153523757922795236575397792365912599246540601523569095979227714567606640006238608625080583729854385551091282129751878387831649947470314559981202192061259949828688776080526124367654234557674578587542585761976206614698125791819682940991863144255960686854144898481493135902870713310513546546052977128703624801573463328462217664775857504652316859822225832112142847530522210383661594202112777044547215637085081785271067488452513881666942966463350468146767566108790032084480241293931070959536640984178918045575595601588261658129478372344760104515672824264368937082436611770728882113372435541676136996388589232531736187371838230217878011672708067159680567879710531506217047093060124367204193419519686580008178005472945950596151043672758587652944160147498700474615363347771037643845634280675239103292174551200518009092293518239859031494091272296292782174471181051110300510596291296600962049709460410999996317391277394443580736245470618303584613898064146027927527359819397395121538223205119767729394819733725627910052876690246245839816464583707871771909478956857475735109818900899486686863718637878356965651336764695420690468558471629282356457113038536000992007466602559546540354791198312842808382794191899452167855566127496979636275292116864944468435147806555810858582799535597087990154240480181373596287886618249876416949437865712358178609202636940190459016961607095441093685900885627791692274685509608067149120455004747543107479585715717656256958974886399765404837707149669240878123875383081802539824870592563355118979349052653500231655673368487718760)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [34643504541972847946087474830392847,2942738678101813169774045887075675135584785387914699259507,166172891338591739148200365719557684854,20771663541514236550072381660642937,20771663597138697861373962836721295,2832589371556780384488814100112,309521907597427358463639185,413485543209087237142265498,3644784427818549212905823813276,3367337155829698736951294279442,30830530401702795198805484865240886,1862147413749195516107245573081217633107775,2844587125199353659557174185656086980025493793638862864226,209004190031321839276090088894998151290144741874323628299106434948,3923535824255982039123387984451873013100778426112204652478,25312315015471814069842611934470124284648033536770721605795829,220749433042225192885086073190937876769947181597261674587161246953111233806335]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 26453269537731109252624944538994116472081019066831540157621002482159262522304390658336679438405208395156021710099431315185580397125117928779671911719419678619579144294315368612779808211358764135603982893510849527581959547930952326926137251348937352543760938734084198931146158096600394539450830272936707655079191575950681757497174006983771016791223616428310833996479508026826221368729883371906097679387933399840542627928071774532387285069248031760096538985353881139761824411376252760884559767547918127186443366827018894896474791553858518218348747743709989510288682614613489165427302673984599865627312619346160261288167461024986732006526330245369865892102055519838326981007752842886290383966379336228434505701525165019651993916565652133651220455179203389313008001669831000496026164204955605057799034888681572476841727191132032518996272925805314613445201965182997090069144671769605485132391157876981353038742336874225965960104436337356232404816618698159876690300613641613116699778206950271324306586956474434318072443598860506904606531083771442216796426899658504362223422090955104659832226556177261809973285505620016322426781374384468082564126100034213181852712192068886431196338061053498475119698707857455181502730450305478038439289622272646445271558472724390414470152431344620884978557681877083598479518920906540550927004371608584543307067597633365518675129642768769593872441393100099841848567416816947961735822709712218170801727045095131256806983261132904285881632483982536862803194940850990334479089966487338500952775606177022927768218135617333147129628920561909439232040152390511179818048709808666686292328831820687129840571563949640633729915708337977705664040087865898634113394966670799841031074912829287534816848544043635385790862429656876284615670770627645142711295871589913201560322418262626406577691545757766522871558138894208225310850874057645313273317491938920561033516863809461485999996275155537124847207459126719237137701601196762300168710577337819728657895986707387422298351786169458231753384855653389855993418159837086717897835690654343781181544958010260637455793080070958108025022141227517232304591660427814266552994205557340609711629270811469163467137347740246607760271949514751027889104587393211271977506092311833352654024252463855923422434693514601531453482783432690172414849003604306629996282439639794757217898510529977884977788019578649161284404956413351579364923939994029143856976839752249195860575226079026259160818075483474389150418450289683770972804001783707137740205167013790732638863712157132852909309527142837782367783379548646104721528656346314233724088504063580293640421118909766297898116653859564876188603897324001985653499962518959401616104745471385993284995809407767945531171007604122141870872583848587053703772420434150892621688411758275359748659339870081033928437327112576761428580375289999173561544219640)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [347239639306561726019594947081503036806273322183082136,2416739460829466498525267509414,28558900526089675536221329330585768,1822441188097977434848310870185,11419310161540560920952526444180803385414959275,2535598632220308038011507196197,3114378180505669768573809401871115805045437944169178382630,10061125052635147214813601842741546,25513157751072975435534328936842896719566466102338584891146615,170159033565629991008205186585050399108,28272518893893978991075885809159783972587722424687566681928954514114134413,696978715322273232442685178436080498786703,4697577953140199172885530786661055175927358694070079645857219592984000956265733198948879355531775026802508258,1897336625387828877917976540217744197390093142729253634119204721005589583196897778,2582557743240121324334381021187093466460379459015222165500072227891587395466393186372818215176350975394801629970731778559]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 567113904346788394749360183924905186928176496316140215617988704723120175992419110169639933670462945415656666669492975332044863015949814004054043599641883409453762018178211803232827778586682550577767883645205234335611757146878229481907624006197993454761167058330335056828652307670454650078108618352420289836172507168746224111437665571246829656322245938375664978000869143131088701169104295053423143560161784291042364803804429431822504256272980766557366233775755943992949131094088506737676405391292908460628945508192940075707939915437579231550194982682915465817456183112661894216240104822176481431536751053026893118758161889999258804225678624427974342566436980749794959402824918966742955581247945202623522689671870127034777671088015222634362311267735255785947564676105522686459756631719413549766444213861027271291738031495802654675476902262659081988927485162405497899876064075423686768951602329152871536387329212529262763136923341120441960479161699547696608520415559503362566404942658765436101458525620495757507601312346352015206272668742886992289311319831163598642064021707428127730358066210416488896966907947415995899410948735453253909435602907158402725738687029666715270638638297559873256058526045226528209271643290219290402899622407158654007378472647158829086238154198302458023073319224978498830555596208208925650220506354790914874429817380981025821243481120545020452612291306431192191227092576912917188945288344157073886522020733226538733442490183574515058002104239652140822732655266953609165179185271975783712138696047920310759189715332618960875692457318245628340103627127899187429002264961715180765654486400888572866358223270132949185672465634154695195677451378957382917707423229555049314153657914685804173508914559576598431360509312590723188537199601959443894265500206504700973648291447659293415377163432710198633500885274924878859761534742023238931100273393218345427481661498507801132610617269537569335771928481011818859037724608848773162387217909231111811496289926766238526203330898914856534418572654405104319227592047849281629951376683716390608969037357329318991428302217173841561208048118334023915544884310544358140367915405217301015780555351292110181894786655394960535384378533878335431069891144116987812947222759776024661766988812545402677622563015373328750064708628039128948697169400041824922906402168962001435136935496031245843900406823517063667985861114060272751227448989389154761720869526431286566075395905115525253741951871466514796882690642221369906337464181008590334320468563094161948729294205322687053233038321423434336345974600987382728767286163345758120466521499935043973359360329869636887091140210075247431905462856729794359947494969438353539490385267295735690132587731224695416738882043165475129717724403083692372130880624602656944040404086611049679222568255416602)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3387157494051966757516339888703,144231542195280534395630971005241443031,17606389428134830858841669923029724,3114378176120228192615655136678024314245175340568381276975,93545918293216596827508197420268712624887538697009,5575817930838815084378341715347453040894034749,23855253027949824484880410660563131345396684952361105669717916611370337089,3114390160069215560652304187924768372238279308934250021758,265987294922151439010513791,691536856232048346562072438830242864874370,30830520495764186554722439661011848,36454765969963087643530,388386284457894010712829241262725012732876246637575702495195874196,170160332115212391907878313500628927390,237276609157276134076090985359933588383,84415795567535306351844551099689780132,2179035620733156281831045219277,93546676540339388526679058271015409487795318211537,4060590835221856577763650651090,3763491271455481086040643912660,157531367605604374359468443660024595419,1756533444875171492922170716386464192150072505592765414982997521596419145258812415]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1214247819980610951990744988865669981901000310745201510482295427899399356519898946028297519072829543385828344824338283791389254738607580526943695239730634818019379998122802530557915127547069224340421662419076951144355421943665167088219600254173273751919276745732362334122303388070378257274329836939453227207016086316845865053248770116214320390920636387708618160235311255143823268911084591914017351635663595104409285168538915114405568786192032413268821322911757567551307276559208949830826313031133425638480978384299444352397153060381218056441714809663096954583705641919534870726449865435229850923601785910735580153587932967515376946260106392745961959699037133161048919027755633962613348159579587824875216565963535688151909421364435161997074914622016634734943186046529884165389326799928778712716992917641836766044374300099238626234121992646894393647883491580802825125564305912851367571891601991941825368531966686205021101470782609170599316960376521774003165845653660967446864572271038312448463239774698851464141042147495118624090146226831085109553372236701519739650198968997461293005155460948397222390667405212214526698157762175984088738605339635074561580945606729133520694558597414869632302569779713614550504860866804317353546962054367318627901419806294830306246352366583885712920433401004691237886913294066258334451351912563429530268047526007152306468975732910562339422323288043224494292360310224841166863613880793256642642496916818419837792045723594101512756943203488560054044586214452641468662581323223615589676114580127044353916754612225621785285984358673615498001574070429847451502799219538105240478109953072231709269404325406620527646258823050061596652602502179871550396601515278456709730349508345648225540592769243419358511391875052681346949808434278287756347623360162224903608119356755856807549656017946906801334402399142648812364621085337673737900482916791969313479875669755101747201646275744100435097625507141654692580657919494508800306533235796526043298489849468774077457926591578096620540199813649477543501297884222669101551809601625143753656170153414244602676204162547000110115129714274363477751789604732438001428852234177099514590589226845640372947134004149606911645519587718179376403893967810470295728529016747328010115513651446863284201461776244593456421566045812785012784788737996173400284776015565970284529512593380201420805524160572193123319147043610099356166181844203677372176728310411541849457573672249041765439874503885063028039373140382067309446429404175542926306485525806094488270426863911818711390228689134573744326295775683901492280056313089585006367359617686844318133190363661140459149759164744973711332614855750889971120999984354998130746729256758253752051364362670671202274542921287710781240025622220143297285493529898405726240235980303831099034366696741758247324237951508238585941662985403032665)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [309519841453954113461601311,78347302953164131860394493694822917392048900392183908998431780,29074789135630457390117,249913767681111685130969939924113605729,2178967913803419855137935213671,17850105160760309445463618707539049,309517479838261557001700458,380173117202176292378396781101931758371200106106504392,1393962748367875472442148667154574142260429,371193651142415224848953341489722915498434056562459925,309521317301526822622414141,5811785846557201202226995673673855935845709527767054861674,4659349199826052780741518709256823429764417707884986025329,5860825703864909645694462778542665829721509179676930131389,347237080742026983653036784118348035644207732309411266,4610249479411279263490521981457265476936132948978150458858,17850590534816694935412564659422703,20771544757308350255089959535920626,199041619057603415135635591389034753225708190405210343753490323092605275522559]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 8437504661037159472315563566398725925996795562647058153530410666922505360354687248092418828483763017502029886569001306141285286176338208040221978914529977658094439571516653989846906117350934807917542016595620343940515114121284644761322023993193308750501065863959326257918806203812880473723164782343274116355638904241766555448659381126830279620631187077436108984924101506444708687845986649614047074702084099747600360447815640311934939816077963295551885785994280480879994128150517289164804937952483549229407907699739518834476632911911385837401880036156332461864665399704428811322421271592923435698270156284222398388491581974045113805813225836426197624459122401543121123493954284077648444741994986496318577903726659698947743871296319969295100160154391778391640307313184500103065395263394686552865855980926200985908288959728965022107776019186319723269907859776162965155486167781951513772012725348443735569636609937323114266413582246531620419616788412555386476073841211458410061905159813328206598530466222149987675974289106173099717658376689156982247327764569098007680889773975506242106323660028889098686192671852664306729172548919017075495087478233282644108736834558240600800543997582759170513240595299237663715174248059976543383476123683820133957849602752241492590076758886801723568324388415556899021240577994078284047881457867272843372398466598107132508717502466518265178117751975352506851221705365340002368430083387213757359183334875737437360503184006967284176118251391642583342178873292974519798537775180144995540261187117802063086299082180724637282455561221420800168112131394215424495645070501535974660182078792095505806231104011472002550487547943111976454467651623949216538185658356120002213595302580167926707321093701827048669546489082379121512241769632158460301761367842170632336467174408024515062095816752577437013583106251005906976714860988046181790958201572594210664652251217189282846591754540960369700647188614322496574640037434004937313259584045571189440024412899993423299732663067481410579262607963504692262013071904398156009994786072644682470903258640962792704215252695786699074058312238822294542533838430448419101962722283742578319862619325907580362982363902250720225527738191633432539157912582271461481951963849255248973039605828527024831267205921268608973232932045563992289790056797730265855347025563127562670118131019889187380968329220315475351103959793540103919389866356760639045641440736324088807014648960686281373754136075592703603841686897772136155971648903627689879606115054769762207268420378813693986211131425052942807784447179517414534904252006295566511007118012286390544028038780453408313247639345296384445442022779380439340345234071552466614443189881435815972240606499162776365604262915975598245570498768887339234526634315411017677131932089091741724633103575263989266858819537850220324)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [309521317193427235816752721,284130922385447976535475946,4988096973335222167249893342418419605594788012319197006574224209987308,34388009956583444465390,2965951248857063851427601372626646138555086301475530465784409583404837,20771623995141681014752196869375782,17850679612090334842163211281516383,42387338957766965291170851757410090770675408619449,1307417024586530142936145741757,20771544740387521481586836091717567,19482031696802539784128,2139382847946568092348486043587,696981373615817339214071695524770775615428,2535586541190810320817108830149,33589205502847464287865035117545414,1285044473919315515213890987942162798757835,309515708374264179492046797,2535569614457565370476894111694,1197932184255255158832721918733616949151696,9817637093724522541903393038288864,30830530399283615249898735058962401,9817567764243519634663350095857634,20771524916418241695876078283933669,3733781919733707576651456399334,1238071821645478170294787917802,2060145019929353439854069303276,3464616453172102668021218707273325303599721435040092442620994647508991]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 37756451402013769148427914449041356359159795947665259172918733801592370202271930516213760944792399217252165955510276424998404845265496269830520736380280937822131677402320224799736820800588338319522608464456536839258044599634170047180791289611504498377130322647440600423858714245577788023062720233456018594042921274981942734967810979535623665296947532629498958324429220093045360769364037202359070204211039007273952882643338561074728065452486491820263339167454456161601741346440769101134167898372492781827460380388520339373767630319574508413037393112783320186604307436043529259976298824761074332325689787888745289808982698424347450155760428606265017826001269772746625766882227116922927701998860867830826248273437072122939115515819486045991443262703543065924877752860740351365933299944026886769756628262257396344450953261286197103340341345062835836785155851544836364577525580092036611772471433182273926844897732472606340801509304676354214933611404060291459347600425406421112445853560439349857961512915043887526823904756854457827262522515713904503807517370762852534614511528909818595445359081098836850945917750129812228484560633689240225855496358860751153180857075063490652856233110305004372781835968194645505702845122859086933007973986648078276589511323934628340938861530478873183189332501710359311082999723773175193778274853531194277740694033101053782018696929857285808695878732314575598058730773511355343234745559224720711891146776659692643287585568600829654089043452447811680071123960659096946345131741248179364556864805681808035339666666351907163890991302468947453786278707674605639872422615908448228790850314933120327219861256717846696285798543893760131575494695725604227831679346358202487352582777366742107169066644020945372263851465763729786192922160884875659397283966410786485854577855751453340101154705203492819391868076101540493905738138389962834982478609552029662121508837747829472617129626741790658231558381784226925143495056602618594105799688826914544315500198975265704270623885135999260751531847356596821101711345714893970173600454756294880230302458212626264885545516413246700759586203528166620768576320764556105893624150458309658222176157130469767947867436376226427144782251459145871717211341943591570221926182881366160662509527222731813174980914903713938066647287870045961658045414462375519703947019755925554297496273077207228735498599686560585889028510552590440851186198183580062506936439906508834107530303849404994055006312505302358177589993917504691847415912693256246511706115645043329637669127391749966070103455705445130694362014044922540295947115150462218209737389520333817844017929422104735469718959205724163547202799746633116070201906158500811734152225153270497309691142011384936021449339983887268243445865119769467207206000839382208716741162891493518404695207294422997340810693858316293982415310154669833998495403226155769770699359433292486120103647366863127784)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [222456519205638648858429464,1198433564971132767903240702016,374186806495668914025921275767179774813613580578572441,285335421148453955318237339,1938453072505124126963317885601132298520732,1938453072505124126963317885601134714439837,83968790560857883665128205353010952274606923972343530946840743,198285677884097350955354280,124961793134527297363079825343017142475,3367337155829680722554127010027,3773381488715303467118207027438,2535598632220019807639113582831,626975002448775878867616517099450897763578024277794034265117804878,76536456906850493593006364155505747831083908448254017940343147,114739297513915163111393139788377184343267873048987,76533489708137173379803130814951356620641098061772712630143406,3065350302761819441957144987636443034612427558989752551935]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 45750713472042786136127198779822562864415863132150586442493792725087889484785206620164172498661069519941746676082270982496647404670154756773086357179305856600941722024660475229336423666937625120258145779915153512980971026123377562279702548839106710911030375622014768173824961477544256967077185561677226039257949174906995265819507736327469697350684194273517986802312070533088058412155886649886950341870725111750676130093183856999595900611016038027567395987932708036742566460484061594784842844175364475441533768634285367983632300725782142591815095043694857708878820386489236994428657407607962783763897877334825933150931474905630242735427977416379139219949743023208701328067931873436306595948617694673994715740874984624554280579736113489947638823157841107348641134149859346828716922672147182007180277581196304937385579437028251929052326463963758903597597814626202919414608299445972620500796738528675929134962323174999915614308738695355255207539210878100251391563703551690799218703978358827309612922528404646915655991613136636636876679265394108383769341378926565438602975606304648027021605386395084487097027243510617152954691713964203794493323408650537720833624411990428207231949207932505011331698848756937904239151646497904064696809033858802858301145824733090664239189729419778469988570106287656953084089869861612856503552578142805469408025667139936755363360149084245878547682307015884549218685337544773679806175639780498363104775472199233801588930481566847777124026156802140326228312198436895448366247679938210898150672824761722738184415950475155276107325004960941385407440676014440048954066500900008235122766167640208114346228821157278677080979964921505771248908823216265269043300596745890609743897676339103972870397450062359457776940910221001845001726341557810823136206583849251669608188726302428495993001026460958874759762027174448009170776767696474258750488543171653363151148769779045397283002736957082763267518903849584142944667449114052136666827105451765887441524960138282251902152596737307684677994053597994603613419939991841461387633948731423857559978829451056283961425651606809626734643602950847610528526690391420805417795187776476173602307587065517270047713662986326879996281102646286636919177659360978295047021865502397028470806103981023613214631897432506621395551646778861480197009342393225211461092946723182432289143447714470655313523118378845353284981166293601623011925000505065166466926205451479289246539822271618495572447554824096975140803863337112437863131671682093218957871679426152269173420117283708439401719063122613919573648345523260606102722705254116545671179215762791903261002895288755654825239525376496234617701173005857663916553024651311633937799139247087256861225693498958491075889126998367188870665366599791644736987475999922450825488715871968932004839307346300458202150186254594617746915942011339984823163463377)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2307751163739633055309863340626,2535598623364970281461831846483,34388009956585592343308,30830520495764186554687263879351053,3783299521305050683860203850510,45677100402303334231620420901748762588218921700290,3451175981590389535094788793235806249469706816008012943221805988563910,680645826161727565198400144518654738713548,1739122272408663909087942750675401642805079645733251375255124363987945,357100403880018683282681846633011652067033305902071679464044612595,500954136062493824407581913666524193278968,37782931523471180516346,766335103631016467565913826429162494012215244794809343]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 19962805782465575808128650375917389050087565225280280444157121724253294301953150365282420920072446337422872984551994173011243582728389450260958277433958260936034632186222489210235047887906234624032702023750989603337185405509101993818776393735159874161499749393478463890926765748257096881128314698543054695609579325062894959782003389276335426852714839361603930550573433199614027672824897781207648053572796780896600226268668440152105405681515047375835222635053547100291295963114781910947677183529448264339081610551184038451925450108968007030854435426031567263146589726377074668244830086801446333762519049299508637694364769115987983823394461541415378037397703388913232556214571171549208666313067367072372721254703462491457510808030224201034764862514234286925874904587703636773190163585794577664790547247724587103475031480259273151626704884408419686425460670559018918188643703243589485528061796047194614431294850084277119743894930050799202909673023452727937591386639680099469751617230126254715886768511592844356558001903061812161244721510751686490359846424537013449525590912503095239753991111719630724632514359913622678679782479649991139796680464311501111394204838848017830144604437983838340381463977749863948499401415555939180992410066481584285610826909868838331822279684424437960387845441944885668754257472772533921840805768257064046922364205063584836173248081071931236049196407162323147971414383286351676021322547752621334770456606800898804351692147232136282393895582623951710254123527732023834695790887781203993087442121674945662315064060119539380345333631640974132926036182468711392115289974487119985759299655029860127683270860409048889990248233603644692490714421797420330278612062077887495517905475627678069514205590052180931926236361207529117267300263916451241988365582048529783990269728771474907985506537269155604003826303843051974373876721472260807096633554178044174655296751885258769743771530740451145094061713912986281061881615639146717361821269184741166606834318773722685529783584473092698077070322499645095956960555121747456558732814589991412215937216630697017274515447494536001040253707684092936593485696306315949251924376998824532149055031047209707743830029012768437234770660961767758089116709617265478733747870825551202104626766743889127733110058006646853958401866392019444879825173607986321443462202321975442737704686032006546807446457843961532268956265545359115627417134587825305615234670836714462818861048661333963974431968833087106141820635472121469772068226164543342450070805332559456470384473806174975525014126946748144608875046258801283530635087688163153173713183773478747875754173583506638409910559032120417722663560187995180246572678734414569740734168849785043068471177073494090650284154539118547739658441973885761278718190734162238002850868139559295035499021393518621469255270574)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [208704292347160042721549024419094907957,69792323650982480267140126902794356066846771924034,20771326824241697713866615808117889,32342693479035012015116583408212922585811053455243142354291851,386162717893304453097060512789569042050120729722735883,23041728506159402168703226862947616,230923427017410153710210337,2157001445749498852844776414570617753192728891546797720291988036242741,19797929626853561205993386574236988,28558900489821163078034898870521166,23041778062447780691442246074551634,5122692669328587834985726874092717395570556228469033063151120574696803,3451175971345252235641382512202377840671374323305059718499721452047719,20320426440747471489222158709145815988456938349986360813761125451202940287,2535530924109403565029295934862,20320426444038480603852598172042739596865714773802220754549291371157114264,5709671412662073766573910312643140257355255200,233957190397697824917944151030761278915,21370721497931772709502388189660991474832980557681936837660790971037042721173984103881,649560388979629100627401408081028432984591516348042721,18824235340775347997534425465769448,265995558306801545015479787,2060125672098058715791563443692,25111374200160786721652053883010759785497522007250547707071982,5594815917276597072236518296966691582682628095981530860608917613432319]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 264760966775627732656392755333306753025013725166709120899401590530102450020619334750034441083896982126237350926323949216349186357468633598229428786620192870563397249770275432717402191465346393522202783052990312574738833738028052282300413982021060546871108683486639090294443017477590254008609800048974370664837286468252922570971863885565459062591090627429752660686554881482811796819667033238339186003922746116684778354235327116807000575608935792803221366560033973768095765948869411074761520218535811803289766107754990066911398087914694487915214046127041393191313654495820565093307657108278245086199492693312247688134625471937780823114003692234927677265512694036409137205349916053217841435242236404188616235936186186874402219808113638933081268265927331520702407572637173119124452291615468320617135136348699363479377352537549328295840946544390225963673552522075788454047017787558558305170042937868659836144356337506387371666886275295935562389430080085203255876141367754012029591303547159707075620882143661503397832373577791385878466645246864959612336445317688181943054972050650895605600699302537995375827821742255945792119909611676639410346424460654005308009883972154163248500811926237463288828706734196327054743658470986890876976815925403966456069583010055669007264908236581578451812617459348509680311526608893388704384508779478367708507593777575060896340292405294250769061578140711382992483940930745015362901864188083236301696183899222939199548476366421602236533037709501650114497298017564810573842842366404855636203335661888104939996490666840418696566289292327158303639747186114787640891618247065091987099852676100253384867449574979712176694586226735479223173164185608451759203646164880536009952773098023303384317528321259999147630001806584892044043880246761361056215327603402237409396543103363635431925774050503711924421073452550955171192986418844221445342701109904756089189193457837832317366427841376515883520392088646718035430958788437878720717164377762541730779702831161743921098510800876166275089136415954722133220236705201410175752897590061897529995019511338756000052493301893137521186423212560600469704438113300490357906150873037937371548707444369218373397110574334352145377507240852038075803872352144381812335484056611290173716542050438862211041857636371394964451233663398048752881581879323718265836341936090137749084519486597147104468903079617218715805600910242453780166642983779051701162709699218202296901179650922932578445345520392895250534645784599187428219830789034193162003862926604317059133519444211350420084883591248844683515433265216693844707665160845628840882963592537690020302869505544679536937658079383395425375952674230167870937317593935764562453083127339450251603108145053387346702863811346416050715479804961419554417529911887105460381821630767844749427031894783935927961642335063441659700976)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [696981374021653712680776631060791145680412,18824215495042599661584784279752323,2139398573428091102713608949437,69792323650985805608828789443221358825381267394240,2139382853850444941256790134467,143571552982918521759669971539892653773,1053669613641259913170790741251963410240296709375414010,295005647204031174551424792,295005056259517751550955289,45677323578549330992609464588798521180599328821150,2911788522656161824095520182175,45677100445873434659472694677093939162093567201184,138852290470237246793935557524841239830184676741028,84367312679886062170308306934105951282541911030846608279982037,309521021180690184077529047,302797949798642557397399244472924946573850318774465426013349859296,43591259788847943943910306090981082330388250540604077237719027,3289468959339399791734090237340729070874916511679104493100070385340408,42388365009856058952984241292279078079973869375481,5174360963117194696409209141979780315047677947,14146658747825139845841177346415854457555255920528418280802511822655335006151780192255]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 3716671622588566898867748020817453234424789415570912425444893794074062458728076157720909652875994269459627939632574588555186815518705004845165113911832957418182032396879803008583524946535046669187517435588143180566459618822702339388471538610671381491507000818679550507276347649881379582179952842347331657049691352463744572506982988218550261027019162952279532555253049089147817852542491719126842207048972145134939672779971374187520658164129019715308175707265576371028569858716762060635079403182825365234415125957720182239944889152483785715620235509571798382279319061003090727123919473862603674645106639230584781460818870841863697321290079631643296648240874238920098584980364987949951699703816112660973624728562086200256171332087508800429556732788313477567335653420256250095289701315404023029106799140781932723041595913087791470168509535806587577213317644506154342542876814650482178454447351102037105952005996720025208171242247146798643492745963189265854403596556263945147375672522013313121988806233949102308911887934838709182671947667362442270909752098030878615088358318426546939063590478416667787125221712109552227804674129586538070513820890194164242084912468131179412838677613407184214986802512026908912281194024722221007129749005671584743794024388124299583011497527323197148500740715293574305085155271684021231244164193823752906974876510180777401857522148555032236136548171455317821637728477332258598054312557921543567158466492290261637595336959598769040589184545068580757008856062144950924383594408998728253450960842236391830126700304026430657484260657260798128971317111951559744568601386965281165475490793533581669762491153233840835513696740028465296778240696484499083842789296727169949906635490258309344180180077743036126308533111853648285168562312993093194553136497401947017470280181113946415218819882396288723611717941604576738357572836795817074121194005870807707525113475098859100466719614569032631324647475568928226647317158540613280308474374657168800522991790092452200748189501318257461555639529441908346768694373589349273636915824500314126860950910134703646505822803525049085321198437561289976906545056138550745023859591228469491681615739312351976914190532436565977510702642345217376850392533328538456293386034789779358828741107866562846147882853556017020035625853305353077635232298431675796958222756444951063704747736841209913409205273844776054672629330842552533205034591193878359232051963350050493158884031605896716227127685344172845560668023366589423087193075637147401511938422643235830121713624120025706295136263872095487999113602239183874742674890925151877403358569990663110118703497125722714479668645398924892855776801139037821321393497853043156751480027457477989454585379003247550457515302399893252894139162608580991049389301687197326657514943072981793054995126727159298632850491856479554813777044439826042749)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2535523660517745673921002000514,170161468306616958448945057085981216902,277818063226809448945831058095985021064,680641838234242345602581349947332250063069,261145687928841642823143660,309521316328595364503638296,3763491271455481050865130688793,680645826161658229675129880873460645155128,30830500677841897104213320446431546,5665069922263714396554970917070313267470651832,5575817920203043729445852160858003243484697084,34977260815278487687678,309521021829358086281646591]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 274853006763619388964566515431442671983240265378524814876026735316624974652395418792261625039839327007310868565394392824206153719439463232156131472353779211400341494036824933815764366145949722534188783634390807088802688505935416505006357019585516843985672570472049262658134855740867501998534398660053638693227970683562773179623871736355361593923463537735206645847502925192949246424274144183472570979926838359867405800152851916666106591818542952488537810458971113943312637140639784690225940601763159089469068578704309878766506999605410603589101387398429407064416918533456622397378148146741731720460382869232906691339210205390296241368636177152782896950825968055157523190909847896886953558634252464438096806106670979126637781489682565728591061161963564095634961125688038797246796416198698562490381400737046235065369678056597805451374872569335065676766027965062992024358202852140529640471957213909316138574275595721299259715184846070058912014179012050991113718669305808765767893952690200677886905885582647730362930823479553933983710450402868462874332075983735875417439495706025267617049592376983873848505066019630333098356819485426461412354413145111370554275655482783666492171676965869527901694839693133833903919198137139974943676515812965776936823128341788747015604034385918877818256644818828768851702098999349872458305865755895799508723649518710986232018340711985882273897161311117229076519328076570002469157121328248541792485325962334261421566292970358860285521180782130446521057937683920492415630329131471149255039836811079751426639723297241039468476778297992662511256818644270887961573503139830076389924153450909767316384864253591580940746224762043287506596472203829031929643225447491870610877900863413550962710619854057169808473885790261282511272392020345329346229743126752182808151906052375821793039482356660235968677566171738543849108896461972307159867874534286512885891304650263933677119520197215231612780254999496211529946512237396340453048199647971215641414105380629282774888726379781076886092074839870447469748180213535778255876229213144255553494601308319217077945443637034767884676438901517931883681458597523054933320844982610774085140058030372904674383787567207689117150754915388515225112375869109540956261272226368599071422733086337029446583695371523190653712807689958299718346228015116062286542772643651915122783332465140947067847202172429139839056553382003985901101334540137190797778454302665976702903264498713991966275530386795393974566255965647804939783099993243818567944289254603993671593464294664915258486674346038695402079114823289705132828516971997616294009112381988550591842017538322071845323976221691929038643986951587714164285050325135674519630733413147987736761455730196182160739175245010508915064869646242702720637630853319208466568653899368018322499124556407050206025312696297895281338417)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [309519841453951931620282880,73926850215449485420106423442337110639410405710491771424363014,33832594418091284332952402132980231,2535528505667036179848013304329,550786627831498404914771860513589911605161519810892358,278649232709702684870075961110047559391823781859996084340354252165715740709491,5174322843515676861567346148466867138154091126,2535603466890064579184571404922,69792323601969191764565031462243060967450004312713,228505280230275716007973514,43592706494579210509604543378433843993448558714056854653752192,214417053162066042252237224241429729679732279012454542817039674843849984430984,2476107382896074436482007126921,166172729059495779901203433767468192651,357111451480978272121470086037003990807086515453681129750662861823]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 39587848378993216928294131611125002550726350729413106255170098138283733544177271045658090263730481869063332436162472375661450618596468157176405630322077596842077163006759673818663028786611907666289877076337566612230086107713839021873704912312711024207358955760458796355534245825754031302032853014340505604553317322521129458837974628815701671121680196337281462087426320354724553801460795768642327317374021774018550584759658183897896192438979395605813831849110537071803871167588216800603842312321473177642335571966986166355966029778415404290770815787827008593824016435793153914851771007384837543404000429762730739746274138532194934727020466764988089567798835356038875926668685321479126005596859490566386687761186313005017083524467706142275683304040574538772235781797331035318934829945206243073037503408362959291522681356489324206317886505433957297250307133348706391449827931581840583570945338941759073184036982184392214683133610400252441096093961869703822188090502211012376606476203119284679390898359201439312306442266868150444531873388901728568274198625089249193070927039965295739360435625117212350181762145403686337275742045431343403390326893933644527483258645093226748928318886969166852201845584077469168483361130144327084913117781528896101777476575686706356990385434173357232245307687027206432044680613743534981410599382556237984988906397072550534942116795699181108870010650085182883304954457052037111446462586928752318305897223981402888139560367939652815241548577670003763865339555224290725360334187581556639463961921763168360914162525081622180878945949613692801243677088935118703193804099801915629264857732611206828973962147124007379759319456378147375285128779273259493758749152895439817689636954287927300732988532451053254813936181833333999217809144781014568929147467007399446743462214893922654977000184484884142903717963704083912475672170301196682893219611833832183723885952081104429543314834376525496059340457284103756616034379942249693645725855374098282495623129753127708697783812985641834514508839677153057078181283999780764058264406800203719307247740302179874136981301040699727294492158470677217761865997527704694286769136282760716900860112831163339211320874936864397776639623657693595888148461296845446546562730050647390313643763935450193586307719102160315991031014044406557245951668096695330903921749335791887046330894519710946583819862748634939497541238066245611165295574834834506956063864475731234032617693474996913598215799415018282005324146956100725636391065610012330420258689061045896038692949074727257088539401835129669213732162694046027023167495958292305397176731881168850628335065617224706288382471897320646814636822157088489516271024405030037568988947985732140928077749350657529867415814526401152399352587741717605880527055037912381819334261820147045326576057067235878221969534990)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [28272518829716890039226026262750677484960369952242656193244341713309914118,84410846095018810516747552588529292301,5174322840856977451371709639765039052998988816,14328813599246367501142528083528536633279704649918803532849993060340138087943846351913,961590403113174983651763959372556087106894472799974355189940237446740905904831801657507042364,1897304058862569103308942349190237403938288265177707702021470731052011093605602376,766334008307615275266232523261302918543643960833692753,696978715322273223978433319515419535103060,139583219716643022757180121281525424900231462933681,5321375302686963560007066816642932653715408765403123012852,23965343838507092507121884735238270065453452691632315458375578569834878211,6277850114117916709369285306512331933640334888129493652770,34014771798475166919849360508211858849056444529547131248269948335686276417,2104808913180819057288077498726373893793830703776130956981511989315514462391358790,188763438184444053616819042146467861832,5321375304514063782910710131389141424864717152106813445516,2965896931738103578928925283035812781300405754861838602977576865093014,1637959634711818922823963902166372408349716945654843298467983474331463396518122912,481944785591270343652374830321489832729025253353346472,749692406688691414082683680316909140628971069289562843034781651842774934960925720383423370729,43592706464638521209073786316421610116903513964700548001814005,93546988228031987800679496024115074232733905081846,13175087107949410782601851016575179227155614561479669140275410985936972691901801682431]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1433857771537719803675737664854241901889771359472223275124574092178100160030471068010364528348739905538992741512551774316155566631003738092878139607219310391168061011276112935863891064390782624742040851650177579374570220368532217663207131246285437172608610115007727289310870508711778293382924075880513073802520992092767692011520552336103793880807325003881111459440194270343404301511405002875906449781282913527722722616159744362842906394332545113789010559113730316728260203765484016153433627732158247631724031060936196172400058953941925948362405300366077405037661764132075164871252192741055125942206962033064505599360027464980911517389716973007197124488202985760567217975600470656221630177117765069744509400065715339794277482557479819217274505905316498371836302341327468405586626904712947239496580993329700258139853900117485865540122086075974619015596834340600794155592517691837663624845251970315049557812456018032645477079289140973082041090747838701334312491102820502988310640663924006606100242651131198567903158993479195111635282692448257337264210212735495602800975567755833745996012737212248699415635765495262168500459761272316367345658781810043029266886462399719145849040120131643146416579128010518277480799231947829843698565265665371793214200312937650503747333181791346166476159380653396552934388229032619156381948858569543333225035270112545551148637988867684658077764335679100727443371086213778597096880059502954112066435261351301690008874023272918882385842951188053385520802878339808104804844554643042016029858256596854292726733580582152331917455506811167210308622309455791890859040447402755309014427859335143935821240238658325433016158105696380737600448911304455350221243986468704592828432241935393266718555301610574938858326103400820662672170810294611737557984991860590457628195552458498518301731123494354574517690462548359155604719027423498212112940098982030435176736297229170299053809848874841821699509562220977957530194253425490195443250151512831560446527998814447602824326643217795724931058593967415286243640926942050143570213158768595766120889029024981456484136363698677474565348566651284755361752634132919432090502281811515601060310068174100448623027953545036171823920153082010545653528770616662982191442256711113547501271585852987592402720630910515891598105700663632638661414864045287263734522399287965463283116913206874185422128290000781255980172194135204970300852026467004109292556924768608293639684477026603618749321864162626061184651112872453861110272420703358969662726032836227828482403754148594012696020942745955967679008321068799817664284531711930168753552560945417661845726990033034087479470148988271698997924100085813753132640609345886755929151273467383335972902312892129714745603354163561760128673627809187131179938886515572360047582131419907197676191167216072669311054070246905628621225966)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [85080896363045947382709650666073937417,24795396738501280454154,20284756968898734161355306425996811,35126762262324090000916,19797929617182154649078552199845400,696982703006072396123011457940192861410841,170156112542091316681658199807118726688,46773449817457150932455018066683779756039619630671,295012730663685696769381971,1862084285050087471287615641240,34536232504480978458311,32468539656637070857930,15254035992299359008612283017778891,58588696765509108258518,79291861237160098111294215741273030632685777311447,85080409377235487923263749020506183459,377181790108729808667937939871171982685509600208869264,1862084279737208899713297307549,20771534832029731627527569276622751,170161468306633891232992272972762732448,170161467098244811510783239547822200737,25312315030446359845935043234952996459127587728787568637630463]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 47466824683757625319615441517452454707755709568333518596148963361729312384829773774760000485716603131424345903737753038618616957510912134530661120004757370794280405740378526197615533692506118507290819983566288262262432207000548846474436191758337586146745772086782881318133574536520955478931244453677667080945776653003231465854136676814994870281434053653806842080982995220782659740118752025754422945653564089911282965237622200745193605219383488769246207129823124109002025089293201658694123399007818980009212465078443738362144188225090725744332244812199577695488145225204248539765786444632631712507477046582266112128808848183286293143696964181797136219631365282021684565494849178665551426869895165285017427858889527265807902261430337967587724504184733408520131345467079012172344701268996924013248246139507452199272496222859434211052418626780886412714078154631997868202336421120360506333211207763930306886611028430359974060457548824801003060582313306032359024041833187734282100188177091042160544428678877346622091883222006078267598859353406624904977614293411300286791290200188192013619662413786941356274924413305137476464414874075730232964294517028237347803279069443795736069083080463800504437069731650879288606842561850682706599653493890758072195153058823477764118280022034296988683613219915242767991619191585552229092053264910773317935613025489922972773925566928197841646828261230096138381442511526419309841786942333566082182743315452528086323501889868780794865107614313388710534901245939193485039638069297895391799484606257934588948457259944659737583701865393714791540676281568708651677826591325333848943783904750199772113734490513162292107663056875104243662397836722152641686194060330910997291050521223580638849040300186782851606200857331128778984818995552070097151158257392902687777139806928325475471280230743741164438964322903472837502922882914389902253287922948326602223532255907628562105534357857379468030971217050217279250340202229547781472764880470152938661935630715884692653239742813408129905272043393992964521490388812495546613496999139045684251586843656338334354523366188457350469467166822457997827464856099610138256933934129876681612101385893882612270924051928865726735083294258277058261237487935042335983995599897382390443680352640484812534270867880274327085593520398551627160260246623191665710623924648638301757338341245286449484480380965296586521470313494542784383191667574521851665522677304195822674094829671324843399597904906551588296822522434225501275938013137492651598143752131681856938303419448638417433191964173393915708594120301010477663286920063569493598675506433368605062582811147992453362864714872442327877423622461582627011887954728005025445250155433205833044803520583892771789579381468310613635469901866261876842754216784308550754259278044154015053949594643277180373035854025844414985653075780)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [46042698987882056722160385796977591935513311959057,2139382853850444941243904972820,362047965300061472037222324589332452596033002385422697864626821146,20771534851374907582130056791611474,33588581498849345023593159978506494,362214185082654157319509901877514072643693400912681249,261151591103100416586176808,30108635492477640694057,309521022099644417903319430,658540585923926199824309934674279978059104034440501641,9322403027182846214619567928557101213895547276,199129354808547001242890626287681640916963923743357749403981568408,2967258608217258346159004956062834114306189654074910693811,3109858921119466429900986964404,3828667879022728061655302880283548133070212089458588195966300262554041,379968856743119141359349478258752128692394298736697674580943342901108180376021,69999232801217294658246501238182581189991380210201210620902490938119852801705187416377573024559913450,2965793262741354404484133818935494211411548854830787070789184547052021,3097948624263902178177442876774362409222102530176153381743649654342442999482046975]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1945133247515383092002851035218089467556073729719190729462520423698233984245875734032075043974595685243786021335312773425882048816384718206391582835199811268614252665244456877526663882982098403700557440193334265437866950479675053598164478228215782026227368267279043895190761753488792910984306232504823954261812205662134427886168650149995673707070868448245477194973691781405789059799864574679319387847905814296566561730228074793997000171794913514892046742104506251196834020968636495770718776328417619449873843062222328669054276510127798884798892574153504213085744972688349662408351380845528263982419761959279647351465299737127262682978960788817250169657496207623085745696851016542510224230881433980983004761288358353400499448952563775251484234975307745541737067914206571016882453753575325068269602961129047378485940634236750536537114473019553160641201500789909657759410634595674550042208994641357927742992634843363845064589329175129294566268123413252497093046144200127947055083334591590563995448870230281313772665966704901812560414420049315121879610931898546520172215551607856293618949893305462635818616064949814073677624805122398890960577590248330553966200787591220772505592083606285495224889589047490548819111328698319588580578238318947832668392098931097857450752915175747451850659005090989127670151972592225762792034776888114932724006187647927295646251110903668345593082136343288526798697137574902787576397483694597450019471336085387342339446719927057834391124486663648249431000321882399020022666827164809050724818430098111846118819853569599889139774589150357245174705708599778554138568792273530063130952797523351568009230802768621536706056858434141432897131061779375575517150773728434133235169014259837652273713069639070158480792440215517873385978740578087302497169864368739892008164814461749178196097137566490150008889297133753777912286804243901995573029971167404243970858644189558333659954192242810542200367042858320844577335674054964158266035834191135347429029594797462615458141439426839140629833188809216332056450575781099210198464786296462809916930604726128716189379647006266914936092265092426441318432520410060145822093540921524803978380827199492828304249575977726128011880290945865957072615254503188537274715580353597316142434535337314254428656862923675588040659274584303851888105695235723790641081873189542768237680997925455077853041010175832758388938698869476706570239609477119988729917879218736486896565134982314116219841525032865823037912494454336585765921206991736969281490723348770195855264553924455012990523498270158683713526400092502992315236146661239436751396822508768233147969042504821366167025788632851812588159083529904737064576738619743906870357405844286967380604102461049176164665003475448817201621757246934753846017500534899695206288359172772072357932244686521088068101210269462209696240977904)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2060145019929677868381021690596,5397411958614798744313566414676816351436856126,309521022099644417903713088,2965949587883937857522274242049653286963991441503689697178230373079880,92083706697,2060182498991701489093278456650,1393962748367845812662584252497439267773279,766339125258518418349693129643087976816876020432395106,146230008974524626888741065815195409264,50423468189035076975343297784159081802257687653316997371517819,3397018697829501700118812449681,94768061330,10884032354509186571883305230816346892091710357,658536566259205647765795912608074111413390300274088871,44196117388887065758268558254446202948512724830656020177607655,2535598613918976145084122815464,363700098207084052753957170480237886592368609820217615801083616255]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 304189500022921972984995784571174600083105861029146495406698127455162936981420272942529651591571355935560476914654511161317475139819026070451526565505149085606974294068826536809910840194354834788461082249104839654390906003939479841044117563638271999605381021080204640365739496538187280313256442180740103805366573368866861813426664070136370189470772197708295376554494215086021856285270216597228294080839361025897664278205256024587751117146121766083876350606119113587419237872047399748734453561008889842779574601589663525718697679440311409292400705063790272620171101093057659886038244456625978095202005999584981841518332512837850549381880813553963631423458566802613573541019356172683679035185793512867881164576887117338010720901642308573322887090754447715057200876152027217209126909133814921515249195633556519976200354953310967447254168529520100317374067656143300907294574431289115922570824197272325735014397941923772475191249028032506971834752359180006016165488939155076708334861511366474625036405937865546166627021224388328939944718126352318124773912630664490878558660940814701950907322406943840380328561172370282790223271140349822947878611283937475271828272405945410871210876599858169890327561213946151914253627096556770435850553502353728580271041214204134856913492717019206241733628635319706480631944668715863554454407828746171932624274485407086604483991415220253909305498634357651108660425627307886949980054629305820006146020935932246242751615800614148005015897807712951602213263651627679079269878011741614470462282748098007416791235488134320511342900842200316272618375770046521619619034255378956094414036070855292066192489825288616989001215724941755574826143019306563543068849368195015399592970490879481174949474872577237767501834854283755662495559772705478365742186475145577578252955976359387422493934496195556222820424762894082424462516859872727721261214968269983658237068919894419130220198550034534244193403106565852219088470270133596784443369413293828462461206940858866795813700282560908424871086011575925484053328821518334203303766563038154018642167183856697438890205847428217303880977213605711536791402612716671706601823375430420795429511146544167009027715331365711764448147723988546625013081190485050319455897124451896639218517603614686639337107372664144591355437192612947874415975256191499326641949883323892518935456827590591850558921932656053898081348503720025626053811389642833392419151730523550133749242170619423758653106783382918882629881510268976101337410715631235626433988219172064180481272426957563407541284448477163466346306281470529495173350452737960295752763464862871438774148866435833775839950322966780669400216827405686303446926262280776603531574665042489469955902518782063203931529088507141318465488009558353514012349561246924345949885893635635132926669783785503344407307318542908736779141113256291912386908)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [11419163081788395774153060869075326272239623171,80387764288912278539017358010310034072003689438351,78926262651581375620813673177593751052347756895662,42387338957766965291170851757410108796069302885847,42387338957766965777958591811321781688252506955240,15543085437366617994762551523370359075725489544186363136163556696908272050741271223807]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 7649476837701946894872418532900433890049616859022966442840290956871012319502006750986092402220300746108012868825752656600797126114907645738317467844205926163998612695365204476419620431325175147600344809624303699470138224978294149474247165194509444892572562964843686675464811512603189543063721616238949640475627507565563146265964450309554562576827521745447526293811890446756705535819496860736493878651122341165738891826844664857905793968039546425708222172349452591313356756016058679671817627720915928381729860924443161979187066535387240175705367375058589950559492758985947226348616961388185836135585123269338188046749871893982565463445546169787404040269253937570100926821767626068882907196783074447292835188540129018093528508230475479845612364996420632042754101020064322566178463045644688466477231877156430858418785269064795467125459209129493715080292395349632116549062371543765199959407595202843131154577484111284153430222243336379842009921756012633103506556913581951837555488533237134064821890266354195051253103007338904323035026178351422492070958632156497556882641782151202880456644367418754729617017834049271158023466329349782972319574271562501790919869640054907384708365606267853110712729494702401256886188838057280488730618723307193482443948503388844254224161942452490680864735957214390194546502847990426329257245286813401307454863796300125446792504867874679718411165022230941052256725062360905972296825671498001342218573686355985685925656835048414464248878173410898701002851659928307340643798397579527623299586061500273541951015001605705794764681207604336980826079738156892330771720311743639450851880861672493775032192060876466257870789587259856017267528742857844258016652598775004551062187015459620557953631117962745845260082237993831144050052001977625472209639423445688379148382708060899458255349644349698818712166714004910315854093342141430909763794198798551265501360877787021712142164508908175055226042005478686825966936573158617670590885100727915700875673409720395550939066594419881598070480819098443120382646641330358020515662431854338713118881707749966900888093905728012267677237771805331850205781637830398253146100450517287541590457959852373651845600667571933738893475511913147994561216353535182446613132082342476587899274273690967543438202402431309793760932482014914891110467978067933432911831599044592824957099136051259583515507420423849899118716382521312795654115470477501427832038671578463264861093793705370878829588286551173502098069069135311469888639178299492824866768579083829840283325867549036888342763147553603888241854934981588627216963884860174162834581753097377100921273448472239567692104075582228489259797813043747124686666141279016018876103486204102792169824145136601186050519882428543239133843033550977603621119525604961187616615250313386009017376403233012281245)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [5709682301696517112872505862560440432412220985,28883300220580402643788181124832907,5174235712618037755269879364918217373959970454,9679155036732678387488424323025301760585097074,42388008094462449685721600885152401048623905365962,478947245063902615451404122982214010825465275731271647,28272882945333489374576237377713647189243022975028576160937210100857823206,143569605515098855580530102997545934832,347245485313160054945294798138905128144552149733990399]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 29634262283792893207059553901773701483582925068123907007844262692900484863765195062847785119637544686706092181114472272994630740577861197630797761629906101785821558796763385893127768911511047664947458208862573127747201966536598587830223638304089213380008885690868793540670042953190608387572054306104159580000912080484798026705830421259103914927961059189773276930226597828089610169082087029991361920321660425896496802672819056275120190893982350612001695072573571425301553724550040145704102930514600051600255207218884379352212862659645708810959151947476593660608037028182000530650703831171919056736755867416814803299521188159392486332182078364478088350197112422018800060581911062627103014643553565106595061157387826051233777488047021525548980421801583588427616833049136639896404481320205282618280925407251996073374328321606398394067323991438028631189178580887235020597495574666489785391968094675108021638984399349159480272783504688631437529105501467920789477565472942076636473347096874739920470365973382237639078854505294043672786650086215774552151911408970016435100407931442947331522406645857910914470842233469957707307812350330566852540262834909559917085189475285427616112854004858069910515577685372344935816295180354151524179178588987896343569186475313373537170344882398067147239798444695019684137215957502994622177215942470672910006740994887966790420309138809860937632995788901653188823459948035264401376664199726511893222862266282090054245029680743224723898518876180341820829525851510837618401624155784244002728799639206214151582136995082851542669844555423306201739936845452352841704416746091511614809131443551115647539596180330167904080224403914820682716578372939494880165572397812708565971016580957920776316188308201005603221468383439712916262610622668953582222423869161510953585907157585851020651594662258970377137567906201440898313905080955167764888553719827133446531035890426981335302736331685979133431921952294300338769259890313172273195281272706843663947634216230021445476399566642504454071472230251000335243124550980608515074898033923323364034328073654829847706985149373366845278888390436495137489364493011537761510307321846540091091096475562767933669119405486282910135130038546295849331978863130586611191217398058531824003595510206335461042898745158245168201793456131465319119103117677625095714110968191708080406584626165694473085273253445461673308887144329721784460148193577977376269994290086844696267210860246978396857893889595160880166317202564163987658866570240920878579698826307955124783166726034565359257418584709081086712900060621966651227285933394119311765861607227114416326537572019848278819185795201304504204179345047747006773099798651128823500846222624975352149005930228596089705701450781240331321980222525022374036686110952)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [631620570387944061922592695912866989596731,309521022117447692461957181,85080896155065975563353879781588361279,3783299521305050712449117708352,696982703574168031911230022007437956636740,3065338329044101793252636681374461755394671351697909604461,18596480000437815927017,220742585700983304516368554696513822131507313369331031437916030679477798953241,1916614522040920727313632339872769125572894,2476109800747425380368759021855,28041825482103433355553,3763491271455481086040912355688,309521021829217316310245768,2535562346144171509243148296588,261146278368855160199471560,42388008094457796495300421552652156343988601348578,5397411958614230727904731046939961278996275683,2527160551605948479115260830458227589862664890118756918520725290653932368131908095]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 6393035713587777547876673013062768187703906606033966659536983063381888811300803872509516707740693973307331829826605096804889253313609302249192403410204894250661841664925214060004621648132165719785912604131704258122588208222866327273926111609410565180060802410992042809840694829368865732288491857651610467961459339044332656766092701306556093754265688188242093218254801731320498805915398894455667825800743797090666046086603877657948203611735434624785193473603610757295642198071755142319968165072589867983670046810148291037212064900426199682719616854524815730266933815303583900749886901964689483985082201404782530000083346462238467515734895037639185383402573988349060902595397069774436534353648982157933334282218716399095301065190203278494405714605604278644959237721998942271578352003667724317916750141009972550259444564731311082814935621453435151314919453239134581259736200865272750874520773928562496365925984707275092363769399046104922898946981457793751441386727147116472186827911173604796151249102020171843327019223062056594283851590233172274049916517127368413745550808778880690805163284319368035236592194519318690639445447976540897395687203753413378087260698693131788559528435404237681600599921366708391767498032054832046310164372976377672878319147327121855754489179741296888153027827196413259865627254824742922192230152057018772680190760588733353695225002524325027893227019217359136104087579536033659287679520878228846382400814509146003143939370441865754266904820620570076190064177829622213829696571107473559611222278530307012431505287475177226091739152154235410519284354765768920060779131741288733945974070626021623872092889673339033180896660787795239299514406526348008215491819540581765266540440861629975450010022638858250105180512005012604362531957000062099889760083107909996215451300334685695500073677375436230370430437749698493118748702242603159298185833044116676379409040980126976568789584375498939020375937791053767121456146491744947841299860678909785176249754710448320047757767784985550974623454670268804717712467900400290541871918003508465944960439048360313161408110261545804251737227752357443251488944838636922439228230443141373370131531946179579411111186020458961272423871705474859761146336168077997877425253326727730914519848197590385367474886441511348415243470356939430192026632584499601667337534650484739656398410933914086888515844702695187490372355717192109614060504738592221088589681955517736255611131100176258171983436781736153290999483060093403067887104105230571609992140010654332044964759490153596246973279612743948084548991573225347309409383694806979801047481714187164069993857863403033039006668421112238149978261770345064516839868810808069301303655615891703749694698797095806199011260642361172431050645925039697726966276471065733946800564011242318868543443441006818861601052016667482179525317431137379043110296846273)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [27586226269962689948646768565183044,3387157494051966750932156604999,3525793483219698919150641636033,1938474340153056685617284796918037033411268,42387829688496208250315289266905975157096553505522,1137444711336804185743876883454689345734918724886586114,3089858257332536004146631200628418847360576157838025024270,3089885197193331961940048980308017092519109893717888721692,5174235710624195761592505555562515579632476957,5174235710624358129809267889890882910954316574,5174235710624195830918357419395322536172053280,5174235707965090732915356956301315355552834337,5174388173075312321154898228932967894922945314,7895384000902115218393427104776164887952483107,7895416668009339628485919588738478337700782884,521216030270246,8430313305614963491562423361725094384213025575,5174235712618037814692210176436091795362407208,5174235712618037755263833407600525526447022889,8430313305614963491569677802248633880974844717,7895095438796510271006578417301448627948479278,8430356882362667098096590713602374690983764786,7895095420850228536165566123181516115614917427,8430313305614963501479242745629749226041369396,4305953665045816117,47139003621841822236927920121129635175008184165174,2972677039846908727,31879288692395890238265,730416140410965669681382354794539692265146204165890874,27156814112127991046971,14759124775379198206783,565752038865349554366098326527769167487333888518906688,739379166851960996731636623327362084789198364913296193,532837926312613323776099911169526497289764702637384514,34682941583427567248195,37783183533699854132036,17710892081741086614341,9317956058026921220467571138891139326399206397296834634566,1137445807864614410782473607614400521389154407763534663,6277760309225424392207937025831627252751988611661108470603,413470488450011326329348940,295005646213127108222673741,265981981647278481251656531,302267466641313578116735828,297431761831604795537122133,309521317301383885305701206,4512193713694003834693693990645112699542356311781866595159,9317947075272348949156247462814325367979086071219240952664,413471373767621662277952345,1137445442489205082044428044047939961029820674621432666,4512038065961523568812071730778139898512530481355722089307,222465965307826231103480668,2139411868069124898237791003485,9317956058027188911073068620371714463819767070236254790494,7846760335505906373889250649896801024760407419336574690143,3109852877228238113106425733984,2812711000025158366473415713633,2535598632217677814875058529122,2535598628087192530390775522147,3644646609242095470455102661476,3248549315490802066600730977125,30507051718885260993443738631725926,60263021309699444047991230293042317650855570471334922485818215,2070083603224962338983527736168,28558890586300848794992708804338537,227316080436573298571631907603017950058,17525824365341722594201208133280622,28559227342262408222011327687680879,579253160820191866158231849598842359039705834214719301883766891376,205711373037834818201622222630266823807592798094084955837882295153,51426529454353649671889243070810525766184847680158822319121266,85080409585238430661429841973366907763,696981374021653709053999154202508603057012,696981373615767781712782153834683137942389,696982702843813124129501373007130476045174,85080734083962077540762162490191438711,562767287548125419827020444898590755080334346819363704,128621779008942860494481291656733814726587444913017,5575817920203124898711646356261581339860001660,550799050238554773147268683111997852127328580510802818,6277580686285677225644406725602612183175962981343259386787,730398602525105836483935454283035478806685976330101703,9317947075272348970934318945833628490480914997956548617161,34536322565486464951243,59621714433636843152332,60212082380763015046093,4090253029095270880087980499919,4090301396164705704361229640656,111947932625,4169529558678970041954773590995,105504760788,57998473091917868852182,59769360522993985807320,60359584196585225216986,61755045829429983746499647931166849048700634391516,32468593693245193642974,523862114631366449062809428732399556758701915092149217,706448610309344148811184427647269331616582309635548131,37780733498543997510629,379621450313938518376637414,1822363807399419796633300788200,286547592640418585009415146,3763566225299019050816625337326,2535582907033158461037272196080,2476158156303965974915583075314,17606389428134830858841669923038195,76333186425929616257722902206229002912161972256937665570137077,362052183487934664920291544534404846373616685066304687223933101047,85080409585238431694609639687687660536,25513206790940515439645745876349275521022479018574250603242490,5122692664909508210280348040091185797406050883354022931607096367113211,23303078417978129925591186895979553505259776787993600113370108,23303250105375038831425960697182566104626309209712979385902077,2535598632218290407786259178494,166168915867389790686737875021268378623]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 15877035035174712722587587488176830499215649404710858551147780603614106175914523002990742152617401318222778528306520091243802274616391948168460837112356888150675874276192547594537489282531616359641896590415807577211545368979433204988801048522952908925677227630847504748438805439812184366267208236396740247620254040424914948409962201540805211053982997296948383026150608504387733172192862816232385348825235071494329895035831861746642264521237055446030437227094146034178921274463049687495178375101053026524277423357226186343448611736120024446392201563807021416881601766218588828137427691333421774815728446187470256353749255994609599809555695170603486306990873989520845966929018516377164110847043016736560949251618727885226333229975657267449975366800561847321292642288362723737049376329438060092618891938388526726235584373417480158823101321690655013492702012859514182481141611953445371830926328331194629566572048771606375275297182202224389206113920652630294012283392549881204016233463994859234241066427434495700804097685618587389353260187086054022830065294954938751225857425933346819619759586743450263624562804255697105715128471377854817479059012896490797042342869993589265501217523182575522277275410967764957008868857743939524329584693086550886582287602378012460507261901400044524096613811868669732194532910420909547399365039200914202756966614698945621397311453568038792217698496380749040152553936861499885947760968846680709687848080231750328702076467351824182302616344920396982832265670641636591932588604073170017223141761183787903518274410452494111513278465715864423189414805396574480367638569044297105861937719140406735390531473046572728968231636282492262459835241136609144761413167827708221513457157640085440198668044905936632811963350099611795312939644478607986447840272695727923283068386947156093245647083627769369984022283074514348381845541559097190961926674703637334801880181949936960275143526590149176465082939290931006926820820508963146196919762316290416949116881071419564398266838374290631469176196959630051404785456029236045263104500223284756340370918175262005481151019852231610465339688842360268268147138090695030463100652611933712140917191248955377357647292871339509988976876430601169277312156627679269910294343637721281168333313954600289331977089393199006623719826530686379487467022260709611475228783019352098604505867181573027944605543221378646694186647672630732087144542510318882992924023618961270937552756275518456062219973101903140439055312294667098539391749872003271392230574503798119697412686034348926137945789563211813786623687884429497649743914498960054085259324571382492876127779916306722791135432692474111282531627761178300738805334393693901796099751067281117641651274978685012895680610178220633362749781108622684958086003945551608900840256861499696677781582989268597810049562722584338348180341837039552846934954417071275949451078743603680595669076733226874713446469723936428982638442068797994649596935150333017677808352484958779309475715417434709778154124826840151168715312032057126356084710844972323415278529385008251267103660795194105304605524985760609516862331204095923681091011438403476945327420792671607422412691470911589256898224040296691212923467962586973046535821296344622738970245)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [3109921794411725509774216619093,10304424831359697510227923646309462,295005056259649692946293848,27666464563740175296339029747754073,28558900509164714133658722028545159,2416681417779997295628741403792,5174235707964847334090546864673521534748976292,309521317301386068491068581,1862084283279145981625224553639,295005647204031172940555434,691514918939515740540465743231566949803181,294999743326995349807457455,6277478916811414231327671603364677535213350421035863368885,84416120086069619604328332739973506232,93546988228031987800620073692713098424964281427129,2416744296533159259623604249786,6277748321619783823068552132630961311781514912860805391549,1257852265168070866125126952131,90255621222402781648280176492049560402135509230789,35274372417458049737926,4315986391785087030948701835824397268833308408657956431049,421286932808151037100412431253024456298291863861531748251697013976,362036515792948314852861074995832707299109635234598606066510587119,261155132878085723250517232,696982702843813118084871788540826799990006,46773226782772605764416787610702635094856084120825,86599681677824140808476148969511731709579281196284,127329684596434429764313630205748133672724253386446919656568577260303993354074107501241613,1043055927822996730052301879077462247966853917839985681459802904636682117186061984923325687073,3089870231415361338919236141983610341583906603995339810090,19797493857451737310724619433338155,4129916686052077215054167696685,288967807336567064281802037,28272842462630369962000979612372411183886495604661943886700479732693722427,1897253396179392226391680272956874196657504175068755887186134479802667844804142414,189425375231147869802894231218145617234,295010369642523277441131860,309521022099574049157309782,84415389731144911881186995716315833691,27585225986601373577245351622632796,2545441688532718381368140522852,28271251718806356344053563075171027465705735043344803753925433328407274863,412262447948007033103246704,10304612998245521277973545699927409,6277832132529131512703844596066827529773508419709330679157,212295199145976225078875939432270668799793800207318858279196157339,5738040487888122903404150436241297323728556651805439288733,212294998401380202004430953801012347664615781037974980930503828921,49014773791891030000921273931555877324553571852652230709208507,3451080531879986790372967418372365058698820665082844042682144716875212,3163418037813378212041276993527659706875628838406171780597,23042411887748928076017101756327414,20771524877722284030362638076634617,1017766366024558415000062848292608636744325694394885630,460991966876879769238138976687765292106981115563730431]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 743653867141840897804149101790555542649480819720425691463899241158870373179268948968730478656775692940883753900964745826823159162733903803117297488631532823700404736111733529260820272651625328415041803479027919920787333954353370898096659734469024473948369698527783041255093939936941988852246989615045551917699176706858776189923641556499912185218510791619470015151090187901483002153425687704381166575396518812782750585651452300047951187408820861886805714420299676276268371692660332044005678661405987885035897216318689276741162567722445169809561884624005863292891924851480427841305675357086040075201255828091647819254849406717282226220438792031241492211266850343508689280425208180572779643699316934313997455691728507948088793217736573271518471155449046999585229089790901958997815292615439860342600648852572099832449920555375596751279779506457102490433476460893044788771879961693828462296700885147227697569079327112075988403144463803291766026398274614243354474014694658367751883703674688016721937380800353269461139138303417905954892171910757741745096034596160767903456241091475274606873135209249955404335229641601584770640578987749537607401236665639464764685001463650790046957062419504723239974700886226642719839261304284874193941971894621397611852185737796704149105666584378144677057769857929645601564878736631341518539991406887218643748105750087667868936981832762082403207209706448923964264904340106478828758168611979762883588476194175543841286465433562125554917498384709045391447138920838669325932122301145894988947490030823735925752354814440492473782004079417439674643504079690810647870852210451428964462016055514749408055160437495645814260500735806024446744519364312160496062058936822198626727050123448601053923486740077359995831903059502993129997860157227435725848445805366334913582756550938971456289041478016345579949927096457578881647756148906686172116200321424008924992643203444451947535041344874244270378917866185623076893636916068725722191782900018631733880901509998281991584710171828863774689318393972011601231121521531293543160008059529602151018635023614705201538575767908516444047944713108924900146056943266070344832398230138427121418889102303194559082519417709400844413814897860320835148844995120667428109202400130921196271315620337211588880590571860281558937743284594604541783666167533546718758597134606882770125751313465689435748372344035403752535100502601547961624153802602413661306033556402198965845011902358626253838719529486621679324782320370980580029952406721398776812769196324705853679290236787783440758425798072052839970284321399639354747551158768241937372866573278495357991486706194313008762898407928317215330732835544198964623083186383886440984143130766231074949093963061474392882481103800806322724590916937510217930091995020676653488771954114994176700707276346325380551760995285509401610082474291320645162706681941268516191765407362113175602406683639239112510154501109744942699768152673550151392444344714932)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1344880994886811948672336857882233263515173,696982703574168031911229625622498611160826,84415146480882578205743888262615033668,44215598764972431313416730023075179886715939186530,25312339535401929425701676571427550108435642110858659594102632,20284717276227262248105092675823467,25312339535407775922981734078763142724554591681101966581819276,25714098593341037027009491826649390301591325230691424292956101,220742917011776124653367594395420585139785399645969572304820701654159458953215]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1495785923208051131481217265946713818445964203141670221007633775434465157742883240181218817924639696231593514357023696903254194594277970528111342151455006812832897189343301455491614290332188271106893044178379426429127998041611087125916703308082293813226126123175605726857079429391347359723102146590514892371354326969003893168479176724885695942034785983525984314347429452948229337878765389923105640023649173825353193919414500426525027533367486586894830047355321908313181700546500183092494684453313598010240531114154672782419454867235929094824718990042679462052108257416966031247791178818654397221307498262045251622302768764837827169747080750796907335425357341712238771808033985486995317415783177714831699507939399645320854624657502973774734386377855476441778103377125910892341775705673042343551463949776351232872191265348146300241874932339337618293993661554700862527613372906554206344898849175070133607016616805917786819569913799638942998869696314066770910269933629708946379678998926054382913549087937703234276541259496050316687688037026141335689452376391342638275789141509033071668951644127380681569996697577013902930492504460666100032698669815712036370496263975980759554181280085855688657039615924984092171813263936913996512552502868901384472542885371455200523498535160388808347180100053882345479778783227869920858043248540852570823775548271044796829084424509508554961936361310326827247353837658259430762418452558730163689613392929334160929093704990367901101424833642304637495949206230475383048757821512821399558896514586291809005212982219127797788711018254437709416993976392518639165216669717158093050620472975906697525752483022775653902313938807522894619345776117921244375188436446244291300571847790404546462312030487928758163721780838582360690886700424374281237538534461968570200348117306042227341620908817045164608930211336523482704951681436102794936248733553069958684516705611473367878099160220713928397030391063470661207330432406169965293844238047315103548202671923128207532951623013162714933031371514426039500674017252894446414479405040419274282128805172323324793423781092417942037264490636958774704662855314975184836488820263803550502349142026383804648938977793509165240501322245434426767164936226709135224357344560276457250161735230035773766262086496929386237235985295444275775097243913918971913951015402365929138716761456860854846554650751791260726092858459963432537405676778569391066610273540610973833821811209364585515352503100219206028186667763791322667341854551889684680716622008036685187181143048815099315678153722789907569779933965253832765583700494221622745292666711007174181551721578709726837651312838280135259047216582119844204368500737566451042050607297319245900117101560248102176792252545739990740174972186361128583953238335537108108018454014282811235638592218519843811364832)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [139217710176162715795330746112593609479964561402069,93546988576487780832270321056975625203282908703090,91546839456,5174235712618037755263833407618542123979762134,295005056547734931952265688,23071090453519587454275730279631355579903347912279818786885041966597291315796957063679]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 46793633400826938293011861067241268004252895666886128207476551671356585324152375794132831879779867486867503807464598743596229869536766058110782489672043031239143528259396181229159512609987017001213733240982505681839980016583617559694143670987083929468173623495321543158072340106463491997579868504071442852781185404729923740063169264753249858253260174819679627645049656273905692411821332327626476689364348368218283698272228609853220899058211578692042764343882308905898651822985459889414207390982064195934781457569308516085914959799221706259579174241004466546743254483994872959853281261714671213091795727763178431313925764851015340408461202129708699171349062707413600301315013641422814371759557736003002320921264129164511923442192906250938059537341034207289129873513707050819017904712272899239206608864656423222882290874639664344966781419000008455850669984877489336726626257550560950254569774960286155926212941779732591941213672445144804874578590887619753995385324701159899191055504216387717708780359395234644823377363725666100019901719560136724576646006378744807101346210620922874135594910674307665099285789173745442025404095245053801667336535819020760118297404747589911900858918490153378930717351120513867854139567599400143013684366984123942725788530777036440965052357131931443817115454570553221771720748309067157696298649958138849991640245841193603056159078270617302936219945552199695925845081337848107809841197224599029368687471260671065630207634480978770285190929794018896814151765020132892328827282411221662283089412460675392429273857090141017914012139372679645778103333438135106105026154056446182894239782589060557183668723584461596101093333805217363412763803550174993417057584796921793542799594238136145090956230758252122895813860031798843650583911420570440751836182394538599488698235753103234250503570213207198229493118803948756956651180691299960768631791945750718161285351229067817051727003427657100393804131403045205428070143754278122631604456769882942239294266908667702864356259923588724069142133737310517403635114285506253952512297601957552924284025510875136828959083720413685429336049913613744224653001085521197841986726870792316949809875102961202661833030132936946556875477369097905903224941799048832909813421264628262730725682903521904469389979226090816698140852426129683799893478244783667977805762706901611246193070940786700145116432928506170055670709067184596144403197037800961536633410473037826237827995987458285710882201175692129219063386997832037092044594459376171273489931063716225724533828147095896525042669186012604365852317122862045509817439303003063124353115800770027899120425924483187733425332776384121993067615241445203748847965967933930533761761866313015386100626880206693596130083927467642509863521705801795927632796098221606781045066762584494749637531521681329896)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [295005055827251350549719847,631620569819927647041267659382544568806286,374186806986399647921584113066298670769648287192050644,3089885199020387474473573103526254772510015391282638744548,127325920171432672771729378600819094419146825106321296272872657581137842248974584454441983]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 284026039335669706696592680107616740676440189558510160083222349849300973783452342459309437581535105839891358826605798728137743785654754556563054744610330255855464682033075239447996705165102977892988808799058941944449652155908191213758290205898150163373253125694709607662293065547723618745912215941609541126035516913051045357412416067198208753356710069099603806388513098758989940497136354792554545858195202181017495364946983572734972668130518790530036220856954703943679641034533502634360855497009175819867091753859995983290427359279540343134777472174038423666189704115277117117496126073545740273840028321005549836447941165910268065914750136218010972696486028175900347153003529018021077592588404947657623398791493527364287202525471354635125163697766124275344439359026886708993406235068884375727430481862135518910979028139551666527913447779786167039780265448632381926335991370648768218369225105042743726635376559340974651063255157291876002718634550752055605247943818071172506679916938237515275894084669567885941266115518747032885865973307941349534477428492492775834370371137461908316661334348935917331396872714110997048678511988756349492627057879356311813926837215991689538959756223996278382016513698002081075719332781146362772618214614286994386326321676365669948586947298448288586515883556811364100686592342218283947921446255259705271832643232795666873403986526439831589478474555016545638278488609766891536502362181893730146555236390413914957076158638986223655277641775448234562815213632461710745313223815659756968828479349833948248544143972628719182926446251079061781726841166215413253074727837455377690513816294549746465312325333307972424733695534151423568713640412658839067941433044050531926357317346074238076273348744238899234043194090357198230297365912076275719538263453469695087410127436627343541036983540805826689000202419727559571187768013188979950347899403490116481667681396717793057527179734644939982650687123864192295338165163229253440502016144051980624375162451510242437682409951820987773506958828305241231249311372740226814974228093506367654303529614066644708664132888161803428620929304318004304500145551645354091001685991027744371536581440566645114123352481874999351095932937341502999261939900576938112170592630622783734969054796629328502547186065290920754150751287155717949593702882315914487761081301548630142679837179364518926687806863524493350545862489245175531858833845210123990258504410031548817528586267540676572577543019956552756545745388974327534389101312231650586556265014292547895329136072826170221730100172715849026228358781988120708280040274184968862854202175792207415064957026302013054402437671969776237015043373714033494965992752947253787292524947842818649778730272837079470328818077175021665207181815248170233388613500)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [38368760211811067070353113716833751221221133544288248645872710,227305209928726561501768960,5174295616272077812589900214044057637535477209,696982703330798934589404045295049543511514,127329927444823016534618658540138220728576926009625627258486264010757002083236249705508351]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 78205731749437156867192447690794891960395466978057466705523343139130215322287002577183316279817245439758778257972604494531975929052687770491613318527962032013853412914235321574057859961479924195095044179564629096079427888741569794579892221366067271806944583764069732311696557981037286823179182320306991940844060811731149913108264377655004145086457919973511339582319573294981499445098042006070464789334947521848455133350987455459712518749524866917425766764638564304183860409746535405667408076213567145351297892812545342580129253205449397965141885697260986838645482706843439358115724580478966538675919342793659741048665056648883929846197724305447943169298889111203060475369460787173126558332859694586450204386267458453707102463532941194165387974823163150312582365589900164955958569095721301844620282747194287211197228756395578285554716132317519663702032586114143428785217027796637505345824876198849979506209119620927007771700479247952583906524343745928022310103827535537023036351146263957032066060508243752195423451174230656552156904574981423338013382839947341338346403500862918230584245260060728810491360050145097383111511784093907999364913771345902875666639251025878129893675585645223987477600373879742273535161471891364564640954825666382162669305911467012916608622701178500752997567088085178128082906084839721632546199399336950185860338332051310077007195925439413465106329189146965083394938845002788129850198717342093058956703846851683669434855115953614645067037496414496477213650893476161369540253155553360028011159421437944393738076364180626480475603590583973478588350314419424004134458454954883151223556276577252923462103729485693934780046056641987671979116005952255242480567385594903513116393047955510980443200910398807500243807611901508271515902242364132097192356459819819473149073756863391577166517594875592667844970091852694581367914157925784644695227552566674157281036542342013614503918590443027791878364285392762215106807559293446165973257833182597709709626270222873124682320632765678895295066760754993146927094608968982033279254620958308929187127838774508724193242551690206625794656131596426235108030055861632499533160588053298301578080280514307399171338041380123998139989008450163881965591821797909707537803657710301913815418047956042793803111737707263648358917266329390332436224150707835564537113285412272173228529677389447962035959651201053761121778816272060142340965194999925535962345434843506546517016657410403849392644761732748410350144910986712498035853376058608688994166374839437196657935200970320625966863441451064518612039621446790673171190960194555532082631625249446177466449004265813657620797853414275340271514488188244476956852268817582594142035786832850103989009521063839396079078414504830707774886226721273930011679648811360455490047036206993)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [23041728506157483743357154181639948,43850223355639705583925237191664926672677245677364,5575817920203043729445851422826106310470791018,766315004682497363331448638341293243630758630433353654,748377995444515926950561277129324879728758782203391929,5397411958614798744313565676644919418422947785,5620419410600104975728922859371403033482751959,1725645590686903170713573580975802113933116594754002706114142523748347,153551880423168547148820479]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 604337721117431410938460117290332371947882808595726050315611973763124781374222457485633250476624301165762455828394813641575292843926481356866126115580389269393336682812429762183026331843709821652802942171783860543005707858268248674460591562868173300981793474936594279381592805010254709384498486595843649418965264525392211842431994913990764935378793762550924449537251543991293218649739520082432470101031421942167094744849590000449159236226114269186793729446957939061495420955366574864225440365048275907581736507524450002732247957685546140986270557824793661495467520441747929190714864934107194878354798055949735059444961210277116483101431314036462019038807434228421075531337740249601121434056388897539033438570189941621653712575730009569631610061237321075423676616407630784465350235815603286469754963148130798858971543247640399766778983986949008304822713470910931497244564770815703175762516763937599776086215923492383776031168159881756741775766655388219263472653868182880337411205234343133797076589659794169612289579197519047119263600431950304197381444759984557811954749924097466363014572827954168730284750097120716715066781242130149094534836096935880217917273095994705461660074134716947207161908172040192680562185292699072396183741151236485025697193782647576086429969843910399240833857408982523833015439414334885883378955929976239407900723831582597426962703258919665703176250054172041659082397346755512246554816582371383649068017662213442146982128121803175154530732485805463612858829432444727965735052727960326052167227983006266697081502118867053153834420895118382023013174227883196787618616699716262103419887057399238374095052138277251476010637906242520944701146226582771043420342475500804138873501754504628073455668644162948126810056131541463541559726085707374707493685092919127087983106913803464779082002250744681384857324682422143722291484741014890033476320773215228267360278026966532728812425713924031982994122296822262370530372621685319620801260923862193208607785264549518811878835594981409620638419644802246757075475560725228989711253622671317370293833005535784587612652230313196100248558559352072718064675078497062859459800893219801579688608110802292953352726442976377032479645311637806115167392358280435673206356207696675372109939863866299273990111221178085809577938266721495556699408787548230093274658744928672676029078896887977920175953616958512022484047878025164986979443150375084094643788103876506417935859244288215978658802100587280740244174133835611598354382576589329952360222397420357533366554041552584985549510026502169032968497197845694721995610051517578329152047236928150788144010448361940737646299128310647556895366624043658363061749406896685644491775029767842667368074495985547169328604601794583716197077273201433322915071100770083172954977333527072962280952797346155181157637)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [631620570387944061921854664015933975687202,19797454224023239431900860786339878,2436534405707068896059181264936,3179184777706134166669339160617,115804900401932458229711797509898918449794845192233948793286819490361208598572,295012731402225464567689262,17525943133832163980566098675789872,2198847497065253061516075757617,3882326258276840137620578398368,27156273680172707115170,2139382852078620761445294960925,67234472729187461493813039614666950373991969845667,2480520805755306500448130312292974238852802257133499462723828686909885,44580974212432735145850534246291185533078223876547,696962762476675882247957647502127163011525,696981374021653709053999172216907112542673,84416120135587221175743495349910630870,3376361479959444910438628179258872463058038900520386536045592751542425173215731789068054467983071256404161013,20320426440747470827115232250285856144999284499228587839060654840575816191]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 637733108984912862838888315323740648000306673290979668706324150112130571239621387571202372791960389024849274165245497034564721726338329027504081313456261525174281287647516368171561460203384589010044075065008620671607729047759254036521544941070374784345762288911177225530515294949991526459613767016502218514545350347592961287525114677015029295841469275028563754074438107607748359588298992588480946425573290813890442318825295651652118218103597480667858366681237978226725484524844520696608488700385434789598217437317464633940675611885378854969959168613570599767929911071042395307547425424707877113168687913409489431806630229001954995499312623958022647269968472239160255747273572879441483806788605432138185634827968165918592483145019941885394033764305839304440466847282101522476979695081943172521852926888612583039612216662942360502423757298521189540230675407804861772353243293317085999638206696939200733930920089575899469721914053483507611533519505333032172356716606396013345337509992764895854114625405593260369649376366994019726160898311735558405400862388302529088112512000613790286338217605067207428917850372385054626169186107062978880880862839205638721339921489939175408024545892824665470090534879835021926540612949163610135032914073833755884922704201164380622002995384852090959061205252991647112004041689281624370270757396147031002473755435848866522722757673321807646659335376317970681882486033389188158923107275595008699282062239487302561968749247146841371208369623809092496567568253761215589952803021835557185078929813348670421140179793467655827566385810941128178586342244383275308919484254252777341852859004623957852439741045202963947512860674412556263284309984598194203014415013405569934008180867161977200801217071290790910188895960719926882886766024442496069699475027716040474502129151044292713197330107854340112444995165017315865430016528455923786377608155710494404861649239095043264928324097368465750568323018921532768063405940345130357771867519624001085259885520135363303898125426488610535641756061278384236661635243316785752906927331311564463335436767801557466757646258854578070159209946998679730356933634078312928281100732205016916271141207761206907224762726034565598277828421692869240737964039949912755658089277582234574904818102679993727552000345063356504383410474310005189797641468806775248496051887942884067921069951276567329687647917847684875329350041200209375149865273531822637497419043615435199984806895347754438753644047513459719938157695806570056048379765861695077076039022769747899597959085124706484219806396212349625715876054816593501497579882318901321117107386983796465994881077433646626943925845824473273778892916553248012474584464875965318984741013387185484945854205593269024458323824363493032113337455619865485860332575854992162832477857605911239670498219761496774906324750565606363480045)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2844587126296416535191231849109122179726259578924710883865,230931693194456982004691605,124237987895052975458725127068453349768111413818007,658863764479276211901694957231478885970584,138848231397043692235146670354723999908077264040617,20771604043019327310904456864002822,631627882845643285665895950566334625608619,631620570144555146678034618928566960255920,124232813425186878619579168820706421501327563158450,6301998844002517826995408901017206971300743407434486903741,162180744597126237475716571027415823298,294996496465969952686633924,209004190129473399851433200548280909966241795218508689110844699600,115806004843145475747308134535293292703711260251783860400295123934168849445844,383169562316939866095161153133871752262259402733122517,128620351630573748646313157450943194881916740072406,263310460639616885373758887826983270579776740546277625829004014564,1904770848644209464298740286057649193538801860997284989976716203269730876994941928,15903231575286415233894889966695403,461828406732355221535454188,3923565767502910495108533873815623160560213497946447672301,1862084283279506311371218121712,295005056259504555800032241,880091058966438749613920689124346373319931105331328438167858065339999868707285587761717441535]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 40194134196173787049445988519718775668387193279915459574527194452929174481563859251961337234306926099757217840303233468644671989401567926031957592421179125385605298997826985273486462357786500146580054370373314717497207257923183814591443455454846837799244451288486472661921542923906639031085608284989764311487513590320106738182885730584353535072411700928117140866436575783209548399034558279552297011170844647332557224877245787933948611365040730701029866361927216286773319934412109909277688858657239916568723583749701229339002833295342966390909262920365671255202054099058854401429274940166406522775719316695234316557856349275994513171338490564527016515395838217017694426778518751400876905535928333909075556183206563449830371912028199003530230545415868530173133126378029332616407680026359053748469872208317169695218433843238002914691704713493855335410088898131521116376632261179778128577038013116829952922560791407970121844511130465275005234811610885396240120722258846308549071387614021834651907647006066179839896237692947557156291657150368730832871090750288911499317389426813377117541848867005569498341158899855257185598612706143678537902506886648492282223220949437278347844113561053708472594529125416591918727951970180746418381957508251622356695338202396812147734609729124542744666262373496549511950859673657017082404046685313599774300071374529527656860804580652854789461949829719539654916301543638833010862654256227603263244854652026395590227178502893124557465058106600421649561538716213750906326997202129170727178729763827250898665856228366965715112095231157254727529173761477278270009757183808715497054748989467276308844967441675493948248120111588190234933404561971887933166220067939539620507768258578315013032140330236080181962773210060176604720173282672859456164640142360139856870991094581999941388117474421887143419658742534862027151354119435731968635391876385093751308978257723196386890663325392240153212107527766854441967621001570014332314310618241728158165097703971860439156315630053653834310783650189758659100210844706747694093265953166807252485097093217733319406267881243161972552469958335610469971405634412115877430679066198443242790223890211520114231984438770495934472101121845356317086970089313659457200703104722543633093408324356431164534687785818181608534623262987018688207115378857799455532497602768619056994170438867027719111913803186097261515816800032276322265906388258286445698222806356008355915875579173846686624042768816523393725500397856562863552916805330766111755758040987935779195470177373689791282957501982402252668998747915072663294380720283992119374763635294784363003162665156907959447693973101081958056321201891201491194627557763987595705283042719055528439559744731882640253227560037127116043211289816860593324515921152001035933169054792114231240839793956704491419225623482318102672182807815761415689363848991514294801589317176)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [46050932184440408006210759932928713923973113789148295790352128386137715843,222464194294377922935289023,1822441187802396988364280460568,28381706618656167957974100949180836845706875442489527775428763004430775589,3496082921243615920857425442221,5174246615610673181036280901077937475973412341,195415495635482605372970723403708757560165851090459631402697398037857685861883,122356330607965333227643036246477911173939407409773939304899212195899135440068837424887295]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 374453784235637389071377707001333068624524838247640987949416419708992764579019216927659323475388628444768868763828592792767946595537038458633728241608158136953416742866548579077857126422974478811485946577094412824261996940033978912037723028558931106191738238946333835000819761586437204011819260859607308573848064654250166187900772441603302687411304909685884087209127423373589262903585740219906031781704542976334773431576070664058092080661749068172739659631642254694055866740187487973078838462147773846348235702931292355820347941678761350225565895785014950508681337037453222344944230468110292746307514242246596414150397356961743294008241413472333208074536010685255501176403489925297246563331261657217039781035786598976750672109704897904121870954929281437166014985616830355268729694659757220781300790126048770112121516468589418629714983005168834457286035711412233565085647328755980938859203276239172634621656347689905164051565960366539924831694337941459764382241192766113274858487160126368660297020564157513359364873834829456479395785200413750735090631605203777562414069033295362011826598508001595308141860835699884412265102768748182643993805501319100354632058889711901636125390638435317265023500325498053759113274446772520799360385841363284922984094388494521434092061244489582418233151313428268480977674859590048013615280306695331954270122994359642188184948469168399260747512874944040659019562158363627649532744509230980891436452334945598144165274288303295054351016041826096232925173870759384209965327002177182834109434017190437845671789179495623520307631220860580425326326442285361447115529096748493051160862050609442062410155531328391853833954889407502212993775807034627546918797724817176399757505486371988519648715516487402074769074034441801556299873568113727134879590087378236887854819583183912213006184272165300483296665527743464880830016481733930447818684343994027361689666351128132381992487437707656187690776323410729908886622515277238060749691317327287836197658772285823059135047914894908413686324824743724610104586470805849519823595913208783536012850368891693130673307061099439886259186918762213631453530532414009902181247822385158651256700161461199962425485102782818286093721382971197465848132504349713063210806704088953298956880242210765602974875587024623408329211626023686822188480627247198413451665497762096141058563349178786734316244363104048127899403795484846993545662765294680444672239571276428166500656577146509376091670835914774163049596004083534835929416550450837623308453011211033099716815122201681231620461772960532526909788663540613937687399443622130705493663357829720529598224340109958844635860594588224526405781507234872445223616077723903149479510705306455217244913260599007759333472012720236946665336230845338188341421802882572633837135149740114981696172349499600395888143788)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [2159119771468162565584593778400,631620569819927647041267641365947036071751,461828554846790351815931805,46773405205057111201145583555767837945275234252766,3451286242650447399474423058915826242341905874027568578197244579837922,46773226782777258386970113329810858101494099113961,696973397598874857924070202857415923791856,573433716142423046827197751159106261559700240784643274654360831968444513667557768630488573099621285951487]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 566593557229221806011730044931101727976036198980953348143108315834323645999877682792905000476527474019389601291991056118918708613584067059518249446099052195723671182947524811973461310381097562368352009731194945656656003697795317850256208754637643200967675938117454534941387487265572806798548917352646236962041276853431992710645153379682303092145135280192996421073526438977161857434790770695937012643401806076812865459049323543757174263322588538953550295681139201004336021731650375996714547639284095942892901104289376034705330728941942462881337089120735252580773164273284612249435552648226037053378264866774291173812592217961817163373045361897493939521926203083050332716985475197551873297838543075702358006861345157999990003606158584138463096214762715244563639514170641723135344025579498844981970806294359655921557030778663487832058546375549252796750360496328844638764518881841855773404972011393184336166578549538859769711972469116818562071151345987711526797031766937822043304573342919105662209777483505314272588663412763329578757365482355461806868058141038389455183883289959563220671839809010426076968960681695549416528338615441874384426420876404154022318529788583273033163862272605782474187274958018688507477761654037473011962242900212250173435873996538441588704186713319963031595220828731428044612601588257356703209461059165792574773945696737293392487237187610379146996722269422051291081021739215000879097303775886177367088683788349801803839945181231630005005242505815126834249936663289349297213384815514211801456111970078440829189066454909640721105353222780369955289456031788854142914345054559076038143332404665551353947227532014901460538331459032032434869667810264533020896659464666313005117865199500200865309156677309332143312092962783542107052603300000434194366804329515963947064756395611986925707796770575913425084231975971856689678752188624122303547312262621719697636569586021059125649402783465160933747276871171288909371966161462260586964956242033334933511114941539858166121376170373495631030529655498776514931814085827452145483566894047756343321719956949829064574779263825145985503540412653886636354708083591208487812457518215465234387917383495747254070933091541372753677740127634871703116096370827148309195056016110822586660732047297968132696559875361561928867410091034117299332314624137802521323659286128883409746115596725779617374935932748692818271908451268278254200193241097637530338542472066153704283529118987094395874933340546092250133574731843906822391423593452174181318948884339034569882201685782996576082456801665041170461928011104808984592693382647882142509704250867038702353609986516797013395978925405545934000499515602434737313894797484811791248871527422885054506199853530651888003908044756137438226017685758398691337299215162536957332082114301587120151936456762668)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [77102120339346636601717241376605338101,77102120339346636601717234779535571446,77102120408684577871320149413591644663,80427705624911646960656122706504841720,77103013042681065144762689275701099001,77102120378974016928471022816012663290,77102120339346636601753276770694068733,70708339285718770174488759392520503772499147738372978441320959]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 1541272391425347982443630547940791739203499267975607259412528214859972948743588027666490340652225958167786455876034141028385698000122072803692070972412914761047986260656379839722000338209444145769530074596919159406331207383354993651624748853484408395875023932000562891367300665386349510354059589746073980128866963794439504242589244167841497469411212455991991697885765039457885562445170364358408996246521025131363155320018936696442524286364145249378253698250884650155678877822451071302956493135891548320906626050899428370503224677981270690464156386912482440097018333872063583368699869784405671273501041633028175342851079006010205947616926087804627402075896701201722162177584785254282301120539415478366826452927014343333084915598307427204927491988701824086926379244753899961694274025595272072059844954234892576975302418478053177075034518925637531500734495336430214399881111740792390629929000732349679659833618005453251571735582660015955157142707626888058389918430921409011071994828508346721012540021826350350991390816877017785338921783730118254878067951480311262613134981460257127550487871175122300895935174466365335437265305157101149594893118780562545679912492631335069960500602222455200762159265070973111716348399554370579578078655043261324050913599288905202508210806083093876580186408416823217618938579787420739501804840132275253356945851549472376333377696892140899710091506661609052891305607007146909312001240936314978107711385444852913139546262068826988059371902489104200511918643562742841958559267910981451202933508259702646927710534682610940376012427178487820176340158204717426802330384049696264057833730817182118217067382635981164259308592060158599222900943866394096120147707061179187095163600850764427952583971776646183433452964254452000208883611206754367199798502077476100633380254208590071265992858428128829632373684895212667135996100698451008857290886639095285794535845709977722334399405760833829310198651646247449291566849171460480276571465468505464544232117310358345132437353889787783294489280693513055545655934324719364397802744889310194079041211682909875817657544726231038075892638765045309390025247184652587015997189894852424258234134690551022417759384218869503171990869331914140296196768429597004952478428119024690299369150753572313018401317360615107291260902349885033066575142148157164266075072553323260065271603998562686060459325201198759089811635814669435435110528962179574016367023752082239238933628326793645412336942420021698465767610080469549930236679891715794258139161077503579834548006496295529988276295827601003710696216693354653025443653704361218593774258449855544590408993154175983090577042331972127637354872983196183216904065755228437327985894114385493484664318559587207442703532039243203930435948437998121720832137021307186923689253891428470644456715676860321214729132825424421)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [9411879924236649975795559543995347]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 468 s53 31232 (Replay.Compact.unpack 468 31232 33880874938394273216731988744498055922220126878459946748892330117686022225586157365235750139564633089388487128527483615149609138410504213999878615346325456006837206766667448882466049967275903872661644881158998497366922313087957707006177288593516408006164721442467175031380862516569113550886424862379618901577086797072975830482790854555747661588449735366034593337820354471901092816573402251874960219845773282496749587056891333611394939061282326370663214210302093669471429086863079074498253107665761779230379558793965693655991402546080794118181749322930455624302614855974989049135075563491400521317256187736624894597079188990494177105771904363837941244121436172315185278976541966334100768641029697252386016640002556656788347401453395095852902238355473428351394661418027187115573900072427679671491837131040731191121716432594495726684773733267092985467881641258684234134978440586016929092941296167440460052544931951648378545941108110425513438472390025817471894191698795255382212999750004119794355245078670869043037189195693759532141616866466093412263164408962172501185115164822555234238259091302980166159775581852050807497209603470493588770068707722308916169982127021467550155038815353507072669944927281601756146043089920995977670226200423100427641209971053372662336903069657099829220078506046174323780624293437766296733613262274667061549509904419915838447601632040963062250051251950348704949210345669567276421508360349989104281756755057454439810187941404589789696698312744095079032174848214488271437593276507945826607092002054846883316871586252244930047934004808184763301851934585619712892025604193795453476411862445913690747663941807725615593136437686130915444832943794944474056963610008289779724203133346384919388497900262557384913880978116082693823733101334079392500307996143595733014709981649993739319343843093442261587602288598742850175447661184305976881683859065129597531719268332829055283215445471830921574978617219107175413927673371792914168220787653685172876207082721555207229305493327918073264979901976320428956328782818460844176845950689075360168070570083314550246603600603701585007568180540015884071383642061160596604545205853335003533034222394690675983402799226074017735138206299190786754644537166583762728294486045629329104186804458897064640193447793546731253386372731699517470812104664810406990218983978886320156427390062416527601345940010508626146500108544404405298242803636658261814900503071431832284728218823328524493104627138001761602941637698557833779020975146167473514175328730563541035610787302422306165599343997820507023099339118440343517)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 83076749775242868428342733338836992 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31699
  rw [show get s54 31699 = 83076749775242868428342733338836992 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have bit3 : assign z 9 = true := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 10 = false := by
    have eq : assign z 10 = true ↔ Seen z 9 0 := cell (x:=9) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 42 = true := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 58 = false := by
    have eq : assign z 58 = true ↔ Seen z 57 0 := cell (x:=57) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (83076749775242868428342733338836992 : Nat).testBit i → i=19 ∨ i=20 ∨ i=31 ∨ i=40 ∨ i=46 ∨ i=57 ∨ i=85 ∨ i=116 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (83076749775242868428342733338836992 : Nat) < 2^k := lt_of_lt_of_le (show (83076749775242868428342733338836992 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (83076749775242868428342733338836992 : Nat).testBit i.val → i.val=19 ∨ i.val=20 ∨ i.val=31 ∨ i.val=40 ∨ i.val=46 ∨ i.val=57 ∨ i.val=85 ∨ i.val=116 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
