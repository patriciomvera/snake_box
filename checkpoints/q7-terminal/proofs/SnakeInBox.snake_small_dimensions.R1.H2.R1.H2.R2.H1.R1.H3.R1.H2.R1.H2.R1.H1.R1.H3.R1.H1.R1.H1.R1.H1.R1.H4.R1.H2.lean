import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,393666775060500,464035519238165,46981746710,62014132247,49129426968,62014328857,62014591002,278079800105610851337310235,125355332636700,90169885888541,230912744001566,230908447985695,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,525613538971699,420063108370484,406868430917685,420062571368502,402469310664759,420062570451000,28725579833,3268289863133344099724308058170,55572860987,58794086460,63089053757,58794151998,63089119295,63089512512,282920816622902522117689409,204530908565570,204529834561603,239718501879876,239714204815429,459650896138310,486040249208903,521224621297736,459650894303305,486039175204938,521223547293771,450852653797452,521227842523213,486039173369934,521223545458767,459651433074768,490438295785553,525622667874386,459651431239763,490437758652500,525622130741333,455251237245014,525626425970775,490437756817496,490441517404249,486042933760090,552014168559707,486042931925084,490440980271197,490440978436190,230925093015647,226525972762720,512434434576481,525629111111778,543221297156195,512434433658980,525628573192293,239722258862182,235322064867431,525630184984680,521231601340521,521231599505514,525629647851627,525629646016620,31947657325,33021399150,31409672303,31408623728,33021464689,31947067506,31946543219,31945494644,33020809333,33020285046,33019236471,26577834104,26576785529,22281818234,3664450022650534889795930886267,66311590012,67385331837,65774129278,65773604991,65772556416,67385397377,66311000194,66310475907,66309427332,67384742021,67384217734,67383169159,60941766792,60940718217,56645750922,302267762492004626020765835,274910391472268,266113224183949,266113223659662,266113222611087,274909317206160,274909316681873,274909315633298,257312835670163,257312834621588,257308539654293,556419732115606,547622564827287,547622564303000,547622563254425,556418657849498,556418657325211,556418656276636,538822176313501,538822175264926,538817880297631,279308438048928,266113760596129,279307900129442,560817778692259,547623101763748,547623101239461,547623100190886,560817241297063,560817240772776,560817239724201,543220759761066,279309511921835,274910928015532,274910927491245,274910926442670,279308972953775,560818852565168,556420268658865,556420268134578,556420267086003,560818315169972,560818314645685,3723878398533908750322635641015,295011697808224143180173504,398064284766406,398065358508236,19797929666750622442888318721102032,468440545136854,30506893365331175986269552153202906,2416735833167861125340178551004,454574999821002989960433886,468433028944100,130083280804198016664320581103066182614669075943668,3763492480381300689685440237813,16950504684325989337030410764894259761806741752,36011917996005155180796,28883389355891336869634975299932413,345287726633219,111413072132,102286266629,3773396000105323967916475683078,36750057930947762262282,113023029515,102285611276,468434102685970,111950074131,102285480212,109798592789,295011403236843491831714070,3773395998924552176819246731544,696981374102783361978077160749058582122777,101212262683,3733781917667420008022474756380,696978715322273238487904338121409338806558,236619865813851644096680911161841193250,32470161148251430588708,17282603826867026243898903331508530,295005647095979992025796915,3525793483219698919142050631988,1938453072505124126963317885607733932200245,250568889313218673551303019961871634745,297431763849446150641553722,3723878398533872666546276143419,3723878398533872686337485443388,2416739461273719718727813075261,33207976841616005435724,16771336546733791791863159814881778714424381781,137390788881926944998404127661442994149247440425321,2828570663971066218,646599390007927746828810745013173209815909835342516622,112486027663,101211738512,3733781915305948501027127824785,28558900489821458297997672261128595,3763492480381300689685441286548,2069153403848387370242970064074012760347029,110875087254,94768959895,696976719776339251570046730901849629299098,2047282957916512282808120486437171660100012,27747505066844585657975377033466285,3763492480381300689674971222446,1548324410458263834660364421605965882166187424814213982146031688648092553716232891581202207170,3763566225299181187015313822148,43392550541491856582025534767771480944249991125391955853971932,1800993994493190789367107727115295168239785888303176783693021942124911417256546814,5296942202942936877052761026458618494710729201658188796415]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 291207714214521930011768275048833664920083906891583873135200737849589858295108356535569762883041091676091668848466573624972641381413644095976816589576969319488498756965908539072648471672374621446363487073949431830109221596051789610682361682035822979815841254152707698363521123257459879809530940119762903234349347724968392119966470912499200215075167985830190213027705542703650770214478877290468379395587710992385428123427735253379461446790812970480884146351990045507260498401648582276121177207030365369435070801259218089617745688678539787151665709264081826435467605982162004540323422843612536142822830650528590829053769475112703703037028305243700377957201151085529614441732488387978888107660390064406908354889599085013267159515782876378707499039674206823420064335192399887312098978234545853568302299700654660538250167388759892617695195014963616560500234917737137577447903585792131257154149514377043166293664317823836806932326555465263047510217271651626061727404904533184693443741847394794710551104747327996274914399421528764915191818610690422741626235640910719495864190082078513320771880134533120938856618882255880820921030441533809133239990810694288554445910302115399185050225370093892422350340157672132787946760018021008194217047536867647080239618109627585011100625428455439642374211306926719107565522465514285659112294753781054798588192049587536929570329096218280174659685314339140572739355703133323240198908670402378311369405474090082130018945269131985385019905233109470613641368801357493539849673514080081074358374669798384246291273613076938348539717816385661905512892607227577658944576386405696994986687396255210071551564738293384868831089590430326018858315811273044157309250156158867477255545066194447517166113618694340760442973004690876342220424179557989200096581452248123558463074217140243563142074954813922199714286683945196455255121514796794322866201563023657184833201683186715970803932809837910309337914844437583924979831482454931484453497428301445286895384023854927690449956761219930333916807807890684663090098663455379613965033606130433258945825005354335986726107435493035835019357057035108239050160591914914754363544678741085969231953693929663344381391252597291112770942767828738634435855357396522922345481618437689685979194751369365679180355872453354927906671074843560856640055784766084107640153087377754859780712836671234970832085845187928458335466901647333847193146744832191982839635015081936158613972557465786829944488298212922402934422561668525619391927733807631199017786921941431508790326594753075899520205582382773985771340806765291218801773965022188848205828293918032204737371947648135008158746888767104510872480075242574655529312263420572732481230741745346880149171861364585720758067932081248065482082011295719885372006514300627457169428560931951406086542472070477822900891576933428468657168042556287601160507276804010373011943903877052743037743476697397005449290463511933644088695736524214858531933950495105272893321194567975011995608351477800465882396861859430192449818314785688614597184935817093133921552292539710983235957630708190018810488488266359489392510401103986302546194115516828641166222725957844688803295569086712910779294914404083300890312301533999610197371839460698197769296893417845682674970025386431243039522467513729599861200477581888580229897718488784650861153952660558239733704447563897870021050889542366747647783766351323900287877000417645341879653842131845869241847728578540981985878843436254206344045720801323454796789106921685565565490964070722755964233465928303556638396045235457873611007385957379939026283722684625952296412204508087776060208462677816836540765611391048497409236830669249847459687202467137204690367682153489200138377266341085186)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [9501211932943145582610661280811159925065486929,32470107067667943395923,30506011840789485334709264214954581,30506972598331164416485742591906394,3909597323735077467,249912470448704741061580556596462391906,3050483746679072898637832458851,111412286060,3773395996563080669823899800173,696982703574168056091517517974264265314928,3405119383647818356,3763492480381300689683561157237,4485992096752210592,162183665868291610893845926274540933804,10705577402895226992347561985749063910454366894,2228558062140731386156382589674,309521907741522755330183937,3763492480381354750475570647810,85080571636514735578580199012127511357,2466237714718169757560147809086,257530126738967899341624162,77833883553200455477940185570100529727832230695854,2468265072335000496,9501184684432953355726401712497329329333572575,28558900489821458225924685060412384,301055737060873274921718754,114097165283,2828570663970149348,305895130336702263264809962,2416686261009979831326678324205,416356246420062151798778421102935700867257541417966425045801407482,2416686261009979831332317598715,295012731510465797989471228,295011255230437562432754685,2179001770368223919152820294655]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 166407679905739184522972271776492436719641284332136637592958634293922807800866892260790930085104356340463285177220301754453801842451435009449338212084992373445866567472731523859886968564770752275070481443866494909496100099075132447130747637256629716380479661844760749236618375824687594116645168569719555864393248919946180271739908697270433653502817144200882534284120122501754640294155667728103154369139469008099805872770202591123143811877682285807237314066220131540923135243079278586879693922283669154093441880593695329212980453096898040423528393980423012119286838686237230441612271189887602115670434750149743114737454515713461362374474244315200081346297997333422575642028244408263815729970318334893933774351313001966897619923507263409523165793305167704319798908105425938298857220390078293683159239484551866227426866223053302796469591982795949513405913467025766122353774398664632631933270566789925368611742368508886561560596550546502710174399858850208077114942125703185869523779070169846470823119713470612766427568549649815544056399375331271083052248371850362635406618121721338061238731634601110956673981240584195074025807347612665440884400763653000132692535931002148740527974165470604356084795065605847100121159286417514121313664278400769252722746831381138771215049175764976761035470196895435904749129097093291433186330375277469198476176037946170593383806386137550832300363387849296827878350969734465448928601668486772154062412815093906509591335901344684322263552589234510803826615872034714412407183953130560151679121504357225753317997343182262741639926808323559305662587667679161052961426590753340477678718969173074452002082488793185756377727396300995984172855125340635805083316789604865833197821771238833801925168609900543722906825016164603621540748336708377757413601296178391181089962703317172437036674937425693111244002946693123235462611268437842777232849546274941783729440834055897475295841309901210572326193078751439574167537263294029604391631185201695944318976515875926091033058678316185818236441451353685955027049076277150902413136571946242110035840663410175586832484274612365178961275552570092877843005679198764474141535389604450860834970744732287469884879714231956635282642764232619774347179440326374489119321547574721632034431065842002911457129115835031939183575570044802549751651821770775065312036957308744825395472849374489480957680589830039444687371807430179249441712183916297058617833811122281654190771733541891415813035092932221594674474422784557933902989194954135690303883765544544767609015500509183633972608298366723037446073059775125508677749249350196951369414506495932700464933365162465227183891949304433066871024033729104182952230083589735725037486571759186104881117824226005206830089248700303441051693489360076593975729455617400382010941449979068774416048040024927579678483960885901886423572072299108494381927857007307650292182936470931678343738169498616)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [141578684515252012563519324544325096548,3603145811899356261,295005647204097169408267366,305893801522573226440397935,33207976830610420044914,30506893365324092436534248543589497,567352831906941,39195907201,24795162540335207421058,29517817253581004346499,29517817271173190390916,29517817271175069602949,324003336069786156507731078,30107896891158669956231,30108185121534821667976,30108185147923100734601,3134852824983639179,3711348765417247885,26861305980577678693518,31583672463447323907215,31584104822205959607440,31584104822205691008145,32173968282603196322962,32174472690159777059987,32174472690159508329620,26566410312165588341909,33649960036470056162454,33650104151658132018327,4143711926126646425,43978947499132458472603,3351060798986622109,4215751927441757343,4215778316257694881,129756600833186,402469848454307,411265941476516,398071264023717,27452034198080779261094,391704363136410020340700327,391706724319651455163307176,33650680691584670012585,31289353326164871091370,33650536567599693698219,33650680691583862576300,48110946184425621394606,3855534333513405616,4143764709665117362,4143782301851161780,4143782303461774518,48701314078768254817464,4215848693592888506,191337842971835,200134472864956,472847183615165,481643276637374,468448598135999,481643813508288,472846644647105,481642737669314,32174977212080062010563,235322603574468,52243088967314674128070,508035851195591,516831944217800,516832481088713,4215875087778288843,2047375332365407694500056957029581749097680,249914660988658786462498758542601786586,4486062474086585563,49017520290318494168457322011097858258269903538476978482779539,19960307800332928413392562725623192,49017520299304172279199401833862357777089338793527410919544295,93547479530522019664624067250888598668719336363499,38223563444901229499886,3763488852275532137509664200175,2069153403604909313644324564816465576990192,50021930127766323582840564371040575269749028090340926252979704,128627398491811972173559147576616383868773358835194,295012731618618168333964795,2416739460830457272853517997565,222465965398034580272551422,2535609513438380711120368276991]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 413464113887414392040314764873642409860626063652671213856649076974567869183585708475784481770801290782919605937780605295191173292697863282104550722625680854678422077447831687699968437478189625559353898679177447681535688332863023895776240722192646455667426253873727884081005257887632304604971026954648869087710205516395941614857071123490681813307579430844654211784557759874149236497599114789685251565276811426560540520371276116152729724309132920657438040144081392007967343906663219472860026387411794129268546209958626765445820687930083552851996484090181473618254635649493139306818264390862860338518586289407251803735114790842368019020576558491350938579453753260361913691673668631217988010297730576531323240936467903375699473143740642143005260497889038027555251662931363695354083901666736597159283643287370003505050560317309709485544952893594065287757236237839943309914374844644381478728903801395655501708931994484774471862030465546206103243668526324421393333593897533065956483068741095740438879271633300763102532849671115701394609483656746874818439215577072098176591168000747945306135364104054149447895808789728542381447160270788984833687528188506069192541610384217102762870800164846642575175337542098100326816849791398449270000722864761529068305184868010182572765682424472485543620899336912712616505599525354918550325163070940587495516133277612908662436097218648328903080350210130242480909870577037479469762392150089104809752519553823186161973100161438747313603901353440154828790791737227992916261684697405119125026560697965749799685231760092561089665069942781682500754921561496001849273654268622371652924793081832503982608162022654447190846078387469544984069751430230681723914104184424918066946664139084894788266741393430408011702732659819239948442303356978797919449339829681405977832417904502182726871135883101929553616562628719374777754153144522698810123967520779277931523188866179131752505782256763312713316411362819440030999689558952162725858503250636950942923860566476510208145902737150391673659298793283590754363815824446894387515205170329795567073220881487544732935549504328638435596909749415862461371186806564213771195691982652356120003463587959286580440736394012117857605595238893097131721867247917745538497699637370396273545025703484274059460696969379475332899700425492287980302375602831394514282987881778562870370915521441081405077461644629393602001273676974962518590484260499962034732840966288547095060007434722627489867452601337022571090658963110983287841461796564133383297725238055484297288124060083875632344372456525901861200035173395614850464563759324178726322246490158745797791258223881130091749349666991063600217112325784914730971065071096456239337551543256227086980910931280991264815913138292793098473331548021400822158154285781439187350602346452287992547405777821469246863350014459091136536055531170984619819669576533891674428887588810466344189864518306669038494612454477112797224210305629336588257205425657359622067589387734704415069600470984725180871554601849076237537837857845932541747142058919254566452914640116218674123553117009927515876564550424062)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5983500205251256596994246921889266245459908851499254224531,2416732202847744546635873949333,899405343495842,727881529562787,101211412167,609134273763040,101557443197612856434628321,19798018802064361204413032713819889,2149321438326321377866848048885,89161413364885015682697623372111779242048186455845,37635699906033354151719,92082575145,15178938795116101638304543493901367196768079086903996485856473066639685881633709004599,3289464025236919622015302724521764933778011562732038971840373949863881,20203696715578226576073574854596555,20203696715578226576055978371225550,138856394134090651218749632961140965422449468807123,2416692306082340262381890443220,2466271571725911845520245135317,220755286289383249924197282762265014646929694334981764301464180475348879644671]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9328218718088790246895285616060102981093548304407541160884085087818462382830376795634138295692752846553361829650639406606972900672564947835140997181887034668698938742088846482280182416521767752132948580267915217689331528759777696671140176485235438382833123817150452660165586197805713497062050062434642722900188824593086716468288996092851908471039871321492020352152058058463988502705149893953749950315530659905361414152760977376175412822193574453372939509480098595879108663637949286752037018112998991432630305237038727279255163992661904015020979581328834354725417045095973819834823752663892451611455609022663336658299275707533056785380204594478914139538161546630568051050805971143413426006528442786029396860645224845179559902043857130944050954789095636652118883303000000030285969398604566082506698713080215126440737982903065973488437984717315198247467037717932736573153716798610724309059716754312812300876632807805470258360124267943499369646821436529575779019887830149520621337090040885833213922449194707547820693053908431705028684273079309144856879660713857112307794674323383520296888202405924682115455195285543132643528828108561570756966146532352909922330919163873834743680307573513599104003899508566676348871751785687291013216165509521218228819325014733467775680634880446080652021862917607737066146877477854317896913776308943806391612927773124527308745255683698639269537669727462477590575930888682963908036879556639067455558508014987887637119989198809786419086358725545459491111659539749730624571992830055936904132154393018304535301676510088881453664016444009209426010756949634178343047981834943867205870367889426397161718475733253398889471766772857969784975835022798795580937535616849584606264062291212706549549156381204109730023311278420439539310794009772372799490759352338162468585764589493815360160721651409667040587785144060037696657877630571276472008956684218476341942297520509341028587375808406947127354896913626728379990765834839756965494439578512551173628751692681578339445172543224614446215074386129120497199015512404196009449604396959334341268984711338288605754402737201684433803454948732970285416925340443882455764159191170539075045661558175214705097075846839031212570289954675443474151714324245743827211658736404361706081007162518931872700072864203091522941092884194481388076041631161732616712870865629623643918633471140524390277418426133624415354081743479250069371520164736280307448762284784451229446550420707395868148529261615104896542168411167150650633680637511116423782077005807935700161215727044550309856570172838677629298724663004183277383178779539207014247323960758290319808888304732281002784384828510930520796732334965899796430121515265803005148315497568282864387252073823321667958452000363805835651926490801106733168840073491103042317638913329059632656102586872323683626699090735814650)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1393966071681323238699775541481266995042373,2466271564641497293737410828359,20771713129250330392972684065052747,4139811735620833014505708591180,3050424501049752422387882793040,2466271564641623431916009691217,2466271564641497324523736406098,3437802979713632036532665046259248772885489789307339561356909513676892,301058098604371898172446813,2535609513438380746304740890718,301058541002038669656856729,1938453072505124126963317885607733932497055,3763492480381030438512956446885,459410703171527897864083623,3763492480381300654490598873256,1125515574950397651098009421534073988658370132133550368,10385851615283155049269660640614693,401545901518178664796789801687400520352828613355316483273112295824,2416744296976998177242364418449,2416750341606096250388237949330,30506893365320402961618717065877911,36011990053599193242010,547623098325403,218002235469401622465695805461166823836,4060598090105047969224826231197,2466271571725911779543372437922,409779652293270622990398971855617642333541694596353118548526078438,2416750342048872151352795634152,89161234958923426788388156291775096699544309340657,3981650504696470002,275160580959274943604685319674409392628,16994496445219478692866010967479810858715716094,3763492480381300654490599135743]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 491593800893141821577986769872241047123373781520015919382194421389163724668058724407924175442143748933387588446937288066485282073376786554344115130368858164629833046995120946033792904963481688905065814752071981975142219186854564622338020761479962955588305545584180971135170032272817225098213695795959555392888931812022366736281131472883070658167882326765714805131662195608561715529114139182072917271561341223471382158285951024649123575061085152264056588225860900542156327698369192588882340573607265857279522832474377075005056931469481651172843245252999015298594537402258743085703727535805709896332483128025772569449710523650191752677888709122708341092269551124057879201340454929371597905946663933998323684958437711242860959864175734667198087121510961290381442531096214354966695898687979408853540927972965254768826214275544670161882435583115970854648002110343201431117784899688349791375944646323526136797296201126988028450754633875623999295094051319359328680430889724507255391192649079120996423708458053925854710417492075410174496429263805898842601800513997074574015568357139050795593181098369998324295627547854278521009882390588222266095862749740690772540628838446193308718514188202161117265826266985947158525226069998292674315581502126473966790831822204992452304675787897145334323002407936824216213964967725165333717481907925097900456344440973980289433573453627582781031891522706859289553546753208431944023636926975898373864458796768898593788445186665771896089763145328422071683732568054688855026506294265297235863951757437664477114733148900749416687285809211776044031918959666001012265481193433517241404337006553766128036077939864920998518397169515854572151905060144808583728651008974200554661427414237999654025491643315359673827079065437764735758043488811608085594582925071445257496882108303686643902055436077128542792146615702561496398712459731621852804484525279901530089914851828991911784448906007971361310930126162780988925142627789325600216371439757254868235016556411207896090777073192842512915949980705120572520181017621768980028815716123208068558466825757351652487303465566829065090751751013090731064323758632957002767235958057129399822491050133274198971579055940709923694033343461652030710670792134293684389386482163750765581443054682463423789806076706189672664255838260802780441275696208518884635284693091285978058343452936336441579955487590656405211478526090353521876198284220394112947916328276118900627851475659894530172083951925644026296471982835638524704442259188178339550738242015682842878077858637294089700323626473730986343439965967538440135914462625583101989829873489821033684266802155835073986744016208263761492310883773367499027412906029158655962917656941284128849719462008379470321624372159567059958171274965265644470864570109176877433022394208957435254344084050715513607513268439265814152190993701943525505433424738318234728223428255046448295481221506677501738820)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [251482546378110312668207643,1916587273921850910387040532856100833172000,272039746142385536235870755,113023687204,468448596138533,2416716486811801317281138252328,2416686261453242209024809802300,70524635696044376831612986040410411586435039402605,36750256177291491482222,194660228248394848762763911,3405101791461776015,4467905097188940479,17282326481147610524495171723205315,1388496958548881500465190639003944322734791,20771653702083816029053481523878600,49016833681418294042576880088794008832131808615259815584865115,9501184684431898710045929967033930235560762228,2069121502376488532262019579972065099389825,1181601951116881242091386101238852461435785,162848036724874963654993481326965201831,101553901350693110162791336,13737890662200313272906749523541115590641064873,3723878398533872666537954483114,2047343430893508856516154993875841633622955,10928677417665536993303906022194065766782999514,1251216771364976938559957401256645839312765424447036390,9318210502175029241387722487370507089228755383244041624558,4248716608564269051576838265840,257530126901150262483524596,3405101791461776373,24849252799696694111690277828618157158175554461021226548653803081195330559]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 81936880204043604806564323097754543874010411858595247283196779035415143765039720449680182147176724271716224724840520032491171973535476447785425840717436209732676039508532629059200432111688848474968059750564117539547856583034712273616391287550196733164277327657629995118915283626496537322851384098100908597387287146775641277945509559952423588901571610922551247035521018790106887685794191981323724681685617732230611705385416101650462788881500883135855954904581990289822359629911666630263560480905175194055680899541936934662535372378031414504660156429209575162342814136325669476974944458820935852755501223859964771040183473172090987092062580366662516848108680813541114723673530208991442950370633506410304981092961491406154534525226825894127974947722376608487387283397191887272892398435779316606693891466087738711816582170379848399042940148922324489099272555037349626732974785557686148991020292105121834613273433297275030892966217217234359726776322846348714965745282855131445807572260959391310147069014538915976476501832230932143119110717600048649790238820383570433507417328404702972899097082762359155166928332925568834703568021689377667314655637908228353427932148664234330350435660568124398492970688317053814948937289966338256039281250417535086366860487154414511082721573072842607205888203648157704183041498511680357549300442528036029267596592584461297025021709638552655793497559631455611453552529403449932255613836737070248966253641117175530312948706776696726687309216722718446094616951748816957519987454081026565497506828118888920524727313322707133288885021030053162643676119792222597148537243534899317516121259120894148741865796946788566828004840575593757540078238686688796683718278191472201439307718008922910900014980543668933111246136325824266984422719297896803484924254737104413331207984069869418884672721593607158521054601348472552284881981219532980301604812549451098528396571998901115868361522788858537643940486145481992759586794313411676885652894762420277726331092362143825947806494872181761926676208095223100339085061355919133233219288830820481099612715413715261574895628514526433296749035645188340532586662157722005096367693586367993946500472228512509319182005678346062954372846850700089872873634892754653897522781393217107128500390674413080798275363444411709608408875652576675346366603344978395809818114543967672364516834971030291731424390228896186476884204994404962310370307343134085430867572190191993622313497993600055419484693036954503556226052715154331780836833175166854280758871058930559000589914969788416057093861979774251806370003221666217851635180961715270570358266439132043757825421780118754552275668620940441971724761664359374118688941465166760687469313983728435142927930359504707295905195958846259593709262213136920239606774914410970593219215700359025951370892426619375925903743596709104266142814226352636357887776425078541816091907723132)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4630230433353636945,5223331519090638547036272388549455204617304884634108173536,297428516934245611226209505,295010370129103360006692083,3733781915305984529824146791668,362053791946310293114183997387473589321182027590277294256596065530,309521907705489559727774972,110874172675,20690533973234595540424794495196420,2337513710559841927693408279827,114634300695,165508440075380148787892417523900488997,309522350427347328759078230,115168025943,101209382232,309517775202462680950512985,2535609512109710710468713061730,37783526058004213341540,114095856997,3733752899757895970849162534247,85080409446555293239122726224929234280,85080409416844732296273599627350252905,112486948209,3733781919438559667069225147763,75531384962498129181355072063979795619582669048610158486363518,115169598847,48414231845978599564413793245099702495918187134718221767286225,169494257635361510844028435956245077458,218039090076299873274682913857936894429560420014181364162433411141773111205354,170161711675713076072135289223885757937,2069153403604909313643881680776333404282354,33588908374265346747397268000873973,3050507925195465184623451053558,152738340438469467284614626496440655161901146316285,24989077512598686292362220326854143]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 108940001510433755046829422573282801559615469822493629000909367710998218274143034280016990195059812240271552577356844835793200500569473272207578911877906339771889837369442450181382503885536635058950065298135268291312098709087759181741135167377082896751528424687287248939034577360807229978174832592680860794798279153502927169714211475993153964904112788254507668662898980541782203151662540626157987512293459794606025007576072119535745763606875396823675129655845957175672524935685947602136838413960385190665629336753912572400395793688878287957464267117696663291123833416004000670164917556399328541949001070681196846171866660186345823369964775866505383513220182310482598417850273767509316956231894421172259407049569235918584770627805399817929082191068948299521098432014928885615671930407335907144085655271009057259832520300410514951653512927440023591495278935892950673074212185244422081224408680267512076396431470684566520543907218067113165639810447536478087316122057651055137133598381482619482912371844273946700151889226726166980471827803223741668135718278675343230620809933455604343692853417436661134135525847375804633269823671319170228364534922430170733146172303149794856348696339079726131680303714695688664790692091341291734733621820050034300025456446073190633070198098417931779020700084042454546777604379648974614332726658978222337712905321580620445288308355783647939909991058520126064791603100367616976396850962137173474308470738614463649048461437444786348664485077727207813977886034383830253497790674854954452446608698964932789849210546087387853079571796427486010498502700299356049346682193353644917105543437561197182620630419133087778700999567036857497710087426308682291601159553691593810203010558172248833790030920332415133935692934018919326082955802555244487964955879025155908805069249316877272696580129273397062058709869575974539446452485200436902479777314504755484646154475859149755328248509651495536196490806051643767690949955261096113875950541353265026045351252974529419187837605744714229682939019258894505441574500005167286549069311199132518757759582218723989429953498851528131439005270998284964309817202136554789356742824555037278715628608343032808907943467233618577202414274074044000491234161078448652222057863396594981098228445330321166730338623970792204269060508015897545186812682528316154373648094233018705875946393342373181857009647759021065827396212520292455100788671133025347125234927907207838726573753344681695864042475837868073105893154578005429588388723618480718493740371811838398705664609378489925932083564175968244200126011811486632293018524048337412529558099161015267066995534203282804609254782354106669749894358121350508035183875099542637047102432758419744421676583350205907663141726515701081854180988194277569225845598437514547877051858501672461110215228265486020138598013105869943534984849568894443832618380210013060947279295127140853696529675341112246027409)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [15255386704402389134323853353212505493435358723,3773381491076774974126438883001,3451289530244303698507900294531626018230396530615555334432076844900052,26612432974071876165585884099518171,362049773841054914220152006186645588849791386441443601366910115556,101211872997,3535711512562530955135843835622,2416692303573204730794384957160,20771693319789193640304440762834826,2535592584787088904005767176075,261155133526665655663468428,95841591182,2535592583753909079911220322191,237277583079404843588110059891242180501,113021460374,102284042135,696981373615926288814909220071280999538589,2047375331797450693488095628601432407678879,2416724951801295813707712208802,111949291427,5909940405039562068296812036203929568988112352319778201508,696978713942792046971073328147257774088101,275167477691614204853775309866681638829,492802085405139071868447496807391639384303352290388643018354551321304977168524569686047573962185595035604,33071388128369862808331829650143225814298607737540363832367858536922995796160274238181439620119850028301333700607]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6512043590025717144332483426368712320821146968648833444754510980291171514675138284504312224762819448725386955846680146410408475863741121989054684401077011308360594241469849705055682363292444024504215644798419919158166776848956698322594628547528159285083689957961747371506924087384294553449447370116042498810963168934703092241585310661902480509387400063332639993914836040997846752648608340215321591250798260020555279184518723145222172643987874645958196761787720107820376421220374848285303709083573998947645091882392440238605759170931972074054689854204350290029694784380537059496026121725428572343341716103030687235140698596098638695865378742578637231171294932994745608604894698261383175540984428677167147161117137880605709031279537720107774174600869236470943135621103410218349028834663135277499905029177657800444829420606830297014618457352305308418534352323932663491591441116736280773037509070936323264516649863176727002424069884777348731471274537118844587966669095404463600313152909196994707648283391159214178188592347103300818334885360378584343613302995962544374566508868898687087014048246545148865804362801371244343682459269452566948710927725647437453399996838908750426412563865377470174099526196825908230712403938177973093567771997811295491227956206268518068281692613997058619856932513455495035232500702740391104279348897397337023570121028600038485083432702076763083714866996583988612054368774199206548945645738167439559126938707596923527099475841549460532143622466020959622356658541541607272790411436254960847646580179379964274422308307168154278860170221403270288740257832470717737076100135293110277936069095679589012794993379719538199007599832182482010745462419169972739447539111750312189013322930419510390622745982619681460877345708408327500463119788458265542959197311250533037090601354558088043234566383380551387611519964679528267078944165192845145154610834357190683850900777610231817878060379968869300105647089034780142493131086575378335124576141590155771866059416130538358435568148720364057999708324332143577098538488796720013748838060078086138255314106519049627503612136911212117226551030071320383104880928688700536961910548852144244430332735406053760873346413328016106280733539230269304934324644626458050577830931309466585801244312598727876750132088586587752084206719730853428653637987884013308649838122231670511477765453066910953054863474254980062368785329183595596741164801215340830443125809014266648926347146163273683697073166849673335347461637765881435105441412891842166086482225836924307548718800701599944507058008262683708498733709710748407462124063366458591489684129772683661567266317979069883781476982320593976491758995348358757675052405867220497501627565381771655033350259034267583676319751433558036032040067235023195266533001904955285261790832216112529360296517)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [70525884537775496818356689277560648221315819020492,167502200840368185860295686196086317306,3387123645014479282234062577918,3486301506421700763510507577603,637599460694630467025899512337356954254297179808211276,2466273990020326953752115192153,376348697508384650622434592997262533269955237834939319481309817784071331389819,20771653708129330552812377542402428,3083048529657241539399042031348349327855474541453033238277889802824859779894223307,308312096280054001072415182,1911588588438081488895001272784,33650194232446772453841,220753850550859029701467563077493468631616730988530266622813189895686944072150,376348697467918402549380086048607781178121279132163495993594017495571432088063]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1379729538484273010835370284835667207646707722090651771137562016872890656003246481308806319755856106994099935174144867794059537154716305964773852533151663852775024164227128495469478239645382955544217721920051758253047619599457081993555842872533476069197229345497440729281548393276542987066915198844349077172094015415044703755448905390013210643604987897741395372168738597631854702542217105746425825202307703933269875069069733289746798851065233308915454792725092030530745731940970378606120126235774143371229246892992084675068628247080925195417548605498345077472517895817118103189334654473005340465071491258832886021320882544782635692367393472850006223953763386389218387997539705259070943204375061341557573130756602368143499353621107645603922098791086095155075586379836825798302908727407522678057657770743792409587258427663449210909045656015928217728401423823515765946433286592439771899547043160337373900434298669666284162182740246447816733919514325278545190462682405031736545713949387255786053484595577206353417658692422057528975492967742143071878861826735784418419826196492007612847524911018306436407398313102885961347665493990688842844520218652201665062416090915109872714395254824601640695783589373088678318766355849024463545157480272655553619796019871600903212931774080788103985592329050385443462604136567721720008960462426631981980843977490678470192957481416788043702369657333126286679173839466668777129188133543664839217186029227282152958224636584058734416151712781928988404553901161419291948355940992936611034484557834565925180195677387537527050154702641674866760492261949526097511811308659831292890358022358662407017391969660301402883560616033648044465146445323624430300021207937050354268936614397785967738408767891995444326082660295388352581566645295783014365602050766427283446636024377261973748264759322816432337636844970277181807093474703426203465183495291427964286293061677890087735383644670208824106927327931876902226783558803729824774233311753393194399591770986695267457427207788984619277589218110140468907659457211611003121240576377811196526426461350112771110877398029131471621650395199869224883548561105168485898228572541226453015126653628931751328221681470160402657308882650942719344818180927725863245663198534317883835266747804139715334687973822601760466354836176378296673415705654700893576575332456413097409381283971990781653888079226534546748723258985717215269182421859829580149189798105102220928020005776759774393122380636339905262684750370105477967789131064493097595334275709320385384161962820485840530703241217731517682232628008448931065109229674146028686105277090386430419944781542854728898657325294760318800634760799885392204555581058370931448020746299796250302023577509780222059211115938371380803425742169484060314450042751130581323837168941871090559802530728534959444606861348)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2139403405146746744934171714075,376352120841972533445351104253024680273930334336961437567378127673182008779402,301051014243997462827770507,27585552831790244359244673040818834,36750112053307322606228,295011697808224134318662293,308312834257920928134242967,30506001942105612290022095569298072,3763488853161065929439659827867,301051014243997454774674076,231611678348548056914145419072022524978259010789576246563603306693097433473700,110876402341,82955903654,92084544168,113022509737,91545838250,3909566521305735851,3909566521306522284,94768898733,3333000191993848496,4558164037853520561,115169993394,91546624691,111948767926,101211349687,111946932920,279293744178296237845062330,2505885650621626557101383459516,111947719357,115708043966,543216461882047,268413411711560621195207361,305890702523649436389352130,413470488450011326327759557,538817878434502,2139414284149948771611616125642,538809288499915,114634433228,102283256525,2822658050524519784743469720270,3367343204000553657863777166032,4053725690921362131,101210301140,2139419128709628192471013139160,3733769825604958437173826888409,2466237717226872897385677890271,393664624468704,372358007887384040822153954,411048357058066173695501028,2047372673909416101696358834950747172676327,3477168178373075688,3477168178370847465,4630195248981484266,1916638458125018507984374061391177277514478,308313424607778891958723313,94767063794,115170386676,3981650504697389813,116241900278,4053699299419366135,305885389230775280165593849,3733781915305984538622387299066,309521760131528172884665083,2386991418316611182935186612989,30505942512520507894589773817062150,547622561391367,305894982708713084797330187,4053730104537195276,2525703575124884535462131933965,295009779743183624014013198,102285091599,3377255188124370147898277372688,85080734143383198393100473984323560212,309521021829358072054555415,116241769240,37340551996459176796954,308309292032646041167405852,20771713123204816301605542233121566,516230216621349077870453536,696978714916476474264982386933970236351267,4110115690790947402684741460773,327668424647463,2337496786336146917072230196015,111409931056,91545707313,305885979526554850129716018,24989127021736596126433122361942836,2535602258555117275268959970101,2228519375481486008107172143932,301054408372735064688075582,309522350427347330101257023,3050424504443899282153278153536,658851137543780115003681457103326474281805,116242686799,2822658046391908618701372400464,113020543825,19797543371422103634332423969350498,15659604967093457588579049094685540,301058836167914263832044389,301051014117890070554485606,301051013685478532941751144,27747495163324271374933177840477033,115168158570,2466273990020489103136084239212,2466273985887697764501454627695,11107099720120176975757126215014334220005679991,3733733552221550857218802983800,696978715159736631650144885105955707691897,17282524576943847496705151156921214,295010370147111160102134666,2505891698350282099383929152395,2188929472002876404135522214797,114094941070,28558890615315806443604149726618511,15254194488525728526929091183092625,18256347678913287934654244387070868,1125508632103991030462686182256869025419969172814439321,37783417958417406108571,696978715159825771800767841024046118478748,1203380024952541197647945583918601238225825,301054408534926234663265187,20771544739177414800245473228104614,101209514919,4125695326173930409,3367302095947641991225313731498,4268572012277268817378808964012,15659842680596105442085650321679283,18256308055159443653868521228510134,3723878398533872664338930377655,22717170371062338806881139238249400,3260977809439728569,455778612383807453159629754,309521760131561166825890748,115708175293,170161387157154585189711884206973068222,2060181287704392399250813887425,558584391508930,3763492480381354750471275684803,76513321924,85080409288095339661887417726945338309,2505848169197843091267099698119,538817876075464,25070296340731645169339422460748751,3050435380791725033106872869840,3050432971794649077610860651473,85080409288097755299539031581388317651,696978713618332922894503631152354712757204,637612614700276879378637357791440585521858593264640988,3387150241382492785279350121437,4486062470865822686,551988664083424,305886717450398385488667620,170161874024146978508079233787874288621,34399838300349620723728113476445169,272040189260608449105830898,4630248025539617779,3367340786149004507199608333300,2047364698541441415170712255066095569478645,205376111140952779020607747143664018427,35274390528624593085436,2535609512109908829257280136191]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9531242441763330703567592896584116348024902780146023071141829290408672257221342806711209990626967887445276284220462185551961485776037507266699366035845106713558501939153799335776571229611056433030585244458620838413884845213739586371132404073986312270886137852534557839003147333336557883854025926650553167879858026153885095288628622856718830784334488983424982745733321315404020040182554596596500729163697133705819919958743987474436316412824677971432554499134135100978585845804859069331946390585310667173609042005697352330506383384089094236965058684599723527395002010736271920824879509184102503212492237446504625801274008980378066124554850757642695208050060025663842606829788960347746785717961692710096605646808898838606144835179339660060410792698327223802133878048182753382149412928601034448015443412713322886117047192838503582618494997093283942330740537836299829800175531685694652065999416570995813787554635922946940676372186914238600342969327645206559182819395231086304304676981660597402036731960403648746395695149733336115746792018807182657453259081097506668477094302759427394377309385634483490531924080951875701641437038189453262309731470375909419131104845746437310459278915875408039572276556586727471761018637281404576814895108888153984500915268770343229338744491673160287992921597962550176118265118885880642319738810863810502466015876425278571186300605415816404885621954130151611571414854730221195754479549680762703697418903490388549248393527977320416626519647211694074770418618369857147285405588832715298159492899880317015638205888332027476904263504624682707397379028101074324885911180848450303343655728531923072810922089796546848586417794751022054367097829376220821888963413800859623033745751843703458188247561290829455761031012419272354992884005984281307481339965772711127192940393642341832488126961821955972714637139621859761664525782688258242934939029266298501865366970900640418700617004968784114093491547333061301051401126664301726652150248854293768840999077285630628586184781004527615310178575084482363875152766065997628209865171700398860266024572562707018672003623436910530398944558567209337182120678129486503564449902311859096781154640838273275174465753224275483275175276565221617091417445313147845192454134955287250861180796393879307189787045798089999350243631481156626427664326951703729521768210412043128962480475387179311686250298966724215883025231739575012786861933117167818587167607413409892120242001098284083961051063061278328561830858775747713857952055097180204784615225923514512524773688898299197616616510573583957809423582033059898792327758423722134706917043331393591675332265746527272028358371551966758033076311908060508994780111585362583505345616405926276980676788232800303120121654727381903207767701413376619429183197986549783397792599135189395675373792008892147600536098505199270441637412097412465081505782719598433279695042067833344025298355263407715524473315498803125101920964542220962421887152697004434740279591482496646429989563513437257541180987462900786017593332127422559786268391892301565503164660702959924275008092640425374470698233893966018192581086941597217925110224884733123736585652511224810037606261025522210765374249284213640081377207579601584684266158803960658340650871455703320522681510701025858308190217795009189582498731613492926486967886704303692696508691266981793616257330314474643132767893007609547717875198)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [85080409565408419409273415886410097664,3723878398533872664343494796289,3723869935315049426208776004616,28558900489821458297999871284519945,111411504138,3773395996563116707419159274507,696981374102783342633197795423546388784140,16815404409903687393688016553646282997443994644,19960169131705718057456368527975448,272040188053505202720515101,261158970233148043407827998,464033369695263,32470161110855148250144,3367343204000643734258934490146,2466237714718043645774659855395,301058541290275644221695013,305894982708768070848750630,3060342538067312797524101571623,3763492480380868238557358761001,227301668694507496554767402,301058098532389076026008620,252578308395567444243251493329087112238,459410703171492704633398319,305890112173789270858409008,1851340786573205404646491160347910930572338,2228553227175755047148752348212,261159413819881673613485110,276872497293144161027925057,92083496003,631625224633317973171051116414000811091013,23041728506157336133355975471408198,3377240671420984715371491238984,4485992089236022345,301058098586432271553438795,165507141783267514213567019254441714768,165506411458017094789034281427580101715,696981373615767782922593417160451519030357,4630230441943573590,15745023091536398202709564798879574753651926110,2525669720921750189614031709279,70525884537775496818356680808585900373838545429606,17850659854619059009275737274328167,3981527350535791720,33650464503393553622121,85080734143377154207030551772196119660,295012731600610368238527598,2535592586410618537690994746479,4228943418449380394298445014129,2047282288190812301547500559860902143992946,241813648884704646470444148,276875892503018377040209014,2069121502376488532259658396730630276260983,189425375231147869802389764286326645885,2900654636356609151,194659638096833835731788928,696978714916545807370400921198742957761667,3723878398533908695342758241412,308313424697861878548538501,2535607095586705494855033201799,309521317409670403855230088,2069142770024421090913625362110526580728969,275160580959274943605189786606227825803,277154422952952317414545497196648342668,85080734133502650473727616095751120015,27666474501114692461457323891500183,83086567383553278262497110602514605212,9817686608908242480069699531580577,295011108088938316237153443,20528235079903912113953252200719527,309518217924320462598317225,170161711527160271948743985524848075948,3909592909584802989,4125765703511385262,3050430545678742395942117090481,83567031604710905921999022505015548488312690040949052120278217,2047284952002013639084030076255025559807186,32470161148255189771476,37783490024808610931926,2535607091159018465829089354970,4486128434318419164,3763492480381300687475947513054,30830500685096632955806379701871840,295011108088938300935808230,16771407327461332594139393022149968706108171503,16771407327461332594139391546356399613815596278,33798488866542830003461,16771385549389606205713556529441638531110544648,83681005232346111800123117391014163081889639474463,10385831803406527768505412305593644,10884026937243248534613395312752691284942169461,19960208737324494452344765805176184,2387020436816935488611519833466,14571684290485456960479393355272225216487199413915960204780889670678672020086024447368,5885456414713423216697465503677988405023490290572708193685,1778770054990900507870818829432967661609959828475408949137472914192061230129227162,257530865419563517665387943,1393964077190173596047091837218573157541290,291385068013400438760285611,1026787493574709557215508456266298907619152233212792799624361923247109004480648587582913783218,4477420021737472592750113399744010408274358946072777853689622977419704620525512838394837444865122818360550890,199393368086580535796344335724540634605,2047223800130499298846135365848633000633839,38482999096188221078334000211196241866930905073585711600170304761246022847104471833865779594422207191109979284977,3451292826275394052201988476985466830239171938654749522593237341742591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 17872698659659256129719265751457910619017578624381590536640305657165965466617228885760587779002254838025416174945563267183247606471594143411323640849495839250638267934297465601180245163002370662483435012615972098541081306313067356593651812309312261243045887574602438248407771606027392846506114285434126385385004243897515794692393686568780116434858800392280906799621364974250626748205630888384878290775573982383872136466248883676961907044813433875777489919340055003163932980706931172783832698422396532661868105703743454663517126100558689600659195895843289809095780434432054493871008426807855788889318318635131114546109095019050978270098728657019026298119201412935698884004244513521893303732368758206978478349288710394848004114826047439878680721408026461922077457331284282993211987278466886941276692054684740180189275804517935465334673340624953564695282122953535337762196699078140039852387361796218165433468958409877152832582000542911406609246487013361764523741197437845242873025043286166110017203431981662850453363749522507076843884355630042308979587015519631063957926585156588240813808948718266119706439885045614725036500555720611110746579594223940062014165004298864363542310753352710455943580098203289024050133382036956099332591242444839340845281521047045659791119571372930271445656783841558751405928756483680990673065620282027807148636536117034946917279034445988535818876062585668628728581590129579990460047318919757783626254599014182956853648113276024970168827303145446075555004537776260276379824902698281157836655355454040085418156338601094706388161740271437323235343199376481118171638811840193811027846807149497138441724051690801188343584274044290672157944020550918302115709922668303392070753474998769661570746909771612101722559035814138053655251392493079912920702348401804848401124101435638057879385495277451986788081386224585242190596657174005802199818777277996493797797902208665536432481093762750510943844113647011850991418742141721599576850544963467747133188875178916396383332474230839899294967706924582317788392988380118875276478214894637301128540761993008389645019217773213082727561866081572289286994892749295334654537175783520630691519175116883812567966376897567174862413177812070577959028778604921555193434810896819728876857953708550397241087145402371018116564559414408815181900465236364781206289092486706337867725593619792003335709383928024893330178015753782686556495722522228929139028378254318077220930647767688106272760916276158338993346399566385681865684987815198014225768048395381332919965842058565696754398747921532037680976989728290028406759903564053484260607117823984074509747349340233292408147900342408288806840811183935507935477715994632565814068176019379890857924010792977736210362393612765362878625012744925999679564819105744638272575147761058940086336269445463684542154561284513765611651265224839386641983929369025595441180205026693854765855253601572843228416766283277711920232472229044257269813234506331562077732983741696394910442163219751805538422352244376481331769277259811999318061059030352666235382930877674781327665104655564262653711595429593789762410278972283530013886669067374671270020025970)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [13661028604479801705528346209477792170480570780262913271807139441143882332519163635244,2535609509748473419240485955118,3367337155829698741366789121583,2535609509748473419229479872049,37635573774458804381235,23041728506157336133369170416412212,251480184870609704674928181,37635663831053085713974,20771713134087215055784415351219769,27747505066844585657975377033471546,37340551996411657496150,3050424500902124420003460687476,301058541002001273374516853,51428270743479997838819843187676236007865879743506146632541825,35274444571820121532034,37340191303813672117894,82955773575,58490900147502390790198005455852807817,18466394634293757363995945712143341365064509074,3367345621852282965716307158685,170161873984538946456008863840242542239,3060309892199630209352917984930,3723869934872273547238477407908,128159419940173977735014061,3367308141019678125708655863470,114096776879,2436534410725430145578361464498,28558890615315806443604134425568948,472846642587323,1393962083591618358769424305634647139460798,225993748123297664182642430146966595265,4269801720039974595,4558164054496519876,20771653705711036570010122649642696,23041728506159402222755218484405961,4486062439458416330,15165900697084577683212991300057834766845224655,23041728497696921485452814261462736,168166571379957879760113825068170061522,20771653708129330787032541903136469,500954137036009880975372828121846432442078,22717170354137377278219939782108896,22717893329258782513452153697871587,696978715322035523773821349377396588553960,115706865385,3050424506805154581182138689258,27747594198527414205355169770415851,58441194949686898075372,512428528084719,2535609513438380744113234323190,35274372424054317786871,35274372443847674570488,5040556489931438519799631004106924892566890233,1377623212498373719080254356883194757392128,18466410986466946747482953167751821452758361864,85080409446566175637804836508893456137,4594223630059448075,93547390327539894691097195175040302224074012075788,27747218134252147844878,3387150244924393752633693906704,265991427100954327112656658,308311653612226236653709075,19797890041791246993900453969012502,3723995678507222218809292891933,3723877190198438995841274095390,261155133526670056931206967,2139353838155034741221621409593,3733781919438559667073520117562,3302963748040808803990238151539564243806490088543805719431733798119321,85080409416835059856608916077070034842,4107742508908586909,2535609513438380717723344643998,249914742197525363140272459833973417901,3477168185889269678,18256278286563715567167150199842737,41965691592689404417350930120604107114306208018088597496378773636857538528,9220594744546196549293413300510828371752263723527582787576,6899419512820644772671135271751123566148275264830452291718785323337925985556992939014563369056262003433285631]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 102122902248853272408115727028649847580175099157392999365256906811336868969573160278144600593794050912095008638843875381481369204267388434750987590519420620816931910606259452538341676966278405148298988764756686845315987084634580401239068980090891697075449470109031774343378535210788607314797897179840358035078006186343678861167363368813918116369945387060762587771890473325215302067924653063974171200274947572246048960974076594672356924206778044110816864134688896711519748401525982446971443888430051619645133329753226017350063465837500798412500373656387525776812428398427342918726783795676453444536670638015001276327368621678270616961666272621618550302677372667418957524961003767500117049921981332837464018990388070749227043678829417840106663901980762131502956528083931679585181606721956465016857032685933212840337651219140531265908439808579316871221600935866872717353183813062872467897897687308028505276272442841993894208911065581559570606617458425451561580976402155714033472935317847765231688663015018739684771021940748369929877391023107701861519375293482975457030694140438843091405055379687969753737139089140425277110707771739363518006454194189216159792150494294170460793295593250919839609822794309381712915960286552732073364304938909319381349472122197027174108577186751263279252465068000867641071669845221401524921899286480051063768279108740711163441829790489265885228258868108627597791218170395466711521232636055507908778024839952093334944309023551748350568034731785192684828268864945026330889830880786064931121404887312880019275671154081001521256004603759532718068422374782703086542910550078862535583770677037818198640543467237092472791465029707013503070348682540751728402728631789567019164564476628706587204766325151145634948471286762735738405025919869504869346455789345687383042784655056983103874271067358362201294849617565332090747870164033171735134618057571575940340561922294250886779815786483165564190590435388588180187877599573587073129338957918281493119389023262105331664477847332603704307716940112927870290235146272025147265336747260929674130944428745294011262052762305224780673447061622324264907318591687964940560626269987780099940930109481665056638916962083899070070838676050718635462372737125571969063418999292292147980322639587583814259817443590261413269677875467532855294392723885165423511695519798992165659187607668144514863587495576500561407047393003914071593452943647677836066732469333678085884891982315643494018265360744309923677929489431852763310793018756486138783858489097184378207390164431370992961684856905709577261936651264599082121005060992039933488506784311581662920331603411175474453037890263220756177797458257003023957510480096218186001415032455725109775330802111675771116885579214372224337406253024041978937259931737450141214475999771016114647380844080772921137587029661670836097786835507218010242805774876791911463236426712173851176659822055707625332294155229534703502852712754753406540272192782424043204156494017970325615644394913781829105201380255675509063826390736209760984315109375599984420)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3773392363734387113647961417933,696981374102783347463882910898697907349712,3302963748040808803990238151539564243806490088543805683385343519369567,18256347675286510475810356862953824,27057879035472856562631077573581924252334041381521142056085743630075177403,27057879035472856562640057039641685319863484821133350898958509679619222001,658863766020897815031130392129531162438142,658863765777508899787310347042164147005951]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1564926178696730832944290412864982089418694041882347941976191331117131281282999144860047912959144716779686873702236120436564416704277085667495583411188638621372857891264251208409167473030023801140462709833912272313338087772964361984591628683113189243105147535957604982486687203627776215518131797231439435910333277342539820796111926572728915659923830037478441429851275929760923641445670914655388102488509368680216192890215513454086495299941113137492287848575568150707854938695609527485698997169672879669208426536828354201566988163268741081433195557849042817492476251191617248010777892187494756279616951104491042839255844993571656523253871689435793626671629541691793802328690161279229858429591896658674586734096289335157557604963744091837642480181627574540508456031334196536102401854085083409698056320045055469739226992556182419385677749097072532405961775920014817516352141606681430063568859398558054987055838247157564918864815243841605490173217514029114161424261596117901230995863420176570226749575422232102737528373371792012343493775303507459606798257233114446445469423953355283441685964344475286902646995017180845874473114746130222678118059925269876320845723075402619291831565727395242204056947419917920929307096790824599615554469359619078124352739635855689703914792434956516694188591117645855529400592493698197562326905162720853345199866864801429050380911654342293221441163816941674467624294469040650974055473821766609355845809791100657577919508565803976691831822107543098150066911261875695920175362300259542606600093039400941328010520973575576340482859170664220203170025922650396448431693455696237696572780794768870231053235587236095014970695979738696363284665945777053242558164137534047684916096113402859064204462426257222301618453463072477999168355912591086670489142439579753100392624146249151503983991603398953051119718165449281106993632155418592133720084755881204748120816097175747940265264070256125855977247993266695101696939177134014700834814823244375747708007604249585268548716610532365544642413710670841711135755422891457601149470441082272351129348621367495402526672452683670201449585528236798404050203836651830402115355018099097612979762835085460710500297919221169947923425101088806690298256200968800569174374310715021149794779335474576171670244717525901955616763355430298413700457150628631085656941319289504532218876215230285427734846967632726655100518671001010826546516318357093885126561488170995110102326495109534691447300011434555877642648897747401116159634360155517437961801726805580653799615391695856486338589876372802570472966933336602778583381309521195089093378806122810770579252825511785544506779713211199402007082262903450796107980737141793057403207370450692399760570566375830023553550291843741525832375573)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [10036386238300503767530612039314662966116002306,49217995226991306278364502041615484581124455968787030010374783,502932032605588156948687489,10385792148212051807656014795909763,85080409446555289696609179166680164996,2525689064472805861821340199558,237277583079410889398664550437978122893,696981374021653717518251031100181190552210,1388501613280131897311634493564652417067668,85080734133502651802055275002784918166,30830530399284500837738250574932631,6008056057977921557512267080844850819700186870576020859544,120903798879048162997316252,85080409327713050205361769213288131231,170159439788329008637876281516165343909,1889955791503676680074578220203727873983896422426293956603069653359393096738155280,2535609513438380735317409573652,3837508939080608533,265995560126508718927522583,169497097697633707674127224990917896993,11374757676455985594521967316084995614089128882,1225144804480041928744989503765014066932666,9817547926978122354813326592879547,20690563658404997016498425532459966,11374757677786755102959198728504455126513069051,93547479514173177901988804887814464630156929018879]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 83151095585371141380627673913116195722911883196532985381221269029942082772603069372462587943499637935724106311096408432282459365633731925308141325094552459970606700005291817284322356855605243508470687054943657387243814563704440384485040813298437734810275430038190379970208517253121912399940351643621694951233341567089191331650519803340322534599295281060616739992248824512676516894293194803577321425118845183661130977921240156176373313876353195980830077795914224744753191985990913670238742922574839118163320983784030482065505826489380002117559531982435000721211955200406288465360566941882953152538145943183960876010048054366966323637405814836942147934242475190101933848051030444293736426894814453554927280027988921301434367183392212524969332374929958406096523393202748735048960552820711751055731143887172357720811465022710523982896038564717941932797546919620034787929935206297618798087768339985036691446833951919065998862874438544281871575094014376833838860046972100052978286567493770996567662659980778918550177806663273919994282540301899873699447494048075783309180105618951088167353283825204936815431062062342893656525030008032241399260439647124679494812658644540656127479384113962344803302159887444445091967911628388227449485081790129285369846933414911716165986731085090279497567281186534302930527686621193460712223487234063792809643165048506470350638778263663305560464060720746660641680243470011455856207207996224932185739513334195471239771009419990980340677186841372303598432441934292860425936470663612789112113928227595424858863197761382030057979212491708020761486427031328027413339216278903714216421818431099198203211225176531520682597657329510337890504592779442289524436646591736510941577924574728934701800785367602710075840078164385819048974850263977463691682872420927982237585806154887001233009132478716958002389218688617458409271785090815642303813255733350629896543190152888945815200503903648217332379339986393037195518248093305354445105880725651721382896366343403284901146939153400509246779698991293576339435640266642582245737043999094610332928021203767402793409123588356077080884004665715565591631817588292418325779098322636480072986714288131292449180003051381158404387815509375397712234210609134338345775454285040600209522718150939746346264294590012278807771823696981056594682094347392880348974267843790737773794692905168992905006110391576057491399292561637448203927993708244928505422347288437742202953409829856571107415121864908308915037992962256131391094696425599086782911359599506323298289338027547120488562636609092001249360729799268700302492080691279542435559036871529679957325855016951485840499876851677094023928401407203754035894900539004520662561857441700355117671009808121621576789122527427097791375529689080571126104010865654361425932835452496880653937778085838685409908477)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [308313424697795897379826749,5397292183875806818224291568359434528685370440,295012731618618159744035913,309513495017317664118582551,419654487050187734339251585073672444509581694480879712376365133162,20771713134086034446171294494174572,2535609513881156660471224085872,35274444560822589336954,631625224633337783838457141342288332074364,2416730996873926539914798476710,3723878398533872664346716024231,309520579431803472500272553,37635916048028336598445,143573987109859426783292477270082629040,419654487050187734339251585073672525698641230973259661360528240052,3260969004756774325,2416681425749423072238327737787,37635663806857926159829,169497097489611417989929614454678203883,20771713134083672740395741779078638,419654487050187754070237389111129949065939133180214229897043914236,1393962747637272974236188555933087803026943]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 114046819207117284021307746797380996830476433146717441037002339061148960909265549204739304418622812592891132600612273018160701627569225228497358225138097335140556604102103144824930214250896728529832674203548596131329323640126818303895978862165157115439124199835197797055483775884596682534177265701113107971106847850260758974843197121956372460486600675476333210340034506540028804795127035942057798195148957224158088207282525128493837061934284140617075841981175141092387084506324271494175202324940338695441039512540001006741054127369017508600412989169899577612358720388464378333250429433028941148014226474400544566473611551063963963442058484245396434171765292117723482735588075555189403947693744186209596683971836483421014938396358241860559900275742512860751572079373243429217327236360074383987542089167531075632248268645163219806035431015348022076098014607286450680564993847194469865229990234703788192939851986108804395550682196157727609044360823448677822826941453961668852524301955970436943425693802504743400842239362578009895451112687766494734975914489192469769207011212743959865622552686943637964992897912396337217932401451096865641574853627272536312009175446366599538130847660985868356696554961233147609055327657412170783828813239616379574702243720190498278072665731985471460203528541298171636743687528172741483250581359635755401222258263852392778713433761550692414578178348817125624809179373984138955201659350855751921614946353995640201997127726322066908064216221910015171206244751182631746402708536344717816275456878316592300716191091666444843141164493943138561337676621608811495930632337754678371304206739364470106284607009164826041352979978242705384300523852737489193166428868181680088823050090513018554518958360907753131520895330990495341736873166306726984005575664627810638298694143018228654300925246870075005230352385872093731334830863051758127085878240540798460711725778061844813659113934137259811980435868868725826000791865360230587501499477319682386840062078672964266149849024741758506953389811934298748776006729210772378349958817887115866767042968025533632242334191376631252754245801823762980977932967756718133084710310241969437613901854146793955927548664049546865922409730181112421687785212383477732844421522290285600940915712413386122015775499633927728373700800684336588422376400156218275433897704735913659490436898424043789993181118581594574929353981127856898017807399245218845346062277198799063414374936936656419003487070506564511952151857891901408469628439022778265802548986117445915833518678366748721943222479714502396196816994529719160727435677117546720641875314481292737330022969239796905870194910176219179635527372112046166200801716061521083828358706320606601453055104109349128790028659346498277383241167332153490220769417815274670549504896354050257975530285133386528128154258029432690180904)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [20771713134083672740419935598292484,1393966071762383533127007692584784856624648,51227354376243619914459422006063530809414961024569479096577580,2228553225847157128276899802669,5709671412660369677701887191893852305970736686,261158970827684766871891506,261154690570570116933529140,252570844993723508733944868938359680567,11374605215990840502853081248421217295131258429,16772022499487229543104469770582475816322149952,2535592584787088904004961873473,93180765929396965399372434329674339281044310208068,1529994602086104729265390968916284338384463,275160580959274943604685319674408873556,1531978384434364783204775276805815075799699386218294883335782378060077053259781570975907327585,1388501613280131897320932769589265196330598,20771713129248412454085742837116520,2525686645587860679074663116396,308311358410295443220344433,631625224633337783838457141342288332238452,35569538438201992588918,37635880019229707382392,4594197233455869561,309522645683371894986714747,295011108016880720856886912,295010370147117771401080449,2535609512847940792173610348164,3773381483992360453135567302277,309520136169443359844511367,1125515574459775812213600940895481980455807484165893777,37635699906023689301651,22717160465124173262914251028999829,28883300214535773545686455465160342,3367337157157936372267916504727,3525801946881099906468215402136,3763488852275532122107911188121,1290433822012900027748731151259301368966810,203565078921636998368712568297963427413853414282032690841308961252110837624482,2525669720331399946787579735718,45200429436972792386778015082526835266802060838719550090522280,1531962965046319373051250084132940884322570726650098797694273094722299575049185310933587734189,295012141214655439283826350,295012731618552189046369967,26713858069393739001522,2254113484646190218856530814700524784463544,130939343416618824950044408346765569721,123321945666186998746066621,308309292032646025866489535,3621195402294603456,327668424519362,261151591571659518334742211,29856974738309073029393002677153477,538787542871751,20690543876752105810274801710051017,36602664210315654475467,3050424501049752422387882274508,85080734133488141592878647091749596878,15254164748946138554231537517637336,34831632655246777528026,332092512808667,433248119992028,3437763482783197010497224485655378083383110332133297725201151063895777,37192869922289237241571,37192617700917553016549,272040188702045547884981990,10385792154261403776670171677896424,19797969280835569518417393873235691,3723878398533872701730648796913,230704402043743882996240450589004155870241442081556576795622419472075949485856,2416724952245188607386301280044,230704401976339062336984559300980731462140338283744457128385309937773997862824,419648862546344490522539431535217997409914086585491917730627071916,169496123933995178130812131365122748345,33208084960996975357883,230706168944738427943082436368205063410875480671639051436731829458613305487322,35569466310229545758683,20771713130459698934467073844195294,1889944935995216316932613666737316449804236076795406561173196654425070298036580331,573444380758802870626437647195787186927390096678814798146882346797277326786018525350276063946956262420479]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 82503854383055708701361838591370938659708764216712919248727039041158188032091772374149438476937019911656648087790641319453136032638805552585623721257805331662357266600806759963778167603488712850922882901476925700968241688089656129906351565690173601092082136658002509058662589448225117741618964215525381527530491779782947105215536741123368388060664679867100982041058322175543924817942371606634528517221303154534063740909810872965968463850666198451560479731131740764821540720026503697331155179261936396424279208057148605101455274440579777325051690132158011929931338316719803098372338368005455128221177541725580846073454092641477682142564045155044408003575954408220563826268018556051322295692765649450747265111006250274421798303551174986360608432481729374286259330126260338177566043550387707535188662659829980854057239514967106061938805748487843373673543473226346261019055854261899854957725452155318000122802612175234739533195627966516175770531444299613564980303607784742187094286584675731357098955319688534878014651870475401732053087719782373989833188821298832030802125072168575358076349481930069717590707520888267672300310024118160012179370043754396580126979206852685912652396749056365298178557338437559753117374778694808806626520866697428235826499503653624437080878053535414847120595358082471049060259197864505249607000352523755468953131961115173442171879187147147398446191295909064560372844405625868179028914167978203106458937612296446476050487082247819930744367021769316075968869898568313355099031043249254543172589307654532544663975286089095230150680488007699513014818398134453826560708657903829044786513211574378815101588836487144791476173296969338001871110311736568929617864648290136671048723619840870672868326078562521765196561941063601031200447425821150114910251964471830218495742198406211808282671969077707404720927402432982162536447230776787586395811889060171893720441616994832137590822365825375932282356143034071020678770657116472827715014004865253435673734589902934485837152262245269785117941610976387725182630128628906944955579369858630950224697018621302578050995133444509381351080799971725219090060150060680403259111037038694066503706875143839165838237153437182127629058445603406181282681900234104712555237444665582431143365460161094842991548925450972839200206231144226192731753383351978770302285879720578113875183184946701627161877238873526816596262392683609699658425744157692047605535987516445661176534591300380164853760499258622288959446803932132885304059850230238328594782789964453073036444547835878742892500958218184459397605852912556973244381224241080851490628866285510215979516061819500749167413866229887213802544733870810780485013030522429718803585052669534626342166602859729121642068045304728412890797053412128758926583950596886159931660795973254750388155611827888731311247167773776517459235834217412077905922722374833407741087650161312021758012896860982701955130792825720125873701094487124721300612512202573762806162864525859527737137458612618764300798214727302257503100974161882299754084176308082843593)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [696981371668339547112164735780973986852919,419648862546344500388389183589080641772700953350854407800592937321,236971303337042981392003434,30506893262560675186602127021322603,30506893262560675186564740404752749,1181545458683631847794867498575861078471022,464016995135855,36011575443127452578162,295006827147071980487455092,3909313615108518263,3909335605877944698,3909313611885719933,295010368921859365391839616,3909388382436471171,3909388382434505094,3909388385120891273,481642735677834,3909335605878337933,4017487970317316495,2720464469087760786,543190959206804,3909313615106945430,3909335605876371865,3549128999011889563,3693384937729831324,3549129003306856862,30108635455094245339552,3909557724138582433,30108635386924524417444,3549129003307250086,376348697252125282969011221502797303436613429769555675026916003391713510044073,3693384928871461291,327677014585773,398124011018167844978039911743261058461263826448953776,538792912630194,538787543921076,464029343166901,538793987551670,4197618765568029113,4197618765567111612,3909388381899207101,3909388382436078015,3909388378676408769,32469800785501563269570,295010370038993982719668675,295010370147111172987040196,261158675986180504375538117,19960307770094435231957507011031494,309521317409705596817256903,538793986896329,3549056431244456396,4269685152475918799,538792913154513,4269863279803904467,4269929250501571029,4269685155698979288,2416724942208124122881864774108,4197601170159841759,19797929617176841428231210399314402,4197618762345886181,253900693057180352771142118,26861179837974454252009,26861179837989486834156,340889142702573,393665700835822,464034445013487,297428516934245598341313008,3188794843964256754,3404994014356582901,4629973125887439352,3404994014357369339,4629964329794417150,4630248007015608831]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 94006535987481560761421468400535529128617203181963653910032517351646393856892729701057093108049407212371951618557931703905905388212791418913113755540008914509939947509039572144511902895550494225071618722714361919881703129115496918578231224494937062549654706578270734927759369413761781789387891381434537988043701245038307553869305372705561754712793465059425649889627441011117969521514887687633672961853753117936863432847610142489540618929392845419501534778668129734448096131962897938968173911509812013782506466164181579440435341335261095395336000088758261359615909175944180838104277058094283215395746021164624896797308126573400864405518940481469484250101392110939681230735000825485069978158386072980654963852803343247580339678348132724333437499996352663325548320574079712519086329923263929552052176232113142730689736128874249106281327317608740408653220623224283784930348571779179698154510590234673914674372469076814229947357813401062679070483543121999151148806342207604877951887504310676003880643433691300271272446878861787478364740745938784494676863863520038315348244376290005684178354059426116800803203221062411549048606341657847122695548787117166255482896124439084129523153230671346184534039767347588680288617112237589961164663228977458727143112624759605474979537516964159789056713403802091465596864983475695257419002794435601971597400485086296876278505401511614013336847416815359692234009199993922046953324621439192026742880186723143771398962081836166870196392578977875487184751605712726942988942549306523812675152212846131833696537012772182628190529262670321305303740740138670023724953707205290486744575827383115706444186500691849677385392227627309062784733917793290584091005744871417236864127103280167903377893984656002986967428935326539404147891085592943586543953557195375834031679261325700306164584442059537066152658593131413440251942165608938039483325078203618357329304289107749194037219959548532972812797962856316784471249697900885276097210602385740734253137156461847092426898254847309532348662153954860453096665985238666427366529455812438291665748139102314341569949630362961941205832295435197252886847809734482423923057375323288780965753590459939311347816692587999805189737259929734684541418290791455938046433728572096999054917303841032645485924175147364778249731627500697088743424037398419268030509600353641042811713320056284931854185398253939313017141731289310837831874509568424147671118956996410247023951173423367734293567216471326010588928928879579305792232705309730463610413862521469802678908453766771415376206082684143906946453224480469133480649935571648132646525433131179085412817126625665003844865303974830721652623315196674912780808734015616695398463403632828523005678587859196429452633486898872753600300921697533027804301663443390804960674448634280914723449341871729534104545842761499378217543307458521131744093472530564726930630629806991419813428479976135950934605561288982598198798434186114163033517962940035993135474482314810312894245450077243539763235254218498438265323610223303110056003785468)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4629973128034923008,227298716170479831587107332,2900529283439931911,2900529283439538698,4630107279459365387,1584749446703605406305039692303,2900458905031946770,3332927624225501716,3332804475701965333,3404862067592540695,3188689285478363673,2436561009454662877050690351643,3404862069740024350,3333066162691519008,2416674169685748197033971167779,3333066177724297765,3333066162690601511,3332927624226419242,26946952265777174287394177855667838221916119629422138046533274365908365872,26612115992504192394536138495111730,58831150421520380614590809015653246796559312269876,4629977526081434167,4629977526083007034,4629977527155175997,4629977527156224576,4629977523933950530,4629977523934999108,543192569819717,543192570933830,543220756853319,222465965343991384744145480,261155133346521670568653385,261155133526670053709984330,295005647204031185825706571,295005647204097173703242316,27747218096864454390349,295005056800169633320153678,130083280787847178787715108692435880935307416842833,37783111678449780798034,309521317409705588227322451,229723652944902799149249108,20771604159083880686265386021040727,309517479982482315373720152,309521907705524752689803865,309521907705524744099869274,309517775202462693835420251,309517775202445088764473948,309517775130387494726546013,37783219778036588032606,309521317301597208548684383,309521907741557939702280800,309521907741557948292215393,309513052187373504032682594,309513052259448690256654947,309513052259448694551622244,309513052259431098070610533,309512757039468324679856742,3404994008987873897,4269898481625084522,3981597723841147499,4630116075552387692,3405128185109557869,3405128180814590574,3441165773926576751,3404835679313474162,3405075402644664947,265987294922175630145368692,265991427100947726281355893,212794558642941571084333686,265991427100947728428839543,251482546378114711788466808,262354761052225871796810365,34831632582670418063998,19797929663126354065530604550763136,30108635455098540700290,267204780931709796950389381,267204780931648221076173448,30108635455098540307082,552017923551883,552013628584588,552013628650125,552017923617422,4522139643713368719,285334240503034159461446288,4269929250501964433,4269929247278510739,4269929250499736213,4269929247280345751,516831403192984,4305958048057799322,295012584026615990945002139,4269658764196852382,4630221644776747679,4269863279804297889,4269685155697144483,4269845698623713956,4269924872050848421,4269863276582679207,4269863279802069673,4269863276580844203,4269911669321380524,286545526587043738820194992,4269924866682532529,286549955228785302863786676,286549955228785299640726199,4269775323435250360,286549955228785302861951675,286549955228758911361659582,4269828109657060031,4269801711714316992,4305962459794518721,2540322667446678210,3693261792425292483,3188794843963339461,2179001769039697793960267756232,2468265085219910346,3765255598414246605,3765220414042157775,3765255604856697554,2139341748600321390945778545366,3693261764239569624,2900458905031684827,24794892168196845515486,24794892297952102757088,24794892297952102494946,24795396701117885362916,24795396701117885100774,24795396701105000198888,281713661005989281802793707,280502669871779273676960492,309520136601859309996356333,251482546053851139497538286,251482546378114710714725103,2540322671742038768,3693261792425685745,3693261768534930163,20810305314711457542903,30107626648762680128249,30107626648766975488763,3981522957050458876,2540126954376934143,30107626648766975095553,223678138114762764062601988,26861179736819384496903,280502669871783687829598984,280502669691635288582140681,280501489100014571170837258,268413411711666180753928971,297427631382417280946877196,297428516826132819005354765,481642737185550,3981663682461053712,3981663689977639698,3981663682459218708,3981663689977246486,3981663679237993240,3981663689975411482,3945494157615575836,481642735612701,4017692479480083231,4017692487533474593,4017692487533146915,2535564777426914143719394915108,285334240503047360043430693,227304030166014491901702950,281713661005971689616749353,4143749286165001003,4143764709392560940,4215875087505732397,34386910944130993795889,214005550966207418919858996,33945342142012089971510,3134881389465744184,230931693140550125918073659,3711348761387053884,288967807336567059718845245,4215751927169659710,3711403721937433408,269622632606906276981486403,269622632606972250363507526,269622632606972247679152969,309520136673969689182352202,309520136673916904034284363,3134819809297478477,3693261768534537039,2416686261009979831313793168209,2416695927988831702742238638930,194654914559265511134081875,32173914026069122265942,267204780931709796948554585,228505427714204695943623518,22286062947366245020514,19797870205722967851824703669187428,30506893262559937046592414670402406,262354761052225875018036075,262351219097215336421569392,538793986372465,3981454772028715891,3981632903649833845,4630239236962792310,3981454775249941367,3981454775251776378,538793985323899,262354761052225875019608960,262354761052221473750299525,262354760872077488655479690,538792911582092,538783247905677,4413934498418930574,249912469606897051128860797345250063247,327677015372689,327677014455187,327661982069653,393665163965334,340888605832087,3981659298641621912,3981632903651668890,3981393199377560476,3981632892912415646,3981659301863240607,3981632903652062113,3981632896133641123,4017696910007612324,3981632896135476134,3981659311526523815,3909584125302158248,3981659315284620201,3909309213839209388,30506893262559937262784987995091886,3909584115639268271,3909335605341074354,3909388385120826293,3909388385120433080,3909388381897634747,464035518755772,3981659314748142525,4629946733313405888,4629973121592472514,4629977519638983621,4629964325499450312,3909335605339501514,3909335602118276044,3909388385118860239,3765255604858532818,3765464512067810260,3765460114021299158,4017688098882204631,3765460118317052889,3765460114019464155,32173914188804359435230,26861684241140236858337,4197792511221314530,4197726519855428580,4197862859297272806,4269924863460914151,4197862857149395945,4197862859296879595,4197862853927252973,4197726517707551727,4197726519855035377,4197832090420261874,4197832096861139955,4197832094176785396,4197862857148478454,4197862859295962104,4197726517706634234,4197726519854117884,4269924880103912445,4269924875272467454,4197788097068676095]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 371545647399624083728804796589241026909879143368396781524352273949080730798159232384726576834559736699666664763705672767313881383961877323099924070096246460521482373051235053490887193536840226701822999457766442360041187601498545940538518031946149106337465068727617747775411896610267573136900857341101843011953193766664380245149979112615296485470429657562821606359301408179425875763171669455722054843104685875176451371895084081330174868401599009491411594149177125805708204249616645954497713575956353614194392068970209932849962546165639496085245568001243990197748811313266897763352957741477785537220234917951538939931703352236774252293830509979404992893413557587173937663513709274036302396611671912570904354002403739290021977707847505669278109696686646260115202106241305689729751641448538541203095602392640184859567602503068238560320813571551354070552684328739270898977017998925170230168418333279482670918587988130108992934844421767092447054954829744550072335841173950248751010597644421742197708358469587501919418464734813118318731652211086444238295620786391033585129477091960281497510324808216781336066839929770433596353764193190826001184947604078033816415754400139567904685863897108504907784053922063718234006941386795629326255923887201714126691145084230943871952000871727753772826447770493125979631384713403004139841274650721254506516960117359881331848891565124206482480320311176579547039213118738502468239391714045490647350593803117130926231256059781952576838230270631698684675524631814159098310151333158399384584485951580276648358839356332200167726543897647304045037469235401682856709892381051482300482111669972618768520664507512138479592250743317920192209633215361840942748840587059025225305944783900029982969204963904991484438135235603020854973799644035947421282106408477854472129554841160737504036936459599350560304346903485297802950875547282561903056293940782243429662990357941345267787766459831772196413231700789504474397998486363223615221047408823596291553968296751934360235687613972828379034161396729475322580150350032803785870620229298704815721126794706724754098178124516581571252046821605267483597612074534686592965651376054153882868135585364821634549344262468113097710991055064964581284456981004259571429104781461627729546691232772717283533311879438027834067828307138110761467849656666695236399204503577850995331311487991529328369280776400572343518010399935626946997237191785033742232952454603294034993847814817532179489217807572135312742761770430111398145841128822737308362664836035191640087132823099175937864827802966813085250756462812038656101525129955431314409466850534736925953336773833505567134953446529195609869736659604244776855818757425710993243980974387165584938065334738341205854038804608472540178980906336403094993988718840813835587643574431961984828937656732505427638350129263460196326618046302477614246313100129096574804621706601500747644407017463627435462482062967890102134408763085841333957788780608250716093558993326121350460657703997957975595929328542454934515425128183741257533036248488639758518211911906860979671767404981245571622243685131861364964769433756466272239906599583558557376950865517598845058186312257827263467352027523068597432611761132211315603294575560431411756791806947541699945164234926326545891925358444737407484819712724105617997234740966856673156618412440893913848298593094652544914896930175641450645463530770954048229611562125036101452370936137961993510634710614630929828912066640346581140523618925993430011975941219446651894293709400256647234311009285359436115635003741012005321513246986448535798079706347439578424748574409883362980040913375065594384161287478320075362877228357850661062735614985171426151792963434305144991400198082000731281591473220449010706984475660272833620231255573582985543570015106616265622713937927195702986574177018378697356224663207884603955594120266518525)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [4197788104585786368,4197814501453870081,4305953663701496834,4450068862515033091,4450068853925098500,543207871755269,543207871951878,4450033669553009671,543220755543048,543220756657161,194651372189866627919557646,393666774578191,3981536154948088848,310712679785004512639497237,269622631183768794732409881,3909531332636324890,3441165780369028123,3333035376365024285,3333035391398720543,3333035376365941793,4630107283754333218,265991427100934532141823011,265991426992848141084931108,285334240503047353600980005,285334240394947768404554790,3405110588628546599,2900529283439801384,3333052994590618665,2900379739120743468,2900458903957943343,3441156977833554992,3044734649991181361,3296967015181071411,3296967002833040437,2468265085220172854,2468130931916420153,3693384924576101435,393660597941308,3224940212033041469,402469307429950,309520136673969680592417855,287759176700890805498819648,309519841453954130643530817,508035310171202,3765460118314431556,302267467199971058545210437,37783183744840985621574,3188911412866331719,2972668238117614664,3080825021809439817,3044796222642992202,3044796200899720267,2972668251002778701,3044796222643254350,3044796222644827215,3044796213784884305,2972595670350181459,2337513710559445538330243380309,288967807336567059718386774,252695900208876776013214809,252695900208841591641125980,3044734633616618590,3188920201175381088,3044734620731454562,3188920201174725732,3188920188288906342,3188920188289823848,3765464516362777706,3765464505623524460,3765464516363564142,3765464512065975408,3765398552374162545,4197814496086471794,4305900887143363699,3765464516360942709,4269872090124399734,4305953672291431543,4017688111767106680,4305962468384453753,3765398553447904378,4017666091201016956,4017688109082424445,4017666099254080639,4017666099254408321,4522139652303303810,4450082058265375875,3585298547746288772,3188858635233539205,144901349133823219849134191889670354057,3188933395314914443,3441156982128522380,3188933382428439694,3188933382429357200,3441165778221544593,3441152570391803027,3729418120178447509,4161763684406015127,4161781306925724824,35274102256442300445849,3441134978205758619,4305931677227496604,4305949251964777630,4305949273708508319,4305958076243981472,4305826106662466721,4305896488559981730,4305896475406644388,4305949273708049573,2139414284150363155545570817191,12982267467400806311717228552008873,1584734937823747352389596230829,2436561007091750084027724608689,34979170574622059410611,2436527152446596538720227439797,297427630913880183925650615,14442541505098924770530442886296762,288960574339203587943445694,261158970269240612908381377,1862017788374426322114429465796,1916636463795692325614072309806430837290181,2139411874859382312565744088263,2535586537648440792181857596618,2188929472002606168336065115340,227302258882196275537261775,261155132968157723046753488,279293744088092273029690578,34388009956585591944404,19797097653767791632988659221411030,222468621639056402794034393,227299897410698060177749213,227304324917506126621848800,309521022027578026697700578,295011993460532464421450980,297429992673582371053253863,19960169120815644304629995424494827,170155463524823686767427400600671007983,178940503226575527728788723,215210638998255837792580855,222468621639056406016046330,2139341748600753815682359768318,261155132806010540784628994,2139339328978659500904604513542,214000090081355298722166025,261148049256180663871878413,1584749446704686358186202903825,143569605772624238988365413941470868757,280502668286327467560154393,194656096249905278064801050,143567333845580147722294597092966446369,170160981231656687144048347234068346148,17931472532025100451799034669970730,2060181287704068120257170519340,155969288980203687767848239,261158970233207414619780402,295012731600467404611925300,261149820359863701973775672,14929438187508089520926071361910075,1203318877138182205433531314993798633633085,2179035627817570763241108288832,2535596211121753634608466638147,1393962747637560196879402538445858148463942,6007669897457232106110168583919071351781785128451514185033,6007669897457232106110168583919071351781785128451514185035,2535562341126368820440664421714,295009779653006064391697748,43390417077189467107289638732599282871178909611602074319074647,2188940354106518711008780498267,157531448378752326312118893073939608925,6277724370165843471061116714369653680199899152738939450744,1214212565989171554516357263764506278507898,32470161141624292914556,295010370038774063212279167,19797810808792143845019493331154306,261158969818808070590870915,170159033932141251440337205470414124422,28041321078955369510282,287757109908769475543446925,20771623968550035493797628031808911,2535598631334360073257549313425,2535603468218824695829374121362,20771663611648611601989458031818132,37767555988345878871530589684148585556969675985800248036570523,941271192896356175360425008193675825344416804825884909061603874210229174923310496,261146573588835516111664549,193440528647535644902176170,295010368723722972020094381,32468071220708540954033,288967954964510066754926002,15165900695090572202071140444275536405828613557,170161143768267149908631502665356948921,2367204931050850553443844568506,35273904049691459270075,2416681420877915379708755621308,7181498817692638388270973482122709752120915390,876647803271389440741655583903184411604416,295010370146974803480032706,3723985993964836054261940630980,137396855158333875298977178384598654006226886211036,18466410983133816078737676939245760165234488798,93547256490386307483084763831301297327910297581024,2535603468218752640433017271777,34536322565486465267171,34536232504485276038629,11419342826653051267887532238575831983011673582,297429992673586770173769201,34977260795473318557171,1290433157317732867077861960576318361449973,261147459050506075830662647,1214212565989171578701220453029909023634937,4522067079435597306,34684058707055683253758,2535573240498019248112911988223]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 269575014826929716085433563522167575138909161760997745597582238582472416546956444634070077236615685914701991061386162290009433378131518923796711206378289115515103111438820507153575082534851417215485750146255413255372299927040028920083930179931613852786144920240328931184480328959187792443808797047285447711305155108524965604339544138763470518144725702964091086619862005041655707788690118789911736828855177873868967672402502688516986882675390024759353877867192721583402243976442037099541470225012145715300698322000403404508073627312643804373774044420089741524187519891308434527166966935897567154660718090088755484666310917900471173322647962815368096597901028099270077341877420692968559237984222269265698638702576598000903819093345562406756017602720346827255964909654857007406522104598720857699280674175964513686169964501286108324515197070596842869937101189684248347778158287535476705854708393025790619378607396333593988274318934011576993572425155985756586593975520478852233585599745748697282935498403303723143267542433384879948729944846380810906363313941103635866369639027766700606533573854823144576961507951656965277841046093713246392443138288493984467470167668000691802769072866518023658178209396324464966772840465336043930236046491791227620448534442746650908016449232454511627462363890545370253835330288438639006151341596704286455279479541751966365279799244084325078978250921039234795516991540034141250639606897466835267751850594932221743241009657948543447095432648453452552577892402095516372902203580193949027660640117171949132512310835770251262118342961071295627676459219330794686088018681766524221490201866032884369692452056023829744447067319360611628530484296992116952421691972270195605076175985237625077428817721334339520906593025985392523125319718027238043743475783025422198800889828571921656329688711095843802946788094628707348847106228892537043379400906819156139468259916741978738677319917324575462539630751601961837326692450531017415941115739680083750754613978196276280845894692313538967421642862213352916338408184812122499706098602729853334976092273135346951488803569697461249234752565854510903628283912287936443313986080675529780759803816336883381958374736008953253789676682534771760197979549653291690055948144186787160751547368187336502821660889575153037429942557427827785751625437013089960211330717972048609278602914257265253413567631549831061705703608107012331682539616033523419183973805828572368231087838362533284935201656468727274784491531609866756643073614736295841769043280662146641590844303707965241989053007235512485525795806871389300141301297664372023340159336622500410556813352446397361714892542983314956855312697512731954428206686914133487567735883078278693920438685666830072687103758405782549095744750334903178741508487005302562177688708029374977621923222306796870370449847093338559920533085257354538042264357768174991027335642449396463031052616542872534094765193970146002947589100511395775054182824706212719649034060041117173606350039096677665597744193424472427232974707528939889079787987514868300284586538676832424835729891428661380274151046662408121097153610786218507654231125014160180132073068774149415748563442409965459704305619126939230370723727779277189232358440813318893321819758679178567298632678520040710262186277606070417128198578680644776889279311839199184173085420084858994142749289927268145729527951910983142163004390801619372451168227364704067574647024569761628373101196100473103984095045191804828653597803246363942630343931748949607679465738789326585524323406311602531295727767108940680774839359301466644451372746549410175230946845552936958)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2535552680641041085551484876290,2179035627816958242905461044742,2535552680641041085551486449162,309520136169463166354863627,1393950783449644545547652123200559959684623,2139382852079341359376980784658,9946829340583293572720397951166971528392521236,265991427100947724402308629,2535567196014765604528758208025,4449939106989618714,265990098719082874792457759,310708103893455169995453987,20771623995146403237001125813040678,20771663582629964478425108410545704,309521021757291681923479081,295005055701117575633974833,2198842661361722366229431203381,20771604179638571621174652308567608,81484425958058340947725492758567557959920558683706,18466220345254336047934232628509693876143535675,37044827386399963756094,309521907543375366842168895,309517479982480116350465600,3765442532842059329,1125515574058329688326262593106151469727911573586720323,35273453658931121894981,2535588959633141468272687068746,43389681389530805664414888454728318079653693211841346270279245,1531958485008390359219181217663830942899557501609310449448291030353194191031941838624205715023,24351954225629182441040,20365975776477002337445484609943123,15253837913429559394656975781246549,34683860315545277478488,32617572777710674949723,261155133094205713235588702,19797969277208054009418049148827233,2416724952243531265129094723170,32322586938345965368933,33945288105411483809383,43390416993380386019352772369055615150765652537975220488779396,631590128571955600743569341660690973153181114594113157,332092513105542,83085188219319142924822189584050435728,287123064924724094276169424281807763091,233958488471912458624851263858265601687,29856974723800044570442618959869592,20771544757314549063708646326679193,281706577618392367849551514,10385831768338971542009828029904541,500954137036009880975372774069854810977950,19148654818123022965204587353257634,28558900509164714169729300489090723,16877005108871725987103547402499748,35274372424055123097254,233954431920667086386005194560116405927,696981374021534866810227271243581487494832,85080734133488141592428278340436244152,2416744296533735573023362299578,3723878399419406515654096598715,2297877871589615669211180840636,28558900509164714133691718383449789,3367337155829680722555200911039,1393940811561922637386066330777558029448902,2535588955499953958034035717835,2060125674460034647933258839756,93546721076488264604156801840809511795058824623837,2535530923371389792445954537182,92082714335,3222080611204478827562522638115817867473696649669619968077394799376103,337363990820429763257375320534756914142362847437141485817501464317,127328288036357836306482488359810462528037997946163652715331421803087973400059878276478854,2060145021258005555851467175815,36454964027177931061129,75730094260761243849551115246737652479549876287497539467098029,231608475425944900761930676615575057867788371316184545072609936726636917569511,41180141578674694035544690577759219501185368911456029749950442,28558900489821163078004112544544748,1198452906013359217077702768629,85080409416855611595542364773040044022,28558900489821163078019504096720887,28558900489821163078004110933932024,227302996751809671010334714,124959440107551721965972369349249218559]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 153570283581866767129041907149601642864018530730166454253416620393900971703909498075949024696531357197694950026588423552625183951617254117295296453570622894045319847581665767431716628503687322438472675952093416700402271326613044841480955856983739542050319240106686733664323621028120592209915733411645384332630886290043926337443195017925161422661492788413380060390469013464835181951840783793956228926701345873038888581483478788408350418037947825109400890953217297453888648900501187880101577809948863685615331091696481318211882142588645506772174328601610031644905462401082440904608880464969194518816253451376912796938685311642209811617373252292128938995574351026650963941643625531212965814864522838199864507892215340206981496766630950608688074222952258614241181616151128990663995359676286236349254691925936355870832148378420929969102484662513314071196980391274042638659838645457666718386623761958784708774691123677141353208869419432559698167638959877576165799107280367030796562234304747758338200208233427219191254894897356233181841315246872803192931899538362922638648780450171997398960115020908318239304791538634956883316655915390964320499830188220816668105036305274025691098136928462337184767917932205673776242777358255028706678882495039521111593688153936290881836756744292666242715108182149119002683491391657665480561905245395952141502025998449673104844566545816361935259025471595436237529389880541760188512152288786945818030981406161752754070606041184275491035953812658338085127177720242504825714292043441175393923906205434901558829138583518067385795790650698882705702106078260105542377140994291612731387432111492021295572334622139725107650820912538146851292258198701214595666212240992277904889512293764777367922822554750381757407022673259875955603937534457195348268089467034900764073018408208314571940085607439271251538491961413930385996939876713182603406650420597447844202882130365651364309441187655655831740306721426287494168196987505548948891344301386306737244835886585956976022169733681760510986168619300882076185964198026846944637805225621034103449066842990838959618906526932892039575279382404340823489136891913922126922762907387172174354606829699309690593423086598523373205701749795560629280959268917293035553764666368863752603931125982279239107064986488376385367042488688176791731817872919286486815570616208876488498370676637339274086051484754616712580440981368107645630507409441106428949342685876913077989934456934566425786625157782467493392720422450145650520661533453951350290928867157845982635908990699545183099822204251966292695816668707707590143211812229037886677849775263078835940932468064240773680100040022897507324218347601526099486167793433526594662342490758388629659276235677952116972796749736795209708682232895857682388786454352880336910963075004371989107335318831657763936197491652995167697539638075459621749626546820028537140779814876773389052843495722662897980946430442872669431838328258326824096139384759773298687227722948612624555884826347841592759310771999488608804356059893022196919357318646726438836655230717)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [397755486299115418749253642,309517479045548845933934708,680645161547729667905055652140372305393790,1203383350537975331182300942282685817436308,2535530924107241687664913037474,1393954103679779698685740238782634281810164,303475654573278418782075125,3261431896067954103751012827642972842965844556163089316152,1257898213499792208667982182775,3451143055428244209399141339631174538681728147678166942521464662931854,3451082171759623324775581605771419916713043786451138500066520764397993,16345114913037968505457868339413257321491674601187638696285586485323905451,28272464959184675259570587264909987661919394770493564432202060389607946705,1393962748367885433997987246779476648933843,28272869498274265933829886854173981019454828033510459762171345881785055705,15542952017737401434701137918849261740785042265363372069711932701674698841961454778857,14814562368888382183464266785661616977670131353753992043610682891050967738894695414262,1897360154933223480060638256389321922417514278780580759580550196731996381626907135]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 639382640217290679688384184464784031998996076714001405782801853552936633969938093077064857223354230297635484610991370181342497570985668856735215169401906718917687790076347726402757018634931866568239775427162451234592766464982259545926967970913381802194216487948540312696279382189588036337118756145998167875850817017336459616562830671031047584344024496458501418189468456907827133832414614257551753496657448520996455915728253229160342495483020412397950033996543598273873175134282396838223197858580076461006010080916473801105998430458760862137086282708102088037211045325917288160747575287490086244674439101018799805061708083728517033838067244714741798029873051366034623814912046687641490136444403444261792065556325631585691236495434284896645542107547084656565529187005600085698805996103099470169931752016823211400849313356175026996125471585942997338843428586909280258100804624440668607234894586478227516688059103657753480195879929221891288914789730448780702410679700249380120695451039436919343613184928382053114436781894578021404309459333430132162722307067855824010305961513041940385191670232031358416900816199382224451503960987811067529182789521429454964691716294434843622387268723027482131424447750883882013206650644705612129120707518116307090773394373365704551229925367871677304574639487716304821867362540009065754541471663682369398993773679359486547637227766823420756785770356168654996332024666962936757230139437242832327251933020138324068227992416862501401711150590530860164349659032922431363138375940384870154029919488515541637033123388641150569024601738345301995818169392276402116248282578543540034968225698220599850978078985396761831025077908607406946168626734914785970287871532140378287856593467509441942735107619873165111425158284516854381535669026691117711418834283250139470953962234006509327436751877733114708750815364017299402817659895757107074818557466120971816856630998728028156284024357216737197088097650602115525585814512150524891027915031779273643547980644172264052304231284730379744605861257097163901855936116896935518287808539203879576199541698683488073051785813824247352122707904241809269173862939193179096276331828871567918908786820817911647591000604088363469190091097487267461857538842848514138414077377858291285757252149078901593567086020612878708516031502845823774194532773590824266763158623679362164319384799307178581104510697124114404393423047954030753580692139982153293549259841574576989341025547735222070000208310846083260245611994687919442816900160998912335276380125435523274126511102667601913159742902972998300920825761912336931241381171438370275641798497352805043983329614436940963397911733434769231366120923457990903639500061490730271943660655884061578616384996801496898633864156473676682632651178810538019618156881912402211755691207865141518977480)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [19285561637890849993546722406973356492911009757842613379152588,2534537795307457441843000021005732617041105763425026987426498773924559,1630542598239175955142237048583119484963472802299872773825237948438639295596739299,230389521827575743350266125056179406329020354709810751829037955829,83086648750906405624236197271744297775,295012730825764712262679345,304446466825304433095178326287024693172612918268435922693465979853,76335834895522817545884864991429680258954283066256039495351251,253228318989209752806616308317693295577,1897307676040478616679479791123100524621270016119019454356886370156650756109908991]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 596052898944715612163373346777065008846338867383644998595448554920374396963015483463442567487203988424108436828428056257554054747002532748505952026378539563703092085065999265745922864898467697251351607976886974840659663798319658830029167090407408572623346613867162512299165949317886714596818519682716519596346892337039794046003408904616207825597360717868206438237059751815383569363489953036730457909491992511144085720111208531656074733416878989880141803981561697740403815718150519867644212590409041972955196755876914489051369257115530482836118493999061500095507528395487977299838002622465255770540909839259856963685293798852604031601169070612042127419042352366263829383155540589405472270901142529545477840631472920368847168053350186021342767326202839517351535275237379656366917534677871847566299657651143805894680562693534692105678127237618716620890289190567791909799225339993683294782830364103255405904024614334080689616877736174057320574607805507674763503184214891760755695481052744385103625195609233729294742616473357178447255554050081751395533420567904318161805020053387865733189151618250570124680351080852032114893996145798669535961504236208727797121384289953249259651164965167056048282657305675394476806713130000858036869038707335350325676534499173793841276740977630145265512128833514667705339322601231976754614779426753875514389786480169640511034510016992540780188842751036383813509287376684383639691204714645349606364402479104376240987352460782793660066296139335235742332232717176298167780494639954714181027818063665746350680721380239512787628787259520922343914972639967186636796842329600109246285236841784243549507528155404523059412709949371266733514984351631964408873504729984843451328781200162559928908915073713916587073508801672984575976316183295812486586343274210583405863345229937773661128874698249439290580513603893007373663531331973627707853382541013789103807328194997879410256003106557173456223108429076844388489222917244167817323317031814007679568767970001224982353365408689327850484701853115276784247570056267933986526570857589737570019722714604753364887696130801574615251298310090558613492900782768679543587332705070605103571860829430682467904033764092283239597854846144094276272837744199855523247111946137961510501536294168545992220871693743848370938719499684013679401890574606745584523701617430174987351475949675032860256626392650965323127535451411778503890150954187655303066504771281704856577880310538805476362992439175933116886448010157524751572256049648671638483200904095457978170906364602452389649071641631919823080666443709989086762486263906039501051387548203717241048690937011428246703879167937791928371347250763787846733302232609492328853422897285647240343777308800419009883934495954900445168870155008061750618150104256752)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1307410975825811763841018510370,68697178672112576322855961288889438056367640951850,1465880603761299216141966261394,2305106782966687043177298879405262644573832449099355536570,85080734153315734698410127704976276674,2436553755900015486608018259139,122302606976210525231227183333777128646,227304324917462142935252168,309521022045592425207643337,20771524945431133092949891904715978,2535586537500866839592181185739,696978714916476474264982386881187235282124,15254972987513483053308414391003070317294009550,4209121874843481996410426244303,3496068412215102958068530691280,3525789856442185996880531569874,114633653459,297427631382437072156179669,85080409446566175342656931329540635864,3733781915305984538622388878554,309521907561303985727093979,288967364398536516628856028,1290435816017202520108163290028941621214432,20365975771641299059039754670259428,3397062224620361103849827089637,2281419161134938358446809888973286359973099,3496097430124626995241842916590,261155131941134673973361905,250273620558495683493510425,20771049508747197579540382354390339,20771524945436446259663870707121476,20771524928510009045533165497105733,269621304405304169116253510,309521906696472113339317661,213998909291628974264696222,302263924560206647998692812,243559584990426246123091211699289032188594693872766948458975346126,24909844792797315957943584413011954508001193102566924340051416,19482031767178800020958,1317245581759755853262412856805,28558900509164714169729300220657127,696981373372428426388693081058469386698219,9813471342456739109941762838562727475481951730,1393950116158170458173631869238614535585279]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 79899467726216705591877668985249762467571450974744685926149565328526124061506025122121796633394534554793430117946763262455722735976492492155949486344313553250400101249420856631866609296420883418018946298605330461176126967443783080946050794108581845663580787170176834374940800535865336742754096969931299286047868328868999691496697328238826388157481292569057474832841958941131048482015460808468190719728723518713625926438863241267753488170697769804764745383711402975754787109607363452491887060053598429783211481720830250062125858652940682771367192924063323849173302154269285730920591610684927805301214846601908532082167605634891365344557059085059032632167664961232260979594095763336577286684989807381692849828970772731129124242600493274245331155718663408147199642728938056955293962901970378986481680051182547837525340839523800547396488027812909901249264177073547615894066847475969324396956858159883392210265373479702640136254364586949379550855438009171554274466221240604443643453572474604672446695107606834782218103104509893127517357821250307757104214785086573505951012984047974626235220657781222484836490725525062820748197568646784317636412778607541609117820545588472294456654225486595485911362540945224738615696747027694362138577631191060778664091586639296840871581593391403363332719195119783759280269635386457111012994964100393500864956186567136098768357818720618432933567793431657615594979135754716014489270009765787289370174878882828085538439217785794097523673811241248811655302733484135236542699494817078248976786504189857675347299469362363234075615413452581820489556807277645599099857583621081730651588730127480366744270919340138457804170886521403461729487105434819742418864280087740078025038414175685910917474846471637053360788156561181337298446837332056240029318980359171009842856399771945077642434211160757683670218407413541461073503646821147908545402177899371194481406026609949877946743862319356352747324021360087395339748313204369826370248966191701411815523369018213121585482685549922209979209746990221355228261091530910694285469446815597143080224623147630745886125755998635488919229874667947474843178036845599190604583663741003284212839672693498365075793875600842763715949649288292886828900696884333103281760907374701943491990167834122186720041264223515010597350063938550171120302820066997633088868706107762949354649241009477755774158246082057908211039002634566330102075857161366437674725874306523536299122580368900243509580679447724111999834279248208376330787116601953422542922886693051075201219180652902292624841275391163195496141512742123141286481154340646430121456865192595649038120725853985843901571824686650125339010883733908637688292841236727911216629176334995408982732050115602168998600966910027033495635187566532583266738743440149336767742870116507582393158290264535024190279371096218175347754080264609652238052134680971929116011289857048793958014739845957251994292727891558696770685181862706205021907255953908646428674587353424122741)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [282921259344760264836660809,253228318989209753544558128860113288778,1624356273226471383263620120141,85080734133473633745173506402570387087,2305106782966687043171981723934168907046698933635392880278,2297853678904484611162687848088,5709671416650406949497135959607394583182622366,238176244948203254122692255,16771336503528364846031643914741271408909500067,13737890662200313302620939752606280100243193509,19285561655854897413422788746672632252107814659153352548564646,28558900489821163023960917016100519,309516889110017677432471208,261155132914114527249055401,297427630913871382464183979,27155877354625513438898,33913100087572523981766689873870516,85080733846266708632088552369308712637,28558900489821458297999871284395715,2060145019929407421476946591428,14136461674526597389918458780907645081533179587139799788463763647950372550,146231631844632595875175642670782004952,32911783951752741502711,19229903306032594525466783772098340,80427056746302973590760540080161865549,13694358984168412045110471080216678733432571644441348118850865286699171726,227316080436576925349198844478668717969,227316080436576925349198844478668717980,1756518963796183682438337977456497751293029815060125827001672607189061875821330415,27747218061667197403131,684567662518994410871836535281079462602086900838332802754298134527]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 6421995189850934383596070162528479865581141705147617637829958625389529934219894446212190535810537696169320171128379373007327513168930030867817665748720812775435960018401075616027150584013886794868071190163649666540317759217160361923446213908201211182865835996104548627107737919641646468010751903984480415642616387967575874167378776229955503687504177990986303609574867822374747780856689901214937974711260712905300567939025940455651393916247704328382581788862579386806255831416391582405739729694089298868178961096476676485963445297279114746112090154676008407128970731166560204832638689546005578720533259463061672852437297058203020172173548413530368144510431387238427863467602284723432675682154800556914638077667500677011956926345559394681220792414350342080394254279265952045792693104888072227194943385335926391251437536813735459126235709577448830038368085573503153986670014740415492077403362256555460770495523421558268134926219646886963618817332060795097232085152278511934090532511781911534808129977699835912232264577921621152613636251931304942697826976212977225481919812132957253892678070888672648560780912666249576277769426652528305478477559352605899234547114475057483402537790059863100298144119261647649824988293789294353251485869227475570385570660673514297790279312047436467230606421487526090364419318796641864816701771289021032764262202939608078817224426380216571221532828850458338838077276862864452269636805252265790765800031718086016462279947120346608197136939871169519216172068985589605304064520411057592651028710417806358183310869105036048277079881477453251840190776909506829948182242395944449664005590537416218328103088460302048921598212424299359950985789597947308761466591426951957871564462708677037877416712707195646901840083270197912734102341992474370808106747832495691703269688936282046893167592175061424257710431940052808742718134135261380828855682648121814443396168380373023245411050532395670257908678896129443564581115267532951213474320923004673509007394657064432729461603272939138502819628860750093582148530014550300428496201313859119459980765022127034486150793238048432084853366661658150802892807369086306150561328987839912694882869931658703367598787280244653842477913058671800271131190095729279555422247145577052944964594061179817128675998082135954857013756906836489209116589501970697741024757301331131434047414868990529313853671069438069014208575173696232950435029492714530943158790492158706657150889470847573135328365477440646200851412704883765888118680211653749452414688126021654669779461399288050257873112541212417551290117283976438060443656606022215561730805118866379200872083892836621797474836548293896911566275745802439048326168632362481049204938411504693668400448657743963685919663362165860488282252921490506123475400987634337867649306945287383664560261084373371679531686753925466555866183502253862615682476717698735920451082987779635280535863469791405713538606691347980979344376289929220709)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [20770772142470139824442782507384880,170156112898578149606661467508661174331,288959394504172196780884028,2367161405736433252528250470461,170161143778169461150926210684360343625,421296576741541313209083568460042916585107892860413174438475743324,10602349657567156960587361968621489538613628887002242087432522913892417651,30506011840789780536712614140756085,84416120135581175956295557660324184190,658863765047480833564429114803056401858719,2070073923553399467178153263286,2476148492572930182307738697912,421299389349075267984132935474863579123764506285719335492242915525,4197832094177280274,1290506929471498934744806764433229389152551,309521907597321788165472553,25953572505344592733751931045082858511947223675909239745081612473054609762,20771505051339579931934955896979816,29856974733472189069180194777514345,134469569977220532463045815274796621343597138559343,13363075159522464983313602798827381511714918413777169564203064123956806113,1279545450722970522794575584202046189519347,24989077562165677968304131447341556,204716121522546432317279392719275901431,309521316905196859665039864,20771623922602589054087223923393023]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1266296961105620171794765784634004804304302379333325455444298442587504182802855316519771044087477618480900604276181543744990945714824223404902583342563172215593661473222194243534985793615515709192364344251232120675108530333658844940043312667531552463729449710609044454072573814390587970292195994398713388249048479185702634704501289517567247493319810284963322312738519619280904995964769773331033184973969974428695628561815477415819373992400310370067861326070541410283084124909848600233941655425671395715070329614936390074309260430365111197025768644675262601264224929860988501555946154131342438919373437740130956251813913476592667298334133181236140883821657853815054894847248490814431560948414455993127081633005217845973484282111558328879835869869278767494236530042522652621357102592837482431269334032670220028384720375169983444602500109108461432357434003689166170325609029703737936613918546494556306337740779607266696379963031568042277168629010560517939508795406794516813122670835526526375530605473867686582845241972039379508393362393106726536495881741972568012331152424028226838134345254907656819564604353407857370112523768288090433599384978831619859646746078830416762834944056166644829126516873006943723065197682125547797865898462824598834895794005667365276563911054554050826210075665077112139377327920772776674267178838026806892175774865294125696794066523462254622645589442361739881512629585148315034457452330857160182002618359771830661584401077348741043940217187483664821859680279048319888777373665449153986319372074859636218435674884898047054637743539090143042104376723707932332462988957063046881333652107204938088255559666666477738673685368089851481116359530194045406324942348380128322750483926709240480165910913808281135363411055847336286772699156212567283059509228205475156120513196420164310133779185014716407141335936249776736193241069755428338135653643986317957182426167032320516170583436804297157428890882366108928597333005668402002928672918124252427973145641879649125687629210091626124525428045701540838853045748037919718918009057660176003958840621299080123231865402871623747887839263316207569453210262521841859143402638640589144143542473247564454388554360291901057108033216498963304152997911274911483122098612649843373302713330976573754826111353199656672410990493404581422131568594284045240468791583079329060847815559551232867614120425953147382935636282685648635229681706190295490774875929390751930766649306534496245632026493567034923312119801309437462526038550763762558080569881296768255063262584046255181680879802753978812517181511831979729122220649742591847327107944021742773587033637721615136933186371801406830615870275489536214400390454632018164800393064508837157707466064764208042152128734133675668529085958102005983629355410462899727574614118500871534353679833756697919044709013641862597677106926113044463432224199885319810546853044116419131676958588)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [27586226269962689858565979925824039,8251945478917522665645625362517447894324888109,236621487644028318372981568469512667801,29075095441968912056986,162184964378315542895138662998074639003,170160007675944926353579140730567705250,1294232135933490839915449459060235769571443655301193408417226681369371,154870071730134526129472186684343239461,227305210901653616742777639,309521317193286483294438245,28558900489821163023976308568277862,5688997635963381184741064972187719611745162385560984896417,84775302320069925134352934378095560781051101758382,1007320886820101421965167302425823148819377,5689174233956457076325491031780890106848463475391836505013,13805110445077066873386963178194155376239873033729144790603238917602952160,8251950923433851957343039581403487525432509435,11419342833296431888251991100811944911658861564,86969785356984788048951822047630426567730793071615]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 26521067844816023882195865794490851600420789073774903089403968802436472221826132940226212499511098219632057359843077232982898143019032246390966496965285009991925180229543041839170497802087762947811116783544190591943931788888024413532520837819412053922168351016961420164877467311736201443702861689428969470440406408930970177864629278978515514293535031386861711199393989889720064528020241362949101138374574083046503917795765555887943444254819116394585766169355645586844866959308092571702568916375905191166497099875375998194784888381036486541346164655380470425821997401081417941507607161565417019109964079608482259831086729946970791397830380246729286448421127155280800403658530154668024693448659184815793182734859511515188628630147914426065040505376170559246401749938965211072517532209440562217239316027141680776694901252372628537566210182353766561632311082552836711570880210496641901630693899601416166553766634395605405352999194799012591334208581634320154529782100056301778727386598712155039350771139250908430594574795943293607255285560681334472799491924731339305692422180068093922962988478636860868357431324494961311800030768794590309649329362157276046063778543933983635499596688879370481094491320568974736907839029976310079106776148453138455817706500832375277944935412134953270048525215614755015632698894063106539526823400453974545603449431109394544386219343642421016127731674213246115314605141135871186489405658380055361588152298457284551379509332507118118613750102971217759988331644452504163979096333204185696014524004634742851464884155607860105605720654966451535537765970873133553339694178477793578968048415070407759294219168133404178343844170042817405325591254256953395182118884499074561333750230494015048821152723111976583133938400500138004308635001875809138090306250377625123388082879790250547475874061151672828923225191221628434605552187890429373770122254389674335414511526902580957000432252707640957162825754145160353811625104451737864224515310079632661546993093375323382574621835797904426401975587923103618469186894680000081203214085696130357735332936751885007595078648569604444778622619867221770175567511299825550079741132687315668061918394232197641640546051145581124193345497362821221985820741067073815957739805883975229481256790629304437047696119571765562833664374567633989434942149936445497769084344919576355103002217829762394906423996877975855249896434350533474793445386380244201223438221750496549631711439163262477794170956933171294791832785786827522487496290790357310743144869430108506199774660086507408315247008915363206990368363472869232507072248935170168616160289699209813195198788424665638447181391915014051520924403609576755136564547401183711105393145176045023530821668493196774279825098256107659838079874544872484098662437492318864917759836973907141912985907240595835518520694953717843782)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [34643504541972847946087474830394419,95842255924,1617751495939298517451453640104471337655089388371680278190470004360343,85080896432399607344208680686349730969,20771663541514236550072381660644580,20771663597138697861373962836722944,170161468227340440968850270882579367170,20771663597139435731136911218787640,3644784427818549212905823814969,1267268896850983087576964163983888166596240763943752696604614428083515,30830530401702795198805484865242429,1862147413749195516107245573081217633109313,20771663611641675229852597520713040,234618883669215252889764537580670862677,4745255057475715620322058120781881208250837717217070190329891417277795,2156950429282311313344793941844863951127832276822491727812542209344972,21156313021538854591786786098586958142605476431113955756703325329055016300383537096285524484368343912707600219553154675656191]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1086151259628983972894752228561482723794574735826663019950717373675930081543837162392915520965742161401155711069516650043654317978164457802688864106078166617995127056179451384628405875360382751245269925527257381774202408609640978431003621521850409903002441952512040233561082890819269796769463406331518339941862630993206475266021594071383063910116324457834807353889475794637193619554814287407196882435693868300795335433977569072384298344376744271792048679581707560632432490849797942842300290621029663904638694252314665117798352211073138420188250132136700564956820785636466176190711867470462044861770923662759923020688497745586513460814453498213652470715032990613115520492927098023121302626503378953916579538662940377982660860154278123386982358256463785465724443166435547759314635689737255879636682395848647018765948196283679012827244707228342504440782995953937733474045685532626059126938133821102035527315564798409625239271284473804288547501305774239743116457901661256718634822559315708465183026420698666180420575124810131730352428060518857702992297667931220389326996098652374676914840203445643526345538465749835868351685319094289805960441076934792951036191991906646893938243178478916439840294637376723811044009776807759268784791680324938067124071935983768940312439491236358663298274397037668808999796216917661762533999555572034628212468281673614805007276540735185931091923028130733178688127333123729131284369954951303349744828080880965323939483417300761511694495819805440238472586466328113714209087207878733686014976887234573823962847244258735873176912560859654222400698911219649804361963600355826213360488913492643934820043877508611818015044290458898887776575427217099582334083431154410411179105159925541226583381014061245152097531852465805118855615950939725989631750767696193671749263878040072020778348968746508617899859409847881733078299088644842805228620170583773063377774356720010577120302261535333529826508789530122302505049525048059557150461786625977739536277582434886570504016218001765819927730570225812174220610574563706188365105573664002734066053797026952479601567221064074710229713644289829762183684491210984967135065383584304203770292410848993091266020739957643399053472735424174837555991928276393707548565819846229564528956746692884404794925343715407063678192233564063109163172552949549620762129258304956790306256861626836066157924510845446191837694448859846032884198348400607581337132234107060355091731852848728280507002771902135177465907701012260022674557866968012693791094413593448515171240572092571493672547359782487486633976683969092393514239412224578763984994135747390780232515456765560770071872808967690494097380734625451485957864125052933301300112075206086935944992818610391092554035840504002348892172286643547459486304244296218182558369329387412610482784181365877157437840793332272596)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [11151712076953426178616785884384918095436236315,154695910260129771432734883293497236860723019245929324253389407772,3050424500902124420003460171294,691528879728139837674281366462680204363298,2535598632220308038011507197475,696978715322273232442685178436080498787877,27747594198527414205361766840190502,1181544793663738148657310392543829838841390,680631866995914133150873128832839021381179,3451228644365971396440667665253716794873517510363698349664596056917577,265987294922151439010514507,691536856232048346562072438830242864875086,30830520495764186554722439661012560,36454765969963087644242,170160332115212391907878313500628928092,28964152526570973050110250131801693,2179035620733156281831045219935,3050430553942991833956418373217,29074789135630457390690,29074608980639240210019,2178967913803419855137935214180,866419994674821,14936031068509804429885108476349568353393796472832975987552917423677019557239702046368,204061448714277017444952844260740837300855725765685165852056504029,288968249103578110230054622,82956437238,9679155044045136116434819746128889754409289573,17850590534816694935412564659423092,20771544757308350255089959535921015,309373740382834204142870871944411269619750821166234277106367481720,6277796226720719913360741389697094527264685742784938297218,649560389024257834220826121539349949515304957104408460,680631866995914133150873128832839021545357,85142149584033595474822487689098565983549626173330,9679182279927662422976459778988722074249906067,1043071844170509760843880194154552382261374870710240389924886757951062763358450091322687768470,2763647959968374492152078648339249605400257641112143371874872565319655,649560389024257834220826121529675148757478361149261800,4697584687686282254033444490248303737604735839014219223595842744164611370237973489291072719684090964518422527]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 569021104993072435048188706026672753811330467690148655748944929186913358015905303226165126949822851600624543198618370421376517430889186246393488301994841817200764183059347947999657915037723455849015078162437201624386252749418163807550994844538175062290816235320124711405418972270379866765337201670561202161208719779485214549709113289596069863838342432469104585790362676048689487108223961805139065317351530784600325059288858720908470236391613865214151282976925205338652369119684884078070444942447952878039933329910422687704590030005240191899213278538638426650293978132385717196155600062247868010762168972470241450211433868316354251642286198686467414517824515657120111355245831074023057003514688229608098136113760061375785323400221721162559361387513458887441837086205186803053840792947154343980473944581542655208341086391114935921702022666382914715483002465941099810934422307218080237260400733932328640510517075757327708441554548508004211203373191645410177238046023103737133977286217400285922099928057547708350542423447649146510317622205389873764477414515023179082152224407980191966418969582841065598330454584137501721358463882401594588210616459652436748505003039467232687851406510435630233529081828462805874764046887562646555393821098813559843755139959624459422133074748181514535811642973814504722979114966289589978423403156410013213206301343123162162874537739326648758154988783938337955640673558157537166783270280884219499159672338013327897836878994858908326408718539561603420372105806188997035416728375573410339737704839362681942317121670403022393284333938616322942930281785352255507454484712111781000265751871065756296944791464949812943640916997597900723162224926027027860597460207439469829639689905376807294714760901669038822980248401388131839639322007729050049707355487382326829617692391737000453952149797803869529926473419688536335911805797258155046266773568518231948875470168160728386143059863652052182579391391530848599276293669160546269566193635878048314197084713289591034048854438057311177635814709203178881648232443398859231786699528219511761497819115221142173246043060117530748689922752728832767769237953698029311410811103126783955736211862900498326849689945494698985725561512368679360802328837969196538390211240851590377931633912832834351235734107954653762208266728038703907433443340195290221423899555716471651385536630679273737646802407394883816116941435625563627837813626032700084033403923337185415893653371348591520347585880411491758110851660128389227457452000869747779868275270434666661637564832912570252078368759834680548788104470500252060165249094398841727463538335879250254220172962799069492945205823912638064999618302509201677783202414999997719268714309028500471901691851977303062211138358582443909211827936104150996790127199647309964543435342112866973650911680466062294776992516570029391250524255470412655130545751992913643896706891576121935378599598149076)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [298631539093010370434975817,34388009956583444465766,44196117652312872580034297385727684985123199136924822556919942,5174360963117194666684139023187884317865035912,20771623995141681014752196869376137,81484336727851632778955808289993254564726821406928,17850679612090334842163211281516753,18883606447468217736665623629374682996478427121262796828985677,10142403245063541571758180453599585,5709671416650001142851156340091677618066999651,28272869465364173046263319623348511553853236404460570679886602737499130219,1823230599086309361424943079071702622648900506792272719430392651873206301788096891,28558900518836120690575755157490044,20771544740387521481586836091718014,1197937505223938101509312914254782700898696,3486193907448872413047189719433,261155132914114519732603297,4511948259607396294480514131264397697905631904616406993314,880091058237819342120641571336778684957933196989077315863935760669246092948683111962895337921,13418157914145227259278870775860201978711283864503554631514911950234963549456829663703,1600877211285822789898047351393854205360618323105876189283016993241974202890865151]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1204026074609967870250179475247864255570351917438817319026453719466208563064903109183006548444866270777724927056872939165014807194794825545767674061006669544486270559531954553159053405462593895352973271296810801153942236767044992731305902827312183538000647309971935025058900329890910666115476244879490975791112566136253921627518488005832198827951624882773971878419015445109466392747009230265656471120890731084975658779331778103855402538265801554342997951713182280425166525186415045853498177078533937897034526803812171427270010940580018073373604160898023959776734767763690823201323241249543023733548698781829132303730619797714343649314008889211149582429319891088246756541502171700122741781715607137835560009028516829175215557392658612127953158265659442565223781541922863166253924047055369792163135911744431550953871464594295066203172694022779034623397023956743138990083456235400367444502384151827642312401427917050001386818825273251156624860298505703992494415656259936162266074346506955267114400932766676271111216290786739457540664047991139357117529638893400004415163737238344161596989058814629251872611746334843506654644849675828467625533154945950232683671394516137653587527217339828656452434785455346046057186021611550044562623141488539537996503730350102519586013999223807092567442426177102819738584660003572406333337435502916742034575633029965086356850595249348966058689688873705788726004257333644360079782450926655076956748496933789266362858869144630196062823728653327081529440329910779348838771945191460741666005118649174809840581719799799695356348281274893960755678961427553591364565475460823152176481121146114518304114840306372311620376808151766087119820876268275355881760851354985497332226195038363439905587448861812325814556505508973005406202243817231073297629162097462419409599879460270326863126479148791074888155976485596124386235349490265218205659862272398692714090886936751804774741879598829641690363332033964172421509514098868333047449342726633964643593505869092637405118507879300377373439600860276990820730949917935047408856837081095877549886148566208701606055789051128596227519287736262871577790305209424464764764974126142954994137108431564559683381917395945737313578349483726470449780923880829539689501906292270005879659673705672558291933382170992552541097608987882054366506201765986923500750557108800209022082829738938865073666123330652640898251806191408850321767850961183842789141748311702693549717682596697847064666773347718107652523457738012529558113588379710994583517893715834819648459095091621355777262683635708191438656960981500647767972143099339428628469022453150074751156897113885308789298205053009521088347957726917521286113951659818624707304317361443072431313981094544501744196066919130194157141922084841497435657388502554291221892063747107781678070482932806609989808770353718180659886390871341345967697720390306796468359001)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2139382847946568092348486044183,43389632301775704126676149139549322329464463874883982006045208,2535596210234580506016970197529,263305639016185764060753012794253706749638197630819160000177523279,2416724948111604731999782226513,37043296023978259237458,5709671412660775662653551809643870231494183552,1897347483326189281890663767165831472819270479345496279475357816996866564225780366,20771604173594680392864454817106578,159632825838243954883748228467827240707156485958877291226207505074,2535586541190810320817108830903,197480033307438148282374291369898035126545250570371948540414020454,7181536932641046921678070412270321456357722983,204062051536722972450994168100127437146476194032906267993808456589,166215446718335233481429876901308375531873269123333931136790449085,159632825494923049189289746363737054567879262808300773336594664426,2254111490804156874202529509173364601474031,25714000486685465847624532234502408593314062847732858990971890,170160332352998438664468166226475535347,1808408306375169323446745178191225582446799385645247975394369337437220612738403327]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 25332296053257643425226900746288894213772079425680871542017507500527056370616256204060484891890417380423455304098327449796256386596219867832492927371971611190642174686443370996150955681506151854241127604435815865024973532568462306876438664621727704538109232600695531519526907814527134647128845447250183760633583787494034620270440922888681799105696240026448836712454325825725088559930254590674198316961035903761479423235349853438412071283290359860095601043102821253280443434782078911796199915442668596515337366025288696881960759008085252290300904783179687271927214305874437802257646586762766420635315498886749997018367001821477992863366588189652440206216437724452827508433531964429661869387567145000920638934010428628530242495033076396197491638019169659103257416471235759431469520827315538533636243894021949512595374059032916867925734277064612545257609263924928196054771781920819373160337901293802324780234867018463459418130076507697300782740703654104441536981784121496872386179714965023253534155615022701823380469552289006810606323686026802684418955262833247627143221640276513637667361702470791200984009577998367071550337355158511703285249397759804762886912598335815914588475156165775559435587780504916615147548546649428070255060774062107880787142117596302442472822310580604762221195852520581946319866954095000790802663396410882432950878475179988857207422255444223701469191041367084758146360129201777278566279711217099715966862748743723604303252088003580447006093728274258247117842653194697104183935814500952231153555140964804247116664645892277986795257008366163073000522398105584508319278683447010020855060123451629831313879033337739529730191762518364226790656456613914094962181967931824433725987525032914979691751964413107662992291895426259420451446231989012582075003118611882010924282880832295737746294587558651881081582240322809469935458066265987863998685309981866494675663940655169867391159218967466075845086079867078607665996443637039563327519889324273721530301276610861540451531821603547276609362725364501343209502318650955399393025276926800101848700160761958223300217692253013962525075414468410764465407049641239651859419414785655268831905138576881819473893278427099979527087985019002421195880426533097671947863681966515436719167119297264230882637036727010905575539978339650159605657659267499094174523764900478582907017621427526644266596382926511490419265941784679941792051043004157495607568023793653331161694822745508434122223738646801424011127369951234522462655785863831658612286972355612721861697440595167530881611124965959362256207744289564697423246095941381407653945679518557975079627845835362347256299381105578974727963476861752194831332782519176055127020667670218690464355942491373332564446809061732289929146901484010053761378579851567551897848428454094880118050726703702150475971277185168835368)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2305106782966687043172646337932061364983042748575452908633,1285044473919315515213890987942162798759006,1257898213499503969488221260912,2535569614457565370476894112925,5395006938627091488660001431296624598710370755571721686193,3763624253295746788246847114562,199125336997536751774930962324068489467850162294335502777866931539,13805123928341811126178932226101587334537042920191600477556929624021290386,113091575194006297051359408189152081028112490676912639698264639755680540151236,24307390202653031863788036611928392669954236978115082377645513,13805123948087865814033404731961217525225248979984430865159887984204598757,31402539245874046735805799983866274643705875882780388374278380216405526614114521114853488236370872118395759007511065644912123,46408252830419566735446937278074070319800649600511]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 241162738499249385438892568058514319971116752822909560990838002919034392552135859376883688487689895816850472353836749766604873607303843022647796879207336437607596466420071272596652458382463983422998993585730307332156257479882204951208207360960822092611231016684199719792464148555601360881642837387402573701595131854808273813771409734036730099612511393574671985102495294887593146202765995674927377855682963574681508991650277485161441418259506639307336260397305542594542266346134303610603186172584829066271822772888286952067191517695984680095061143712899342919268585028173823459178558041716664428881138872384883182978253211784706457162589699947801005934070555786370920672588921945523801047937002057031762339036147692125955457606647086702357401297415161050349425885930771880944294947856937752479683322466925439061269786942805937120818846655077609808955896819717191170284272872160292889897599468398209109120780507980186647121194533478047792504556307215831254117138247147245565982697186572418572669114870568398958977941337284793998320704925689988312845757076916086889300486674093027439469279037979697884371066803352168632431625352433637385186226285386449816885929115136476821520959228533037164668857235195238263839177019719705892032842923697114319851933993373509234245984609984260865564170516554335310557187677385017690347588583506894397926170211490512830642308890363513595719948844785934335528683455451766533545470744928343559811914095201237187479917393397731077752249629298457028780609833756339127812325793736690802259009578720986252769924073984393556878279724476353890556125377031965792599958469313064751427876325676576265821654137779573091254991276394834256251812583917557814374085553989160535588955080719104179485743772062594885342151744136243016659765740134396832754123105672319295905601193070820180382116845239746272566728430910618850686893922373541283571676014053722759307966712858002651341988169608349785316445027713863058509996376927879754494964795884825801138735813869253783754308722170574775532476788430937327615186145810615513573210856855268411480072496072441133336168762846035917448001229300046829781790320701943764132853286132943452884150423694137408533973674698539315478824888649296214218392449330997600817636918169997010508978686926490673666175395945558623881751509409392036670258590819720657000990041295842074738676431098493590734203927937051576153741034914122685763536309946890470857201714310090991983774148664317046609203244078641052331109793322694939952523610157127929406018805246979343545742188695867279978713335043829173247109868238759738790017870900163069895345107265382844339590959785817898770832204288324660647987176174925793375234750956286900863989650017472126619491266008427625333234286877610277864479838426013781630207454224647651967803644096589193827002710669952148384061)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1685195791631785619160889451940032829934874708069089216339967358422575,2060145019929353439854069304890,1393934830117289168279579051821067371826751,199124935140414071136677953408171717419025185263590905905577872997,25110712048329689742386334991791200565468602292001026412269213,285335421148453955318238879,1938453072505124126963317885601132298522272,1938453072505124126963317885601134714441377,83968790560857883665128205353010952274606923972343530946842283,124961793134527297363079825343017143981,24106424858422922357911343346634366849387257286447832246668974,28272869465352924479953506691419717819206848266242915258930123187652021949,3367337155829680722554127011518,9342829212264654658836209840592815138541645832548680093395,19960030355466986186761991059459800,139219004098505126590474146291579996385255122325241,10223522983585053952924259036188485,1871978128940227150820040265553,42074730924182007070645550754677853325949663108975300834313759459253571417,42076496808920848171038369407336335854737500855868310851210551941717446567,1685194146127571639817744528588153732451156376187639744946683632570338,1685194149743231279257780357001035907323641041756472280609877387268088,1293194748574751534649663531721541836955028850031087615]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 5326074039482830664813699652667605819843838143782664905429810453767732887619919727731175724154414980776222770148147054135222193909276628782063211948925196973291236472388204878735852749882231765076147478643463247286630602873323261596968459207188695644162898550942924051731683650763583353716235006944688076564276650523690468611685854751055389985392540880241577011391049144073952838554488510035959457926823489481137805451571668560062595041843245013565450624081330605084799216363979307308009643580054111012521911301184160493234084525719502873094049053949101367153386463054091448462392309913240960698893081511757651248517829461674327727487101042120768668065863943140669455397021563927402357471706742308118194581670290099705805001058546226224583288441807480730956977467068446226105008439849921850264343892577259915543024054312016953847203004615015798994756450183637592912221341292334212124648090716930430078823790401590488448024148463681750637579657937696790257316485920437962565351167819676597425729862826803802366944083058486999030617592039874170673683277704593818674373618272501885205202363661783700790487896745134473778223031656134687350251840581949353760207803531729303550264006185702512674965034633482819850545694071613552894377203911909554532351094750681341226912809184202385415300058464314297467924066006940850691245174522366378530848027620891931229094176647478257950204177636665671323144034525885177627266118465851488730499393232046926237213176856368571302436446776770851878837733485418900076701737442819252232591673738455107206580553343134465072710443648229598850582682902967240575000963830066474328690697524791086952865968662722470994339066031630782400718991278290366931531218918611475679107359934243689521654179365433638382144343240380117551956376397858172656229849795422923770212885295315416002115221251979125679048677465139390877669797076232542248921109580049796647031877634817752945731861315315451134291354308696647441960947022334731978191077742922304354098869797595229358250865239821346946824666110667801142690544418559948979417117557856246074622189609587126659312273228866246400560456736519230727664218286784558426113237004854137198420805982631976993379950944817436364297850371877023584375657280219754231912569108577025843030006009576351566200441453259109994787576254361382093545342100573465207621593101988151746865552792628618475567178860280542984584982315659617639119312457816311274240822650736705815700152238865172574324968731288901059342353059223013313796410621782894958065802903559647960945917982186687370823804126367988455032651250792018918380172437276516661572140918989179361495239563253166691657272331028503059657605860328905943437416304059166837861066117767196924652673915355826476246187571405519175689095223520560974812156097666385630915982134878840454780956385027313351256565938675520194941361214727672090661050779752743472)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2307751163739633055309863342087,2535598623364970281461831847944,34388009956585592344807,170161143768209113647870513212121174250,30830520495764186554687263879352555,16770982599232943103752733316568403291256148290,3065272466837120329881143840230541714572070900951918203205,28272033641188471046883779439180447312346718403583935857574312680393691463,680645826161727565198400144518654738714957,956092580318476514069955072253947780512200367703648487275409182734982488619372919,170159196122078928687156436324649292159,196323213341972447189772545509824263069378318492802204788218327037677513363924,11596616756350775903916949421491079111055303266353054263771759943509892246140484735458,196323875909621739083896139246387041663821753799263533145327622640002998096372,222558905292477552216812130440682928323544793907583531107909854529852598014463]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 3411610508979498131772257548238072898770899469451288766785193142533992522519183041395608651206030385042928960644006425901493320750138893823167784399275937245730526842652484638460637797387921352828005376666118623587991338129810282485954974650977957796167885948828493572087956757206551133968642111569067019421078825038297967622610675587877163967072744598651765571663456342431704695485215845314351882666392776049938381623671209251428442610627016610139091070035314542226664980777449144072222146822408989624976856615450053418676065375828114410972995429560604346953462028126743128274974335201950746025983389976896760108759572028226184544974650708698337403075169019447461272243423819749236315445445459347119513280748165564401979103079233913559880772454570991741935350268105009375582070023143115481890393775769332144247764021181381695037635667141923218375116294379619435714700590492575573318854512517373039677329847209293355318936629891149636948710782724511310784645001652678300600304027667550676849610025033074425708141385622846397965403425160818227470357999938251595504685869422373046402822989465318315318010930379933657846886607428056491195388529999700868740463591071458565961523588459379187612598654794811247926356612824280326918104539896624737907276708284324291394990323832109566955584630244879498068386941724039381760394294672825099083517499188517910620886973862414752721915675078671269412702851379345434127048891648483398566417122810104777060273820134147334950173577528475155181064241309888424276528259579856679141775831125017669931960151823220918342896850841635558465241924023926330881500786874478835837799238319313185779238634316708079588842462042625939184071026408204714028033887854201848044364919947066201837623741511727333276651811214752092321831232249810531364172068758903693969515622939439305914920883007946817600696120182875316832201377328632358753168600542750431562454185266824727228697931263291765214166329448106425653293304781319844744587294556528134907715923228755229776704749050907928471412073685091763389210713986520507634992772405827552418727634735960178656565536198011630765702959659051299427238843556336213588043009574101111995671086710958655322329824702414378788784473539423110110557101842075459236854386729980138488466506459589954230888045269823753462165109531104020919668359018891956886827220848183959184801846437077297098867765746584922435625051847603790136464817618891014807137290207259849362326976718358534466158976999878167443176273304365673411645542293148486277463274540961287722663068839278697091907189772615732936554785778203432262750036707584766786248888490260307313967209948595357381330675534916407373900871928212398145946026206229605727118450334277604090550309171516225961938129611805016925256910369359607270589319560092649183199061753576104884862485902267127516)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [170159196300359219305725800727160967713,69999266298261258462536589146077162066304651977728591285319468623624304710302905924552554437419356751,3451240164504418286475506887108549209683077802116873597563111796396652,38482907342795542465273844229308474918402881645873335979754887705967617426196557675705529866916998090912077861500,1339510256959229231974047556741453926683552,20771326824241697713866615808119717,5174273840196140836217252664178941299060691882,1193234778524387346019985171878238320725924068076422599656327114094082409923498927,1043072838756163017129442580505342195292621261485952785539718159300878305183876832752646116293,212295199268569878383151229514551690099056128449284173081769825270,709262887919145440082847782788987806283194067133211835382877311999]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 192707603202974193856093739034997637621814856835269574291502666151066446462198249799386441938679263910233883273862539746349999753513137544871398623660262375427733700706906908433729180496343652516117757260768557491498580289772435147251462573264445486928023948249308574452773626168587869496748686887512848761903330359568358077694659359323597012638041062393113868841205187267030321656169062369627382265906048525040508804628580832302114086977839266906886856379972026800087421354957310672556408154513015884449642555003656755051718243158195656908263687719837502524106463062603530325930404796077556787090204633790775423313745190640126567080677707240381904289559383954983846106167784367580718933979759827071149312681926564783648500471635301620362716154163977530655395624478462371379854700017446239426399714091005312345082462147614097845485771112625210455369916957956817260916422947270191273199958081240432240438806534969993031979390764948426402267734425750298288860824600347789479713263820232460130402126544927054190964912539537954389579537741414255127790675780976839670092591138097172272577429230482188815191232935942671408355507462827992363611064402568558050210715888013559107498681913413574568161630011277164136937606389493872459508619180126726588823813826795608929691050710277741383870425853325818594714798318943858063301577423229693003345291709354095892657213528653407810347824469220689352086322110885655502590985559540105317269070166976195077813203354929786528521192470225030394779257177680089392171800386934722750673821547030638755246478487221645090340034764032212891392036527857896691867653686982017232637074639973339958028191257158490546700784896057332647765126462043417804209502795909938909453315395929312059945744786162177476991403149993923919329710702201681824057009808378511118953844789516530283678572443141201826997327680885382992299043857597920108204014442208819738160406897724388126099879724572347818216428866554666107239164180951882457340435437300445440991065741820622523352102818286716580168658190394215941051952447937389287471911403973084364778982755410930511156155712550803745491890412446829456999104400489077532019268081740695855769003937910864063113548812552469597075818531400709632669132329945328166994024774205286206367582393310727988390455653814712366683638340207569551582874229496377745208101616416781449267839173877229341094175196742160493321725985703978096222811737279075895956478685233215231051292849527006921119958857128787272102443480737805246560245259604188116108877551574242079491008416527147946042222305008214637251810182259760721207772020758871466449734997493228762591851020029601585128774390778261143849726918618867188424080190792488483797713970858620072044017467021986581099654759007084463785381015553094550630243536642264976006254212694576)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [25914941316964096482269263995825277868818269362022610653828210,1685195791632006361380517412448667622039489334188520713477194430698620,7409979184101031934148403109586755291231790228398013426380988349478500507188506538160639338239105,23041728506159402168703226862949506,1584732519972108175907804959896,253228318989209752806562236530836001945,1072658424582349537143467203701044407620766,1685195791632006361380517412448667622039489334188520623405201883288744,23041778062447780691442246074553552,625316843156201580276337812179573089335489727614044047070604711124,509319176995279740182114132932909945866015838459692622308359830282074802968135570070974911735,1267796893830737765706001863928,4120019207563023184390914069773,30830500683886968924073866336064785,5709671416650406979207696902906889940396299544,5709671415983845652111005345344592256787338526,43591259803812989513230847011578066496562502293633331842143592,1328605927468720335677978780196831289595251,18824235340775347997534425465771386,265995558306801545015481780,1600825647511020362983173267237955192428121095960109617265794489058035168262116863]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1455635542472709839974121255517673040942534132275326232714562800604221518011093908036346575845704736680314713043730815208114696636285149676119042436764915535728182689969254164405538228758684173567519870050377513193014942738363038697838228539657667250215558643314421618432800775933715427172512118559193109023611643290999456039715763255631627815549242776031923383771727994763198990386740199933135891825055577265389008541007399454850541951265377301826605030816619738086445850113199782865639547870275290824045576022392839028564453799180941808679783027079338991803575167826870109107455294893591205982261254514268632364122715912154887879033939059925508911330170748397595339058988963882495762169165072532545056697217027443905429298810676588257493916094553207057302527349538794482075187653053698128281939096390034308740800430736413549004569664214244740991981186900425240010572689388558263191793718406399518257679354303945157585251686727972816701211649524316332430727182702195750571082427140921110583969492750753928667069755141190245079878425607723080047295725193809888673828849636921651811559098371787737212927339856156113891332956175614230338423754845949868983724342118986318502321700177017067009729926455163809265582271519720684915251790873031889663423864120830890850476899947514226563390117403599048915565754399397848110264064483077650314678661796598937968731033953048573462640507331943103005834856248276936091432011491874007226175099707537504812994638252315619670017216216605208535341935262586649943950248154095603505943979545025350501448350572923680833715648102460682979207429511379238242288628825667029217999765116687892909282497299154654868957333447702087364441629859914561636082202401204707214669396843770192815803680027173317152873513866155796227253257202062152972618041413913539260474967630384790103037708911433485667711980020151234953375037045218861375000463576348113442146186012658003180450965538486374754205165783244328914482922045509560036020769627554230145506879587789357212296286856539593130415239800925552638998306595867461172001921593025382001029877734619829475079319100201398526575813315719031877999876274843303186538824798468059788766376623591241414823698829269633159378557172295507346969346690779198254531922447136959596471744871128059353335791447991265354173944393352702033656705361906779357950746631958232448677356416764070944980363140329044962412412257121478967946484071554858459815155244966047121511023467342503181083658202828289363226933639627914228003806459219335502972212574560953258229819887694435878810927853181444378112501530047339329795061127815483381549178803827105576386224863588943393772117053672366979443141148642299708429623898288090903655886532264364719449396798664498191556968225356406245641681609931319372909814329355596501505393704738826924345220147961847923199560951596678129299314212605085)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [23041728506159402222755220095030891,696981374021534855929305049270319038748270,2139398573428091102713608951551,2139382853850444941256790136611,25111374140291102096269118603416295512695725659443648285267862,85080734133473633892297085828121548699,19797771156017880778713777266513820,25111374134298945160204964653474956283201782552370709799262117,76332622455589916377398324643029254522952388291957735861409705,1053669613641259913170790741251963410240296709375416237,553780513980172237312594242393046687964986855264278449,261155132445660990427256756,43391839340823984407274911095661955212621603707929758970697668,261158970233154638063097798,302797949921236212894149998003545651410049207316282078664901941220,3963579996208330405070577109149560937369473073386391104196507249590457937885210613212351031486498195548297215]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 47885445986881344717401208583354083581395314054748314315684105336464749729970811394770443241004559288808030032531596084094994989028302574236850582250792618805903809077969234071202065143798952807988456438069881447127888249374546748345958952425616430150450402784709322388128079539925731778153068632083596035150050725264007029681090045525191004638737736476852212332227607648523737284658508904104992206701638568762123708156688003614300104367960244220961404776533371202128860605714165278039056057547648188821190927711556439972133333925643811555450672483387820171390695373747640224006907164787177591243198919534339953738069324015969419858807091751721087470304528380302979603664766461329485294730738643533396595256856463631077521829261884721835359395435025730873511999421413508001328577085893864591782188458916637520907556806317536613151919920072862208101222482264210509959685753082805379630802725737247996582788971082578132806089763397681766367136879348892402684761784915551951065952998601341423893762370660337836855778969589019411752503073823452662529976601235005259871985083845270229859163583383706883100595091799150982702153238568275047125766548587869000890369151532276881664245940320578531908155177777318745854244119245175032926537960529171366713163229675651700545276497992937328103177758063050327598846824226395113149911495386463398047356791426723403488454468209593092673040532061383794009960294793078561060494335975248999002015909250256559900611725417593057337920417505354799369431353988088034766129040332337697285311375640429830997039812864618488169242630432949386799646565761679974291251009504129234066084897544913695301140309226478807682793414405112096342301685540111560614133232062493933481476767620320146199654270859326538208299885228510314851820361054750801212913007514627993238164154275741276094787248314135835428727574360977408048350680142552572755744391549976513091775609943047340048705337165915293434621250510035032551714304946413463771785427127305638081607286118736598578366779517508000114693033034755370321883751556636990811156597214150967005437759480742479727072612803172951381130878888650422199932145780880531727748132091600149445756125649577844441578105583321924531943016211805811425765029639891886081505905986646075168596801412706687959658590588079243419997376238170297467455842155617990789942998750730164076426648783547656666189853301892941215450019078661607150043823460800373861205914673484087228943324899983287320968872995613733713187128237171674857507196992246499247016771020145712769092189829325567175612965609982150591336647344858282174523240493173626455143410539916341117919173933584138969601781507045614760891373060394562036336375261365747094557426717281094665928880829230859883623682616600511765560624395763974790530047102455079318489792564987204382639884910120836019291326501227275402800546352)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3065353287878289155125256824030903147746087275076184594545,2535567196014909728527961315559,3065272472318375896184766103523472059981161625716305058157,46381420647870127121394711278617466517308794618787181153086447224482847143,309521021757291680311761320,309521021180690184077531561,20320426399605437814478336211600208812720812899774842234428946703846627764,23964548470710855494243887306882478252279612434973264272006663024152828347,220752525024529306447717214444556106445608341757709298696345252465607234967998,42388365009856058952984241292279078079973869377983,5174360963117194696409209141979780315047680449,20320426399605437888038125461586181281573878332872495307448715861666453977,2480520800733085649755484752700348097842226260182258121348876731570654,15542952014116247660882406464629453492550871500400633742845705150218087664002927843823,15543159542490833511467025045400567325888171266311338840543886338276528669582474500603,11419310158880725725509090808928188811923184127]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 426971755432788786431198251780388240733857760499088751725050009752770244035508272264027873347314423499002453795739555232658721420811671654014533098603073500592841655722274641157626682636703377778538539266293607334294079485686633466336775667229248411529173404414740457477038906741793235697358656891838361947196870689780440050111281682691610579792689709412351724622210911512604593340517579461213739981540714737151031296165032474283587252694442934464635106520995451436710457833603225603560459022155188013576866559488945315904660485822417906385448359521893645478662775034684977381372381088388892313892821800179185431901841427943978888761318946321191814425080692999593736938067769394249844491260876617881698359778470571403037938941063610774066808765361751367687393396390701584770155359431992942891650761630214795226693248856411364094720628070360734116781466051777748625594247647130826794533403003447751116017400342907959519408896486407172955142211701845856100576199836550182662090975764545642351831399887709679259838130591073435616989580031353163785054962821937586911433422644683920324932999549822342301333907173426157753516169865918295756330577449674969217371430033667026322249535813245648407517918422156543460998736030295946179101748454087893519800454432323438079633040521338592014342591231220932767043197232615428239935035305635178184340988498661992012448700666828685909205582403328021215362636027173559259013662345446054047530322362620706506345149615143456595374431368903094834336889390940596237770156746405154565913768367421111901190134312834939030927012229810235757761569319888338973277266456156907892023036238987854851052586968132600451132181694959279439083407843978085542506184745064333293452468915019104874695713000470383149653220627801928473746132108192907461007763351725450823440220225733259739064850937411520856781635432515263330765388903903426125883568083782423248249900926212817590846964002135238031953406341001879058517049154675514220084056383658156409395995254579287647851446643042874560733754877754277156891837052936409399596180623826312616244910257309436117791090994106320595228303027539943273851047648780094343568493905727058241274908353961621131686271866735274999766750202061341053063616895104642506089098105565851511826782107630047912523850677413759026703516352332882598373653731630945907611761820622814704590264396451971888656480549942537085368015142208189639404274183172675789534125573406896891836755615329923662858189643421702720964147554847757964509620711272855669855217507235397289859520130416871682887135155055036232984773937705798642310960344865863070657754608953542035824657227189148139344063495928528697784886713326930692411994180258862494575111626891987210521421132274308014409408478298403917004240549358830441706138559627878623924615272991172)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [20771326816993160454655685795011074,1951196625802976387225718545013,277818063226809448945831058095985023625,83086648552810605845092713786143038200,3065278458994457812895844795367468074055480891329984224090,4512041061309486259224762421571043917481087362160628095841,83085918346450797260202215567088704357,467348404991270845661753634176626712012820342245580135052525853546,233954431960281167643137363356888783809,1053669613641194565661546914716406405999746529715051463,25110712066293737162262401332301911373812647533642369007246322,84416119897899106855491612296965282805,93546988554709709430499544537345808277035358510076,691182622438724158847101073844674940577120482114409525280860953599]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2529951190991383761597988469574599951675584101834345954508099226367409944022289251057630205851143983927766932005107965416779114436465728124733422936493781962278851794501340934736422426694798533255829814869617467655147575738247972630176889003469802802473648382965366963344206093838975277106639109610690033391601419716679743249645634132356562203225980144149728181782397297354602154932699365340389852429906332577273125965529026597259710027368330102268032400502115159970911691411736838717808286407750612134737814463373714001395475138213385116211775997507774973079677552337910748908358658886893865921916509777417137047153038044803183657742510870879125042197316857801568459700008492812612193773195347314140665632735978722837083921941654799777833957822027066867562197287637715927445209654310207311610174334690761869817718798365537257597956577024819408085101471995897227396011428884729804636591431601135493028578912721222975694750638054278601457304207522705055419378150634104920937870977562354256257640190373426615104489701743746325473318318098201161570058105381556340637330680927394839442300445562973962057838670353691497971698430197068656842343114013572118927783894572036464054949248188081334466192698333965984255786649123988570129373451300673241522934018082796181970318284929233582068092565726760306425284225239677007501929849543476904653007500828117714647167030163518365065030355069777458989305864685908215199608819682601761945342539785549916956277460918096035721500449341979445289877728687569277930066422762836087082960733732017691129755640731199971077700658281324539865589625678720736814676317977512110076450993444276671047031873541978581308733532601907944232182928876385809005260808541212029448495803405179462846835141816309831912383212260576474166552629977453444215251555614731704108133437741991504220526060479135088393725495282327503285415457823717712300584601038353689590131607294236682472540938048440987164552712972250565029231593747665266549919155740232937140722717225504483741104947074862438593033404993798438336192490921711328740007717631195369614931282553760561231316126350874796427845758530982718761416402538225007884059965615049320806129966865230154680240415310359223858980692474817746820859383022097269386326645150408000167904234827964066476161306468691489783480492280865354896868571760009816143884819589537684543155514431942845913845808794111169402429232026369869538042545867761249335512656251841064047660942746932650458461408848892870115586095221845172087857980381120220922252526456293618535635099769813547418479682153783242089422847325651786971865677758567124547324796468305222230708909956210395328937557048064144997795178739904928246633624957969044300798402011470329276522178462881767374321666938146871584872318095536895235888254206418859208612395285351557897498185292)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [295012141034357510748789829,261145687928841642823146611,309521316328595364503641298,3763491271455481050865130691795,374178767924453165268694316434392299106052108372303354,34977260815278487690748,15879421017834434877183578920646843629011918335]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 2922038440768332891119955065974726169221982051740896681868414616046445421414189261687431224240653133400936677823013211446288841082053119873928777777932401799001792201763325936953658228539146376008116406406892377486104932552961346365952048742711609537489226295677752286318649154443001584715094121722096218119037065238448238777347010318104039870114891663246224830570938215035783303407789964986783738988625459006207120375270144794157618419579597768529395391984607810658886790514411405122499311867815403768379138173143170554793071579278903718114245569486869073526526515330607995856214918045431128552153631049979465467115273352004859048949291822610738941815277270901740697712137374733226681822119179351842297323100748353509114257126476663454668601425981735490566255071826753450389752320754948409505948712135784290732072902435763464542267935298460430006430131995596398754852123436923915089351839608250469953180967751308491086619962157486745033276211877650450347091929804402981031112644333782464808594444476499525501828087177589652757813774036896252370172566000358461221144319079765474575385464106172568218553220376273049007541381547856362765443832656954556138715626405262163573862533823152867383341797039501221897422908538470918272530230928615638083472863999136064804809858129706469612062577977433285026296496145143907345899689428253257857300639196853088554873798149187680973284637689807935691186238927385400150483215931017657237910045987669359019677117595240620919436264297682349311163616914860207188309848031853351148287990256543738417688168861017296734119218931589984993567734878379160040544223134730890178631301042068578481134069920216878461934244344681321928601700578575812034750020746054433990118830550034791329713608130196658928807735701416651244492304328844891620308657461233927918243319508967520177091918788795034812769435504843756067230018529495446392135605510882455614134173760029675132848537337303883414832818920602106367430325555990787767278714575475068577396984240524609205260504353473431077030994464610432153989360222147241577215860916510418636763557064869391366127514514542107410197767499204148565908268101963544656917496115241015771305587041763230237749609818339358349525473715848558470448568094766455127420190401227576738160209676701177631419176270392410034316225101833673396559898814101987801310365717012105191334855297027277068136893766455158331798006399788903192592892170461402091434757651982835313045706936724347461345396915942760404348664261241613577042429307744769568325353423224480160986396272379671515037230686324112015419552184438526133512440825249421320079211813905311670929878830732636216964883448793025057497661278459910640052722275739542970114492443206572216756678020179557247948429628718122798127196839061947642960174667299873637696783173477889581866556604)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1197938163022808677815123372707486578302494,2535567191292615268062612577827,649561119864279467171774651913153512460696988311936571,3549230175824272956,658847811715105648047981744882722844335687,151275232597508201802004494266165632487642573233801,91515125654945579092689137994660281435807669462666268949076183298696790943055662058462893,309519841453951931620286126,492794154251504423518523743108012861605744311865631937700654123177872089634357420576688722075201512300268,579265416003336250928860978179176371477432748966769645954506972919,170161468227340441263691931287271005945,3208536458371323968935070784617824851525135531593819948404924959842045,18596551996449538072322,1181545458359034043003303061285795555630908,2535528505667036179848013307709,1822400080781674389104430440269,5174322843515676861567346148466867138154094428,2535603466890064579184571408224,6277835138839203726278978996409780940882912530005119098852,5174322840856977451371709639765039052998991847,357111451480912420146070639550029550611730485872118349153607770088,166465043722673780217705570092155467434867030064893645969069921041671304404985,3451284598953793508664945124910465751320721861240863727729277583122431]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1080097363208029112082360510276565081653779420744947891470480097565631414800466075108730752047247883743442489700061937449109114462348439225550182299549846025224469995746286688667671403713667886941826516217309072423979809796120989060098063056133531796001515268907482804064826397227330573016931721426159771051530030231697102538074790881786649638577563624635488790405576261098778083849391157946877785828955338698050651176291624410337952593336289427191908214853265003555615613412049570741662458923177030897729122298958292776276115591318372234952265734102911531231115580297104552755434994504271829034287115391976898489826254868853493483769000999121967764729251055800092033528453572399693428656336612378128771777859564537087555882667670703719160831762416405817738821817857410677706572751841094647414388140791504959959030535344458556923336641196137413761365476089752371809801379928321800380865784836784404494799060889442717691857383786686140718797272336784814930960675779312278201173689873054597060019252312973386135867658009456450427291837845797788184817692767928927691192707672806579100324138063626110008418182203262749154529053850039287324620266544376096685615049814541141658105796504944439904113746933750846159674547805842650823598148339336181226397564889854019680459322115255051391386236373066390944405257735998483879972868889495515099935074753304119495570692732857468143076038411162229017866061248220442322125175525354262261723173391477784222445887679886815934991954507927291718997204053564544798515136265749231805866472377678539168333997692707208142665414220360325297826416758845104193337753179795619743085318594136402833402619645536085441667803302261963180586029324850596439446751382253478388803879451424612822890191238423748600296473826465911465383006543701313147733104281747662669826045535340645802525880947335816862398219770270734042833627313868785524537131148026439227868228173511227668372599061950770191628125624501960434278755486048959248772704518988691455419894574596063587111425284500079484333942472327461278137710910287938714038742988094293482825338689841460701737588305057787172323494563473377637379725613107954791702496920458113249747454153532677594305837725190680837030212086663939284546521623682124504714677090795964717406886069472158511972229706901465644206680739665927980076718447149608364915013019525987016599739190444750575862691587364439435152006429961438097255074699981613238102988131550476418202666379272341944148183435565342134535340676892600647659305537366304028046376065376206660669004643063601930238203429109055643267723752883726213471956207704964472117638460447746024220189004733152868234174149250713077854888896957453611762612293774278379788656482442238112559304764643982599742966704930930387918466270807738090258446629874271806734530411526942088330998050413570997191528469700468819916849350563397198084109889488437)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [11419342828646487454839128468262709872783319138,6277850114117916709369285306512331933640334888129493655653,5397308518758647019055452650082614998029131900,188763438184444053616819042146467864702,3089882205865034220790378797467198376924171395856557695105,7376714400536061446143735680182889708646704861358005515113280061351284272559004597849023500673237,43592706479603566912313137291171696388431838383364673162600662,24795396738501280456919,35126762262324090003674,295012730663685696769384670,1862084285050087471287615643871,278081128415299336834932960,162183422479377574523268365508885373165,10571228424747354662625285058721382733783392498,500954136062493837708127184733071045353716,357098796230815664250893784394463107245510157740565786727593173243,20771366446794585816978292242800899,730409567712768916040561104438254665990005277121863967,85080409535697858171204295729114800417,32468539656637070860594,20771663601974991489778396503761211,35445607746306579508227811994472798185064245977410,5709649621961383353908069061060736727443628357,2925353338320862211192035770656613915945584512111228044148951369277942,46773717442734414841990008381511048096332326429178,49017005383786461817767293029971355504328346892795672257159679]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 463177138069134403892667011687957790360891596496486454491112843056531438242824983354387306008802777697680547592018790773772943455677701537170151916542947874754930905290418709179303996149752886228981378961785319062562265029202187648197980595559820598977411473108667732267142853703551296808833284008414524865263015773758092071459643307791813608072515919240271523747834725776392015518398698357138515733553046205484638727574838288181806958790787289024578749953215683354623379983792377841069341935554371773379364365036866373909770431153237797670420971565222756705506732004344100166893506787593248190509018039653136673192005591760521977410378094333794471955223102833913650180214503910033021041793239369830590864524437073732647900851990542412612049548989748058996365952356269944538816414611744884131490334940545984308008465394179814898385691459858917044958775404708397365414435541500864578008396324954931779575829167199396979429255206034327407002136347572752590414307761511089735277775242802578810461415647828166507014520087805447601773896910263891595955757330339036538054633892489933275929865076544350472278578429200295769498238546958911572861696811617973522158169509880823900528378295132622872947067222005197435804152748021965470079606106872615776782685829947212001769486236366766993930106165279379876521076765276547003339792111449122213722368010988314374658693128818718686163270720548323166522974325101453705142563792836319211633273844753849398398126389032247357097500190827530389367551539295580822348499671686623699340688983659146562623814524715190206624730999253549673785449329526382802748611812488665961507055501528572780372249463567977340142657496234409467523981904727339045552134475905809276739939630073042705230717259155259237512698013751847712801153004381175473212867305591629890508409618591307316147972618856102083074587251590786322468206891144427738207125275344808566157894174579280046836493348244296128172185737152778716326411159748306865720991799686864901505744891995467008853576949544044413926992924489703564917995180106711377724114476884156845366385904467099344134228543543062595356787096620143743152387351385746576833325149482030076253877662433853365218314628268449499371705589640537102704823852354802983254125539093136696535270470186078224326941988019925869710566523743702351439974400684501088804024978706655351507678925977458510603694372951162226440219766867303223344901642157039635730632647561021088665495951980491249667953525196099108978694071381707609283547929937259600106198896367115103053822249621882958791373332269291789228818968664852232650373289672801517522891895326250766587449468470665914917727606324745447173505358629874371218646465349972966928730564148629898749158553102908243821344779504316643823293922810586175486675272203044612907619212854009007992020192670016166673555426817186204277715093098255945)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [15254035992299359008612283017781841,26173686966865252390460431689015929968182690666445142549773994581037310554,43591161643277332927518667964952475610414781499998768409502322,1125519956778724709700121685324315469268432918396297854,43591161643277332927518667964384528515341724251907977501631367,43591161643277333328937528715398326212207116980872827405231035,357099801180097534623509024478810018522091693843520496844037841859,26947343099442231599922721452657646061041737482072537231209233242378101759]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 38116731659571063710982467916495148179107811234453904421478980027274701546057872088389634526266992988324600582172547171890142991193364194846697542688467240139801378612242720751484278357157877831936658968886706323980411807578015410944237555533117569324652181237207949487830790335928737582394127834546266000506982364897901970344503645327566212410697859959570367480085106240974246591714766653786088422296777166426696167606171229101410762173753104491245174159613029083317156439845750575982100730651957851272577038317742246485481065354158581681394820590661212518740973108674675692137994520569045282506810494403552955823931191873653626131475772647403820505579951548953306272978789317876816830415280370821636329042879526610225032903144903508373392475616855048881605316704597504014477848308068199428403490207549834944739582410635011657897500890983354998960570405859589414218901556423118040717552348799553233932142086245067991175552462382216174461984867946103055918115907606656254890889295403727836990362039371421461089773422408537703584079781878988302965614015747114895540290178053344062399392188599827503913780535850907681080725277499762267709016649903251948309949933665487141312554948813340575085375283979968071967709691785727766550428910343463746804639686433491510180145228989982580991597825254816547940251424572072721864942941474472255159292574784720123494522158004468631812315325299035400904708831433650097530522248385192256289174839242044205679414536570251332324450383976196666397334356809423735783432974788447789013111320511911935621746841246597274939963616464721516262711951512702688209617117542530725561283418670352898098992203011434685602401083996330125891774201315489882829995733691443269992606172821482750423511316510653370472525843124069407293247416230542985456116436615757810401655887697545749656428859838063267316215310507007958677717358927321138271187909267381656974418552168488049559524758358676470290041873468660361739434458752891225293332410485718326324743083727033613556654441809312341137384962837946623207534573271440989865683814656188219813315007661967021959124945643249531514893548220835442162566301057231802200822053587425939116300622072210759989347817664680414035112719801795807250926028087055742692402843579691018655792756318679869219747837644786942561984490053180741520524256990201155449480659827443709582649687994472024264388245279608135670109490999717013846654269049696576491616000561225099307471466646918262017128855676753367095558930835583437832232188512407647291628945794036344201233148604206690671644693249999753704089538356767968010744741383656234585722299627825475753951131271263017688701064414518941262873542308896273533871395239070763156529733871877266503993801666316734179939514413301245995234537196072849494041446339393602847662544147818530796)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [170160332214349146885807890975955641347,5321186724032877554628743647996158266032871262930447000638,1198462580962195445604309558336,261155132878006552507343944,2416720112407803767952223397096,25312241389831318543228849164571751006724722445719499907949986,207357881465498161506130732351519161644250441299100493716775921110,93547256359714550323128355225456792172783081383401,19797969265108021131307258585834989,1862084279737208899713297311214,11419342797407276596376876159631574066673542640,658865095573719212306296994030896693798386,17525953121989682695357399925810676,20771534832029731627527569276626422,231611788399009209787672185246154350620252788298936584222011890675563155613180,277153854956348107923184794223523587583]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 3236738632798249176614105685425169213246161750347611569578292392228391869624050927508996900758890550018890770221627036896017359699702865907623990110951576947251858217321077825451458839004661751404251284123209729702190768837889150034955855550588128378765062175839081750518834589382249899525231813874493661536933217536287372179839430711902927232441637073482100168561612163567920095438366044443531597693517062247607657887119535851676817990135063110912068145832948256799555833249980857612744099908169374565295438791707062341281573734637754446572574177122060748451884825063021387268688459701679193430592535828490222190632780917739309812106024411245321827250879773841098308158383363592851526500581944104436949460588533643951911952816717658038621113231399728500171974198141991898786360874241437064096119133389492565975736438485315248441102331874549765811451290396766554434069809045208291837641985563264354592372188910060659542562161918063030024829907132603072832949674525726088609096564100359349038829558081379752689384459147650230407836845757100522148832874030801950650545008875436926042723642254208825896455846747369328777566690283545468606596833626171512017023880661516295198512076565925497010509747340836766511263104630185407989523782114524496453477751562509171993105655856910304362276511786153920840182889277283816733395259017352412855782171145926771952591799450215071572723521431980795947232955656873756879785549270642013455773470888418447273235823662065692094839262053411609216510166860795632951095339189880032543105921132846622536891234995614988672488693646584346354033265838481593500587677586159460479534972136433861123845377654611353456600440107249047185190136987597988723485209775888334917413152888237064800315754339875842207604058909646903129384415662070171836840997562730264646018558059845663182102843994165659035726252485000545092419370439304077376700303130090626814437407488919331146381345801638962629025078675288226841092089480720978590813707047347147255741082421974364305917093628498090876466893402986319404095621108745183701463393219108360648637139642642975541243899047121440126499919047821697543717569260057215000659302997457325868784954447313112705443707699754724894466855186591636080710634783609842615129046174815745555758163085429915647840150178523518113458529111992883909724762042440195726505269975065100479447164241259970791954344236780629642130077816585693124548164044413904656964256476059621931816586762345007575552640912374136161866393774905423873435672607849795847926188559460335904343903006260627754869957380452667128464863366851347085923549645390137963467478594912420433913637385590976375681263289672965225931282456850846848774731462728298894723845346729727274821924005631143307431598194493711163539100019400836242321218086851275020839746695150126456119195624)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [23854134055215091290570261720863703012773600776456516952827704345987540692,5397411977226668329855939218527640992669951719,25312241389831318543228849164003803911651665197628709000079281,207357881465525105019610369490041170450414405958752616845611788223,1698680706902841189756957250913361659801046196286210266512760827439103]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 26898188153179988644053580950177354160399570409985487316640936647918905424168937723293771237108571932468623919877145197465167184326324987794612507810308019581376449406818304875580456817182914519778688669197177649940021112053523561460705644040733597148296036875164205124991032958292297141357212526063475070041243549893622753362781266295298977003584080823937014090751145874646876878769181823912478314076802660827923479709969473871276995128304096998334194962426118337989502138848174749843861560792782036604928649076490939383449675995982860025211228037117687543759610366839543711889377805450262875085087601060819033002152629426023433760898654836973222744628249396676552818737033840046363951570263993189995453719082758918210512898040749188198927503699517058367554086489506042435919593282029834732741284063115953271495399430998193826647785027222842477382125786993155418860898996141226708761394863785618731147081224016190984584709301895927385107242794602082963506423143504236432455214385000646478116558980974729443940390685493904156082434307246672295367093163367540857332262964324860813443681529436099905927315607505376037364218983210769070150434636227581670992821719559044498282967822434258402625232960922851101043208296829567531616608042180728285675813338912369370861061932373581313788424813305356229063832931529703770950180718767493433498385789785097165847645739431779130572687255909727539096185017325060875259320451245884489084646254095026125954846295682190020441062769784376669117761790892178221700212935452410689722285522206752358437783150541271701704340440498851191962937471784660543763047291136271049535836373793322154976991100185506300046901265729771088356629686525454368489711557964983973549314895918948728401388454124485740706387070866425411339785298477892222066391597454943111182261771683765811352948783947843303017436702734743140895624414911542181406983131327706714630394949253776567881511646503767768804736164153896765045242777602863241966744307329056895612567904265308698916531275913047533951352102735941717965536407300254453402149913486024633037626236493121650952000995392120735020445827861211209533390342411669232911427822138327913605131093436575010865944928878920765608339509755869228302943568694364903612837528329608085813140372685031336086843532399005801279178651120154312321140834686562182448674030652771633318535593015046854611409406562931056202901351237387225059033999779607659914273109747794091625074664844579753322326742762930610871897943335524453971178687112515367152011903146853150324843764950208293927744840046022116430491819892367468613111049557798434474961342301995064630949582865167669625107980183848216053942309762949570585238320323302686930246166995270815932029466463214388943017316251302160247700545305)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2139382853850444941243904976976,309521021829408666232449180,170158709324407545182366215014141847711,362206146511438408562769730284780508609030708980246688,20771534851374907582130056791615651,33588581498849345023593161589156005,261146277720231247856036006,309521022099644417903323304,2354194538068224781911961516967437725170429878797265430700,2305124747014106919243639471245709403225755786230955665604,1393962748367845812662584252497439267776739,766339125258518418349693129643087976816876020432398566,146230008974524626888741065815195412724,3383861668302517992733013588522054282715361137532909363176601118992724,265982276867294045696715120,1897358344798257183496933325026992583048493636709528784795619484227630069606148465,362029886192592868837975664052512933344794630854554724396349680095,1637875496128245627315403013884897679639296546544111841348002733471869709070789119]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 29168792444784811386963895531592528890531893831964879495359780014059179984955527656872972589466169389334218403014740449915462321004481420223487650606906560959802969900184400622999865390025094166888564667842777736313508124480956809065425106524567854055981569105589599705922871387421223811081903901794393721268842600689492388811213589281475380035102757708161477423915930973254314476760242780223976347806734608954928279647209543463360963411887920588124633346519934285601849068938216882449676250710016798068452608513817333023364311819929660740673844506871640070032585714965590351998630206099052812999400267602402225326402563537408889999019489394227810061074720897159183968587542797036317097720289098149833408224574217401027486860616231272736083996750577233248700985134205151085952146524409709320901489126597976943793051615714741080172023699768294758938465057538955902106280874522947715931424394907639981303484171921655162914760399474025887872699959636548187206337813635507514767754484299578090805047406488458875042239267966807955224345026067638339905915417395200090786556222160035678497046491097304630959091867260410901545999545121577256121520562526613993552077509071378517282724393801799754103474394918121259348158407767006210570316841269161128896036359472858345594579665024189353167379169024301799445310122899568536437343928852209132628196908597528734305422351944092365065961820538246271539902737534222254001024379858639611293547600346690392973969340718621045178211412022056284759766594823440990138803706338330431447696028198032260155420905749775559545552558874612487611038187840052348564599129804154690914422577116593458819645505220635614360578497725171353340959877904761834202410676998644235450218971547291215187040469994369304512144062143845592370257204842788816735952451609053425359798959638928305312190905166001894640345781690298880751878417306365118420078303372901732508985983549238626742459016736287129343051110991649717227553390956168406047467143841770100468577929530639950344486922890329176263359708142557524839949960658847698537401724831935854275396109898193052273582514131433500075803814763939474313389467877850842223897269221562157598224856367111115374027970211737983607091492272860928520615646160066142271726467316952498176545434758766418208457001996553358978095692397005378408184579271961257941720819034099600983425614988121279043212892035223365302982768450377693383027356502528918804642492545726630400638323965650704834139853130238667437532596720898736232487204104649011560203720004854459990340136804969217433751950688074157237452932197399018660403075686010341611957532303633488700613773803218460590679688509309733561785534416661691612411763950431345353958886142124622438804361428001615104668879331018785189516386862070504661304513723699851778577559416302028292475252200126309857835255220587029403278342120)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [281387298219495473540483264562819132046587123252488872,44193542748481348343349071553920277922736235609202118157822653,22499437726408830544630641939114208497884750901425292911471467,1328619892881912108783016750123855933533039,5394665688953271394585831889446106746877376410051577801594,91514336290083544455287630338839555628834925089153581655807148491650908555831252294462347,357093372373467774247886021048029761490731698540307480014735174616,2582550351455617454374004075298946213074447244372722831666800787440444657433007126111640769429657967344654354170907880447]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 45467663670653346808903718896744910526863525273855394464214699717201134811195896563591361806985402819712869323871077864121711308701256617499427792429654153801731674729673013236849879135958403026917225587621041345813258883922235506878740545701569914335805192346619290635583617979571159829606084059795404708355987151003627679415650503890582739880181934413248355098073889691393617949082250350398603537002472301436737543571880014256651185011363146457950319553229048104967634250866748120877436485933480175540561856543724658529656810381155668759983212386572522352980851550676666784484178481507575636862268803445866687388492878527018395986109906874890369767442636124722897535229673492302501148082106488963910407580655979544816421117907230166764245375772574956304944766634126765024311176374827610890763014971284475034919881959091546472144944244233932323244177064479132267858819446009104997300354850689825910642587347191180651088136308203576737266656689454001799389976804231992980695277817788423076344302210648529755071734049370058952276709286061598364899077370590240391287747430572872257328083742627957214949201018912297447781281425331486185707916541695541577767489533349424059236006989827412002203209098605648798916748667757183358300016263923799535721151458234190925041497326179370089905270264545537768197123267912982774144231262626347192340992507806254753614826426282558457243361326735232949725960046779687050097516156053740658949846469041987521698030010628234176447088879411267720130506861846974560942555751467407553468608393471411336492155929688457018276581339434875727545512726890532657906443301674827102510785350111410326432627312606066763857382091779968057653622863138008266258159966612996204620561231842403345536656168954576862233487536815529196125057502598970064958877847044878193986999805149845618163192860557318345937672860881980918918181754568744138152844815919135656750515762455541780973492412270933310811814604811462073785502811394852494130571841923506586233249930945370500499770246976665751135423742570716627049819420572378942367106723440780280485012391941837684739684306522191101511018813068066220924697291965672747144670290808248109694869675966682414995007567214958211528939665301275519382838666973143338542685803882436226061673241006979543958517801736197444321290870230564817421769644322754746950691239692520624281243239954671984986678075506298008568368107556029287236526173022574968738817379846663284823781938698623855588248599762861978951635425606813454676629640417859940470006121949325706771690249595440006684770930882024971093529676777403229529145376861236022340227454865294426205155642762464675340582269737806345918886812758615954831129651220901278309047354169188517099934693230826132584891101119257961515454225853686950800427398790006550549049641500983088123800152356858190194581546877)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [34348767742018208550999259023846074133377370451269,454574999820965605759806790,85080896432359708217188662077546982731,22717170371062338806881139238268239,236630168396481928782963299904695987545,529850250163045027143539141310318549652038608337661274,529852442415501023497916446837567624076568092236475739,565740710532689272563487655202009989008221641096981852,281385105342613164450353837392249581364527107749866845,281385105342613164449461312330858692392673572867435870,565740710532689272563487764152823147039689892996214114,529829423764713061776954738801452342619008511298923875,565751672508669324603483108304785862959131677272730983,529822846293645002445713896753174322225132677445610856,4305962470803565929,362053187088521665837050978579502583542329652185170140211966012778,28927161102461859163499,49017397430244398254045911419950855392804698300345183606304108,32469494366986883984749,362038523778867802550786658175409970433581637082851872227343887726,17710892081741086616943,454574852319145377717316976,411052636774753270959336818,421293362816406950877983834686739204546868810619259002621308071286,3387157494937410473054398377335,222465965307826231103483256,3723985993964926137249604332921,3723985993964836027870440353146,3723985993964836091648558132603,3763488853161210035821708504444,2535598628087192530390775524733,3723985993964836065257055874430,3644646609242095470455102664063,1267801729533547841065360977280,3248549315490802066600730979713,3367459261470054914375728950658,3451278010906652832102696599638818625889133558639326301379124579691907,3367459261469784698387616656772,2070083603224962338983527738757,45941003082534824286924012886134478965436962642531295772671893935782784390,30506893262560675132521545144659335,85080409377237905626770460586518670728,148219307371725043276661224443210329481,186104982232517322365671068919057247626,30911660032861337989466492813602187,38873021591048567848504082611417878640274131822502471294186396377910766988,35049202246809978369700637818121613,10385831803402543199727897004535182,85080734083956028040732793795911249295,80425758533430589018134332803845352849,85080733846231645060448782714455879058,80427462394501091991190860925938232723,249922448552422044208484159472370609556,696981373615817341632513630564387830689173,2047282288028295518681825068084712668163478,1181524187789909565274829165110598243511703,8385886066379031834405316965822379625117543832,128621779008942860494481291656733814726587444915609,19285561655854897770240159100949761632219602566584223414775194,36963498541809141345097731466675616471503754769716728033340829,3451136479436081678302018541594202269655692367518667139720176356978110,34536322565486464953792,855424878407106,81484336727838340336649520395043401317149887851994,9817686591979443722350208165146077,873017064451550,4144310963842412761017298122170555334799515806933687889376,21842746636452204703202,303472260372298475667942884,285339111073832814094216678,1238086335987229891461845380584,1267796893830773849479407365610,17606389428134831020971256508378604,22798696191397717548096695399411182,9817716302540534145429395420540399,10385792185696870026214208710012401,10385792160306032874743317551574515,2535598632218290407786259181044,28558900509164714133658722028547573,28272478493475728656020628993824672551713347511021004094912989452531035645,170160494612290985980674869525979622911]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 8278750082920465326786545701406121730288929551386928388029107772326676072473172380134859290964707703161115760628719860866387676257762763788052968079090799646867154922568138688354969734929819484785006971430885009712527842894570227321370127156876403742347613096600271598233745126707113752233890395139839832278146301834038061139932964915028384524036260893425787161163662748671610381070043019325768154975383132607419616184605112831640852693907128223702570404706128274796116778916144093847485642373090534317409222185048381162166498852469240176911220212181383304319031436921275852668968705493810561424757588353359919596032689515846740115321118035411388998110912793747213933545193400064643202838270875158030907817379340545383764595685051165420468363896123704339331070977994313967502006919706389764065822234099362517392415892614539310733953187844199830544022130215832466075657573053479570787639516944981627230140182576183595460157881062369839631465575383573902161555115159074251941461096955585995978943490304305856533473570284948550862396338703779367296512575318341481771947925359627370754559309836413448866003205921515386165299212609952069760773622091877315608100569257143647690620032429582920948013514732726404065132757978604724697266885401543755690537011726480410523032081951673304045888536650565595097009452918769600042999178438676142232265411341159731576859663488857697545401343426374646584959711389666364048131859059514396947611683397596615328094454656561397962192893496342877425891076965827390371203695941134406664314206281847206731842421987075859610606023562274012658782521634683883209300142338727573302025454047103799095161311200526159021452961265929061039558295925724564652049188706202416094978555293451154994729518133731940791429674126447229276217975957849338039126717028330368389930148832558925148005752205983094094094227011898140856052973049865478896612289175508896581342583694710845642947577051019950399048563144155617635161531062482160591231166953002814602571365037632331805924580138423117217286738089754217900577385434875526685773684920180605707153831769701756076519178409307812547410625523635441588633348354949251439051335161504945635412865979799867840222397102572402417492243369352254534182051826930817522849321141934053036384476602548508926114375378474135791164084774230966221758328768621715746685735576370441914183339680699929006733677176177133042037555600416727605304722616433882456367040423666191397412456366742577113535072209834638925563581199743027829761892669017250679273517629235498800992547818926745693625886107270979547776532093798562736540636352733574316360698172753555250126492594931090575202759696513160395205210064559086808560176994540129058283423808077402740930357211977562739684279790651387026534888211581806726458580662851856906938692079424448171281395114738313832737594777194235211430118708097939061905701831447266676824185799594613779839551619156028704855294847664695234890083867449505110867965967903851054618345386644315883062714355493900979446226589692774938257573464117463676191223986208239638033354281183578566292835155011037220733089853720573103821414599676119220900588)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [401528424301377774208907916635882837794535329877031674417638436363,295005647204031172940557883,204065064594643713159298548018365755851828763036623698752994176582,20771604154251276929176833787719330,401532843282865889173759228055178480719642744743089240683135004331,151133585647605209122008756,84416120086069619899548297712387518152,631625222361430574600788342186244982861524,22499437744372877964506712931354957458361146484347965903367940,4610120775559215422943034286819507606762545159224706395929,6056952209848760755955770242444193011436442058692759809972,51424322541034702924262030593495884303760800372438236938792918,84415795537805395511755354796714684380,3464563790597755983843004688160178629099643101804005158826702771744767]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 38720596527065659567678344062630539140967885656537482520964986183617432187747419633319297243488436303702453441945583835515521625058206779980260887608352592219767174942480978680022689528620049892501134716291630604230084934418914858801073279910103349270190669901074799490111815253781323521772364651321448011749034905801472112688207309931059623372942190571408220075597095040940972973758397916892094994304236866797257330211465190861223392056894322676327172879553267864340766047316143371616266307566088149413859465147464691742738662037983698476251006975113249900554906027633919934710946531874603194934467151688816712842138358401537745961385336883657855185384426242155362779801970725412510021672493850431750671878634672058236768005044098746312787846397014022749291568661716831522597715463316478760918392843205340175998986861354972092093414563713164327852312727229932793368944858636719863856706383497800042723170227655116882541141293546572158228201434591647385194835915625807937889412032662356526062366223769164235112241757083138852831764632552958710153068876203386648241464868082301505731321603904958034164985377727649873899038194490292457137972493534773529812690141834336518754074280929605523757806019991890855105277118374526298732410571244507394627314528154939349991419073713101222785450892582997522009439396200377623120193628791324947484830901729938329178791507696406236926660258989608672337270685758170771204202529415991762728880381468687604179273009501219316582669277942355202864721160153853220987795479145439384328103007211559195109623774480062349299982112465357198914957841330621874764050694993202892578382196777046885767196722476597209744433910149568575221931034904250060653386264010169604080024429964382903698310667738735296878019481574941642455416958067185319569801084289426454887504419773100130171492958337443782999677447342612903246662797635208728319183732043481792772871975272437162746814002599746419421409892187827834962129337913717531537396702055248380764753968629471847396697312891124463206996220197516746308040149549178936999637229818183120891504826901694007378477761979307471294885546149408971335955646164154015296118585745453644231894524553172839798909135422445552756216248743512500549239008479898728538775321472044298513948856904282696481109622735732047771795022906895811080355045784359269197831320606764650631840204040618046175831991004237860157246310641555890602492163822033704451043752883288458756962790576931757551088509387229124178241650585173833411231855684488734639916079140819798980264021934012286940502992906882113961731387467791022125274461530722290532983614251037398656802188103165290719115141228277451437514486098022796378827247581758951363552798957038463171275280551486308319583281735066871473425969016058431904748220292885595359986137767774925524330321569588827637939440073903803240825129122436371787579442097070737689102832236)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [24106375788631868240048675024588674843715956379485924292194307,2305124747014106919243638578681023050304571388866209149021,288967807390610255246848148,14026033772470057401686584801643473578154779133573706340826399244262994138,3763491271455138766296455213301,28640030157249989430477396732702976,23123214749892438353622262155473225,295010369642523277441134923,309521022099574049157312845,143572526677257799496838896751829086547,20771623995146403237001118296863061,25713313814926811095714573434550510519966457859929710123970977,1897251586707141977318134892170936581062912929133624863961201764872271041575154092,3377253974623127430855205384621,385073378728117823301706165783485634479337686572972127780128059857,157987320937601843147134771741314131313129526009782516893700223485,3289325788390779378280697496721007358753661213739700200930962256851455]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 195035683799918318523269484209468612021747876051215225685656587933936488905236621574581231998244006900129553767889790308040619435544226949991828543157693439662059776328136352723210153109564626442535265245065743513973843932990158492761163550942133642570888500250172288857239272695542818103130730248272089332321625055848918890909320030335811038155712478892547459827731295692511068759816415232782797464090022478659227062897443333538833425281919156778812832158420636653810298110091651055903277356696635209972728949185248269501561266225384926990135079088735947007142121763666725563215789795259863960953721909728763152137495828612247828266552906123817535415246068376709607940488323488700112594539199063515326851574762289384564397779484813585666341074450899018900409552901543883133798229387343419785809646795432362462098730340285125008266294946889219892999033922558838087076342985177859322151144665192143224577049117121317435741603387101013390764694108983407815365499003231372280287455551418891933867321760767975590867100871614418571636252781355109689433837243463771868559655127245875574730465022127860375735647362366156701706905268915273465971896948734859670971756758014236822060863191787300315087430725094407922258571941426820101525395265372530536008067182008567821157152159166199254200372491046953630236460895217139918411633923395637161614702161854583798054935783446384219103631696728487613085601995723187137639957515206247058864602107778616367119024284196390537156119736965381683651737528466845315373382133211001785991599457182392442918180825241535030646378388092855843501867803542054549822421431196108053021490517303628288609635397139488942054787714385944604292112384242104098136716090043051231431294955031342409092988125317593325683022890734822907232599632899052583426955195758911034786373280464466275368145428830885181952781468186426579688084122405171529721185006503544338984941446584892985867658866280399920458373663648279383315861670237467427903319115862181100661432226269932864182065519215854580532806176459229983948580963021179171430061486641292851367679762941834936556334149207795249060899792690661396763063837648855125204845372861617320136328886987025242609874197702449601319521869368604471818958002768679048066451343592209823704174434545531562895353677066156770463881129439063522743847890455365975966829319909510933590839949258431046605595085024532034327488663363894323436874769256957951778712063210312971541994668253123166429160185712430439108106469374750332727822243438323660453898185638898932759835091671251576369432380316377265153593224724485291508344985939651261416595456476421718915832608222173182358823895238880926429347071013602514147156655801468580865343901787033369379270056469296783350890118481973897013946951470369240896167473192884707796899190044463550028465251512467824199663458831536253929636380375502327691175746563316679116307870572077688724249675701676)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [124239058352607228393562359410718467345039623877356,164170043321144034932062507691821134608,85080733895791564791943529023392478030,11419310128965793558600148561277894855741993873,281385105342613164449461312332067618230302600551625635,25110761136082598403242760564218205931565189099627509490807770,205712376957264713853892185902808556093307559496068900415451853811,25311628391617165064567814915890238801278614347850950501364724,15542536961891197879209713499187433999041037357873547000330126974437420462698871813119]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 102705722690415152741092348554745233949689589706103045695892437080352595293004495230361348707674337773428189336906838772439381522558657923267567049713777527756217598901771506398440863349032662814475758583918297463112758419754267416306812714536280425828121123111655634372350483760161156360386651395589281131837628000050842677679661275488032477370614763320683909918822146971764013542732654406956674231813979063327811434320107511076314374473920654767744833787265379317614989472706533883303094107991492348405314935778754071025227446803450943045304114695164862524797121645370097733901048273911568163968592014574088926547825329436918479613179464292147366766071209506307759633757903847547626253107051497137372168652007713996523974636421928503100656754428697794428323996634909148272512130875825165150020562322493847470801090956937432104950456172576325515848948653372046348806148165520080442184111970910991404242675622091759952632469062900012319057707017460699248249395931523563141816055858715544743490077505494015739041030595645014607863067161970065046023119608929899737603631933764670290865767245254271864061390303373212162247639406856294269661605165850350861490778130325973547449047201507094466443899480004046344270536079087634580006224096302285690002653576477627347757818697808551798806992123113736436068781091120909498983095498712855696076310112006728330864562597440842881100900587950509234597191601614022881780003148357371049808805616788833837325941525110770759414178408453070118222023404302944977947811902448325665489171045012028350243311666207476694283536059357376707905074382087118056076322101077461883176516578095678903578453397369858352271220951061112295096109322955276976869556415716160465082009836509581983346966312454717316459013054044485398747199137032616601108539434893820773728828586463319226691875443364821812851147033382378897741293501266633053973306622486705162999639447187263566382815017289315105393910020177470401364118525585497675775151979898392388066370370539972438509402864281134436074271464536681607909343655313821651258648980002497442521666117299320815455646869691972983255496730583942088647684696997563234279816002158383450308472715979272194484729059728535883521083606477573795077581432984916671867650179395889313514544970105893568361556889186362609130359506552103935435767572323889753659235174933155267987688785573120420912091604086595393488985224682207335796262782635100840168368093075263652644293209068728966000495158277096009385084577598612174205940446051569957693397153000647241250532623846008644719607752253434167142727836592647291183575415642172817669686462091726364089454501739909052335788188388855401906642071778188128239895622622804677906655990710772213109888747038019485167622997651415377215540996072677209879790256814629326985070636490940015675894814386363932651266321161506230159750)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [227305209928726561501770797,287377262680096179150741027223536007526426694908015689,144231055348126614810643696873431135395,75531384827794445112119983835847257873112316593721538027648185,51425082688754525937672668098838563460839822127598701329413434,295005056475738919154775412,302797949921236210701273115694455035205048150273083796505044874744,18778033330888549860234034710659606362316928511]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 263832560259213875487913917716658794533916464530647140440880383642706786402894783437947066353930560105734883400910717798781018832722874046462814627458474724770748647213117394161209837307931526769928414616945858701302330692035565735765340716471477184523953422630949413547573726763542187335440958944105119798630853409741295507708195299215349146734206115678285355591822074091219270295783928482103031383768385759833191573045819842657164597124198298369336527167328179823735231933009911003527309063648359881534104068051379721467779057719404236851705869290323543087628816370546966951371613885814529070605651500813714061980398288799530837468626281806498545526762854390840864405439711932255432694241641902955827081381921449025386757686694883769097682180460862243911473100577147259466029470719268095376782280243784345278027722635940827752770637547329016404937709522705329107944410552885314229003415351106476890536454793053834362321799019213501099830205862005324124051639816628398097495456305377137136699623355494036662066513806331886052864229243180382369665094496179956718938520435235961189559910796011902513350673698279373633213691171950722469585963438252911217976669157769374033039154366835973907272940638441352921039413666357811951186083609155310812429440246833882739583020360700734520539347981318763689730318287332053166622911511062353621422188583647147640345729789707706890047798216826185163609841008509889956316161845563425047295388070108956683099274535545402759218061918183447108867343651084959793483829516422556767712378652943958836102284834925397808244971550645525040711492840096794084786548088699300476776779973880640247889638261345298246080855122930433982370229659099713865680150522582546535266359921404168794434974672739865971524102473302950432513493256409020846987253212848026162411573405711121479261359676406054255444271238938799308097620871088687582457498057780327032395871494257996684644393055624173553172761403172313751291941523028939358074135050503706060055359075237095681069878157307465057634570238309685575886610302292636812078262894903156003643996206592883360551444182154174462273323089753515248326967775634989364303766899770403427984677249622037113141604252952041420589896094490304203015526636814041295051639591209822882160301083422440598590699123255086342163955460100694712757088498240795128999037689789449155981427500724321767770415656627643044646856516696319287506184106102374393638899251440175677763861615883757753203280139060427424152329529263384613736625171847406619951881801685022529790180128277965053011165876108182165819375934497785119403473113165256471953524536518999010014976235573397739951890452667743517690134775709310966016768020636494743222793487000266300686436551647704756053622255979527918141681023792161499657913112482008690873469974040224639644291461277123811911897054877694423191505)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [281385105342613164449867059561762088848304963395417934,19285561661843400996812476190656837932703191511404745081386832,355454296598304290413419577755640310350312103380336345542612383570,294996496465969952686634836,3050435389646270299072333772633,14025615837347753812548970665536070033631021345393547025249248139609798492,107432869283407721739357644952106995297521555088951321390845272408920091198949602353117033,28272936899792465096494473698638448577263270307458510358791601102485354349,11415566046932319879763158703655332720773781052047114965943042812176787506440036870244578093070211,11419005194758802229513582847116056747951585156,25713951380969970510184247769963506091844148946808457568352192,1203323529841815644712267478764442826209218,25714073980613239781292916437725678116578838445938232256526329,20771534851374906537031040585988092,51427412279543166939555705969465530373634037916491066345486335]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 38123013637591047598769792363188452766789154345424445121406220876916464772508512795550393516675756129042965558135826230105004170262294222335213845720678195992842712251328445096528899472181085081811112540289605903194340892030338587887094328431130561842480919710026889754869153773159895026114803315681284868047708818659717171991465037589058931697603014017053691289186648314919904875251055446577278440364291279672503211164422396157723802264078743664979660651051558120787008249969241813695157708859065236697205775519288679040865752004399812598072146435785167713955594913877285650049811039939202392077672135585548772869018696931696988137056205734075469507723915056064884611112975461678828794113645349522550265617066131519441477810579293569855308491312662007700768336714370585724079777221791336805134005914199169169239566939501163955550479584256000684971874710634155703063760314807903921700029525998514148965330949751823495555481844174905886800241504484499479842346988581859881194128068558696800647493620517205295783000125655153326603623869488820075205350780251845974862756377668242691098031234273702558488534461658787127626011152820257493040835065849084983620503515576222031902185142433589362162970171981679288353562619130223728797157470374565159495170938680870408744677049175652273910254842695792020119616390369514470753634037162624827662853788264460616569073131296608298165322217243899459072686273616889086756251517255702892867975981553127370954400631989171457514733407662185536419830392874054925906437206036751021151052289529571318165858195090631546701364546414395674749167280167413690226056022056078100971650644677460971550159605231580745506627433024833197529359929075554167459170525580753244666623120585662537622490743934365172769719207364221165460752034430661251352253885693305647293906542928304008457455973543639516755738913939489899155674308284958460137333135803546190254220135780130329304814653461037828535146026953641904882945152054946871433820512650971769830032625901739986793239918242079177332210348964063388897716519134864152602607502376036642576234091470855882629379616040725112011911175646240645503345742350147964069280524256553960132405490993708317315433658346869665913629525970080034221250026180830705674943554963675566848402454554957378398263878134259212770376615297404720572606451203988203910492840592776673465827727359463836137348312288756024552067309194632757271844512623086556401726066001015765114802563244139211325928210344069549422929081821000374716406209356280152472839613557634306033010109539427250750980192879753264638000065795606229359058994847633353679032582377125608801387952560262242299022162192353601599678006556243996892917325765433268991769140523174652768711695520070923332634204633431723052113865414923516340979674117554600934370770716569694053259546307968938774023406501757)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [3451210541403471927111789199135409909026311879344094201984547087874158,20770930606056988493135633035196530,383158233984214232798137716420430183928645300368079231,2965799845562660386591928764040655115277126499058103527607061933357543,1897254300584233478561969615877317802778057224165013312948244807217032642338912767]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 423415292532227046337747200490685461010168140991579481639956467485662344487603861350059253686940407366012784420324037520094720826192944720700524710902683663080184816201440242239486556878216092087589866929752997202821852342645242057272088425935891150329433019863533122393164443343802057270556094498779476957419293410278541260077011685550786566748309212768113341870153358587649212652860652755556580815583673225392559953546659958071041382264171442780534971339782320783030904112985318045025952693269265971958901250750706314076415776934338350641435383180347942205451957598033619439882642404779183862926566629337648949071474148484014606996570428221873967732608600803164622071028697838451706043501388692063247683458021599760068814948319150245663718102331397041152774373769137725640833102856603622071902217436191026725352852266074151772732217433678827989280821710549757839337313345174277203344147584981673776837432849330438622390447904413851438513073930370883165218607053703156042801865129410344263298058848512454843500314692293212677229934100091447700562190278033885296996930989582475331431466944181765073001522257308287102002959075402165584059970442384747209681172601744485363406970901668847785979411550506589732720122856635081410217577481093149806772746732341404218038024874995515389460514989724810757637502807973709170549310579760141377402936728798175436417019490539036686442381448271280228584216812821058442384200107117577123843413577454954429795075381060374682932302239943921503395731145713294666626123272860025984064271084557535876764968510676745033518325510259680022470269719115222391725766765639775787877971210272787135797003216368487397129604111124881873470286800323479426123306258320247206540787289864608270857145190640894538647326024724848380411654407068225458930116436631424937043369818027766197416066313990556519172843963237465468022149179389276861725474170103520053834657747747304668661813920599285616992087715841012217258052745167459489072068156542787706522465022046149420232984167093339657806895080148535285375547211818984973957846025277171010499190895794122626414423444635742372809718823343195647306711472855059444596397479409471610145891176058790497819473039849743534843619616815933974256846363974019307266253023636972697553321433310580783982871610803852574522942642888726780891546171403851893799062659037440958744050275231471114606913872253974305607601646203081248714806850181161995457987848526343076407680867978413900775427692268501094884253970931960668931276484895435266409786640778910839045215614731247942383224020088191041259442685558580254367614267566645828975208860061576424120249388805079410015059263798944474106029387733778862870261883358407703211196838814399601550097322519635758846198959652165317050375999469095880938038000277492793766219288414369244)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [34348767742018208551009162544160357175576563448754]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 435 s53 31232 (Replay.Compact.unpack 435 31232 81417447250275165460079401137460057492163449130714031624010852294770312702917894001666741188473541791730054114241182861600897318310001274885969987120162961669988591544265778308803865338372894431626639361117746826182011276431036345589134787812331710335783545542976470604221171567345762685419710635180031031303237830639360145287569110255833908185263689628184495746941594123998524749301005877673418420265523246348027289105775660082796559734304579673530458087376818649728891243521330952582762725800730921193204599436571260091288313920426716434200595015115596963781648218050208818504052823529836502061869658628230017460086530818840649242554406265347488419701071095414400744509967977366390926272460338792668198880397450266301380711491098524165576581044141064437614748524554091378907200469764538749741016528855104435687140435920221387503813862133357695332234554847995342594869083551825267464567833083993301915081883054145566129561965138469988482813367961997018609145823108101027897302141751712626021610410030017573943998027336734846193002255321685804100569563454981590397869575817385539671735307415742334243369531244385735443589541545661083888411081705370505448939663624111713048049702089641641711748642647201247374432679474356420433903888920254010069583133847493318368175192059031971529116352394458397325909214444355797842642651689073012494449284289478286063823019187381875528911059791683637953965809871240462990955117782040089728100109024407235254276840505640061620052685280356067168242143401777466864564873399057700682733779544053344556206293526023466835208765067720112807236249944350882763862449390905298021215505853566491991556998097987774890820548072589231747749116305683322808243803243995641601861301681443717649338395995858853404717701284389379679323957937410199717032296339700522939349114940461801529457095600522500963809991483517340216984039875524280391526338869007113361697688493498821399022385072793053487348990395001347510498087173816546490282399258941628727468083677213916231757893831441576843209447752331351363088884855086581640349332447089112004792836613559308355114392927566943015244149312356254840234195036559340316633223325014009176894987328439946432876106793381705908184410897075013670129083806108139633658137081144944587201363594550058126580309443567232781716144849267892881140911111498512575318575152766380)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19807342888267637488529719312 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31666
  rw [show get s54 31666 = 19807342888267637488529719312 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit4 : assign z 39 = false := by
    have eq : assign z 39 = true ↔ Seen z 38 0 := cell (x:=38) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 7 = false := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 47 = false := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (19807342888267637488529719312 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=31 ∨ i=41 ∨ i=46 ∨ i=59 ∨ i=63 ∨ i=64 ∨ i=78 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19807342888267637488529719312 : Nat) < 2^k := lt_of_lt_of_le (show (19807342888267637488529719312 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19807342888267637488529719312 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=31 ∨ i.val=41 ∨ i.val=46 ∨ i.val=59 ∨ i.val=63 ∨ i.val=64 ∨ i.val=78 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
