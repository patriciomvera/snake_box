import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
def a0 : List Nat := [39464374272,28589718409218,81366276542467,151735020720132,81367350284293,151736094461958,310099059052551,327691245096968,362875617185801,433244361363466,327692318838795,362876690927628,433245435105293,362878838411278,433247582588943,433251877556240,332092513292305,340888606314514,393665164447763,464033908625428,340889143185429,393665701318678,464034445496343,393666775060504,464035519238169,2911758290802637288882579902490,46981746715,49129230364,62014132253,49129426974,62014328863,62014591008,389272487235618,406864673280035,371679226531876,512417789546533,406866820894758,389272486318119,512419937161256,512422084644905,512417788629034,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,384874976874544,525613539889201,420060422705202,525617834987571,525613538971700,420063108370485,406868430917686,420062571368503,402469310664760,420062570451001,543207872761914,3268289863133344099724308058171,55572860988,58794086461,63089053758,58794151999,63089119296,63089512513,169343313154115,239718501879876,459650896138309,486040249208902,521224621297735,486039175204936,521223547293769,450852653797450,521227842523211,486039173369932,521223545458765,178142090596430,244112788262991,490438295785552,525622667874385,490437758652499,525622130741332,455251237245013,525626425970774,490437756817495,525622128906328,490441517404249,552014168559706,486042931925083,490440980271196,244119770468445,230925093015646,512434434576479,525629111111776,543221297156193,512434433658978,525628573192291,543220759236708,239722258862181,244120305373286,525630184984679,521231601340520,521231599505513,525629647851626,525629646016619,516831405510764,31947657325,33021399150,31409672303,31408623728,33021464689,31947067506,31946543219,31945494644,33020809333,33020285046,33019236471,26577834104,26576785529,22281818234,66311590011,67385331836,65774129277,65773604990,65772556415,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,56645750921,302267762492004626020765834,274910391472267,266113224183948,266113222611085,274909317206158,274909315633295,257312834621584,556419732115601,547622564827282,547622564302995,547622563254420,556418657849493,556418657325206,556418656276631,538822176313496,538822175264921,538817880297626,279308438048923,266113760596124,279307900653725,279307900129438,261711419117727,560817778692256,547623101763745,547623101239458,547623100190883,560817241297060,560817240772773,560817239724198,543220759761063,543216463745192,279309511921833,274910928015530,274910926442667,279308974526636,279308974002349,279308972953774,560818852565167,556420268658864,556420268134577,556420267086002,560818315169971,560818314645684,560818313597109,3723878398533908750322635641015,295011697808224143180173504,398064284766406,398065358508236,468440545136850,2416735833167861125340178550996,468433028944090,130083280804198016664320581103066182614669075943658,3763492480381300689685440237803,36011917996005155180783,28883389355891336869634975299932400,345287726633206,111413072119,102286266616,3773396000105323967916475683065,36750057930947762262269,113023029502,102285611263,468434102685957,111950074118,102285480199,3496097431895766654288593293576,696981374102783361978077160749058582122763,101212262669,3733781917667420008022474756366,236619865813851644096680911161841193234,32470161148251430588692,295005647095979992025796885,39191744794,297431763849446150641553691,19797820673622551787526058064613660,2416739461273719718727813075229,33207976841616005435680,2828570663971066145,112486027554,101211738403,3733781915305948501027127824676,28558900489821163078034899139006757,3486193907448872443835126157607,3477198968457204008,20284875877634163164006128634532142,3763492480381300689685441286447,2069153403848387370242970064074012760346928,110875087153,85080165988320244103218655056420966710,27747505070471363116819264557584696,3763492480381300689674971222329,32470107067667943395643,30506011840789485334709264214954301,30506972598331164416485742591906114,3909597323735077187,2047282957915789238776467919638220951425353,3909592900726427979,111412285772,3773395996563080669823899799885,696982703574168056091517481936670884893009,159525534553754731898718516881628860756,1911606726309908463647973577046,3458977827935523159,4179440331810156906986159477085,309521907741522755330183518,10385811967347694962967165753135456,2466237714718169757560147808609,2972668251002507619,257530126738967899341623654,1137533503494027155905739109601053861317829527347040638,2468265072334999936,3855294611787321729,28558900489820572764194748492452227,114097164676,37339615071768377332104,379621450422038109478523277,295012731510465797989470606,295005647204097169408266639,33207976830610420044178,30506893365324092436534248543588761,30992789678531565498054730271527324,39195906464,319167042423477280056840609,24795162540335207420322,29517817253581004345763,29517817271173190390180,29517817271175069602213,30107896891158669955494,30108185121534821667239,30108185147923100733864,39846372423455736304042,39846372423459494400428,3711348761659150766,3711348765417247152,336089347386791491111817649,26861305980577678692786,31583672463447323906483,31584104822205959606708,31584104822205691007413,32173968282603196322230,32174472690159777059255,32174472690159508328888,26566410312165588341177,33649960036470056161722,33650104151658132017595,33650104160454225039804,43388579648772437709246,4143711926126645696,43978947499132458471874,4215751927441756612,4215778315720823238,4215778316257694152,129756600832457,402469848453578,411265941475787,398071264022988,411266478346701,402469310534094,411265403556303,27452034198080779260368,33650536567599693697489,33650680691583862575570,48110946184425621393876,3855534333513404886,4143764709665116632,4143782301851161050,4143782303461773788,48701314078768254816734,4215848693592887776,200134472864225,472847183614434,481643276636643,468448598135268,472846644646373,508035851194854,516831944217063,516832481087976,4215875087778288106,20771713134087215073809799312282093,2047375332365407694500056957029581749096943,4486062474086584816,30992789678531565876379095108882929,2436561010782828160068721873399,3763488852275532137509664199160,128627398491811972173559147576616383868773358834170,295012731618618168333963771,2476177509891707943601658860031]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3898567560048176542002623665572808380790239310448425051079039595624144031189850804318345425299118903402636318873894407928479219360635508486273514996695907875253610285705554886873702807642259536071705445660566648061395415953716168937461893049796257786661322771816509080108297967399680001941564257034886351832634781755894747812934494558517309534521271405557026646302903977808809798562827374173794247003703361707087322502189333435924304502931007910083516617397928510515139194271022915867709367587801924873395015675264422392747701099171562915660132408148187216649201737545279009385933022722597146340480706696945583002878286425837150414755024427155414112049363963830779521659175288152906957427246517621182627661293427921808260437921284243974636414607575098077543986923617509686092272755426409751738357650523206363625485156919939929967544397318262050832813887941232380792762562820887314990792488655644940116456867722591417337729396152130540692052296837204544987091698962598135870096770212267073968499720751020679151073135098020808839125981434260504641413638686116772041269694722028187576306870648637964091667491942911596293169242246477852762468168619663223906880367196214455831845047331302939395365719921664802553812400238581906733249711992994288524239472579253706732988725579144923332022359198625541060114987519479437606102124008535967179061361617413110065678940971977879513991740745902885464286229150349719056403615627669764396418634948099527107748172922801418019680914507170641713319638589329537957898086537398379504064319880335443923354647621342957939127765164198637181935131512163058023333386902627783191969621382912179905096444203592923681275084483727596224228214549301102600930312042700453108425395332967221552684171631576951428784884081581382353863854056441403705072339820930116628982632881086745922070753288245659567424792000627675871987808697049810618774151753149303171446230038780415954369811644345971473174225381776306143876984238637576279269230194932463087851116602474183550725313070037819885621555179384173848477999976900973009211646678995694505246368321706456377682205372129073053521236326354875319624815769649942467031336331337317722151794829222308487437012039184588439791593505571035417270089657251414044284570241750693646195445161286633922709726160343451852744142532588580285722618224086779856704224067311568111992683567177609497602130999754041321769216365179370337084059635919627185867035496296201540612039145710235359438210245891982930996157728784152508869776769202592072612509440963233043040655475021777106741790371880754477463667917425532161662466019522081065307804702587943377067062278153071327142574916696444684263335187400064509889995509775798476724883891255447761592113002460557093713768792374025856008711790324779993840881806115334862464276512002498627979964332218023368358893841348423662289074391703129797745478629874894411229453324698371145523595865173843427683955890760679776006937379453034912369947641269347790419167646711043822787804310310895429716412139579943726157803874675429706142476382800565617427451948541874195517878952821300934743484675724729858299856537431163228394343335504231036695112721016913834994279622805630729043328276211162141111433884636312120944312416197613821535139629176599705709068053146360519869910813304483511905455544648898597042851745101446508214063267886650332955518199828139896304784920568728845477592458338254907801409768395382370440182178248627556759896416825837375275062353779287471310013954266006524505704071645294074279380887419231876214600299856294450149446446824326959538556817319762653085014753688724007757219554729663577143013029325137289568444904846633673837519745297071098459313360962083266497237816478437612127532210576551290862506205083015772752908303773986258292375854075184659710906937321061701351957991985374248434728346867691330183622844651097872842870038440754977557417619382160961982146730316681264795909136395422119002891154941308765368408229042741995495947506273548251302406379669061806693264693265899704931585763586522446006265822753569157863719060436422658)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2476177509891185314930331718146,2535609505025602480425011155460,27747505070471363116819277444059659,111411237388,4060585995976298829747195679245,4035508973682332174,2179007820014908451136674861584,37635699906033354150418,32027385062549857800724,2416692306082340262381890441749,2466271564641623431916009689622,2466271564641497324523736404503,301058541002038669656855066,2466271562427293443953771581984,3763492480381030438512956445218,459410703171527897864081956,393640733708838,2416744296976998177242364416551,547623098323496,218002235469401622465695805461166821929,3603196387286094379,3773395996563116707417011786284,3981650504696468013,2476113429001218344078231376431,251482546378110312668205616,272039746142385536235868723,113023685172,2416716486811801317281138250296,2846466286233031225,36750256177291491480122,110337495611,309522645467146318597034559,102821302848,98526663234,9087618921352024811394728581337668,23762234893601007637064,308312834257907733994902092,102823268942,3793203041324257920264383107663,696982703574227489305465317472948042207824,2228549600840585645072318108243,1334067067910812081908337646999737256546930,2535609513438380711120369193587,3405101791461773940,4630230433353634421,4159633288820155344389445522038,297428516934245611226206839,295010370129103360006689401,309521907705489559727772283,110874169980,2535609509748563508814213517949,102284235390,301054999245190919690523263,165508440075380148787892417523900486273,309522350427347328759075458,114632462979,2535609512109710710468713058949,37783526058004213338759,28558900489821458225909292165796488,114095854217,3733781919438559667069225144972,3486308764847117339698964206222,115169596047,33588908374265346747397268000871059,18644816948055354893141433898491290912512152215,3050424506805154581182138684056,3387146614605051960193750602393,3773381491076774974126438879898,26612432974071876165585884099515041,3525934928721257509071503889058,261155133526665655663465123,15879486429818457948230325112082577981896266406,95841587880,2535592583753909079911220318889,113021457066,309522350427347328489657003,3783299521305122741461758972588,3783298311640982981925326918317,2416724951801295813707712205488,111949288113,275167477691614204853775309866681635513,8609116764865172951459556796577227566078399168,167502200840368185860295686196086313667,2900663432448316101,3387123645457201140003091813063,233964330687431858985564340726730330827,3477194569871135447,30993988149561577994042411918922473,28558900526089675608296530588996330,10201044684313834153625895206428658640058487630116459549604,20771653708129330552812377542398885,10200936920124739174377453475349781798382444208478866936749,268413411711560619584590768,1916613864160979947011366254238134029816758,233956541588431926896805751359568647104,302259202013680962824377281,45942769036398920028558733366702386534197076731745226530410260032668210158,8631655491926739591741771095038081936063531431639594603514,51629113404246429143470977110852858609409249648194802179412991]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5512774217627010237230655546325080381882030744083905946838444517741302087654457959643145206954736344798456333896186219246699382560904076509695580860782585620648424491878165249078637175483295872983736846607773070880695277275680304594124679296100444077845299357110122960490022450861725825596426104458431994217174884663246683871812453718736168898920333278226474902270727049213598385771901842567590262678491668453992874543730679064898294566194795414939510169455380563547518358392621683475776070311836481080377185584996980124057529977342703852652232213727674704666137751000116121649030836886624066559138731733706100027525722203655628788191493465752489975372917539515612666586675258330562421232425281451926654922861342019881705598188818853710486954385552180842239433517713077850901217935778820546340180147104234932785413878902240165766543405557730972794856975764511942704012918452514546287002958796271485348403450444484111901993104746022521320394885254582587648568317463358713430981908857002764927077656394606832626270337710479456194723781461933715002694055973144317619191298380335332043513704658620614127998847662295200813484983375987820905291634025314717248005615092060988258876682309546443873997760876112288241768351880225638442596970469233121669211949549464018179353273025435190877955153297492187671358283663867995918420650345369113005172585494875648373801640396425924118519440975293236599772881201966216755235712098738365331363763510366293962257625564969439135372584538114892934412406047297873271094643221531967224136625978313040403888708478664624630528352699539826234513774226645317588000908608861519300592515942457247012978152992091528749805251607463191198153964803207419106094043269290083100653718256193505210714063217899699880210477097710316608106132498696769719843430457883231971826724797978707314922816860652607627083114713595367095380545623776979108017183171626591990189724139531873210790868404022985680285965723306971561048107815845321347478283062575458418184631696757838366588864043931046479927628971363489245805256315043934302579496793269453654579832473883632608503392958988304392109402389799691592740173952146699438713857767745967856305161412984561781223245909452589609374798496775115446919655351204048456234683237063719457199611523544385987865166289370972307330606021732479370517086700005608318558836542857000805310077700204995637542972212657669046703941899220390797625640836384181685099466786705816737797501020088750650495396474299360999086381900222570036776315644382304593726626603653882389028308437698429785030241763119485681543596272861618740102082740134026555470114097513509900488033761445160873964530242374514394735480093972272027378851465562204500991880226976271069559347038089564679455271576531535150982431749971048903466942892836956144783954783945800500533421610327940348456460938504226927731074381196632408697792429056641122092269173235655078785145414103176717183534433569226666502105053992119215054057480855740359400439456464753565820973239366708018308973727941575792586265332232690685464511953864347790965240880405508378064514473999020937111853846991836572536479559561111267310403951068272374163434078122547812)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1245233384420209163410147115386387346747602159746061432,93181613401333134115239829275640202555552254432386,147559967137095173201442305608042386572,1911588588438081488895001269400,1328613909733387830807173509676222508078238,1245244711414775735298702212177991364196769058311542188,2139403405146746744934171710894,162184315232253784187805583845217179063,401548915140177492952265121397256261327097246609617075073376753091,6459056585021694144342055286613864642616864335460755498684862247631037964363670525390017552296162872747267583]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4896872855105850068242206834877043725595549706805101256626889650359513130084536613158950843363313429179686722208827573155161673535161776393996754661601563583707524775069676658033900079855134496968865453871670438054958103245272751929142993733417153611179131783053509756575407762788552999052485363767048349656011856947606827294193248428890012823633023818294982316041110607656155502971983909993460932183668694331306197861795606647667833394062668013825473420457520447390322439941105306672679809358080831423654521469184119194420465964184566426739735182505884122190757569807820233618497853499944080792583666438124980113756075378818264079420479307110976757353614697526792261548666395784444239568953883518776571682344279027696440584593136266648940406987761304616947601645699449838339552581934433034045384553881987676658707536890984591385912812010968068040139035220040282330355539479155045556917569815624399749737262350997482246504055278738541884339443000918187461366815137527581593962065721049777407884243761619277011555830971785405534428093146349883385637106856109781640052250318692568786943203071831488915538754514911687967123107464128594296960921111623188494895800950165499389428516760227428848784368468475514940601126747500721829311573201381493588103477896345840523293800183745488505709159428841420122223127558721075823297557438687092094281827100772643084805511108179203219555253543637601992132625753132329840242629504887106417472524538651021469613118681785759384026766348169831493800004667694855315280401778776931443913316558224203481793822618557789699174068250082393137297041498078976983552435655799393140048544651709666006739600500506673958982157151923534120506339760778738873875810862988158171504763320186359193463428588094890092701978841828117737125247545350008037935353103625888748606970113896454235381754536412699214595328213768647332667901777138752669873487998130325610660317481044198942203243069738425235011034773234020406208930621085975901967351571863796328964987914789095586308797250763792222413546877224383415757321935656297085920806777756540137527276835663655182791380554625515229709782525359744729570349839517525943104660418990263226347096625670631348269955139076406987218516025026230448894242098430183906428981744815146802781717596337053509871476164151028197653460498269670940558687825972413342276443124856258645720612264587027037372043516935104187395828882845489082146710368093075406256944712138751302829841487198076562168451568052241503767527632157567281686535653652413611856647873226906706309304301409292857216413076995130172908656336286207140388455870221798188591973120510319997702902961937026693332048059753097542977147976967859374462556377019684304666989615432797180017080263704204342067398031969656196415892697829036811389433260515548758244646613747888225804318937452)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [152007411061373991125329832077501160840332079961632,301051014243997462827767329,2139420336602033732033748538922,4758853520195310088845677754929009047167736545650735576355308787996239,36750112053307322603089,295011697808224134318659154,319361253682708318190712081570944941247079279887644510975262933251118263965291,2179001774795568617424694122092,15254224173691406717715146692793970,308312834257920928134239860,3763488853161065929439659824759,301051014243997454774670968,1393962083753917242428111509763975620499072,110876399233,1911591006289756746950906418823,105504937608,309522645737434884141356686,110338545295,3909566521305732752,4159589762029295949455062079121,3441099793833662098,3909566521306519187,309522350517476503427225236,3333000191993845398,4558164037853517463,86177912472,265987294976232021961905818,309521021829358088429115035,265995560072399538472228508,101558180977295013760374432,2900667845796959906,2139403403818473021456029193897,111946929834,3909566521305339563,301056917958749768822232748,20528264756611389824956225522439857,279293744178296237845059251,2505885650621626557101383456437,111947716278,116243076791,3441099793833465529,543216461878970,268413411801764561581708987,268413411711560621195204284,305890702523649436389349053,2912005025240183189678278336920686158497078367724718626942071224342236,538817878431453,2139417920077911419181570365152,2139414284149948771611616122593,680629206267975747251247172039073990055662,1911605516941763354196464768753,309522645665377284733540083,308312834311913546127775476,355471170134344972147922796399822581967687187746698144250428004089,12750254329280376611480753777889892062681491014311374054696719949012105874859534718782,301054999245184305975662399,538809288496960,1822466579672259847426824640323,3405119357072054087,301056917436268435808065353,152736556182827011896477696010168569419336030361422,3356883641978128907497038225744819032840448940633302570178809159882596,102283253606,2822658050524519784743469717351,696981374102783336583550101968687838140264,4053725690921359209,525612734584683,12982297185222830187940106821343088,4053699314453059441,2139419128709628192471013136244,1355828522015276652745439192563917984012162,2505891693922505007149987010436,409774025950262103836431446031943378884826235468898712482562578321,20203419379522542775383481527211924,646588792559808928584924779441780578139981577059964844,143573906237714960561152654918059431854,181351270181070009876518836,5296933216900342880690011877428846916861907836643370997690,203564637128969566387297645335211763940616532110429858584843379778563097368553,50623845327376189925515133147161679834340628325663167247423471,45610582068353784603399016983554496991156145489688548643471547024753956863]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 160039495284709479486688628984237296289539297317931824254124540591780738206561531986689635807859695611737391645515455742950639461016282110772369600960370574527762105936720976764067903137744432581613196681817442842689704716007805808366690706335363939852843144105165344584584753204248696202544026554147976813860585237599354858161905069629215837910854264334842764560050500168427005029217393171776252718123960237372180350569942702354954348251157482259097089046745531805564857515226654597014692180225618949115037080932322657433963520133061434307826526004155244031532166728269592409294962220648542117110787489203715430719991340896300861492230246186306782119921938458040612945850014345553412158873332348561801540105959872210092479558232153636640797436502704030771465761079375889714697176673821807172420137498697175549411649750672751301398715947170648093106220623347614992817461150588814233819631103654271427093930220284547348312105067141945224470612695052474557406721684408597735057889903279151892104016424207340710478301477835955401660791036320553255533357289136518448134721449891512315812927247495129001616989105230170739435072740683766444980673455878395427012539329206152643748240206482151970984216947863692090987070902202716414596286944537827183393504753648541258605074469760706575915809838957047929771024847777262064010327341960708420477693707025170682070363327275002905390804770499716176627272553507515423787462099405477094470725386014655872731934489116986172340920794662679182291755998636854853598505330325020015026782381197935705449555857167647593197691272454697770330457126985039659562252382686112838296598965620746701926408268088315206732443506104046000969326435180141489165757648821970912106802152502974492058298736008016988110909645397241111436874416434709057277626547206658078236542203027622061926295083933604365739440014538305549873896122997257414718842899697452529785984997531156717887019547873254431027927726552791797887156322792030280236165000385983003965862475285035863484731604754354745145785985745096019815819091789154380692232160899852732925494857349679673848245443958556242517974741805189099640899072112094456070155286459719749226813633485401509562783534224288617844747046485867011443956119749489491413691186338489379921690751579412387772166740881902661418511006294966796080038584736816176835321803222557456800192293936251952713540485344545580826463548937939348155353832874443002245637958471004342049168307930909661280164157135620713994672589548963127599313250355019387197685753573131838556768369261038702145858104579226576788810543183900086272807691273249705689660979561354586867169646176959023833777026800283600724379588149471399066488415272850535603960295873419244196532376538462577824780553313583220024819723396385955413002477498915666656519272121371107378796071028752161212197282399175003416548240253202001036939346359352639394335490254372916505603495608191084228237981875325588075724675028042231501872166191532800224604929992463854756441131402991573676700333123757518527522211892412)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [831964618123278908151124105321,309522350517476507723241578,2828601454055200875,2079929089491877701312470161518,278081423725371495029708913,393664624466034,103776251332241759998686127121452082000767243131001,3477168178373073018,3477168178370844795,20771099036025932394994484458199166,4630195248981481599,18256080245173125262425025298733185,2525703573944166763373861181575,94767061154,696962762638974782824964164994150900832420,101698112430674494945680428375707261156,272039746142106232361490668,115170384109,196327300038625133156310742309500741231673834858348359104080010167404554656050,3981650504697387315,17282197735385591222415653621635382,15744968640374217482894302666854972003862583617,1050917573835961764136852264755159160723786,116241897803,4053699299419363679,110873254241,77050321250,2822616937747872391401367607651,637615173398577977986023307841447210687150041007004007,305885389230775280165591402,249905248999749882156299348689385986411,3733781915305984538622387296620,261151591625702713864264045,18554916981897254793004451798469615983517800814,18376511022304555741844574881851185563831671153,355471171017242011643220165375213035591909266893587664844525803899,309521760131528172884662652,2466271568035752169513573980542,11285532906956231637428958987756595660571416963,16876836768374066806367159872395652,7142931915749186218637517100073949179419796907947153252203349510945682663557463745952597227641324,3459030610937027053,128621645226249741524106803023208291220710279354866,2601945885280496825318601348566177112593449431542248345261041567177215]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 395433469363513762661449044758810851106515839202441279570610278521176217116646977986629149099553220731384390517344614709538304051659180558511045224286761637625954785262712668521383423538324022778985414237009506254143155829373088031936094638728705571577170379118833890869089843926976778217525571793327510484066266667218930123884592667334527524436224397213276328795970454382478078833877311916212114913779428502698032514926291212451607670446086131534205034919000296591652730000716391579897428945903033432807092647741974078959550502940277989721653799784986307137223219023404660521043082895061823672673542275426001118820539218278151447311491741701465158999655034484278565904411324304259042114096641668632689837306158798749279094550807174473551817640931733539052572016686565044295935826803028179161022600112917880897514688051011318353928687938135105952577042673373131537002797447375168502640632567710167721149048590332537099678376011248285709618428565443026725751018155160481334074371921190123274536296204579751900582114816310631002992776163762726191552787282535115298709818524379861268348126100671195892091287844768536280742435389774428096818825553011945196564652113300250054600247526903264938452684476527077161495215941331458720639640639615210513012802647099443513218757573401002325222680187013839884890590920109897811131197691183990280772757963367717421225665930506766769037011251989928819296990247077861456318075708262966637723613555209917600381155981010423904529949376778638113621431758558533896585284491574631409970283496064238986607127116142321850139214275856713975076276194511676938947756406795492482352434060508158696634275229026867648417947947499980643050497764937889404021193257570417114467649387837261567889099002604086983126695299071129557804606484937104006352918689975516371622845803176949538001672184825532537640569606765501158417998773592132088468599270315723014524733798487758136645355788690790572841921304194912287729568050061394485913648188076395291160473242269896910123487058616538602715777565941618426349008579494742323776949957075157163600917298058283668916015020164264321876838425490473376350718491540227262534628157294699765609521774164800454680118131323692320571628825705599318621082390820259805209221083883899268766751040896200892191016092146732159765441107935024918402398281037790556878946012785712380894709808835973817228160310420960947400899409797568908353398282738885755761583349730284084788827766024368740889444128796248974707773231502590277945733186379918449757717965810515957872736652656002697655308895841321289550678480025869462912189553837352337442773888602818809882939428450209393656515915661439071951676954162926175282957460668938206537849855709943909358143413530048812071551512370777980465023546329247251098150305725511081218108424935528591380208326717365466927506567668138834544614031348480529619525966729380882241209006952605)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [833067066423204560371046160525717118556840,2386991418316611182935186610874,4159745713460026236618599176891,77833928138350653030599411169147357321901862984398,4120019207563023184390914054871,11106990824445363494671626174796391288413035226,547622561389275,2466273985887391398776219409118,305894982708713084797328095,2466273985887697643546584587002,82219102192493999659364072259911539739536486701835,9635081746327066922024047902713458559727835921,143574068526733786921160132937176062742,16309028360062847708611617916984087,368636413390518585524351599317748225223959115518436960190152710944,2525703575124884535462131931975,261159709220025824889740104,295009779743183624014011209,1881896164038803480619021933388,37340551996459176794958,646600120981753866925330312444275307998201446103227247,308309292032646041167403889,393664624663410,253897151210256208181926771,2079920626715974224237244029813,305885979526585640750291830,149555675657152117511441879351979449219,20771713123204816301605542233119620,1393962083753946938481796895512651570551685,9635092638687257991459280162681668856546630555,17526111601279579430322238547598239,261159709057744482611534753,646600120981574191853907767088453691063990013300874169,994184969970778692584593701745270446363520743040617096050963404432058401095100044955720489983]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10745329648066477466767852967700757193435360394933563525837294693949603761291494544620215855428544079981413939800610439829920900536647224287298945491942670323967855901572255485784172885935826109039245011088045113225518195699323720813143904112549403744267978286666321475811299005787406652392225192884717359225855651936209897409203918035500895049871841490853774492871526359970005531735022309520816581527416541848627782737089151178841278858777570556427206265779010961997515607540783111436543611512499802548678325211517872905864835882375786074912794072072486364288617824224595065247447711759831140433478524002066543192849927011638028767124131550567566137088417161286711163005136527285782203452132243230283512793915150220524807751632615491466315209998860053480220435320531402647850241859328962081911873390956469065676323303851499484683757015940370505896018199090102444558231141812417514049931468958515347047804599461429965846508300890693028398833627350353525736986192838242198995954376853498144988951322653292685780798069689287264060164006800360507572033168809844437154362764478374737315118854289929121405982320042435203457894337991771686006052674167643589898530761384769142737947625697557041542830139201787701209898673889992556332316585042005734433124507910750879740123209562719836678336177807511365928372493721357404133923333063710142395828726280517732157441405794992633818882601982972285757686330833784396109957705053367349504957439547395225618139153986745921601658278601376917963830806024147558633610987625034150826892276548183810555185995460276671466168135207465405959022913067843789157733201114345511399745123152277385354709186541099745384569282426406719700292906156433028757644214502526263968178244631002862421283171181730591459703122697380022067513200735896154908874188387509560951577957835074945364222782363089926298954617804070626162080671598072526315242320558382680767665722517272136945613087905808682697273695851739395092803670175580109516904415536223988851805088760371328990830749007548109984618611421945471069589414990204931237965341579980344931834182261037604432187345951892073229860643781788085997021733542901152262519236217490037002272778856870836472448831397152987188704709209467220509718719488878019257658236407952981348332197034057899428199383561562907767644832080438193682913379141046717777645365833020817172310588908251062857565154677018716391503100323571805070089726491744985662698030030300650484704412893177297452810743216898271377523347217219061569885890734811983462273343137908182545970399255170514308878007579893377649925235348362869046696519682093438314094411000742732297776539067738041609945086100462653425640014353090534666478372873809792976555821334570342058192483788981846787908547099178203297407118078575497139936336816812712709989056177218616976129698203047019697319183066919817629610467453326917756153443890247123508)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1600904358339723198760031133070744362335664460463374021853189976812357835536342121,89160878097989621955873722949993244981464033008788,268405146561409287078223131,327668424645917,9590137168880978950374483661418164439815986467,4053730089504808228,1225158764619896335374496846147981916020018,9635087190845587020967787425371215587539295544,1225160094902656701037130306925262658477370,305885979526554850129714491,730408836828167566109301967579933023911963176477007168,2535602258555117275268959968577,3763492480381246631094869957954,3763488851832684163550658043203,3783299521305176830838654836036,2535602259293131199588933606773,18256307993497585521232940888792446,673538153785404504243908882099763312165157335126547851,301054408372735064688074125,15700595844987602821762966568130478438345383313,309522350427347330101255570,4486097655238761875,2466271568036058535243105213846,8656301153570334080092175206284900410122771409028934049190,23043313114142156444537213973568936,2616195632574701287774422467220307902902751676236868207740414226566422260382834099,138256263751095364124000022573430742452,301054408678979835053252022,4305947080325701047,2822658046391908618701372399032,90988111940250847388995137968129378494418309389774,113020542418,2466237717670387346902313901524,107434022883898232000563413723958218349811286736167226345114176633109524893295102703050231,5983533137270148606212206127019048185739263993677877124607]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 931697028324097761172065920632781296421377134408850947145042895471497268419135702467984419713930023767596861077043638080081428323324774412672471599516190204966539564036839295701505179079627401524885093874689236773926358591611464489977782669307833267241426503260915708653843477153049241365045261182741778195981504569160078806032753325277813944214571221657916510600242965054624935281035278825551486060584830924720033347201930317709391343986467582608200565531854193721079306267591382355332182833025643104335130415424603680089012040194659458955420285871006576637038997442004987188811426409294894851096552879891956682336877343566347888610907433653473599615292691723738890187488724522130378635542973953396408410311146357315319930530496100042384209562879699436014421555642589263681279476867676872378389304448369822649497848083414117457415161218458310940267259950370050993579175036150532283981834173832439570282525161553769785389527904964500057924311969358625398114517945002211333462025164923802747356998385390356309596874092116318831978804375449560673850308530907048650069025803600489494715402642531160318514850218922939457289051920774641175950801164775470045212977995823079390341313799822014175782936691040936244615498093016955010180626747127251694184716825519914160239167953488213656742130451611567249358340480891681877017395944194615833834809909812782668789610557665464550732003629319320352143370452384752527392227053183683771125285604629479536750815763386057088790137779298382622578244931545592717292180325128216559156099238617558336758566318108756131666536486039311510772371555710531802152363428611207942079126504745966783322516757107948779309649403509750518831655100931590260231666071983017527424487779510180321700544391984340699806291923074672899255292594998957527265023166707977073561318681547337356610870453502019327270381747432631209874970360548656671519861887423257197309295176101567924031030367177811970606771470755518657050573359036586899077191557948740675350787475312924388896499996303383879719526128504671205489213485016352743578407932432333489983531993089069625432103823729188784603498728424907364052178489100979616694014692538113688249801368660736676602804567049888400255177360117285951309700369333583548307373490777008773829318210517122538586517809875852685487070698013748745853338652228298166993674143246260747232526805432653785764313687924002300940144217569424600240561901298085660538603280331552656094143844961314841809481349572282156520710088764676222566945074664180597511302113403988484495977291527192734863212741025104354362668058461674912611151946786779985966826864792867478806320783337572155426039832973611706831841612708602351244709348738703360556582914766437730759162115986935813148176394825109965020215216897814252082378001652569875225676265622358313026009923292557061579255913057927228251447576790089175444829031635704134330613829)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3019869496084304212732183721661587801883151058579127434429287467720204,78928047065104211948418654235584528719202467618479,9679683232072155028434579466032685535258091188,19797543371422103634332423969349317,408130129802363476763176150887082114905265198959096435650968559365,233350430457794278639738632,368636614282267105229157276542481772926601477887499666012466716426,345286650765067,301058836167914263832043278,301051014117890070554484495,301051014117843888650166032,301051013685478532941750033,50021243533845055299370675800869048082107500176744595551592227,345286650765092,229719520333741153487626021,295004614078276656565100327,1225159429233894267728608712877960985714483,165506411576917374084186690055894605623,115168157496,2466273990020489103136084238140,167501226145666956591578086739691315007,673533401898016111606282674950413957795829107141255032,308313423688925805147922299,36159455717450356399997,23855266499693427033447405613347374563651478319492705025059994800910475193,2466273985887697764501454626748,2466273985887697643546584326077,11107099720120176975757126215014334220005679045,43191388912107567259167392963377083797572926206481584919814130,15659604969511309119721916924141555,3459030610936111092,401541883927949558768982812050141819029988339820124448751364743167]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 9358995560381183139535879310591166104862019978997802671859174656752803288431951563929156980974663829406136260219207972327128454882138648354396581339528390330806319658495666050009202880598714404815156455123223086305768350784149445174611869105226839560762695253419997776362031384894849171973853988547588101577767738997338234851951300928581944785574495486577061181314206895503530533953870875367907274302527549224512427479257637477577523952523075315574041731356602036435184922038381748587020762455932879981752376617273472283657434815923582085762107905258288836958124585417208972751366702372726783758489756596598841064878985753570028538152780594478023867961598809270917284877753956302424475071648704968096665017843394216059438624618506547351161317901881222341856149774947101966560092358631725372937145518277867393632821308148735907613907453899911238469293537288671559212655239501685183726567088820646906826430804763926307933434333762331800911192969507623685544952766406004007563245241909681443577882216448875619332949625627686273583450202455457608113363312125720766706485877613615674987344968167697280304685889836274363545683434389005644784717933851568179514265113823180156480354201580182950492203932455553179874875763869623104287242559948417265091439856498497021395950056864261812319277135154897090786504779469098983750103800119233552106934856508333976057956869310530263198775156784156703894869517343905813367613027962536301143807996491963436568690885233062056380389227935850651198243164732506548829009807292803673764334760618235028313903704578904886465543374045277980891268179018865779295531377609001295247642579713329325070611753181235014979276865134813740941921353228655997453703457153820944365400797061537719661198261089548212937941898734770256411453717050110597785008632541111619486226048802910836330405134131470559063720853129856000470585425858812355592513612229507911271932116532283159587984275978029437264843478680768101784661946045346437653207919856160373661604459220250562915470342843927385924612033878861263177202933501551094062620555821616169286674009610248237512950549112974906760662235806499302885951158515804684888221002640291700033477277281149518034671208630437195140716076188830848906676202317001105630126898560726983949594539737677727822146364930453220262165600779515578275978371925564572998633619503704432329064765501728044621336768274145882202332667569241175088316896807346128080969394549876100808156140801438511682319518864773087715970972054079829067146695536168922974195322545564946334693140017310682111411340141840720571859935130771161352057535868053080699085544210257112629511363639988579503825811632552386758597830918576300934223653203100051669562288928865405935175035502292574859163890563846056045390671483727324034364665116801893660331978170370849710341129766951611215601312194335992543547639392903381608)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [49016858192376252274425054976512117237268459900100260397457414,23965748380883072349023613806891774449529356642496577011787708467637526560,123848300406178207365992810127786623723344963956121307745217980759951245291539877461368957,20203399551929437460196598840467592,17282524576943847496705151156920461,15659783230458228753205739786117262,295010370147111160102133921,3356868829423687213159042005091546354709516391765275681664010809417946,27894305572709016051934,1355848462382493110697730643467762588066019,11107110603837383503385668898249786633925468390,2505891698350282099383929151719,754355906486582333808843319396475652886448350284652784,35569466286038946717938,2188929472002876404135522214132,114094940405,3356868829422804477766378747293859572799042681508762517934665900400912,55832200747201812705121532748536914360,28558900526089675608296515823444409,28558890615315806407566541582213562,2525631025554398333770639778239,18256347678913287934654244387070402,2822616933320635788316375458271,12750254329279713666351068318278298734784308299489757037755157991173835797915997970932,37783417958417406108150,309521760077484981921522167,301054408679120595897033209,1219715575246643744396157151532976034324987,19554580360754865369043798095864319]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8744021023001044315465171779568114928206870443401564125238581228629521482306885342497247412680226752767601659799342305193830313543340862137278332010420598273554289092691468555206493065569880098456722062068522208835295764158218362241076982648313232195026224121636046814293335796834625479071556253801299423346657632005801406464893615954940563329801928243379800336772036409245932144184066866596544856415817393112343564918287671106842225058993191772566938822438903402869410817369024683250108097196893460385567723604183519020170031750979940228437572593090326087736893765486529337081620345263152927610165784003531706221737161569431769665195029340126778006559359155191376609269897821829521166979765591197494585153307020885932167984282629715174057544657433186269454842650420835271065204169838632733922514486302677482763397145510882333934085780033951693303924178750486201423019850062666849795777334568251552072631126349639027613653039578299045921474990348267719120727921711275587480375361268817679350840404504212536120577190048850939396131627159108841420901497268945373422829974380143817162132588545539207067458014689723628644372432646661674354053130739705898596659768570985899437459724209365209385435048583838714228328358026922860660907331234645626287575037877464290282308558716999121379020268231787201915131339997365636323713232277701725196592779226822392187983168841000713243662639201313598290246288725684557425815402899000075239668806127840288357384094110899168832921945632543626676887507740436118550326146221747309700049040734032694891733451906946127149212696938614107707049683857252953545107014795025002262616262811939625631298913334372337292133196208531553654921678368123770101934358447995508493046720633210619088999781308463506321998691194168843968562295649091021577684184065231007236814974171370240624065957519577991737353586099994266236710573436859473023869365372977099998490561034861712465858156696893294499544169679962642314039416926516786357289347192906212470664678276221612449576430822974344010002800357476634843636201313116796890173970329397794012877800669770636657287014046726545431240204148389348848381016714036874557187288427480201360949852213710319760672214503542095709964171761510472394484654901118377777084980338233551791074275467594859808354274614056268430554463246569463457998985648748207367838249989809986762793271138438843671254034121792030285733388359405950254165974293234912660856237327634763560830871509437588509508151083061467144729404367023540299262046688657198709257700317046037871083933193030464723441497744758518368082791290628354439608472314806604309562290335288221795752445321136166680282026520442163517318937302552701065342688593294958684811508201792066281429326249381548101670793181141725156955890058732173534323203100642347616623224691028286478178861756315757960589173408048308536323627972)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2831125185037226418785729459991873670000407103053536086265719792476712,301054408534926234663264821,3909566521305342519,95711231150706716507851588994427167427,229722176664692030702527172,20771544739177414800245473228104391,4630248034129552072,3855518929074496203,18824215531317459691448955432084172,101209514701,2228553221272202450814935802575,107434569318843194419228916668031579787377191690949790198451556821662839870126983492281043,43392476823041253859090615874252614109407708946616994006180582,336490557743847,4125695326173930216,19797899898157845330518907764515563,261150558553991390600930028,2466237713389445674113899209454,3242734684593890031,222468621638926662837904112,2466248598445702087253022089970,4268572012277268817378808963828,4100212171067032228439365919477,2846554257901986550,15659842680596105442085650321679102,1225160094415799631510333176904188744737541,4017683700299801350,2139420337929586730020476232463,165508845783009060923389862553092301620,309521760131561166825890614,1911591006289756746950906520375,2505891698054629703074910249788,3138904102412898656251250532858979309158784762307140002621,115708175166,2822658050524411645567264465727,511824561475930613117934250230469743747905,90989360896332129837959536401819945035682081055558,261158970269176840963728199,170161387157154585189711884206973068196,2912005017003767404584509815251729035800103216502783765149085331661743,78930455779747781451159267374923375416315659199420,673538885160959845872619061727133154476644928345056195,4107557767329784772,2822658049934151910196073210821,2535607091896852215377641350086,305894982168248144163709895,11106996268962098216613540993042051249934738419,745385575347375952251954957398470307669795445536072699,229723652836803212342010876,111947457533,11107110603837383295400861818355416198623831039]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1017837612311683169795765692678379149413889920176992215946838634447809316910229846377798532460474848669066251264992988446893204296323132958205904411128770855662414313058465599096736735106759834288905411674689378162879160458912646796478135606483503519829061536952634170637049988880708345852595794808641511327631246127158388247677221884370167734312245202052296776431792573121169594033420745520253227849486160918595015841653855147861752830507024293639288362533712747636833870348004437344605743044003001125300948960738581658921989651800199575963145707125680655902787196114738797165710681245750515926957876062597204611065695556324107349960243054054826410466991520657336254110711730267153918215872608893931027424721088748251433071966759906415503661282972537709364772148945595903683946378010483338122746358623647187381529919875275125940883964049426778417574840292653156272129044737654364204906874203240691287800735575575913837908021205522618789176662737089199335878707878871888640247089445695942980571401090863582730651326351784349053041083831099429910854854043395948140692540948002294763208062772792978964709267101444701606681665631591279201827504059606906426051393617336690010332453378407645318468077374118197265636129039620565314593953252700166025688322584113357421389018505671069716527576996281877422589901159416198738432399253510409774994043338922509704455171116591271169191165065717883062061103250910436614290672641415806657183498074569803115117115848319725174422699150167123262260156580043731994281911430454346052722312056398554296251083271087312006582907080922619802028054612572317658362078161928509549505583448035515521296707435560666362027046953266458312962708421856488324246615957176278530226035076872730557035611594786845010904504157045089186249633624551021812933619281364207108221829096340830112535752316674187444573372400394324048135619900355863943962235897793226200646883731530860455296398148670334321220060282248316725725747965954570121473690236010122142225542970628558296695029438575620099609697870838148977307863549615598128139179147844295647569959208467454046445605367836441267128635629615243907307651918145767577488535842545285834719256898667085850989358727929013396817335377753352823867328452565709880417806634097121843442882995789323358315153564399734024115650960357782018682776525345860472978917381009831757208509091119785435279529740173818630490644152244943099008743743199220453172438623790696895892961673352644970109639007172099451751373489423341855468520057088578668906231861237662687889907950239514432193381469348454511570628292724766515114693351223241533652790084521023028115285109676395316882340328821868498255908483171739319712738321509555453912695679743408945000738058687366433617495406908213262496235282183462729594050373668039362316428004966324052563883587257729029853738930246115585895574258283887337977439375430241835401986401757548075546883502314356002848596054841860139502512631006598267448339144508306999006487124988872886775551015508497153952633741383317)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1355848462382493078051862744572649542558720,2466248598445701970702373594113,3033349469416874182623420708040774750335969262731507881409472736044221,1053661209739203633042326170863596132047535391908930753,5296933206669608390130338323956056114736908967441739424963,76513322181,2505848169197843091267099698400,538817876075745,1555031629845682259181345481960,227993175559849013305531739574790691697495946376680655347125748268079482316017,143569362383708997381947654016225551611,6106108834200333603868186163439019580690151631709257803027,4305911890047116564,4630261234711536917,3405119383649789206,1763016439139185918461793314072,3050432971794649077610860651801,13600283149033817468537047932405932847482755937199049914610590951814661759456671835571,224371028231199681295352824573225859010075733613455574075812385976843896137200,3356918203198459146606343998396149737746082771678102706746818107844094,11107099720120176975757126215014334212486243839]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 463675372884611580416808457822966048491689097149035678496384007599898596577228598400337964761909676049240474974906722681731953678664005726579729753804949409854951376392296132834032275738891995015210237708454258388317894401964429231435259287300209192765290103912564777631931005868904418466146687175416398422961856336889373694614688307955363642801305451260263157935544599002760013289650147687820566609290244156546149466180689917776956489787104519003325318412630056419790709486848231075430746289709560387989644804414325742885734305048262090091513905529925977739956973448357166482076493057721926644408986931567125583545450624197903952461147911058789912674979704619028191414359448163178231823692396908269644468910846500881414448577783448578301058688178316711483501616285369551735989004399954388046210572327632444769669349263553780755333144739588251976842014589301717032376142388471984205825311565774499920735454911111390978466447634927438139590983689080478209035135982021301330577069665981558180978329844866092261697833007336315811154009383551546941637669284162022772888277568606506717307138856771394447012817378902229335404455724799305708432828720419857464972362780913136652866907500099307520665306494304519792333354519638852519796732455361035196566711103553557854548865784470887417230232343060859050310356195028835377614802023156624627662664223682743427747472563530818673739209057291198249534857742225314395614982614594406922224547624690443283620895925122685716812050153834080936837730364051113064304892043401002717974722745902587285901265897922876806883689223242364412709837692692144780823476407233003792896434705465107992871066355743851371528139557204081087144197661415776260758353902487088784393726124407662113965209015875399443044224680153176613438952127554070761719750750182020586614980592662805714814471713964329848056876085919137372056367745780562403781833440461160235161793219514326612543769587812471696215863490710868254773429791999395855739946406417608993222057884584450241500873425469770363636351771895180321226874031143439193550016666007230679003098409966488994947172063465862051918142761648451273067261580928332542723986008394891871296408237486821512735052136731447675324859458775211479384093770688096360412896384238910369440815835909706140400280249219485038724413718482546460038201495447242213772109333699961187168882114557941733885195835027087653360038881357511703306423906328974124227995296848034752978968585696762204107876495265967684564829649487640428800424870027441946044166911042747473222521240396612603246533480328299785606601300570755202140006980278268108178664011566680230064786174730179746995928538601194166685406518707648811715978600572092817843994536082279036673899026458603298226389094067620188926239145330222064262163080915463463893819267051597531179928964420320940044942687936637095923753406749230721)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [143563438998963687932388643164519573402,15659604969511309263837104999999389,1094447126318878267504402848607211696072616,26418385896230087337898,17282524551555076830994255248664512,4486062470865823681,551988664084419,32027169028295203006409,1094411901776989967233770897720114266941388,555517946323592369561934633422711334438349552062142522419799541534305049775096735129394424228498865793023]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 619669371747704349207320645920892039550260038400620069105939906169062099977609487845620979801915805216489279588993774183017245632349023570395347212315508679009036173326183323211901245792659694188182164451777753130189972023451705270739526419173273647979848874109428700564395779327106373232345175485945446546414406097869875487636016723683049078720855798543720136027874335813331711214350238899018183004310086549757491746616468634401095336399051913903453949994691376426859713099290822111517593724853776265984329288245300110973743927524381302048951581379711741194647315101675917993590204867655196076569422854834172685091713988205601550812901608353385502092244209033994622652249954169122067097523593278287290009085238662023955695493376351801177928086561939671673489730420290604421805181242165982222922009659012950600373066388234277118673432136492803245051493057876258388495382301735308933106472825077055126824293199623246748976447296948758866503449056217143591352219147923466360332111870710365539657893320575038582846553101069410562157225593461573735919079402515554410693739284843306718837610390835936122905620035418658080069123695219468689410625085138625593126191502198296161821185375040345547165585092606163365471695273113082421259127935077297298562587688330050082291855341313291208794222110749971467579924364563100817770069877961357994916140450714921051232541978850615492000409717576075716485613269049308282703851701627175388318762724387868503472397392463052568516695918447046561585795296003324536660475026447829691421617320697528790137391769080471156444866872141004635622265904571447415328853208448201288697270599306929816139813879051023334749138049614253961015826876805738414787532419335318983833595627316950417760549983742874588484692177866979564546967131238365791879944106596069942901326417810009408403535457715106212039298767136315569195320502327489619502846063168647135628544379194128216891706967718240645568070141150379675322142660124361906488185384628462518137119639349679119419697969952544251709580359164383855846735625411839311654370126897500300329138984123851155640442279451027050384508988579092311625208378424325305442543508239220150617547792756068743435972288676983052736126880725216705415221044800825025835578613319047149739079133802756890556899847658759266650093338227309946539619937464827661572590418177539321593207933588746565306757054655488419209481020353010811882373047076039031519394289240021921545292253557719053664404338194247495683609332647357065984483188416500385104187619850058639978609028869590288814253015022609673104453421313193094040272752968334363590964643745743570005245446446587082233894239822605788949939490265842239321093606288252439661026886682076967493302851458838752910701944550220643893742892834302531558768582845562322020688491477859263456411664213428371847513255853957)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [305886717450398385488668758,170161874024146978508079233787874289760,3405132584231774310,6815454192773658777480654242359635,2505862676308110854167966263637,2535534550739288597093896169814,4630248025539619159,20203191567123685623123961422195033,301054408372735060392061274,336490557745499,35274390528624593086812,2139403410459409033763667880288,18256308061199202541369406252689766,28558900489821458297999871284521319,111411505512,10036511496778679863754281144069436757753768312,82219102181609616216117009391727182674141669796236,319361254504994920467811148556830303458827874143135165550745398220157485328783,3763604910925408868345191475610,4129922732009773215860739910044,3773395996563116707419159275933,696981374102783342633197795423546388785566,276875892503038181134444959,261149819495113195862010278,9634972824064935018488049859150750190975724013,59062879256646349396522617979260101137523921318069232684855373772845634926340885927004336049627507198,319361254504994920467811139576632511472058988991427750740842526905060553927167]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 858184021220190750291231078516001749973644094708354613334331360533145908410595059810820037011709795249891189295840917722591517697682354567044468272491610642548365129011668751638917040031794625609147099285726266731322319622528990781212407295156200108351452330321127426364846743881620471311603437893655244669469100864360952977655699334377612739023874726065168333440806218624350580677101579737863131903263438461693869881962415399602400357869093388256645458435889631298813317124412937440400858812688287604014425197390087455256513818733567479507600164067901925788674748317777244391513150351331913294018526690861013668459474492531799283366195266035073832933816217760998036860528368238255984870200819870777505716792527380763974100707161074357580852715628079530857126025201928009995473980857116082778582621829008094942108684747434097984048258628873755250483896503716988776983113164952209252014989832442961937983208049592593386762535584063444592318591930165529254776869739223295183513692633422774639279431261649131483053123366583544625317336449705016939450344122649837985806041492635290004169574805344518959497810686106573749894766961718786330039098305243013190614906732705177119770519158292577498050348857169733215490785271766109477889316803560605436342388070859601696815152118270927040393672317336603144554860404318693306146037187412108272258449009724468527087748661870538868253149505602871457621346698337014843968161229887101281804560308253949722504455594047911588167073300874045831145389227699882776560118076249942623477852318392545358752219484056981255159808090034663630540695987656644643636585243722341655320560540349941490242571995205378273259929169083285261108763428198582734296644624360311806521632957767373610514934605986580560708276685677411136389635456352364046327525342957438251071197747444209060553357580429007936419998610895432532957821705550889471789578951802191238496316406616204099289831500281916553147161895429175101682915132395015431966313916189412509985891891913583750439716823698292786672937912210282104790631148540010775816524626930554945429036643303000519559587427348240976935997216791313597397816049876550812290428411845826588799982069415142309123884543814668562823725757683953077700455116526572954560154731282836186498690966674294764705218999807186992832922946120995678405941857798587754347889309238498581178202194140992134603006936385887239888754355108206059180448893765010009095966534942428945334854054269794185769276555289484914451500353247885848581120691002091467664752343890788384558777297628298439720328739191471485397714742843373428039793894352299101119224618157959534833364658186984852236042233753757466571249491199893520791115458611063481387579335312108195031144015841287614451870744513385944644159882966892124459574950372589086536664360703162987001980533363580733525292983542205970879820938678434522779459321372328)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2228553220534314620686386735766,76512668312,464033369696957,3405119387944757987,32470161110855148251876,78927913233435024319456706315469260544731965991733,2466237714718043645774659857211,2256084886052465943816896044655646225953870108495597185852,301058541290275644221696830,33945288105427861023552,511845829367529386793741775046173029706564,646595003584890281666287848731652114410813350121483173,2466237714718043650173511969703,305894982708768070848752552,253902021222753659859348393,253902021312825652406758314,3763492480380868238557358762924,1355837164674893790112799636849257806343095,464033369762744,261150115777978264850508730,646577465431437839640085665664445209378687309895085033,227301668694507496554769386,301058098532389076026010604,123848300413584375850456494639065193551887228878597480889603281668425168525620104688479226,1263262835733451994827548901079417650397190321186974719]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1970639585438909043844404860143056626699747199085747549631798465515304585048523189270484036203055175459815866640202868148075535889023908757345482708180632251806529366086578283285543991682284258870281021613751315059387764337446015624483092271017587459722186246908930418133623028340643173277109434997114978249803592559893888284807015563162041356246009495033632543790987293329202471475464353237977112539370518623413933244822774563928938844319057401261653965824779367909504998618396511714888281010031022819331691470929860893893945531466178954588504053618937384126482764629669819512258942752667124990905807367931593311666627963220730240046611493777031757990283289069550556955860357131624833532224696933903316578855028336054909429573116973519636082629987896192179851711926413025710049230792999651811091151643744599001074468868108368893498861785679768708951056092926046503152871536290590179008404119090491596238328420990274825311354502325974566726480007670535237607113010057690254607847475698520531590513071069616996054334025500911015726310475927415187679346189986484851889348069981645877988038857960638015768888182305279977971110971126203133697735760005212677556402101624732706360021437019554544277961373895267531893390145180772754476272035549306047169857227215300919542892838003100917464418542745545668384197978593816491324332752053220871293873194279687833584608860170762265552547231127247736306102189058672698158968132132977978775206356975768272539702745944693557412060027526195314266230625336637796540644928383084352849622322894890618346490126193340227886068209602489091006465279781233808912590946972757105120150745445275854984745672363478436558363475887476598885669523724402201424540872128961396451056961650736849789619284088132636040116848338941608008675383944338215111682536600139844125431811332407472286603596822692303899164967951871004831128708362381880649408509175518807235331554768060006258676536140509777300851620019136063479468562319492451927584065914884761457411506795974274997571461267365261349501561862376404918553377898099095186342553756547272423966295169191539397394257634374742160556668673053588480753587774849622028164821920778130093048488070710064005993747249476890362533311153890958496078377208591760249208293546607107366671376188913687925019607706701596782246393561810865486564915830675725052776370450147441286611478871440355476270056110644491767152312248825094061965601910528207480547710124665136364911157784133663536882239234178231459211291588406925361225980443646781933924135698760712992290248127433567549033798092057115916610203047992973391494420099625481506908172984827858307921757767315480765218310631492255744262406028802774328566175738319009007862983130564575766538778825525936245021087949648813604540771720349883398681007227553474362000717563245393575719149598401508324045293679577873)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [85080896432395980566785874392474594392,252578308395567444243251493329087114338,9634755033375296803101163079126612851057405168,336490557746417,459410703171492704633400562,2228553227175250637392877235444,2912024771294110830570579026739179875542975725289162046960343269420295,3518536352332265516799933569131354422270040856472310666882802367737116,15659604967093457588403105756785951,742381457304251498225043533192849898209928441814494618,305890112173789270858411434,253902021276796855387794859,742381455520175548788981476823746194416902796461911496,23855306954419955030762324042172884756542103218139541059007033445839973854,2911990207663667818103664128430623274686440861783692816236665123286527]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 62556141481333397313649046913566020026338871051814756466120270588028434767567989188330800449944075493594766908053362792761676341060310216753074210990116344421275588826122792971195184406706462805712510881284610447707067764132849203595752267607561308839768481818827763901596211081953031475003697511512205098224761915350153502944143280696209474424662828250902506908455940322111657822902857572149267763175384206594831443111753160934106761024187685969158914650208360820538637538809771171106570443120351715013770955254036792963617020927827981783009570428467367186278653304722403408230288205032390350327721031683722340726659690988974831654280558881887044609432662136523041286717501763144667718827248976797957094760410730110075500972097339446671443628219969780507299833971734810747814822573559081452144742819357408935689974297519877652938208769341168339302530855612257089401574429332660527902686777313128583685127418650010933386287126950911141425276564888203270648433113734383758934637726274395369553665390697166765254318434779563562487516007049045420364769172471811815454875540026498572412323388162838023343466261522533842096777168174226990849139094313300723451905610312619718818035319584257163438103568241410088414092352868282371848937922168544305515089551630319603656672428392303292142808493804856393360439493757097386350642414626791255236103745557547865835429575581912788897759304196917724240786169543002326786710080623576836606919326337569887122524470506421502163395495211351820530936397370781097569284884729545570851961063062856134401504788853130942021177316397777881932217134149083645820305165259362281833506986650875487445984795076897028106333027026860763766351986426410469491460033251423822428866915969572634451164696257117662291812441445968599005894835640078436261154539387104437462011562157494570100421174542123097671084965927508614658392954259075285265954627764998904931118309648058989473911887089076982085631704371698958267369931397412414747440317809245445115008523621385480244156286759544048724871116718214681135389229326003954477103903526840597372265780651421283386430663956007699560984953579874756298481986394274078514103094507780646354917310153398540842212567730442490384137601466689163918644121339455733498701023707024696340735603149590984296121250312192957197218948030299481102525993530023063122891897975354818987156665180776786969225741005737786998244298935025027339527585058445933478345296369420982383852590131337364784472216392683520835765710517869629100628948063895981868364517467880270337632648955639457040023948534387042152599914952028576152825067647350166435889292550161705265105004188155052107078692952974938350322408903913656781150818409344070631426499665406327673515154945819002800246541867446063760748834850545895020197576658937857445284)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2228553227175755047148752350742,308309292032635029942906391,2505885651211994240328923131421,261159413819881673613487647,4540037459091304025,11062345736024024973270283621795627450918678203,4630248007016656572,336490557746877,4485992089236025041,301058098586432271553441499,165507141783267514213567019254441717511,30992789678532008598214867998977801,5296903290827619900597214397337753356622182637959785918257,29517763210385475907519,9634754992831895820339278395199798576383438826,36749247195020614610925,301050276302176912354684911,3410843027421560672801064376211337291103917245239927883559807377125375]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 15491749214024882331781272740324252047378234999495363961379799772753676294383505519589478224875996391116735637693800882781721204455670309766958424496437252053603875926763836480648268874868657791664196319739454762870568729425076898402175577194614025001689312542155308353549965856296587709834469260906789328550939801335186342543955354796437394607409483425275820530473852427695068845747068670382421536524850107638021049956899619125435254308915260671016466945999399181942767068117626186404852570213295918875791315936072367785830536620199936854210023243839495882307364488085918067677335255081735094497273437452055019082450720635546635458702903795703319869834185505594675786678591158412695009421504491480569528834570772737342528370889371673771403560046723862099737907004779192084244435416205541458026815367019764010923932920822862207819437256005908976191866924484377095515628720635607007129368497503910029381261739725654438526772251349414743795729646801608904954303848572321623027125565522700255773681172383834460369390425309577611942580096496482470495424244324710502169261271641754536446412475476444557690777853656370327170702051234653734256558407109043742822496342130220917715342252928823697611924103581279841329036981461261479956696062700724189231606255091470490796201740665068811275375678374974844685468735010665394200276367434596983904066860277326293597064232152310727310921229043731290188178649488488192976349712836588561185286395406854520254068051916778984901425916213920505974076452828127492847633304933074470210193589672440786672211898827362670596271132157784708524374732722563649108332391841926047254058656327044842361595197894715308368679167067015387479658410166694239163754486401851833040586126182961793077507943734148682915511314347612596537258182318584849581071483266316683730745269658045850561051625809878938292008586173184748821752981077712283114302365489151382508220901552606879458589375347457305487832804164252030836548554055518074970651067979594045484024184301176225269687061984340009079420393965928963165487149297070947888509635983356814974833854746635885730836352777478627035136198951412276129030137470652032386638681164683608330947635652171327046301917863201717835236028162983711484304774173321411058933249544751003021580304190794709861032904933877178312924203181764020858668361766522432929608211225940005416829849127740612981145081402694231279357339893884451148990915809901209170623994868713621095066574176748217605115442642364213834641309419362899717566441977690959113250563492646313113503176051192589050019688345198381784918605554262469248884978192742352669744891972678302371016217062141913415189429610042002892921173507226513478204662083866626176655995647009268154308723720628346004168990802397354007345213964263264611770439314183543388358708507294656833967063595199412596293862863808)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1176117552835895068567358562040143952392331,696981373615767782922593417164850370850971,15745023091536398202709564798879574753651929262,252571250958863290673269543918372565169,2525669720921750189614031712434,3981527350535794867,94768246964,3783299521305050677263940300981,80757600544266084901756893431337685036722810925245,90989360890887612697430911022711485025384006824135,696982703330798930958641621352485758185672,305894244658814945802498250,241813648884704646470447308,276875892503018377040212174,2900654636356612304,23762162853617411600594,105505992915,10223433859156518355135774653362389,308313424697861878548541654,309522645521213707139395800,2535607095586705494855033204954,309521317409670403855233243,85080734133502650473727616095751123166,3369037809536086239,295011108088938316237156577,20528235079903912113953252200722661,309518217924320462598320359,208701534226686264848368706165713481963,170161711527160271948743985524848079086,3909592909584806127,4125765703511388400,32470161148255189774578,37783490024808610935028,33208156686498232381688,2535607091159018465829089358076,4486128434318422270,3763492480381300687475947516160,30830500685096632955806379701874946,295011108088938300935811336,1393966071924207005490235333394304406008075,25475914766627096899847910121713932,25477232093217512236695174521991442,3723878398533872721521858097427,16771407327461332594139393022149968706108174616,16771407327461332594139391546356399613815599391,33798488866542830006565,10214966459026624975600966478395274782433784125,30992789678531565876357098164433214,2387020436816935488611519836480,673537788410218398739771809744377972965160287750762826,257530865419563517665390935,1393964077190173596047091837218573157544282,291385068013400438760288603,199393368086580535796344335724540637534,673537788410000596757294476569107446755490991609917792,3119722547176363657377157427555,10304702164991478401066422056661350,1388479008453439567994210458963449691648433,1039985999959138827778778063993338158035383,2535609509748473419229479875001,37635573774458804384187,251480184870609704674931137,37635663831053085716930,20771713134087215055784415351222725,227318677565578017557153854616320651720,302259497341747723753042377,4558137662458442186,2900667843649483211,37340551996411657499087,37635807592157880824273,1053683866360211352771967644257314650049991423959249369,1393966072005891313579614427823081800905183,25962603507745050052967617268822498,301058541002001273374519779,51428270743479997838819843187676236007865879743506146632544751,35274444571820121534961,1393966071681343049367623747492276603761141,23041728506161468258095874416718326,275170723114776029114775087257636975100,1393966071681343049360243626725310534038013,615294994577949551598624794180517004063231]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 7316709427452898229698971573118086035912622817306320707575749662321090643997493714089233138644703043501140724461327125645345525030279549799327266418692804956332043017163721606862068285309390973474332345810437530258858357276626602868258953757795591744520875642274316070019231512317294942237594546093606812444075256219272955275062906360043504896545472829423077518722005322121555851844930419938631715916184201457716361447401450560000330908247846768217098111443474180340440297334470674517327955251421855250951936997375872883672838748017955151890959262892045711858756254671225021591693024235057573890507446271214408216950938771456762269379096708848053201278409103556047383102616403942686801390159242939121914853840640985993363546043119042800267759435810559546870309342480832125337591823702458336643232359238328111351607465028415203217768246494285905834955976463913110583094858063792487414019431743921389766859093591645009043122567922434642943490493589518365724474712349017579994788428744381201080578477711071266701979377945054407707384397713089824395836718949020274667628842179493471281864305569633464748498803659867983400339327109349353978166137723753307833152035946879084380062610097676122247232858099888710143229272258758005451387435782678587807432735023289551641310167082757748046481360057675725544199613670638962962744170453923063062887430580091864034039772286731938470939735326544253999815484286062017808747147510074026728055419282760729818567333658550889614006515993929010464319771890433133976910491520448359432537635191097585752527169593734055461373155556474003468371931729153594464553932278435048828476302901792630536343235763135734429300476634288998759168391245622593348066459223293447390311041493467772881486755428603187336261439767429136989269192052150017596083497541429898891527514255457845904733164824319027795938922400331775682229565843053436079443364173061537544009068483015348218010494569200674181198551202202380277097405936785053103445794602460459739560935048108604235255446995067358952808492572849721503013174241096483489479885203496804406399635934099588262401303229179462151129529479518844352163850191070153022218527003751665056829707195099566564358397175877695324013573715864782613046304652826604485717374062876879184845898442795279442497924007460699182923853150068962960699027945696828219774959354986275793163333933661002657735915140253748690245826005111181721251851285624190884730258582953735774143282495615378733893844353134296147679348207947474740834179888263279681428549791611451144592529298116613998655856434479608344069823490053542000070355122573335134438094116675877988825535075270171853859687351037986962875430052568155205997737360964460638726390587435588620131106169027892444954636334867375126826985547384743020655688817276472567304850556144108539181244514037504131056428035915483500924038980130693217361992831672399306656550110759280580347583650109644197308977234522630164779859269091172688277522707163525807762805902505648296680555430964116028102961211309861808069109994780585380607029560401860093)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [170161873984538946456008863840242545303,169497097608497178809674397524559540947,102822359772,696982703330798934589699265315005591991006,1546411240561970826565175240998202869199589,2436534410725430145578361467634,3486192702064917774345849058139,11285467568087050308893286367310016156786668431,2738454670557754256,3729330174547211153,3459098780657955732,472846642590622,4269801720039977891,1916598574063458259509621684160089956561833,2535602258996902140193845064620,4558164054496523181,20771653705711036570010122649646001,23041728506159402222755218484409266,170161387157184811581522937942890001331,4486062439458419636,23041728497696921485452814261466037,3410843031640287957483375583411296888375904605569148458395039825048575]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3186705709007722303646678108768906178360646591204060693455016497223826673610723057730230336487854584053976725232236213945981930395086563120400954245420609668559224519422964448332901006097292781613111295831293214647397070010205577900908173553393451517802638559005635116071220509810577633287393232429891241664758321642218139532838026864717574434264256727719362036130531713680334568698796015652807505819704321199146258945592868005469845750853168371573237209314976932627387343099237125987235383493351926376156292314521409304765305387418927203588164667688723063058302328450668967358166848625752108499048629285586888027283438319419562526881952992435930071903632521151237560023938837966147297221148937006802902505157682194720111559936780927675885291092479766459477656691503500307230100281027007017254962881556991025471315530854096446359126703713359603241739369757140048738574825776008222990441854995487673712701563626946885867223046763438031500709468513286921893576173816404145499257674143182179796635666143607740492370313170120049105038454922444287837097408136434326518884222848851867249436987654046944642231160042248227071516406550904281329634754002981788766015574679523494621765587519974479606460780531000491087209959560481566753531659192940160400663542679003499795818745329332025634659103106495333146476536716517625092171168731112521564861179155977189986501050666185145765125910402232359502214465607434731175257531112004683555292948253426171073122754939413651363982098634988189844839923932095788127464087434844269526230317797121498784980222751813287677584742361686373006989876124505194634788160576634448797319239069043346787325152476929371541660200703848460124417440058177203358665157064754847839977792036265971839020866407081574522520780192935833976805147393916387715997066214849004026842431005492816881646140288911902530163132975216098296524543683173495551344853570542445363436305940760817132221917823193282581358667939008187011236810822269187807293051103334269647752079574552242008828369792274673623259502826956855386129731027575959613894908279564915132038446471934861121679644118780053502588200752872741058264615914708124850005711291544234978496024124026958194157854525670892305963243528088532637682139929658786336398749639160142873067004918362164234165364595217836507643879307170682548050026267697966428126148156576650777464998471076073559725642467393677657136347110358209227723182431896492637131220092600551892320947724135716841912305707601735350136033548471706847550558096617914399315674430116312640232718236839309003563121093169123729747267214064530337129575133013784316845898129424104685107240182227879542990408061773933220840141880095635533546317089953982897162588197770242218282441045625851675186762084133118298913865690436979213889134582154147528339744356805134267297312917749914515727493179664819004728383530120527387389470927949951712588399544245766422949745231939507709)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20528264790460131840080213330146313,305894982114204948635268106,4209277832177764939280869241868,20771653708129330787032541903139893,3050424506805154581182138692664,3387157494051966750919270118457,3152895787706758203,302259497341747719458075708,168166571379957878284266199577350288447,58441194949686898078784,23041728512206245416510369722676291,2535609513438380744113234326597,35274372424054317790278,33207039987321870988362,28558900526089675608296530587432011,233954513109726622583165178580992701516,30992789678531565876357098969740365,4594223630059451471,93547390327539894691097195173564454598583192302672,27747218134252147848274,265991427100954327112660052,308311653612226236653712469,19797890041791246993900453969015896,1176071692279510531542128053067109789512793,2079954478262363281442927653978,261155133526670056931210345,2139353838155034741221621412971,4107742508908590209,29856974738307892383735692444316802,25475964356764217491943253638820997,3477168185889272966,2179007819424666690570567660842,1040026541656399182956721675196043723978066,10928590305379361121093152797322959436772455806,2864621454982067583,2535609509748563508813944894848,1334056433761049526746494656398606454666630,2535609513438380735317409576334,3837508939080611215,265995560126508718927525265,2525703571582568847682469279122,11374757676455985594521967316085039595628705238,272036794086725628999677400,20690563658404997016498425532462555,11374757677786755102959198728504499108052645370,169496610899996179110142626386471990783]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 24605378911356213674167988130537511857402440899371949532897179527307083820662787985986066913804180482094916258549712180088656041321764602058603446995237622152416667825346982922664381337905322031570101710613875234238758188863606746025816487016963201472369472231156776851217536587819056380145542675560104840063967467618876759618855229615042123179288391587543724938118464623849630905452349736891118473669753255903917800405807124342647206449658164520183542808939799101413124178490208314969818944418129723473842309547111343322644244528737396988638900564495294980022215104971037683804751382935148316043012134745636760385618984989856704970616735127166616085506886431090211861603641796266993440111673126642311417776306547534117011670521063223911943180408956666808554054425229699211228507865677427740048957131834879966483303181566867695755232510164197794671618533658882105558799295561664132918596492611419883845658719468515647888172773442979870337970652069946839203870779901824357444058939300709306183685948102137434285838808450220947806383447782656105475488443754461321135859925213047359233256898667735197056252262753403440923984592938701440285566172642303605952121527245531077128644476252364351562146320898252335860859352873811151466663746886759105218489288484922484573959653670197110177132753043836431613982030524860022449691467235138619258539992873294736869494188122778839759400731077648174550035149051170847278755814667220940707355429418910985216941485443119374601679152862114125238080413874934809777059876254419100476152897127278490779862860383197834301370964564269663737303265824311073531196364029550241128706148818014193077449953080181722009392173445316663686091178685351796900952366013552747630616194952999669722493359250484408939399115292577376803039082586873653122163019096441727268985357890827613820902814821733877871541849402061804412733528485779966443773449223385155249573073853743430992614383812451347858745511466657323689326797614982005288061260847970086644702704081426891665717695540796685888160266237232066106891349240883893904444965460743785211781332009518394402667623037672515305266179764046290057509630243965765182742167323903283155905316408386926500579584069193143805271833073896465572473058405633178919793576224211461869535422567717623581271953861209120864946839970486210824466878968823553469998168466322947645444256021146338102751830058474996975315605824008581905757475667935056188863773648848989786921499769215575983821174672277222450111683328474027180691696696497524231488256633751421918357053442543262522813174545473551777163178497749691877872556580287878923453757494888088593466875647850491043054097325420025711300569280924788075219200425513425187522462490036972165398237128249723982772855679161856168625228210160761726698798932212270775250222315671310097938855196055184802043573015703412639683927362015800276964797289776622276407204571198643107458951837812058791858008760959296425454418376993663246410005768845021193745076524)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [308313424697795897379829257,295012731618618159744038410,24340010744287881665600222415861261,309513495017317664118584848,2535609513881156660471224088084,2505862679702257599573681387035,2416730996873926539914798478884,309520579431803472500274726,143573987109859426783292477270082631209,11374757663827588120748529945701901607851177526,3260969004756776503,295005056854177621121873471,37635663806857926161985,20771713134083672740419935598294598,36011359356102146700879,5709671412660369677701887191893856704822556241,6423311598550435232545209456174082344277161554,31879757181105272927835,25475914770253874358691797645833821,2228553225847193157073919129183,31879234688781707261601,25962752021863695313028309580297891,2525686645587860679074663118568,308311358410295443220346601,170161873994446093104884662605880506094,35569538438201992591088,3333000207026239218,295011697790203145453450997,3763492480381300689676313409270,309522645683371894986716920,295011108016880720856889085,295010370147117771401082622,2535609512847940792173610350337,3405132584229156611,37635699906023689303813,4090296556919147956344774670086,4090336455013078189851198174983,25962752079892577412450061363230473,309521760077484973330577163,93547479394389130499483792120207563199447990187789,45200527525687705569781853109470710912944451301767837869324053,2525669720331399946787579737881,10036511496774378913310059499932506397725603611,19797929666752393258261807511516960,51628402302366569274320164738271231282828473249740109631371049,673538883778155733933437276586771028418679950486157149,295012141214655439283828574,295012731618552189046372191,252568654493521373645191966818897377124,3621195402294605686,327668424521655,2684411477176924089,261151591571659518334744506,29856974738309073029393002677155774,538787542874058,93181078150777272361268360268987950619904731953107,93180765891327878844961030186924211818486502176743,20690543876752105810274801710053353,36602664210315654477803,281711595204945775912859630,265987294813891301225674736,2069037098021378679838680594260784024795127,1239305167110233544007553890300398228850999328415594495]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 437999405638471554970372201237262461358848106585873290215615155619328518179067146691899971304248535522977990027917983646093422532055675370497912070887427406795455443609195924321267112986708249004758402154635042789518700481374411028520566971180598344044389828626070718320448449662145729014483989752878044300768267692376831982875522325425153794900608890166323136323898079321236973229510026072865995054860511650736602034224795786687681583571449816819398989373006387473565881080589180483831381249831470690739579093010913644382542286264668685114243560618092128452885194982495821629236613482121931137208855770038789750926475799209701862846281217475078392443677468354247139196222342151268756455544864105734581525410533124387932127071525766168704344991910182874265025170962835040601624773805817926332288311683024652427012914060404040573866432814490348703904188606952948594069584805469032492484423586721660601230155292425987650656283935441897768776630367854953020184345156064266713335056006294935882476104682081452160390029916676283370463670323093552262384924103693355934962182300860081727350530499231749067671575878740092653024154541735091931516090482243814023882109936362881441529116778703053285229548212396459002780008995611657860134737659064357030091101547756717614103106900881691686876861325861314866402216565482285225640143924631430878637841669476223467764689812731242315534176824671619766351681419677555948943493488876683522872681540294746026008438970907038270721870022492840483110145022194945915083682632312613010408479260514634405090082554157130720746660469800011464971683360037106257534379377499800270962732224916685839983687684842932000106722379708138930844846012831676358069323734273449523544854664169226469059625049718693669279307156834339032576945718651333355005209673220177839039591459106126773035319883314181563840094992578301434912570131471712384258340314414789047408707296098371783363909026108501897877999593756422190845570945013573937287622736687799422304145199178721294805323418885884083794579581918817457437804559677020270915720518268054705164921053812695923191055443261603966314389126642330840030139580827244282078296035016603712017235701027538289718701109528367182492662735755256225412550001107499769085805422250027754840994448223763108116617161552248501331180653057981534826590724176032504195372504043232974273562177700155670995690494419619394852012333356419260604195283534373524737669168786094322102384990330457762386254145539939246291197820529955688847037614128707164070465356900302466134461894802912603521299190205286727548681863335103048276133159468490512674983902731810349922840223718706364871170240002902572166027605259574530351336980612208022690042541939704440622662815574422149936085482058468249665180884566233333977821295806744526988772302989284582595666145203309348888761660941968455153455378306741833495981793166954650783146955374202630541053001625197419424010941692247589978158969558582625542456869740426933778768758591195015445191588935097979180445553513725391404072582658947252364849900850790342232681525336041)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [11374605211343734447962826365449941468307437612,34831632655246777530414,3405101791461586991,332092512811056,763336834360294649414685261740428099389763884683540534,19797969280835569518417393873238073,295011698258590702987819066,3723878398533872701730648799410,25477232093217512236695173716687071,2416724952245188607386301282539,51226667791301819207424497037390004217953426685888214031579463,93180765891341829491706832911646701246284610845027,33208084960996975360370,51227060137101971358371529678566917383271125897430381866695057,35569466310229545761170,20771713130459698934467073844197781,51226667791301821571450500036357905329652778211334983457618404,51226667791301822909495211948195293821795874570236673816443381,11374430970151085660859293550972815879057619446,3773352469772257303688146205175,696981371668339547112164735785372838672889,11419370051900860667064431492823135344525228543]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 7095889930411743231386674645446488335549550974812070343083485038786222303707982911685565877151050471962588767114337738876625249887734913188056080742251201365396646535951708941311177569306561281860851259031923566974651308689731710861015578200496462704069142300593408651776803880426725897957870134491888643682246465543347404210109997810579962431215788428488103766373575600655929502660147872280506366922712979505675190251535958396745392491087984843999720696386666567986190653399400876609734957270616528450314195973172976896009779468086082196331623949470525022860680845073851719366949611678587342294242208485522336339578677987530350037218512369682193551183729539902231645261091308817439961854336680410963565080376424877042935780315867064900194068457966906457826120867704193788737320348904109472752484099066307026802233832025815960043200305408260397043603199273852091888821150371168012909689156815995122702839012540598904351161636930098682105597188979036525653164414901691601179246302716300655100681930980256819124441105716927254599340667501123730563270497720837479921997996573176309610726081914789028200512429231582944157528924735923530679238600245881243917063173652283082211486004105127955924067603711784111164071489794041391200717214362970353769402143199415910752246158026023631996797496818325839713500388389240361715468879641772963530578210994258147959065182409137161915208350314241948097449607623559641195671155007117744796767562664188777545683813883562143490591725276699883523375398139561410126838581185577121231858714484858600785059197283409165563679181777641775355637313846502117402714999871705090734772577751989478155158411089027322166588902544547432922200218210224838193576921571723737566673529117988578823781058172735747994184160748986407067833117182676254506117945177945173845499914963262991719942681609841430540421184641035440871638061322125060729700157553828262362658764710406712717472732778710585327544166058320214559171992927250160905212622775113953052620260808633515675655853056188805783824998555089427534488824222962700116837944650916687101110528804114208797661176913661171004140717072864504681800234873530827327281105581420016914207292694452267262514177018650146513969809263792817341747723538126385613564437535907094489279783404911497216521649928330191189549129118101193021599408177751072378351212376910289841697472685246254631565701748106003833296626016275818009565888959207980251567598102274896503853244985916912400490034804768655409521764613117471381456261530629297804083926282167366442445011066308016704816235531853991623938916601982816091858889299024665615623858060971753999913427598335609888270051958798388115458908220376360307014736381755251939202230680463480909642354351566364895994423572479725972245561483928126256456005259509186698215277627241533308)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93180765891341832493731235219322433961059240033031,236971303337042981392005896,2476177490852416044204969442058,464029343234827,464016995138316,36011575443127452580623,295006827147071980487457553,3909313615108520724,3909313611885722391,295010368921859365391842074,3909388382436473629,3909388382434507552,3909388385120893731,3909335605878340390,2720464469087763241,543190959209259,3909313615106947885,3909335605876374320,3549128999011892018,3693384937729833779,3549129003306859317,3909557724138584886,3549129003307252536,152006028284446755297464083040127503918705171151675,3693384928871463741,327677014588223,35702094656,538792912632642,538787543923524,464029343169349,538793987554118,4197618765568031561,4197618765567114060,3332927621004278605,3333035391398329167,3909388381899209552,3909388382436080466,3909388378676411220,32469800785501563272021,295010370038993982719671126,295010370147111172987042647,2436561007091605847881825434456,309521317409705596817259353,538793986898779,3549056431244458846,4269685152475921249,538792913156963,4269929250501573477,4269685155698981736,2416724942208124122881864776556,4197618762345888623,253900693057180352771144560,3404994012746496883,551988125055861,309521021829217316309449592,309521021829358071515528057,393660598139770,2792522055609629564,2792522055609695103,3404848873453009793,3404862071351163780,3404848875600493447,3404994012746759049,26861179837989486836620,340889142705037,393665700838286,464034445015951,2720464469087959953,2720363298985622420,297428516934245598341315477,3188794843964259223,3404994014356585370,4629973125887441821,3404994014357371808,4629964329794419619,4629973128034925477,227298716170479831587109801,2900529283439934380,2900529283439541167,2900529283439999922,4630107279459367859,2900458905568951222,2900458905568558008,1584749446703605406305039694780,2900458905031949247,3332927624225504193,3332804475701967810,3404862067592543172,3188689285478366150,3404862069740026825,3333066177724300235,3333066162690603981,3332927624226421712,1328587322333023538364013871832126879611862,26612115992504192394536138495114200,3441027209422126041,4629977526081436636,20284846014734398791044142944173023,3404862071350639586,3404994014357568485,3404862071351426024,2900384138241260523,2900458905568820205,2900529274312997872,2900659049165962225,4017487970315484148,2792522048093436919,3441091004450421752,2720464454055377915,3296967015181270013,2864630227182435327]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 400466887740429144935737425310585380720779449709441174896367604637891825382424117062148955170952691416822203354744681155768073020712341563788083280482988638673305468447741697505817514120302124961630272237043244091766335122483527245618087950065724657453796628758140290672596332748802556070397968723289509294501153921558449024247411457403642048922498699306829829698280678937821873674246189211721425640689606576218721346307118725878428732926581007667639415096224221116220014593225508146295678357798144350775426740679521479565406742295459462938240980134896547643133033133370361864411191927826111189638962881881551340912744197188287553975832130143748739672819726345995669971121256535228941632338067767199304343789552981834589803439318949920147736605271702157036641225995381280318876688151646269452443088739811940760840353510898384244105790038174078399227000530824826905251411219089405130974786660294263163995816371318653279953875947030822446333111708120323987339523905883429095825749367119265375361891613419382465099961503949976418686736673545807214728694806098683256727692687586013629246210322912319561420517079575839800191105688418837687835038213984908435528594138201724403102944191579258700328621268930763735138321918393730065036823849734034944259169355791288694989610109407621947060275681362175292442561577308053561293823078675872438476149336875525224707545352967386743399646221627156582502265521201835726738798636374239330721905863935116850455883039219136957797004083782276493507303256393764257621762181238095054245765596357650120884576192398214629695562171320657533470907213222783267601599314622423652963007645317929728921111478565753121953291438597077211732209219055913599451373321535102411346773885402806139854531585380058970739881293690998840201771251451900040776403889447510641621353961745878323675448236514033715485781285737576176211794524349043073953001710971978901125554984936654861374466284292490558995405609476914750513343702949052146739104821526089676162466003156142138812700144119091509780631336875086821866200754015753687954267431946123845605005474918231258905516793088798583901042084194882202662300846453864609146526456926611583696367102026127597319387076213179719984610296163563435988745646606588388727247168582428707238876477685868080451593702212545980047794145092270903900931582321871496670676298172506030030158169906253893078549202830582346568974105617684172005319973676166699965827066906535671041501806935513853633175113032162845376637715293074319664614694968594730160543245560114468224017723149503670570581737361051781829885994825411076604518962040005750359196685154222207700234138999662998224773908629647460010431498873228692579514506628175897405386914226241277408012552381389507008899081247893635439859833407188391481925847068287085621506577968418557368977860295125308767374895294710100478122736879609720409759437579995541730401783342676794372192765752102768088784162214503404042331281504125529195003309936110707398772899353891953596589418150681645216098430475345106103054043258321155605563113836947752879671756230034310008782390102450679026848893232873246640864736501232986495002945540098821752420916825908485670447478071767125179518983395394)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2792359320372526080,1862040760768021310176846822404,3441027207811513349,3440890868369669128,4629977527156751371,4629977527157013517,4629977526083009552,4629977527155178515,4629977523933953045,4017487967631129623,543192569822232,543192570936345,551988661926939,543220756855836,4630243639841209373,3441027209423043616,222465965343991384744148001,261155133346521670568655906,295005647204031185825709091,295005647204097173703244836,27747218096864454392869,295005056800169633320156198,130083280787847178787715108692435880935307416845353,37783111678449780800554,309521317409705588227324971,229723652944902799149251628,309517479982482315373722669,309521907705524752689806382,309521907705524744099871791,309517775202462693835422768,309517775202445088764476465,309517775130387494726548530,37783219778036588035123,309521907741557939702283316,20771663611648759644268030440979510,309521907741557948292217911,18644816946061349412150711904674956044150127672,309513052187373504032685113,309513052259448690256657466,309513052259448694551624763,309513052259431098070613052,309512757039468324679859261,3404994008987876416,4269898481625087041,3981597727599246402,4630186451814726723,3404994011135360069,3404994011135884359,4630116075552390216,27893710950215860403273,3405128185109560394,3405128180814593099,3441165773926579276,3404835679313476687,3404848875601017937,3405075402644667474,265987294922175630145371219,265991427100947726281358420,212794558642941571084336213,265991427100947728428842070,251482546378114711788469335,268409573888082164520533080,268409573888073368427510873,262354761052225871796812894,34831632582670418066527,30108635455098540309601,552017923554402,552013628587107,552013628652644,4630252431102327909,552017923619942,4630252435934231655,4269929250501966952,4269929247278513258,4269929250499738732,516831403195501,4305958048057801839,4269658764196854898,4269863279804300404,4269685155697146998,4269845698623716471,4269924872050850936,4269863276582681722,4269863279802072188,4269863276580846718,4269924866682535039,4630226047117835392,286549955228785299640728707,4269788517574786180,286549955228758911361662087,4269828109657062536,4269801711714319497,4305962459794521226,3188794843963341964,2468265085219912846,3765255598414249105,3765220414042160275,2900529274312735894,3765255604856700057,3693261764239572123,2900384138240998558,2900458905031687329,24794892168196845517988,24794892297952102759590,24794892297939217595560,24794892297952102497450,24795396701117885365420,24795396701117885103278,24795396701105000201392,280502669871779273676962993,309520136601859309996358834,251482546053851139497540787,251482546378114710714727604,280502669871783671723474101,2540322671742041270,3693261792426212535,3693261768534932665,20810305314711457545405,30107626648762680130751,30107626648766975491265,2540126954376936644,30107626648766975098054,26861179736819384499401,280502669871783687829601482,280502669691635288582143179,280501489100014571170839756,268413411711666180753931469,297427631382417280946879694,297428516826132819005357263,3981663682461056209,3981663682459221203,3981663689977248981,3981663679237995735,3981663689975413977,3945494157615578331,481642735615196,4017692487531314398,4017692487533477088,4017692487533149410,2535564777426914143719394917603,268409573888082166668016868,302259497161586142177213669,285332469507516692287601894,227304030166014491901705447,4143749286165003497,4143764709392563434,4215875087505734891,34386910944130993798383,4143764709393022192,214005550966207418919861491,33945342142012089974005,230931693140413786476231928,230931693140550125918076155,3711348761387056380,4215751927169662205,3711403721937435903,269622632606906276981488898,269622632606972250363510021,269622632606972247679155464,309520136673969689182354697,309520136673916904034286858,302267762383909433500450059,3711348761386597644,2576369085911153933,2900659047018478862,3152834207538494736,3729294959841918225,3441082206209916178,3188924607005867283,2416695927988831702742238641428,23761586234516103380245,32173914188796843179288,32173914026069122268443,267204780931709796948557086,228505427822304281140051235,228505427714204695943626024,22286062947366245023020,30506893262559937046592414670404910,538793986374959,3981454772028718385,3981632903649836339,4629973128036498742,3981454775249943863,3981454775251778874,538793985326395,538792911584573,538783247908158,2047282951019700642847627651852289485487423,327677015375169,327677014457667,327661982072133,393665163967814,340888605834567,3981659298641624392,3981632903651671370,3981393199377562956,3981632892912418126,3981646117386992975,3981659301863243088,3981641709677198673,3981632896133643603,4017696910007614804,3981632896135478614,3981659311526526295,4630186444297616728,3981659315284622681,3909309213839211868,32025871844267962449245,30506893262559937262784987995094367,3909584115639270752,3909335605341076835,3909388385120828774,3909388385120435561,3909388381897637228,464035518758253,233961733657485314798940380381366467951,4629946733313408370,4629973121592474996,4629977519638986103,4629964329795468666,4629964325499452797,4629973125888490880,4629973128035974529,3909335605339504003,3909335602118278533,3909388385118862728,3765255604858535307,4017688098882207116,3765460118317055374,32173914188804359437713,26861684241140236860820,4197792511221317013,4197726519855431063,4197862859297275289,4197862857149398427,4197862859296882077,4197726517707554207,4197726519855037857,4197832090420264354,4197832094176787875,4197814485347745188,4197862857148480934,4197862859295964584,4197726519854120362,4269924880103914923,4269924875272469932,4305962474826907053,4197788097068678574,4197788104585788847,4197814501453872560,543207871757745,543207871954354,4450033669553012147,543220756659636,194651372189866627919560121,194651372802360576362462654,194651372802360576362200515,233956379140965237546609251377748917701,393666774580678,3981536154948091335,310712679785004512639499724,310712679785004508343483857,310712679784986916157439446,269622631183768794732412378,4630177654647832027,3441165780369030620,3333066177723907550,3333035376365026784,3333035391398723042,3333035376365944292,3405128181887942117,4630120481115094502,265991427100934532141825511,265991426992848141084933608,2476107382894164710101504376300,3405110588628549101,2900529273776127470,2900529283439803887,3333052994590621168,2900379739120745971,2900529272702123510,2900384137167257081,2900458903957945852,4630120473598901757,3441156977833557502,3441104198589955583]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 258628361773345128999385258363701310755491407709002254615797390819010876713497209494128198029203231747001996077677852111397905065401312427407579208894929333382530325411708551941573015274688343858568794783986783641309179017988364624235702640640499124377404551647653309044714644256535757802190649819234962575799561129290987575549663361188668385491100227523846293660065578338101507374786569727277808919167000622260258897085571605323816633190409540105006849761925333300206429941062963561809326785215432254246452167059200355583796403116934205699039135468339894910045013889737679516427696232442724313804911237047713475645487632284539212054703737346252042989090250962357036216159291809379953430518224708021546383435485555229623773195716051687792597138181899555311011939006999780833143777490423791391369287262505089928913504978186667842200722784033795618990070580382402506160877287326423121645463648990220934087011173632624636197798616234460095797561253388557007848677830047852480766135101781969136270773137024745203181540325776319936272622842102143304704762823269571105943360385618053495454976618199621014934200169116313540478553549725518174079739818950679863353258474862919877067242132353454682512661073566477691958777056080603208768226366111949677802654789598035888221292863559962745134410600110532577477198772696002095541211850014318167646842698347650735972918274979672432128307908865377502332004995455828984560748425808347851998284449628270210923871847936395933374512629578078102659698104481331784041525641108570422218888644559437684590231138143951467883446478151748933568410731227530168638266697075541750505221955897789592881586842432803492669395007778774717982080091159259341726701410491407619899392755169137566755229022983708307891448977217928178130422618593317647941496882521498292251911398789151127408171100299469950850902579583490429223207320141805212250853135060744545407010511676291056428045869528814032138853103754668819015842302787017372698895853153027312258338945120950585173659694867692531446414441061725611028767473785694161109390466482477165616864479977552366246150547267711151605832709654924144659785186742507423002800116351736597747357370024849626533816396333979760589497052747295511449952102367872304024358597447715496260124619253280918022398269228707560492704599343374382514199417575784646621014604759680232738693522274285094523318201789500423678558122569093926763104441824461445771810077394890862863765237431972885391914832764254872083265451636307616320451614786123101879292043683286559341540160774286715757445161346242188349876374366000449280257093787418061274049183869240991417576510983546514945987462748211646572161924506542719008761506400003334831820671455047778655218306869273090807908183361912687299049266756183386687625771396331641462635366735572683992432068006581905568230647330319811375240754817633978596782173901915402829600518562729202681524752507849417996984974822515242667329022052226045464032656671074240907242281036059380880526568007450416471823389929519273574827502415508645589210170507455260433143009982557019463751868447344894803405726107089806822903768729015252776931148422363396622063056082429305848608831217328788230228168561115126420014365253647897832707336744103423338094328020330276228442340268039957896001619085551995065423165204441951063985719389458677337833771672388091188440181960888755391173202479969960957894793382028494484893960540997778147451625366644888303820345341343494519943172110406167452435919798956441876480635475350599222060386155725032658751292844256720068770050330590577970553995143285609815486378063138393519887870867478395390173999280216784739225749730915450102497914772582308367736755337839877520267675252979964597288934244150635775694438509484008888833528627464423853303629689773810925476028386241724849420007144742491392176312144585171951081829499706494508088988899510897338686894857236982932121087598351744316668615326974443897594139295629053)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3909478559836290560,3296967015181073922,3296967002833042948,3296966987800657414,2468265085220175367,2468130931916422666,3333066177722990092,3909456565845638669,3693384924576103951,393660597943824,402469310053905,402469307432466,3405128185646038547,402469307629076,309520136673969680592420373,287759176700890805498822166,309519841453954130643533335,4089701713528897048,508035310173721,302267467199971058545212954,37783183744840985624091,2972668238117617180,2972668251002781214,3044796222643256863,3044796213784886817,2972595670350183971,4215745300034666021,4215751927169203750,288967807336567059718389287,252695900208841591641128490,3044734633616621100,3188920201175383598,3044734620731457072,3188920201173810738,3188920188288908852,3188920188289826358,3765464516362780216,3765442532841111097,3765319387536965178,4305900887143366203,3765464516360945213,4305953672291434046,4017666091201019456,4017688109082426945,4017666099254083139,4017666099252248133,4017630919443562054,4017630924275400263,4522139652303306312,4630226043360198217,3585298547746291274,2179005396702870815664835018316,3188933395314916942,3441156982128524879,3188933382428442193,3188933382429359699,3441165778221547092,3441152570391805526,3441152570390691416,3441152553747693146,4161763684406017628,35274102256442300448349,3441134978205761119,3441134961561648737,4305931677227499106,3441134961562566244,4305949251964780134,4305949273708510823,4305958076243983976,3729365358919302761,4305896488559984234,4305896475406646892,17526081815759774970297492456750702,215211524550189711525494386,2079920626715704056644019043956,2079920626715704008259601809013,2436561007091750084027724611193,33945288105411482238587,278081128469113808173678206,297427630913880183925653120,14442541505098924770530442886299267,288960574339203587943448199,309521021829217317921046154,2139411874859382312565744090764,2535586537648440792181857599119,227302258882196275537264274,261155132968157723046755987,279293744088092273029693077,34388009956585591946903,12982267460147251430062648569314969,222468621639056402794036892,4758853519190875659621772880006984897001208982278515536009998860828317,227299897410698060177751713,227304324917506126621851300,1176071692279510531542128053067109789515429,253896560878381844193492648,253896560878381844193558187,295012731402221048802197166,309521022027578026697703088,297429992673582371053256371,170155463524823686767427400600671010487,178940503226575527728791227,222468621639056406016048830,261155132806010540784631490,2139339328978659500904604516038,214000090081355298722168521,1584749446704686358186202906317,27303343091059478249167,280502668286327467560156883,89161457982718273548535276255307956977545301999318,261150115507762287208283863,143567333845580147722294597092966448862,24352170440183073259232,170160981231656687144048347234068348643,261158971134057100184600292,261158970233207414619782887,252571250087309975635224767052653674217,1733309505859761724858858749676,2139414284445529079530338074349,2416724939404651450613618491119,227305210361248067991781106,261149820359863701973778166,261156904197888751336832761,2535596211121753634608466640636,1333970688089399973782144761242452848983807,162838218760904619813474929364267351809,2535562341126368820440664424200,295009779653006064391700234,9634608017436866825002981959787276832604339981,19960307770096206695849335431413519,157531448378740236168370883277472579345,2139310312545325488148588412692,32470161141624292917014,295010370038774063212281625,19797810808792143845019493331156764,31879756987588809473821,1393942805972002060325963785051956774321957,170159033932141251440337205470414126888,287757109908769475543449387,2535598631334360073257549315885,2535603468218824695829374123822,227305209208150616826887989,35079786213182849795286685013010769945724731965242,261146573588835516111667007,20771623995127216659456479262949189,193440528647535644902178634,295010368723722972020096845,32468071220708540956497,170161468177813165923924059079623655253,288967954964510066754928470,170161143768267149908631502665356951386,2367204931050850553443844570971,35273904049691459272540,295005056259511152869818205,25476598186909184560250470242631519,210371393944979154694848356,295010370146974803480035174,2139382852079269301783479730026,309517774391616823043768173,2079954477524385385892320919408,93547256490386307483084751741157549318113830551410,34536322565486465269620,34536232504485276041078,297429992673586770173771641,34977260795473318559611,2178967919116730649118830903167,31878351864505069879169,1677037126373755789060958592469950796054410,4522067079435599755,34684058707055683256207,1393950783449644545547652123200559959687059,227316080436573298571631918611824426901,265991427100947724402311062,12982049528298380028404998834241438,19960030464274294592935722260119460,208701371739604289151116393565360373670,1916577303738237712725997696316850756927399,23761694406671751462825,106348381828349008651560858871329374125,4449939106989621166,265990098719082874792460211,37928235323162301874104,20771623995146403237001125813043131,20771663582629964478425108410548157,309521021757291681923481534,2535603467923100116571523137473,2198842661361722366229431205829,20771604179638571621174652308570056,275168126005705291215505728687751970761,2535523666421370264075031691213,295012729672812405223931860,309521907543375366842171349,309517479982480116350468054,3765442532842061783,4269801719767416792,35273453658931121897434,309516888839801699788668893,93545739397176613466176015592329689084715633655776,1176079669838015198464980803521333776531427,19797969277208054009418049148829670,9634607998826701140186298487575826735950905321,25476598186909184560250469437325291,2416724952243531265129094725612,32322586938345965371375,33945288105411483811825,1176099609231775031854798341693468525641723,464016455679996,332092513107965,281706577618392367849553918,2535603468218842501286849232895]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 12062212960146948211098111485338780872699560694055998529416109849550198027553507454669006042816270491162118825901348189526457720234468478725940110058536125898743053842837479319963637255977623923435694110293325855340624930489431915438898734727043433462246281094687255110053742557365103991284921637059609459287107217563559899181591375121483226301341995144467398765080497468314813137617462918985629948864113970525977970531109069385957455696899666477309911221686296894212689259157158417226468162616884288196788744414294492961930552587392823513875700108362268093073066611722854059339862610440945315247102961068796118347927678283272116404325605215028100971195681271480333425700461440368357888552384794434239320209223235267262508578048703903597877509446445389259159820772009432866265293481868122384021946121880855940032717235897659363035356069249968761381196750149398082815816124894894738997287249723516201146969120528463972042418344293603155478811504219552343146823588325983389081846397922364713795146008169106986189424685245123701458146758435962981318485960959211900123276617525169859270081322331748513701230172723290410392854337935937696057497834152056058120611255395526866548689495125568039538989928077507496067882459627804981725812667464972385588345642068604629334004977315276771259523471138279510074042991248183359413869953987848970030259920579859925133055013324871832072009748493823632743998512139202313940475959813539830436215657623369995242663520433718625114929151190454314395829390639255415112833295330143201881228022673248593351477007872227766317967595263388039309023047279797866723573329372512138649945648174423421754108406691379231370141733313347079527036931672426733512433345593496878472914027597209028313401494131239130380697361026168286125546285064394825287831232559050233242401964842234236496523934858505898583920306188642244691758077473018849586579157570119495448700699678488155100777822270932463511374335708681912923085621365559866917307628586605828181920607179068040228422728433079962725791757994624007650537640751249570782329500181414700213716350896447454200563101364370259174185679442182320056120156627489199685071911147595633767989817910249970577544346201736866456739675138629328988118924736197386628557915400998889403534961764759251271843877063304987037342009269289541612007131386046530804652359578105358056090241719857436236369517005500756230089543275695472865422254918191044076329920802021327165245854377562498325376387073267675396553927305137465187264351915326583040273179258113712576439428525428995344113740876790201541370374253510185641053065929823804511489896706214208171111135682345304753537964851198205917628575353997700910831335339340351542198629045826052132126135530112653387237409589065136390093506582699068576638632828067962455186356218026788147463655118079896040979407492942508643713965992134896332905891749462819036874376179171510357893063708651763607456483147688315600888733120820318307838815503169783657496882025890804115473602259183633009327568292674193553078234137973836359976312339263703593411090433999724072047727721674017956751387424199894737925184343459783414042152860578094611145766463271594052257702353566305835826210643491981270036743092055977802867434479196733941890964440419067848684033348896455485581796097805132112816547384117189510441124090587210739531236903589061691915159965775732962562661669143609441844933840513013832765269759648466606233132747424929159000244248561734653321019591724062962289495977304417481643389415080279615683239676365238019194598955066248228161464713195082185738826369873007274954550470475718332158)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2535598631332954807236491755521,28558900509164714169729300489093122,35274372424055123099652,28558890615315806407566541313327109,28558900509164714133691718383452166,92082716679,36454964027177931063305,9635038150299390840639790140136755310987755530,1116189973259930028895426872604546478293004,106578558992,8600751939835201032889619040190483,1143478891396376797341141047287441841197302122817798164,128623563030447116226574949408160742638356799701027,28558900489821163078004112544546853,28558900489821163078004110933934119,4215789310565007400,101558181499771949263536171,1862040760769246302469631131693,3783299521305050677263134081070,295012730825764712262680624,20771663611646397596335467165925425,253228318989209752806616308317693296695,1862077027363117149589393522748,229723652836768020453736509,139582773647307166123072249124260756808947792232515,215211524946524076824805444,2535528504485831964019036930118,2179001769039679858728206483528,1328609252161371889694249463030917960187978,178940502614072778361290828,215211524946524076824608846,3763492480381300654491941322832,309521022045592425207644241,610657773512280527936915427760133813324832956345401431,20771663611646398244932978344476760,15254972987513483053308414391003070317294010458,3496068412215102958068530692188,85080896402660028639841881043818791007,113022582880,115168231521,696982703330590948569117677810396588458086,297427631382437072156180584,2476107376105762890976389382250,166173459780890634394043350048433979501,3585247971820224622,303463109778391991545774192,3733781915305984538622388879474,309521907561303985727094899,278081128271184132114956405,1290435816017202520108163290028941621215353,106350248047708567896282029534594482299,2535528505667036210634339336316,20771049441046023515519247469789311,99064266881,261155131941134673973362820,70912443387369506063940769479689507930966551893562727247134856,2535528504485741876639500746891,20771524945436446259663870707122316,269621304405304169116254349,309521906696472113339318414,302263924560206647998693520,2179001770810855476200010039444,5531042186624115616355377142204800148040761632,44193763466746598245117548610163039707912033317415442746360119,227297536119247087384543576,5888093713785456937789395595372426417846927747,25312241446703462507472269441309653454630755352479960840454617,1247959625923871986751011308011,14578186960190453023818838152220898580478485153454859820441169220786635263]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 5912443366367442012861498969642584206762442119852330528344567671128419508068224725176993595604717742116599646843897437925887103840832712146227737816588704804132764178569559284558687306738930569196603524109848071911593556209316369702378062560227341132156859940651573445891603067179596407141150374254331321314855383516830543235018432959658847747892816824105059032478268051978105642815998562781247735018602228969891347090222255547520676453959126769768147343358213195113747090254752486040063740971349080541988043175549815832794440212438833737858667282044154336811143329326238120520557736646748082747092649473063274494138606923239747038962990153922300879283934565477466314474128398006806038050237320422719539109719411174279872485338623169889215643804109898159058775288487405037508024150470388893974492112543207453082687326032737540242229289820310420903170472033983343485398254900419980073422487530870303279580041763738102950749690813095126545174661070991508447272139002076781571820457277089901358649675052068047265940388795348610914000398388479427914394951171064079490837849281538485644929611421344970661663374709175569476514484217302211925989053933706733829193689029158230202763362918426821004356319702039200512481328751020846506012137147839962888591700142695074976900123241051061910252967211738280699706372716274146647119418533623086151000080280970469046670115785585975066005279693701500594522100714815366930520561363525188406150151229122847952864843020540213735073102129988182634239668133540187853700182238348269641432555884520586198208814266766582018536032634630762007115092159673879254480506428848586318209111335838299582385055914163876113709923894060410487878781620952985350834391189681810749864980815826858563585000428053685673487490267325696986890451086728867976529263566342731540803440560590960201560124838498896939305993152135810924642660656908414202835592967692582254796656313541498803745084843502135049198647375644147901076805330563245320415290937783818985979974334987710002010593297789025015752965056351803139290816938160030881477361571337902573255811903414963003566135013261466788586480226989415583310312784962635660773324471056207634074602948559364287913855331927360177616578880863846668872997602885437654669214314146535378923413930592681919401283377988832700964791509751160029305929929885690305226052743285460652295069989982518791323219433242956959821571840857767072342954002733793543827749352597269891165952739358847377783260241955095685852458155032338534162274887321130454086881403598628067457224033595372806048707720309702710982580487578246178446716616002628430422171649987725207395524594465910084145733618635670301226183884089220656618005958957576568637348880712835803522371888979559636022899282521915870744157210971606390215418445031416587255734195478970981519456324164975957135154340482210584698746595943215844317661845794321592969969482560758083435594828720616085876050942576478536246832074997133821243761835867664979151794972122542416949851129645654616454469962591430610071109199237932404680971821723635690849857302971052)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [12576401373706770079071150592115224,15416493375809273989673173392966358,102821118734,3746873680384251064724211400518553061734663013,2139414284444898456829077341033,522729547791308681692448662682926747665258,46042654277500637713345550045485532907113248113517,295009779274655323624326006,309516889110017677432472470,261155132914114527249056663,297427630913871382464185241,2069039090078490595482028491952406785704861,1862074615857860480610784920484,47139003643619229105870098997141320909269250524080,57850827002560726188977,3783299521305122719465619833778,3644782009966909983647474402227,20320520808790137304529682542326784374916498558789676785076284811225777094,28558900489821163078034907997389767,27155877354625513440203,457377388521077254519010588006494557619179,1862084287411306759111644627949,233957190397734095791747765663678088174,28558900526089675608296515554821103,1862084287410189730055487112177,17850540996659252407963183596749811,146231631844632595875175642670782006261,27747218061667197404150,288959394504172196780884983,2367161405736433252528250471416,309521317247553995839915002,2476148492572930182307738698747,4197832094177281021,309521907597321788165473279]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 59583210918452264210384284509538747865170090623948629238222472824903291459952793103129362085347069538026216162772209527763176103974792363398658291672578826244157179953570741706191281345679891485692573083905671273247863027990913463818894883666701764043462074938468978152747036886324654890474720653654300729286931636383498815314739141197269417920513491825295649781086503947338505538777805221645747801967161409203738832901657456501037740323419845243510888176733920050329371150426133736908046080231977872902616611292002069541369080319812393385833103653701598625568846984562130166801388051053876391044255949061688298058068346117348538875020405174631315549787219670219999362932657834166808388656572412186638341560601779965397724648143053774605926965804535161073890440616755817104034220203205135382550764821958253173485126743624049432919742154962541355385081187230091781230064561277040354265224137305228842943517565748953394783831304660570828470868502892223072505203169177879349515046068727718861340036455225547598714271569730378497227001706218384578593104878772207649043358898845746300372520131678233888105540262323538003028332960890085941981219215442908541086748087547272676415401921120423149084770973216659431358052871240055764371851487372765868437521836245756593972627394106750428680817001597713811968580951213866380498080392836465088466518025331777085428321499748638583116725151242342606204417977669557933616210643578485575223445329075458209538027152130768977778713373484172702251547796087487854239815690291519969760741292359690063504987885946996517454359081134722943514633601265234112390946622272270413391388401702216170305982765264374433617240836351252537816895242267913242767913509646349264013098002291760570824521553839422469909355412742439891779064776480730474869676580321506034950602561081553439366548312592228054915805551264579792630450519736533649076012289381506513895054234136123464246001142071355103245740248357816502291568119008073727554029784609143686692052889226360957838257449190850072451897810462834589200224826502774767148676098952041499464268674140837793732911850337481871729565827459486525555277926589559981380638696119868326233313572030749836416600501020531772310890493130115111729507702945330032231494969179807894481974786299451123677904586831894040294518662555723651805692395439141738747864560380303552781920876469906470215942437070411803010065514268735563827686300972924882342136581604212377133609478731811426333705137957301047914191945202379635136773460622528360748008962706135015016395265794990403636201856676320372276959744664030805594722583325687915596916679439455871130409145444800776233327469337297200928676614547052486695007592176986968630018317329990034469276679364082063280194592432369810035746835350486572633669573043936139824206220789495983987724781095438710423097561766585316674405484374111640964469970693728418080314030250926501642895186466685331613424355245)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3644784427818549221701916836864,24989077562165677968304131447342081,29075095441968912057346,11419310128965630903138984561534825155002549253,11419342833296431888239900957063935115191829510,95842255879,20771663541514236550072381660644362,20771663597138697861373962836722702,34536322565486463108112,170161468227340440968850270882579366930,3644784427818549212905823814677,3773510849090826670666253616150,170159196122080137613480484889288033305,30830530401702795198805484865242139,178940502614059584221758493,11151712076953426178616785884384918095436235809,27746569437756197061666,2535598632220308038011507196963,1143432118660357444349727765742275932859284320897418276,691536856232048346562072438830242864874548,30830520495764186554722439661012022,170160332115212391907878313500628927552,29074789135630457390145,29074608980639240209474,288968249103578110230053955,309521317301526822622413892,309521317193427235816752197,298631539093010370434974790,170161224363048968507995225404590801991,34388009956583444464713,3644784425604849852068130210890,170161143490926251438615075308177638489,404838518061347709992002304749135822284224135138550197898591781993,28558900518836120690575755157488746,3486193907448872413047189718123,2139382849275256179978232546414,261155132914114519732601967,19482031696802539783280,222454748174145162297132145,261155132806010533268440217,2139382847946568092348486042779,17526081796417994928203347501466782,2535596210234580506016970196176,128621778704027924550415979180253996353027427845332,78924835289549141834063706387005621220314368361739,12981970284415254559863040861455664,2179001759593721839122942969181,696981373615817339214071695524770775614814,253901430926938898808391008,2535523668783436422144662127969,170160088815503791401106830765908247910,20771604173594680392864454817105265,290369687550140141270040963604658720400379915716969927,46773628245196810254692401023944452720708119479753,1339506266678776496619052533774579931301322,170160494384494302715609125057649493451,2535586541190810320817108829644,1393953442635812761000262585382408806778317,8144253260626951651336763666407615148727794825915165442739508360169234028492867844045237320730111]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1074484340265565246262516774500088344430455454419916853619667371210561772459264133153179578175778731888438796624768732326308726333434478088327210494770084088174253916348678527152759129323050009703688371125243159787086691525735528350875975346534672427262648249820702529280291759313734093195848535980335557159066112735607633894165684452466535921240324048027130369396579933280376242407453988716372453902946965296323858862871343946937518919404969981389936238926517313930791799238936589481672427010858239872143121820580272628387867804915834608969633871998812718964163771047635134838968544682209940478590637056750379145098635006994503065999230504298716413579788878179679087633176253850085306806807511224569518554609770118130356585889784453448926698394979932178626352361123247417713964211041727292004862290482521369043752110326118478173578218449752302228658269699755041735116959730952304305644990593643486387834988110153508475671819783057824704905302429778929528526539853399140064687750884833036943587749869630497291616829422812644477180178500878206335301960534831517733044477496129841722912616947096320067804447230099841446343489720083664445315912400247367630989732309033693803099142336435473676604402562445486787713637357233813770638341666230585248355194528869100860885869236305228070185232457133452753487912615518572971717624594200708061753558156548744389569582034680398917780995098275827526434467166234124357815787521489951817645793219394567598921116004967016826167554369184315576382326072849084113725501457032276957197323278835477539185863232710091883401046606739028000892656234785987670880928950109703653229751998965802313949928082929208615145243449115610820948737136433168155276238991805046314157190041640297455502078952056620190491660896312307715276710595690778101873825290822304008261864899440357042787651253082652824297989421903724063155332861329138248640558954342470785002303620191346288467563873219814840027320145809765424220542607590953312717716991991895944161992116745687673823404835720355193529134280233085165516308206837729871822426955555994592069568512308228418751394457846746502754905229473977918168095801143633222524568917522213020563910232707103480948683893438539667880537506290131144785397677370285166563087902769554772218324310917125601276535356231342546522305389276907240276223495763517830223076277469824317982860208617107676253603567123049179864700372888784132953254245074899707749901740753130002978331308759266574568256965090384927801828604273491582087271500345092240383223216185326142269896278815151202397608848941511430729331874442169329437990325151630560763479391720139984820670877571649491704818900085267673703625672355733262113750077932858015176292300059439743198023872373176410216587723194519530719433952934233794628179382405953144467250169364486818745164007308520086637824197873540061774299610669636760869660847681792478037658199416274609731665897177610048948406634569530313010202012503445950291233287360974056125435440298773673316614170928521738566428811460854)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [275162771528850082796306746579377604116,86599637076337731674655655907313467708191131092502,3746873680384251064725420326338158894011041582,455783925712684010339977007,138849792481880680644681634519461331263578047694640,20771524916418241695876078283933491,1143454042656799264086327143616326876607224961854261049,101559214607529661731882810,1393934830117289168279579051821067371824958,1938453072505124126963317885601132298520383,1938453072505124126963317885601134714439488,83968790560857883665128205353010952274606923972343530946840394,114737691882038942499511123993601401563862595946318,653405954247453718585237406506137803736911,3783443383182509027734415427452,170161143490858551592716656074394093441,25476241667431425252390277324097411,152006028284446755297464054021923120274901601273740,10616336295851255660829543711008426436040607669,2307751163739633055309863339965,3763488853161065920631754115009,34388009956585592342467,170161143768209113647870513212121171910,30830520495764186554687263879350215,45677278802820404605949767144259065900960363759609,421296576741547329849472949369413678842681605183396224864008816639]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 40077315667920783558793433224139732774787603353385609127798722708844941705214175039302956659804801879148193505954721385554633453755628228304424647178211676810347393593117784901062683637211394222796019769155940769967442316710360754633036117004397219891323462845084970415435910726016051476408901308359305832168421405779676881421062243342803289462145192650010212101517268431448701898328495679051662012360189672208493477652549231258912959472799805265883739009270408926313602666220834050689388783644154497698600656595657424423437359774202794133558539302141828621951601277647586985511327310858429898915708904998512006521783617890835608554746854458110894449835884767600418631802711623638407104902867394922639604230896788001315485493580274182971220244878128544318522249935080501789313849136026223368229773746622802318688590132876871907041424170962558940708516327801213485291504434285345817830320297746730406882286900367539963530656280033718108507188436776494900870105305453992906396314632571743489046644089103632839025072654693898899318725053284179815748907190837226053261700809518375698935403942514202036237446013769298283601429043215802187228498694104484344126979219054377756482291330714923536756866236667272136584000605848850576116730019256694639899922131072922371389498934456124498069552693653628340439253970619413506654194702353807522854774114049621671980779502615087610736200823835238745557742162174286474200910247384365351540031758446335290032882689340827872544862398397076714873585006418635307511149661315737187904872453251793140224634540216810610279656354836296440616525788841576855594985281412227241176004412088858063345630829543424170998357791568581967415218413519158299430157093289593093870944972653308686802517649205994310035414568368933300535323724639958174865506059891238595028857666890890824755740407912895685205735224732886799191385987345389696113264035089879356461951901944948681537440487235647841370558127797218530323406549162902355790251357430459102836352424468624828806838552212078532869741133153885088869215538099952862512499436650274638190364033054763260643820793596130055805852183817434440665056581739476084095666686758963306534265966227692560965598399313196936234056798132946092694341531816591683662663210874136891078749299452706303401750089099373483412159681015217012710786828197436271882447625294276216409855780904479983411848550808189082734610190486689641368144345731429791721272394878080353340510808160439874323765527686004661864796103491267439507487774255165875179234298227663357524970782291837006361369335417360224827874300325042283992433872652945130881942641751866725171088408336632737958586918423899184398978873315720244949194407607740580929112783468457516691341135831016115154142153620380074089100985560660431134724048481775296877349331931577577286290175781427984129437532044364109515132051228836163917)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3783299521305050683860203849813,16770982599232943103752733316568403291256146013,5575643681673718316031479057948020327531596064,421286130565233097545750410873263429648805697210568166161294477604,262355942148324517217061157,500954136062493824407581913666524193278267,170159196300359219305725800727160965439,2535530922336930761329349249345,6277817180637924508931015726886805504307616946857039415631,5321393264542487966227459191583456043521593788258045839851,21990698862814687971820,231608695931300981396479480831565892533065583311159955016306405431372278843898,186766675196944610905704006660762520063]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1752386954505071676562200319266605200346718836673263813538542394602879386870268646997796104571919285865549712518860121293686965997503098415549963397618068688978492836567942533543218262151739662694326472728461241545082375938864912739722345226201988289367670572946767623987683281298204165694711586171100505734758308766939097337861530637638986771622170931160365299095230283310998705904809643344634869630138105420041496194315655468529002730031997077124525093617559530034139847597051876682803822300124826454387957392563121884654978507707295277595211365699122793154377617775742115964989561582477655304331208414438720379203121320449648145179781914206943343771959155397816489943379636383624434908148317466485702684898643637605175090679771841413076380574321051591483751087259961737050421953740070129110132522884415380803010231781741743139659045422302597869421691319293344461771055121119870278449567520654211739204552257205673673282574979827534661419430317364280151461856771284567027913807113219447505495919704077106103250689029074308596861098908168895285473715115515051850492316534458962808815075092635730802839096189980619994977080001624746938928071365320161642902133444460755000225904635629868986895188510167105077581937352866781620771060235878578958735509380332257633578545925837958878826691690176167306820660239066287013288565212391641738622678847628339708582624110352039872999007605741146132884777896170627779043487523450418171601887900139509866279070130205085223148840692177532332182906798506222294606223437395528550467569257165788270752146041808973132794965574511416267031776131347651048579379154237036966341679126599506156125969915929014963562971078335361638021309090203505123583495288975002067262163491055919219982288588120324179685118209092899365903923531024582188726360697321227419059675412367002574783442590541121032945591378966771549949842745049610626701072632900659447275179225751216905941453681059315384971230517936905684102553966888404943080342252648987185233487162704971943810182496159602027842795554174160825713088875079283326421351845816937805179369730193921333111771069646758023567560463624006352722231029071744432929743225472494376139149782040219970803761623279685546737385793735941664756308106931688083082824258005014007548903605408910457833313219829148031325241830493363056453299652208721064364353432740435024682130535554969928324642903251147192486547866038558821556388002708176056207405361626805594186036921532969058693997646170217235219918155685331095688946167970374725689578588557676180562012526596835007624185534153633299381428422852429543815999890230668455605560972934625641320997985581669807516916656937146073398411089270149202695705103015542222998276291032150472931417987634982990745473870835127391382246237629463703592727901868720701371391714444076265460705901300751565)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [19960169128078940508553665413696086,47139003649063746895475475997948723039565456263774,23041728506159402168703226862946915,28188894899585663486611,253228318989209752806562236530835999445,9679220397535906300379796911529086679696296713,681275849371350552684388767029752941957644040460177825184383945502,28558900489821163078034898870520608,256938215478897508097990868744805753066963648557146949082693959456370985192361,625328694986399882199558613449912221323984077076646307790162414514,1709700914666808123218949934679173360438211,79292039670343611095956542317706949471995972209610,295009777635252683371334610,18824235340775347997534425465768921,43390294420676245678313304633371626377792552208209986439007204,3289468959340110905593513518484594593426679812492670886253837160958956,130084529455329796669145105623753493970733078563824,102808928395449162302300213481603189847740632390739678702979418992432680840497906852146831572152273919]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 39726680166009175521047261324696016887146403354076392165619985608024667295051126811985199527340436466867445232173907441850088054688073001845056454574029032452675277010478021741774058570223781242307166460757515551677283329181533436573225380549336567624290691541955134938557577973275552649186800666949078978231567478353682675336335272369240162838621974300125335190129332706051273988354376871609685522121481303029023420567552871896849143540753638682538648099723170334181097209778202575099331268913844462581143858643762368462324278068260111516637141978543942128022744805644971627479781966991326808209288574291102115374939141190721948381948160106592462596638687627228141403215543428824556856258050712986220566674367918523153109107898667970273460955076265969536482804573705362691871787286135381491964665886084257995521514702934853791204292644083577148725864638925501122997615103550915611679328605552851953124671304420574012228264267577428524944113091875331882856006635627544750991480368096951684039809836745183173166137541288732559785571764739721624583720145001690520001471321814440315167775065579186491319023484627238084119433114896067220065595240710582184009540492091975199266859696559362836410245278466484495177211843643738656372581854500404961392669676949717536030870096336307831455597555087456344428598369385069090783273895694265410412619312932099571482460697250600765652328048911631867000054484361025416844319000315559146230557385699913653040618898084032661430038069246388927300136132044067534435089266404308134023940132488125705512448739407807695585120942478187156517119149857311409656960562516673681537803612563645442886592013811878318581730894308623434763512820481250182730183900549623020805649611367983955152994476283704522808207556619184267123382266867993317679054129351505818907190143216778767041176982672431706082837391356039381501588596119187328037810824876891903813419607850339421605711690190389496499014171721617068125050400213649212072923681723116972830279693567175366467909492071223189171775966214591794067933950806623445708992046287820235563819415332355138692878394370509947172548088382948872874828985203484940076998755602921340164233887255420450505486976446753000285556291414878126943958018414200817896561854246220253398897978595395910739519376858202337665483951120243351225931180195541764978311405787081360274522282937005587272916171354310472532568924326750371428342980492759220878247252176184634958146493990076315204392449062444660087833877316073885181335040668327102719777526544202020155845587248766058231543004741227671225056683411939607578317247733480761173857131143566072791962483517653894584459242141583473957958131421401012080794650324400004245028752125436757119183716891385796599827972592442618104310060569828828211755266224662390206292164348840891266712610841674358667378067460793422388205790714166992645749010561)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [265995558306801545015479351,19797771170528532677318195191368781,19797771156016109621097509833821263,2139398573428091102713608948917,2139382853850444941256790133953,45677323469658308963911273494136415860310191295684,11151712112845340789462122867077162191831747783,19797771156017880778713777266511119,45677323404316783761114271471867520294579152801124,2139382852374705366970240093541,261155132445660990427254120,550786262322083119274198158932358058474175458340687281,295005647204031174551424434,295005056259517751550954931,550786262322083119274198158939611761055920800961580483,128983229165866174076626465393364325508516498066884,646588792515158420909567342633931275787280998378261966,2139339329125873209517441568207,261158970233154638063095249,302802569966273988762916163956557529071731775880428264097858113023]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 904506366693786969656908114150089441185527834633480700954866224691174034665133212624336405402213596701604908746394648808980469953447940114879054358659222531971591583053789314805309918697857414692791474421129082881992299393198000595121313327576028192626050416776457171461785593810233437883090335439643030139862623321808291249111135739997249558421333619622033659433630073679359388439502168698541144998572984591357308294104355579558765754145358231970042576048185087359611878796429295298828495267233029157856132450019440044769121214187828894790288562233015733518333042802676448772927081648789157488907870343926866694867727336477351152070279979099673538269896516320289698625302409710020189658818276276666471208194337608644906883285810133019036306730897091332637333482406551408880576427070353079126839293995710648228342311153672686781684698261354534521048837655971544714644174692864696187276268454126340657654014795056805214953194425566271184500281010993461789927673941554805935704125661630114344355389785377428943551415022966712257637156540842141136722701805646562258461753846759987133135684438080682681721333917420070234362458653956555918290785949826103559587462955059653394389333185175333987434344743937497569131782791345636581412717048535371816088715193345912482291491794555324249267066905700754980659053029419458437658023793116286699900628822706504366606032205101579328571323278028064290345939465028254254129599941679536337340616344435820862335366309361082931165390873355943635579640360986031166870046281433927986369854876409615642711281484660034890158043037269591670290616180728721811466651845203452381604312132311672825464800186587287645940769244070823465521849277125572620532948947304708305351797526802258623678977696414512958934923668471519995333179670587698272851530615080711075008825907776821857074962403754406930199424896259371510308724781230173677836791985912893365181535006901283739964924801197432600836557421689733905419498478032785459268016928618991643884280934901670860743000001999827715099963856858854234292282921292516229645415791188901686759623270096081453976964800019465405617503874769160218535210118399390403541653350885374577409278228148613791196962391763532207558632889499098505344037445218955266520544022275577800274469992803348173022078672705220009493168760920542192567703087952354730655248323813424337222314819550474677490428390066656598080010704772686038733503501650291380743745933186237168055801097732123721993452698900348025242717903710131906794909273806725626639810354226061919536721385491127806687042243024459137214181216413141567625399074154664471081850157093237760545312258301445775720539960017835113237787856929894661563475788750242206672159422816687301597498897755911595576016955032022925069506340552395631257902661053035038370476743783684)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [5575845142127783406640142848595655661631753742,11419179480482618354492351875383178631162383922,17039370105012288577350839655671513686922776185,5575692695627402826208511256771526229473021590,1328617233046934563349871148308126406168220,309521021757291680311758532,309521021180690184077528773,20771326816993160454655685795008269,20771009826961372542746455079440189,277818063226809448945831058095985020735,680641837828663489052670360903226650939207,5575709029181015031254757498752682954347171656,4512041061309486259224762421551232041001668866655866867536,83085918346450797260202215567088701268,45675673040271100444989298774259786337692653113313,9318219477255692044293794540181012196851998344080202584040,22286134879614078046185,2139382853850444818098602659819,579260996016369425285699933433432943034944494550574482225529376752,8631661474948665881919332854713695024904146763861271007225,5296855376591138655134923420509897638239999871883919773695]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 983238870363844340529179577685358420965073282865812858711580891100544148461092181294643792327785291743759509346395497228506027195095752323944505338798682601483567004285373886818878994392655476800656896468916395428664604150935479112351782537369923931965368120414330955674398146155157296526041231453116058357452532735044623353595255951966209347844100031520167275693244170470335978255921978629387654299877450850818879805593024166642667253127640917567573273986706919335348855689584037257694189349987135426824491120748029878690588096615952131649811539144429095569053965174748681562928848456347937002668251718748726285346136803200353262122034265168567202819237871454626465047612603310183416576001468022279750487716763120088883344737247537339358095507168912222969470019294414375715930923709377058944941756491607944877621937531432483857219699036493832907138216074631464190934657641630773283737308083010811548939166664625962097658414082347610290971833732838169957751809912899665626276075994175806227684366950399696946509576111467668640959398124963407355287836912164747702813925177987579865282300680139183880179747941832419908447358766124992778321368030275796417740407180000604713293115621785360208242965979759609901832591727798798560392471884935374425337203736928477919730532833991877750311272173600403411970224981085441837022229269907485289192226158221621496121210828195260817072728801491498354515216751077937661326974022812889788784220102360808080109263005650040537124433904611457011266468195210919585559200198986333897086186413547113628244184182246032569800242631226849631609285046084192885944004812131106117394015572266616792212043119063283993808098426540133584404837984286008919756708389933125882712572556580603091710541868567293314936385137990064401181645135749663640793668565629689205152991613837854884593910160285113606615647123143258896548595780954660486472236432941444062448601185296985062290589855829423283070858196997765266147453097585689864729237091574680228503873118755192905772908083860947482082252361220933105399868173775002654345870227881397961425812860289608288412312743213208036115141583036963893694771473747880312413243584224368315060436729916781212378496341857306553870229278666683288014073410169890052569763626862010272786204358095391940169546801280613665462458047712043323462624435701960320794527858055441134248416109855114368092653940588671353898412933005552648062611688505554344872345865178301337667953439062887603735799256684277442807750938277466270898055535722690875169293629681313127771525524172490470409562202943423932596281846479539234047185655126122918238220248803417604805251102095104534806436870617898742721399395111898686233709307027953458167055577468765906471135689705579710590279212075060368630456686661912837723359395514314538766297278983052040822031606261243181215553036023052)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [295012141034357510748786839,2139382852079053137811956060316,261145687928841642823143581,680620566610561317874936408440918302183671,3763491271455481050865130688760,3763488851832612105955277459706,8631661474948665881919332286806226122509584748165840261376,34977260815278487687426,2535567191292615268062612574471,3549230175824269576,12982128803609296297551719360385305,5321375302685536246974164314023477798160346501281227133267,2178996933336257329013024510293,322081426016206665017341867861182663254141571560398763296123113262264181772636,199037973843526106883232873151055647811627559172469192375374905006899022975367,20320439920716988120784350909272743066144369011987476327861460679721669038,5662010086231022534625183675646791388355734865101611238262157651759546,121360227140908993165890482829220561509738039158710170308333625578533081333362700694868431,1630486515201081357321546497833980593384708333314587279386999802217014066287923678,2925457010532075949453729884911905669807007504035796664127246498451947,66718490445482970798052752188051411736565613994740213822955951702902208690449259835306151272820396543]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 825287929604317845963662125305022546350917177577704582357316549628280702462076150207725014807764212585946254599363990284094158567489282158443314034515483056824426206846777889690734147206093166847491654837490427517028684476728996294849536203838618972182897870146251131632115128936549994392893661776601311233960356381314386544606710666174841237213304206835868526964453387361707780716044684586774007166232997640951463868852132599408650927640341976853937725153040577952467370802802114447538676101604655727069104454095117707450154563299767984693793596752612692981186655898623324154303285519954202515296729582340201659505156250321255637881805944566275816066515841279629846102221217964369275469885270009466851160610670581988413492524966765671627005373334598525897335074100674350591397167045835148744656971788479539798344880530903385477345888913302815204147206645978938505583778409464076448758568665218091221433179460667297062183329208646132402281970407179842133905698040243923934444836954530837128619321634366051900055038593652896613357239258833424211969974221648956420651876671838286250392735535281536602707707688203234819040968429834718000577493148090037523073684827101281153784930119798508313478229025353280091807016746343558350029272033280682082306583028215081014133414773939918344488047408733234449749405218705814942278214828724703401459467362676693574151033107424685419154735520428047856875045813107201148130452107176678709924991943783887304768348399768461422201296279420965681890034691774061231759096132885883930666335291662968418920180212979263395926337827658775187225154559400205622898897457905362660617618882847389827877264741368180444451376151427325585143659369534291560268987062009469342093714726231273818827911282529306888513704447351684205115979075294410335250311127047242332454796894959388073092498385571654274924194023923207360951482813550670305511051288129112282366663041420528481857892088901712404448133979501585819531115941369625414351497034741133808235479042736238320428237107574307875772993463663612668103781971020415857922782464995040526684832846511578225639362545834931993853324560230638899152963769458117687280137801023472284036001168901763838232858130504666581359534144728664853444476366038290036007801309032656329278632428888104559392971957405630308777982385080801110912820631900842300873183004455665139448123153725741770736258856670269072201833698569155017553307837784708598603430980741187610809368544765425051568322657743702661050329784274514348266962778264468685440469168278132071544822858505167178755715568917144822591667460623737764136338678671700507871064544093583391837639518332197168187609160856464360373168352495186504334168204955321969137269775587216428870171538330806499462223302736097223486792845230576349122447755182299033555565852740853496055898556666490)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [170161468227340441263691931287271002762,18596551996449538069142,9679220394877206880283058678053237192604177130,2535603466890064579184571405102,84410846095018810516747552588529292085,36962664867229162182562776474980430247069467447639345171977031,231604498941522927529634718761683390644438193342596576530872237016319808164743,11419310086427089654414686075684323681965888441,29075095441981796963259,278081128415299336834929596,138256263751080854946814046342690132927,30108635527666307748800,16876708012936655694028344369107907,15254035992299359008612283017778116,19481311094466365248453,27747505077725803496247982564266950,58588696765509108257736,9679182258657418064682715010762954178732151753,2416720115655601801582084772810,261155132878006552507339729,5397237720085473330906447014348572181034882004,5397237720085473330899193311766826838413988821,4129908222390964493297386673111,1862084279737208899713297306584,2535528505666423584736448107481,11419342797407276596376876159631574066673538011,17525953121989682695357399925806045,20771534832029731627527569276621791,5296681772118969881536642089510425688046317546208627971059,5394761485636744062564016826651542051875405975811189298174,143571552982981387524900847003867304959]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1525600446178089655320046074390824138632853320438389996220784879444507546065684232269437475995873203308715345035450658031715744878985336850163934770198683601365292569300239695999084522773136711349804716859647306148477237766035234615499438890205273588928021565782461714749283989414381472058157810290677971705706996446458106569467055687199701440004329081821118655677785559790071580180025581273715050906649245235838549442979402134987138278486916681958812431034536079006992727845315775629571880580710611464642963826513987387692911640192252025684182419190807986355286689125336277260702520366929166305331028838057163677696052177286863328698857635926596824068725445291292993526314270971013886601932133888065028695020942431041033333539273610370248133244226228189982677231296872074604203661162727080039915581777081402253575890332182032374514380105099662965510343691793464812123529631605311412826784020060053302603763401926076518783535734355818300622148561676566362062622062720065944698075008057209156685863400780978078227172054366547964403728399312181403557008371364604400094569460262322188918331010537396040957861767796430407923813086168111904502023374862692750398653627069176478504539890797686425535387018667063777380861847458487828122013881176427576881459355838575344119019413787030660645887658643102465621643894483415626918147500295769266910649989710320206330424632305717346707772219851191799714773717389002272581325819908942714758306708307186912714245873977259136645474581774925953187955107676564297716808354267224283121684306786458337422417268214378843150858705109922376777759883678892301862466881744309907852346865202145323456214139261999200020252028599677883009770504408344265209960427272499118270267419528704039706018933511665094809573552770377338433479088105759804505333827154429224836142799950927695468175419607483396285344493779924817901711793908675778687193566725177298903005745227297833366758655754008860770317935915012416202103924711532023125047919078426100486684519544180173007131344935782723186769197917177202136765811804694450592519768019192195743641320989551763429672437950873192922314765237601139570017660880783376103994334649285782305799973943489156605279549282645663710306670915634943873174370955759017245420626588369969939182299178448691001993301921654683211417435817631828159068921100630133923807756294298459449061144098794840300927606561064193256646368904513624975195332470404422090125050790261322963563240190562644620129819917358912950810153511585651175202949790055637732168524663226183900524865121236948257926100495017816147915319863758795518498311849795718477872863698005935029045871881278260910502047980427277335034705734230298511230895502158176044482302533115472859979026102117392738192609300614735665490475016665226453137590360096926298596524522151765794658987341394529827990229539050049585634901088649197926501175666845187362588243973381972)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [5296855383898468566515554498640733554190554042025097581577,2139382853850444941243904971994,2030448966096610019133438317788,170158709324407545182366215014141842658,20771534851374907582130056791610601,251482546378110280455738602,261146277720231247856030955,2535528504486444453575875581172,182568018140783022021825805,15254885853956009137859212679921256947897881910,17526081815759922472238680201909637,309521022099644417903318491,17525824338742845138919611322619357,3109858921119466429900986963422,31878207729510750803424,658842495127621256213280433565285136651747,261146278368793577884636644,309521022099644417903711718,3060328028448395935784543344103,19797810808778860243693994664285675,93546988228034647149295166076374814912706308101631]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 29027721631199850554900251768286722571024526381487064447425982074662434086036879080065139071988601864799590552939826909255823603591147920026538299269624428216527935774512528768699282299569761889557336016810338385666087079468899445566042520615548885762870381934083731522788606838970987367262995438077950346561263225145281103210217982446006607769947753964479640492440514576967121032226386527607756642859940840532129621856362925164374632264871094637835414025120064836738775193648476358639845830133286914793980604579242939015906499215921323725116431014149690534743691237281238287641483588669614917969829594080963646164529961741022987146987379814113076872426263051161379228695098579118415479700426289995678306696924593389266191245178681669774380838255949999718934338546648121546453383065529996614838445146136987947989651728072533290757515384389386892619135884954055452676053719263060660511067870746606787126362146925638849779016876633675873886886634531696218070721309095248056622280129442946492099679786911147148311647006205836740869308804731376524489118863188790183503057268552013825362750204372142997410774446868282486098203908039155549522549174785683890188818090317678679963052095842817836263486416435306927531581465711298415453391637438863521823802023533948424706273086888049386772497612419338795522557896797380694383841049241589233066145110835808384335840872520895023262696376439958070470153772971270855077064445027424044034160508094681796096857352494768391856323291656971371911031394018754727715759689023142843597038182928253644045340772900057645048954177372556897041180321037501822679504838516138169653890521557498630859343958993810016758133593172296942017431927608427055014144164463878742217941179294351828493935761141339348990063889424140108189936908972344584683276161051931930979043177075613740815318416252722223315614388288577828371031535540599299111732303463516515554571784360208135139545426746501648600998369306523823167026107533453766045225553977112598193482121604966986623730146818595378027073137213400773572652460947369990024959740435299359386526378242614453741938924562111657295237054769757364427383403605228867105594412445914853907864381061690514320878653039556484845071285525662317835468772269985761548426780446330940720042274814967499710286980699731898807197521292086514724575407256076263479887037716594440867993755656873737453403702945845978817964482902408613437575184224901023060082869165665898006077460114373827340691387939708409071698661674261516363440665397214217469471878828053398200568457752214072581643756792355564396415446837495648508587951237844552513680901236453239006360061137626630282948102270768297373829469313097705028828987361027743310856247391809647510214852500945906158793242893238280647412038962998376565988320932227333619671703096829553257994932552242420918136795060)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [4282200460158942173822407398134417559207990793,2060182498991701489093278455306,30694389189707785209018383367716718528076315809354,5394647732213404295776696598695023099238757871793454897018,20771604159077386513540159051192194,658535103508530564491813006129384859616911621116581846,658540218764261222652026719026299366607480416880482297,3496039392091609289092491401212,686223011337534984804373213484926695446290562865887593312119478271]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 882743732081550805050512012700673540150317559932379170770048436645340859322301748721285902278626502885955549892670735261481272497211584651297355380605263558397472656254991095785585739556238505154636687507323472476218159094835297892975009064156500568830562298102662777897385437889773832330560627205241301697063587000518715578314446829645161894845186596847655004452399478695448720783990786893241307755279676924357234478855221056201018074667313071810558884647924951614942481806428792147480807235545270834210207502596194365008141917333075962300557683186573439208825275037448107780193694590654402904208550825573318360323440360348479902158723962433469070294234764292145262481353066655958216322043189030826593910293718382243195798420275892554908902053045000129474129587692342897688141903944552288821624222352886780744062672081674533290970873077395128262927997608079415936940812653348568384365989650486241138615009150259016919042722221673642147095149159220120417909632043830236177343879704079190608665323837821558593648219846073030611421313332482550595587328986621790440558774590082261996149395616999751539803093735119232162738931523872708164291839154070475464406078484723129978363616885684389390610813266631025478447391440490816301095064553669408198212463554427379907317946252765144550944336816649335356231663084338262376986198818975086910112889550209756433301393942114798714522514056157601167494177193064124013282922120552838411588023100846225716253606234185552441195665929356443447630857864846724998056891895961994851923389516533878431335248203124449022221293889439277475617279321890915717330883036212447654684388575504035157562780909701703648428564100376390204850424899657480187728737751436862308160259896301698814647502644583145186921915188566614350201635458057027617831851378718763376507356297416001473983606513287198433867289010799519610993833152142738636191319980302958377619245129506016015650241656801948338834722714738592450679733742349131896288411775216326210879986052553581305150344150169036034914115801348268262311703157729715017286773432656308413413603002383157893420476089591999743374473336676839195609047827142006320383350332785533508378940828614287850254706477952581372770995963866007924463047746699694014784268960793918675575817659839015227846163854826357129918756660992794375447055390881740044058736174943960622909542281999258567297551744168308390068861929003369846200531904582024116214058292174666161098461567109494068548049638432221553017996280120702041851170596820694442310440239893627378064065615153037823745428451130757751217776790093053320831680471984493877698255055763548741638672315948502927165426513325883496223605102915592734227340578539292733444977953145387275263522100874237754895449839446638633642670222814635015362241060465944)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [80386336926880044752267391219721922265364731975708,40925792718945665960767900736382280734654553315533,143572607906006375960495949711672105192,17526022453877025374696974108612843,113022130412,6277832110604778057482529699361638671402668895873330764036,1393958750784913409209621019500647797250369,30694389189707784722230643313509861690920549931509,47268847952866733672990911123287559273922961480823692879222336874887928319]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 2172089586769760147800533331694626407919814555127516218553883248845419520263791154686328481671538327571828972851938003255093083283673772180876894319505672010302524664484718288642474621024581509454060468381136287989367696852852810418982265660326766122528404282499140635848904487954924492597188830516097354943290119492196442232085049202829787211590335700662673728444196827977649480881436293772465408926185888641106247930840901308071837747001576588487834784872440442761526245647117854708549547773677127593427830459576561552079243653367273637164082014171358531778777341698101675614384181749856608343096798679065264219389807994208027336641149560340842678744862647575787400663997399536144729644408322543026460268882343963158678018601292305843609563839626448956286848480324946577962012001341054683305758895115230943105919387208599458595472488174137350393221578425475407116881074548629482815662497079649336659774071093725041019667868258020585231871362477063928208023393483610165214293216619293690709813562023678869224582642690001254870020355107109048636751823560173234568039818467086803895086714487440634480451530438174448411542696943756932326749965194408890965633782533912864235174757133248278183861120077922285423846220563869888298483789845015535543314294925044663245428286599363616117766771318431733069403954256093459146380167177400461551615975797378951080560881785286026121164402497645702693341720334183496407497166464969201178590460133705517868339792114752073407646311672129644696131545789631952460336323034884981590778828935372296894783347240628196022454700428908508868671909285492665410372168860921785783943743131455038382798089718446261710311719237752599467686061531009817266484582985647437574072540007008233537934391226044111400427000794099037019038210170522435081675082039968250465249342244409334947980161514907976158708958931110809949222538606151099714238820222830648378093097685127381098960931405675561343071702662601565866510622783412359644699216938725574908563499412623179778371737541069047602371990813857580565785905864444522672423425864083903481598678400745394109455117398581352167094884640066767350368172848577989032867109425218003087239951081747089378371231902050624196934430129679205576695763275222760694845901811330653993735807213843332588664466193741769152860410738670822741514838030679634449045819855391740568706999676397074947443511643563017941351928353615499102997795205917265940740639532015552620482008472069030717198751288794456328851666711006552749647562797325715130013069618406282030643524100030453400863224516013217170941470833994843807133826879263032457464969846454494140414514596030950660773454089383706598233578804921671394410083302770051106756042079131145299715236623186192548393691262132074999211153868102355613733994217247928329464058420)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [55832768684390948187193577381879274015,28558890605644399850649522949904930,302267762383839047575394851,85080896155065975563353879781588359720,93547256446837478030520227552928802510721870944822,37783219778019406109274,18596480000437815925339,43591259800826777140291683537447141510317224909969738143292001,26946116418577063465988091101204943506142628232274366161660722131367025280,28041825482103433353877,309519841453742998907574977,3763491271455571158033459763909,261146278386880552752536262,265995560090341356329392895,309521021829217316310244108,2139339323665582940298316536664,2139339323665582931502223383388,4460606417094645705562871590955310022461152120,658842494559684067078536591593563551357817,5620310519577508340348694191456007955773840252,170160981231625243708859417549986225025,4995889654018650892385694079821853833606388616,1010253376240622435536258718603,9679046145710081752108194917078009749862275980,15879497298910910801967029729940609632025861015,457377388521146581579800294469076777098220,35079920082983602886392318928106658924365686692845,27168563089932221579773063113640376721724958931493372506792720741025471487]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 29348481411399891273942086118948247906619948910406051130941574436350363532493615735209399403892657331253807928016748386183846210435310743011181855634361338685468076649249096192900484079312414545953951341446699358582234282592173827096082672462557806084413568250718246456174948754479853778036764825203640093294386290246416609848131537309830105886151235377381706988128502724744915602693274977496688024823139991555207817270864769920310041212788635140343823025504439489118704069291065838752889793728666797560827917790929911720056979527963851242575665335239914917896850567496490272220444435019958528855728143913549973251712502988012021535281460148152158285943383088002902455015899986428115020696695239896460860205721991428399701471720683435937231512516030856590970029846281033680770915136273574758282478319710050275820585831459821873083847644137804090809932310913824205838705572735604245984595527615380606450167209791697249046147048250890909744585326679395861746989389354496180367340709467654766192653505580102675987772778298562821504334947467555487301499326258651282385250048220752316051721157524877858418156737469250291144193011035659897053051290514601091959307014553564916562024462181319876187193632424998574140984890792372252357480088768591739498580953562476669651389500701725494129581586706772445631244806060005223795331074285770094451410888041539376506955974606463840316096026547004156439072073963201329431874421539226111983312645120209263929267635878014722677492150250581806806168134809369815914175554268688547234887995557048114307655322883251594218318160168133014347536443964740903890669924092436085475715652713973500061002919961594091937832607372260979581213655709454286130743026369515644500684330933682626709213905740054113032978973619040230636911074128811941470544064223087623292138335028833630931978176780050630763054662727695287592793724876745646994215866040832607329925698718496969350968386947824584785390160792615258352010004562977931780967230952761054371556692597670342225258754579851908433504308086863038903277676061170852468599059657944560771469483738932218452181095605140157540549231138571301127902680585133237976546383809589800614125070590701100668158462522403598152043211823030793074148966767087178732833664975895470137863767436494902352828546171574559957089597001962146285673865451332707990870661163123571322303461681098088227383581531659896658231456493469299527080604473770301760370931680112010781218073801285069413273635307643787299427930553668724687247667235986623870950503418670306524137208635736050141182267583019750947184681314991115230747851640300249915231872754551943598643812257354209762931641465262599224103830469097138838559549183318414584295958341313279478592595201276935895187715914609347601739274187370572504705229007626703145172737997894248606407698558503369019198185537695634159595929254884981187026842407160868783399319607325596065512245601238518396)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [4282200455506400720430585844774123130413308943,11419342834629717435670828586998769538481216576,3387128480717757740762035608641,138848231190112798406212698765551474595411351755989,457380047220536970175680430221559639235809,457380047382825967237390863705540105788642,457377388521106967498543162289284083539172,615286351593803947382149764743752317066469,963791989701265074963354177314389267504358,963795977385252429710972888735570108538087,1029069710337602304461431916352668124241128,457382041062530654803192277570315761147113,457382041062530647548751699985424447626474,1029069710337602304462317468180985518677230,963754106703385204860976418813171277683951,1029096296520180099341181766282432456350963,963735495888782119476463991708175367855348,1029069710337612211609704357972251588615413,4305953665045814518,5754272881787592461472504857343306798930779383,2972677039846907128,31879288692395890236666,9813471299916087787381688536806478150566599931,28927161102461859159292,89162126515010455128421707824818116216852807081213,27156814112127991045374,32469494366986883980543,31879504871771583700224,9813073850111524131256363315264997845295619329,14758908595999746710791,69061528007563513533450677535220061183618666650888,36012007788691680156937,9812785269394536712923264791701302080190995722,37782895303323702418699,22286135026951052516620,2416724942208502436248903015693,1137445807864532733045121484367557212244083449115368718,2139414284150309039782274948368,1137445807864614410782392477985657468928420025588702481,766328162747244188499349081311930373909640127398993173,302267466641313578116734230,297431761831604795537120535,261158970269229623964294424,443038150726706694174493856517759694010670190283644185,550804896691162556207905852829729022814603912056855834,766312082125232160978354038022343864705644539190369563,550804894817595049250040455777275402270997636962245916,1137444711203065072031714936145413780513382397856898333,1137445442489232304633700589496273978537680833903516958,222464193916022786269404447,550785896545260372974917391463506212337745716526112032,222465965307826231103479073,3387146615047755792563785489698,3387146615047755792576671964451,1257898213499540007081870253348,7846760323812867430071865068750188271532213201685283265829,2436527156283483226676721900838,3109852877228238113106425732391,3763488853161210035821708500264,2812711000025158366473415712041,2535598632217677814875058527530,2535598628087192530390775520555,3723985993964836065257055870252,3644646609242095470455102659885,3248549315490802066600730975534,3486192700884326153643471723823,20771623961282312071371008231267632,2139414281789306021509197716785,18555423374566254189924179131478420221199572274,249912469606897050685616497825895079219,28559781940611000341638938524409140,28558890586300848794992708804336949,28559227342262408222011327688760630,25111177983854296311054073434023836892609132359592211153870135,17525953113526168670173089349000504,249923746626636680276862799100389776697,85080733846231645060448787113307692346,85080734083962077540762162490191437115,15879306736797751089067906475286580788673011004,10883967038906039251530185089471015302858562877,680620566691730573998758290784507524209984,522729549008282978144783954060509066747201,67236212165526898327780911209350666376584498437447,1137444711203086850103197955438865908821074628011285833,59621714433636843150666,114094038347,111947930956,18777684841862303207390455283221626322879176014,57998473091917868850512,59179064712635280153938,59769360522993985805652,31878153758901245992277,32468593693245193641303,56274414515200568477822408180937300148386453970265,9099254001115197730172265426766378374707469659,63948012039940455387398091401349476518266321165662,178935780445816476536724831,379621450313938518376635744,78930455431250778619349443919552770287212515482980,285339111073832814094212454,261155133040171328833477992,222464193483615634893593962,3763566225299019050816625335662,2535582907033158461037272194416,20771366446786321243175550312144242,625328694446961451449167318528380593034698638220519941484662938995,1203382021391119100291639982768276772773241,2535598632218290407786259176826,5620245167418238108922728941133024820772134348,45675806953632649043369033965299710816871197629908,939942135747286833105770154906282950082428185509486041,10304424831359697510227923646307802,295005056259649692946292188,1053679842546887887496870159776635170196754702405656035,127286633775162627470897011289355826263742066076635029803900347869544447454837099070214976294469957913891161883182288967963421765720359853567]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1262374534011991429974886762219371241496337205673548684821536672884536813410526433308318079464286218497420840520876559010283311779880164209221956392769264987300591185559845863068810433990344257890990323210842083764262230634300982824413988431931103974290788076980522220390322817102837136969166804322802207045912702324050145700535305428001657492008310614416025791375498391849798291444581943446849688242824119007277933630948571224207233341435198801576538028302763733588981886549642990681196665838139314914300090994279328781518639586042748479287301838303637879342091661544783051714519393237328113317867894027104202377756306345991117830415431264114110248072306947613499784037063607365700173407625443633128881239644775114498541102762578648065565301041649938682416589139306152961453571128624047967168693967109545477394975167205702508057301622278573822867300231310074493347460817754050047975048796146568158953152970875864871423761164468022465633678992088722740890936620504343405433627487079941103941518226535739728341297714876285112931897992031028769184390829135351861903225302413482665072281341071736652776687071205134419357001351472093385477483870254035048180921718603271134823230526429672296007625444014914838450287622611116445854952320853464681641877308443443723421751912241642169306695137459711154640349423567299648948592769532595281333621397510726209662493883849358402470709763244570398756705938218081505904211990497864930677377619268982523261428544310307738334480724341494368047054024668841778268257851990931874476659686852243068506759867683454089830297034307009143673363070630116447833486467166774537441056149586090722374130021536140558626317727051491677595729496540259637593956117504374964880554037678748397089599615286540798662182219243344387642943812187401994095136443909144851135723043951608187300262266203340858202803039040328583858778662677968055315654918966118897118762212535849310760157332955752224066811327371531295249200235181775666031340256904291409583387238171718935600573376284750464360405693518308573432126332073547654469629864168018315726208089507299547792437706913431833132866632943707160090675910774323688686712760358615401609663343037131390253384571453888394869598824680922936146738140143856839451983044026615733180594655592551598225300969741621995327172749380304375738683546726643074116353044489055469396574461715808993294435567642920396543991262688146814334482887668173691286742013915808691048567380894443624264876892812349001365016311827723243036654601685818183121917938275339287717901389996340899670161284141503368500218049341555819252796657462879968023685011712426058288321314202504408222782069230660168092531504011838721353503874949818412942685015654021022429356227905049546163668000307977391444940535848188300673874335368290705118606917711202918715998988156344601381193268591765024428854363682478265413921927036251821319040792396188367494176298117045274688034402730313209497683077604916668178292526694585162545178042305689974298918447192350312335306185810586459142665966956535609934784063939215286431557563816868111693359322108949781999585490587028252640905303380115222000962868191271875110021132205765428028281685713374901428305534792082522371149673654642643077851699893895040471277155105982315555888)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [28558900509164714133658722028543672,1339513579948089040129841248959328083926718,2416681417779997295628741402322,457377388521077255727936425637721265069779,295010369642650810051092183,309521317301386068491067096,730375949026670733573208716416882469322298890278592217,295005647204031172940553948,2535523668783436281407173779172,2535528504485291532071268736741,45311546646912009683143804643028419420490591035113,84413442253358855046443572171821965043,2139407028233919880201621888842,67234428105918992868497066140145463094123199389517,4995889654018650892385693341753932501620023121,730383987107117632157785376088505300575293691933155157,1712162320920012578513631258494581674969919123013447842810994018672498,766293447354935321754748099108236616670472331921121226,766293813087309042102737499640580367001711797554307022,3006239765965611285859154326658345793504087554478197911258342835380183,84416120086069619604328332739973504986,21156272665259758362017882906094935894583317643447840674214035418526617686803508829551997071794807347435195073489941504909302,27720729803702088673311117676669526661810470907835907536695344283839913983]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 35443760723812801002866973548345850930416713695951282558459030780580114534342309379505229688891474092993458539887543432681274247192356796383536172613363254313342128788543607381782329043602615851123755900889665167367367722062939793654676505224563292276675450429858302989390604051545922745186068233491537994127251559849068707488462827687685184537347523500520436567564430456690426461765819393750244612783729130666419575252848928099376594144267519932723440601105087585500230375780307708579191668845370930209831690826826508811410882786421422652918086646743451126771704403944024623281561637746610747944479071144410941172125632531880215171990443115023921461292642425504878441738864696979432956793057063864271320204648743698195091502588827707081622533495098852088582556077415226514339818718296101386217470462135377791382814172148748102837337784621168845041551519610731217559288466237426335430010737885484874890288574959102262377376814444008893346751029852895943679171390387329953439156355718880753920365347055308781567014757073151036458481920251380839016535187734975734518421467610619948779527606590126237266139146226368295576997034412436022533270741868558500988319204085422714151643113363374175940264025832537282935208113869589233486109260108900935307254362625956667550374389164678992680734102837335704255565726702968371944397604306909023027163892742598638081977758891281527928166099629254429474050862532695602332726915931073925849926348315212497690125277543643475942053034937477833360400551972868261891022505907222435112900138517941199234491387228953514710887276665234192168439617526889749989121050005900422156543552704839111190761889683864222369246672991979902458306401496812231952723614371355491029265209694626395702047607539605825342187046571074884146686055798625650445575120057038473591399634518601930751369876750451794063606398120224174283047159225679764603319247910844401729787444276197667495114624007907654363024125838712904392950162918627054541925863771300939345503013392125745859295779086202479288380577964850268109523550451312019296464376359012175227918030853681761270926143986623675165694867992511255200428313669169827366023314577230990375782038158876424436467871392655601224296940583586122936482410992628121711024530115432411635426291923471609008358796427292339582657164060874667377954644596111599714427001703101943897977572347945910287377704926158231634387373067099065336761610435510609214402976603664758111763319956488544333015596911400080917810568527691445146602713463214685316140114721337270896155888257267341093556577023626910396869145885399588012646527205770671281657082930970860517646869993868283233175140368794581955559451031320967649314541917234846466349886262989344461443790462845551388434175601152513060283734321226120078486701665260780605226781868273473904591695446951563544554287862275869856846570492661399962)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [33945450215193973842054,295010370146974807775404205,11017531887497743200263169294722331996353388728,84416120086069619604310258960319701222,5352636229688412084623375577785261059513442651,152879232176882277075528826136543388039,981826939461882771555598807607698810550460124206653843,261155132445660985058288028,76334069143360057946802450662746911991767194768738724616528346,1339496299578436233903888876517266375565808,3525793483219698919146614546935,55832200747201812705283684328307614201,691528879971548551493887840937619683041786,309521022099574049157308924,5983248753892947894704853966993499734462407283041166877182,20771465466279922465346161394803199]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 2298052213459121977264834941118442097716303528500394064727819507388140670140642538872608107282342034988947368943770781981628079845419352420412220950208792009845444313201235452631657824640549394870029992402756875502308651428681913650288123173197960768060668110822488957146285216973592209186466005318533738698549200478380250948637569064725796447631160408789514930215183245540444098726211819541959795316848381434077080140161582809057317794423454772174998775150798416725029970468081716248412114271234426500140301461110085062262943808197897413103672712796427507455186114213997009147005565984550142270678610216856402678268669530616553198610890787952973317536093102588225135351710439309303648818317562143613940438266212298211525954196667368830177652540413926409814043788312534038747679297510891183519819127859955329675112434870551785834112267606921290348224733007279380654675521351187404551677298127979239037759670920939582285099051958250252192590519300639545469692344906069912004707669115418637470685831786941326332044138080654232920162541980671552238048527449223495065351294563096925202840925868301764565392039064967835409246238628836150445683529298024034245578503101092914034990660411585106440864842052430058324961336148253297285726798176942941081085427000455453465442071076823790540223228777312074835737219147658185669788891580038962663684794380960183281631784434638771094731011028024552791188421639864458346287850918094823939164790979840543210354749709550496602160067678440755231040401919988118531084139616142582370406930734833291463048491466634396852977879786229921319126822663956270108204271237858663162314722501773269991379439264443864454022534482686160129505383810394746572305355357173998460611871821085716065242384288608299740332819298697152375651249575920990658576321755778084592325229324771684592642529064856871005138710503261307323425532901367327093063196881327870441564697240428272835844953898402975171329084315595232202706874598903798497831598113397206974316046547673616173607407522648462632642901269511867205757749276640669302960479133077898788143820217738555120055703143861518380062676297800161600459631951176591913542622656408040121337493796493413517018680142175688091557832923735093804378957764626155703141312355014095940801354939718010383012834109232866045062100952944445354447355696872724287614056944909504392263188352358117288438427963321813537181192798912322457544242117504773262688434044930307922220778581744178177112636442294309679253929646733116330893095824140096178071091353651410159691589502211900884057602981589457348377433759132596710290829155112437307632695487062093061296531422201867105336526293656831410727993634254179376064189224493497065754050880987432359476218500212126428264610589170847428768713438638170723456258766628849665166597241404111221047348554503731814599446928804329824358126687437779189396966195726886536297951027413528)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [426769706041897716916347393,686073061471863811077721368810791459021327,227305209928726561501766293,522729548359245870827930500496396048851613,696982703330798934589404045295049543508638,25111374104362275747478431562484435981052257699231773164233454,1181540805411853226109760447548413979681522,302797949921293083942255655034470259768409304297125155496087708421,11418662162214289609784162691914305827560940435,8207131615100331846739947516612158553868919703,4512145823208574810340780338199207081604869510325910823887,295005056475738919154770901,10304702164988674459927425531798487,36963498586717800199739599571720466481497497309728750147134463]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 50200667547780485159350754277416641605180275659759843623452696771805708565889639196055570559334142348338366746873286944113799835549566099021716670245408244560132737831806600291087516962124200565010123280246755584544261973724610452406021228752380584259962546725298372539420410249554155489092416126877741014712573070327335611153761011677842725418152114270063706773093664668302128930695420511404935988576018370717679154492562446282404443035394113612662888467105632159488547682660671500872113137672065686820123798338281329864127188332448346278552470131002553357046379643728204888048244737632395387747074316202735440081157140976599249845602395446258785779897100573537653045175830294649257421912590616310779754753645840129225291682380165993142327635172616729772374730329145136693391184912042302979135003905139965496818239638973541442406644905764245029449758192875043041735302203708408406804894397805574958929900554146248533774060982553514808404840931444130302568461231600814116265393482929508172778136787771112314180067154211922507044087079850385082480303791761913142272527357184167879467145752215247239482794770641290983343350673628246643483643551567332771659219330917940992633980206422959347657308180219594118389063186315780335611459200774148689311641281740839924919266545985004758300784045921527385628456093552888605296663050872347738825828772038003243277043679798744910878739394693752811650454809886369825275542225102945508678673057688384910859608067424170871458798311665047164999638260122217885911364975882413002458753747485460698373493923782065796302472860349797749190074704229353477588919300404201154479445625956427930402857837320923078371913763062458138783328009474006508014998062732770638344288657564600327501233779137517156699942655176911341379617319418572427530664535698491313034432464582706223073928676270173235924890161730113578091680851749599457087095625784876060170880643243569790687865220911266301768824410218652577863396952236448091995921410077705392747796543455143542482982452424451151462260492886642071707241808296161905957274384847498810302630810292631629092078599946932137878853137591134815649284620436592947582190307937472228684561000405695728525757847319058292063339480292764629058924902344562158144672804267022754235243790903193596683115552399849549969366696561833423961984573523329059199021787465612024150546039727190880486053256135346265041062962189338570582068218367399077702763088566810064190176465065538894186005918732253923501332604070129363037690953043282461254102556202126337699710619872094140023507475953000990319717226125291039176763298733957568430236639906816651102632376121105534012353969498860263747933795883784160251271968355497713137343143171669023427127717785557420923042829864968811997746716439065747605901506874519078024113435299178014033638135238059179570173254275551260360)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [227305210361142496621650994,36012007784290412422354,55832768684390948187103481200076056016,80390797386283191888707484944371300905355609040347,646588791979657391967020780157606693314740660249748962,67234606560881241950097337163732035925071498503651,969924590182454011243611623799378991150935385923811288326473283171981559333596744271235280388507352360447]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 6492624621417352396360357440154345412423289694220020505280688719990937003560839077125816898684008973019317392900006530399804055390834178262925450942493287087640769470968767163574071247794707180430679127058775993198792067784063272357064404319955750018951275207505929080441375311351964316696824551724997862129066648825796201117934780176055264807248200169177694553581436444367475622847223432415139807403004093183079633729079693221388382813653383502999989134518212954424027304533570303934366993093277372278563045570005934485306181308771740617231429180823181218444696262175085288000236426141160910313578603566359482894819134187013511414166818659026419214716595984577139281526635696617063096861686916677476947225528769487517590051897830117650406422744117166036671768263893412865259737426437963815249113368218111787803359073854088960598836236125880536869628007605245798421717176785919994902418035238475431116219664265452554668791742807514074402931684798380179025531837964660199832691729059810229369056639949157509124008360204741208685184379555014239196189385655249279948799525466292260420862661541235719569180686310838689991261188509284504410765768104325048859550695143757392104320162555469671693305640902954627728140360038300390588553203877330483137289648691811014984361236409797797149677436372772143123656151289564282030435939555006263714864012623604205856558222668753162331078848886218433606999989783658525429438885644446664452618061090307401265526286762779279173563389974182957681411094181218665537495696871993534118635988650296002720295762239157137719264907798361424321585936091995054844550270670084557494468329605917718656723119277281037056798087666135532082106370447416416120496791473109588562747757458918687550546203919574624378550694194877865635955429985580641309171943504529363656678688122605956253766453888593650116311794789199595228838123101586010941664829324652258316257842837494041077681528723071930020230444211448295615975378195268493536264789750138005585385276108420049268447178110674065303335446969788027647065826076323743707724512205254733913987527956851843905492037407798742918975364046151963377768812155004782014995359064349488652348974488204976698640135654395600868969415844938109652372936767408865593986352806728384165790996510328473553268316017930257339662047800166010064547434349612834805722044638904859139663631378560694115307288695479275588966838009934289757499351825500113625448079439564677870410630877472505442987366544198727678570009131034429956207484765302406377546039944544938797814341864601529200694658549900953077215914302011469071513430652117814971856993005636559456631732708782383211216821399580689785235286687832335122172036964797797200198459002452557442418957443216100483261999551530430675516543713761918615651063407532410478270189373)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [8207333083531387504819144975734824279319176784,19797771156016109693227671639189133,730410663794313753393846797327318275078567845434255014,261158969836807070031832744,18012919142334065363773543466428073,67234651162366322099360480571676965993553389086506,80391957368080680041390338171469328434121346148158,162180744805114668380779995450946643778,13357456944578932513116560967541176728142667151788805049263797651511944792543026407264,89161413277764753976749899537637200881310520371080,2047366027769437173489626813517765262567309,3179184777706134166669339158414,14136299914846594387996981181214531722554658448733437278300264307399780241,295012731402225464567687059,3289501876661840998760729555011176793111267017294031601805223693051807,8144334739579388618989822171607711275105654707323291610114531340767742149980185736508482462607359]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1019058791115182996632062119549745365523357245760214775178856653221905675358887200212879139279117040004081486021444199495170398515617695312028442785389318937374476085326888362328531376550374849739698748077493082478169962425188582649996965289738815011959143816112860539912824261376718159280126136376260236820376315912404200046505942569111374633218920332788673098837407237257784794445252471727200483892697509229587743828207806954175596839858110615300302905609280460816650746686136728981056720889758722115588620042504148676173862856939401112996057824926917936256902531697449842016527129126070192370289535821106220006057956522995042022344807527398669568174217273443321444638015244832121551596148261968474990914486209167108423549544045079284091503310938228159040854394128468794288804599444250894905966592985980744420788229324767256671104833377595962806032778643679604623062033925385463188939296748546600245419426941123415283223858786758225177931914397866949269434818451074568357018970336969803713482315010301404022025791193826944881029823232760715650725538026437575371151736480822147141289945699140884386885038494584306966304559130505532804854025315078343086610883684756377797938299852800575815899996872901239918219091618294626688552426705928204987717603793486802667200804813598891058173562708800577147402612045909468967213076031087967786510110718314715259114602165845577761473146815875925734168353888613068199478357360992772839980853856362752106020784764851415961221751642109296000777463908987939996898875547761957061525150687015944030133017807849731355863108964370730868687758674883440838498330916985735005716649773233526903587646885274072957659033513746330480320328841032842893799338354535229842378128190533213813996525765416997965754665292779079177096366469808261024580201119422294498980887725652032912831074043335792716776522447500728678361218520734005848264314766604637961122640684819916879423723075134675365796491355166619506729248337914381459303330478770041778607708694409740090130741650254157981813310298654056717869480169299101065871192488947354975543331013127325683261487831519421392573325195029047261382306939123398685501499022459977605553809931340583081053253079015563925647850074134002631608315051027104393105641796999263886256370610883803593855962348972768874301283101981750662741531771388118564287602782590335995327848055371287766450628025508950990508174664660636861899662476379008223315963336245581968928585981235199693142222594119718357316066218402792619967682010327956977401765312452289005029980642341819856747008621416856869192795109578994412422429345767370936631946746915516906732020841693092981370816453268304884406014370646843531736315651892882676904340777506599398323805431483216240037624561060286758028898928947937346978298269011748791215446533972056580)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [25713387416625717684327292994831669240073212776903797280794685,5983509180330135068079150079009489024475568488169221580876,2416724952244666249195367852109,253896265442083553451731378,27156273680172707113413,25475914766627096899830317935684038,22728766788543378647496,8207131613106489853062573707256458958564682189,19797771156013747356886596829604308,178940502578043981342206421,294996200885657632695413206,17039175239502735727575826860632535,10883270052878340171001329059025306398134299097,5983239774791193047310824854145952766620968727090861107684,464016455690725,658842494559684067077798523661235911846374,35079786131508435188555093248491635911466061851116,26947397167443028757600611127767116274986155637591993349423219580322212351]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 11028958118780152676174625553377195671042478306921239901572046110918973597603345173505299520126845437053235167947799506410527505667436381814134008669799064844195648379537957191758851284075696885871127362553326545747211929327716062338593622505674010074402028708385528576862864884683734530511085887185659548261107572460064979211995733235672045519794091799816452536483415897343691818894245638556826323584813258974243368013861245409614900888287936229186548782672273449344081367248041601101040381011006528946720674591488612036957860699120029846714863171298191269117964319988026430338946349410843026862991321584888915051537089654154324883766186586534124008937871285702980792614527159098498290528873276492785130838771104035607536766869494140122504207442411269310907234432716622046813951986628201806174536967045229211664301081616852747981719250511463915945020079354670858350546339721020057604787327396792611198624832298043667767880237282586161055194528670934736442709053249965098795011556121950386651426109852669665475726429648243418213825259764026949076829876855634402016744798409734156320545698580407051624928131260947124677104546910426436253352833997469498842001046690971068270694221015901703221348805953424869241366856843530416126221305607053966603933417430800920978023098538441149628475685227592238416892275093471814631989412707422643456521570016079610945809057889949681480887866981274637040096993806870946958387774983988730960904916137910605693811804672329121844612719502121754513616967136288600371179265752489926876566794130967904236095685270500252655913929661684025716708777114022296801146602340733160879103594610784049923846254445867047867198226040578947610407212143098073700805493227033624200435562449828658441298311032508444921882122240216555456910398479244065088075670168822653176537467206069873872961164266924583523162308056873464688042563248466812912202138824296940721141882114735912176549897990406799098627936292763508521796014186030048837903908693616068233731803240563223521775533866466620181537586635870258354329184145247042203332508743640595120414458018485469229295932737298496669626662373789167112528633845988963535921593252107124193160418714785857381058224702483178174848669967629759101291011676737453975867968442093819195517797102449960364442151624337944465438288988124478236049637245492279404916299213786207774249793520369920505887484783719547785349523012555212685490257432609986644096896464332235937498357739851213559307226056266804929401130509911072556614081875096901267248213357612330821031015107288787909133548388155141329398132865334392779442876938321814915517309941043705426425070340454014264013033509439106574436984361211111923961741758073654927545586887115327670698165450469706727809643273639350790971909959889214824826200038198495022726974037249818771096729070491155303867537807037477713384110856536973900674893988)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [522729547791308681692448680688528627264144,457380047220536970174942362280435906702020,562799521072503394935179409753207327080378893256704320048279513848,422943687353943898827581133446091659222047776105243035105646275397,3880787041932849503876896811028842585014856579,766315003389048703280327821384344700054211433618140076,10883231941252028051596968825813931851864271861,49016907034650957186672044659680227373774095141077382355676159]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 38347944990227008828444758759801706340770186127339259340427300327333470940343145446193757206700387188739522501615174617944927589071584119012726326324654708321541387612906664414191324106154352698716363271020694463813567907265899839477399590921231018913642839521139839672606122303080749002849997966973938724838663730332637430083349245401127034896116679078210099854697026611918034067248549060638377686363759022055300388312367905295821845098529014513797371580671216366855800917117150236378605005784810723213129549088796458882247383757147491000276263130285001549155001861476803710854500128155449461711924989570964080177121332980699105403379292867353763610903751972346386603763319670177125738153412984075147090136425319870475997023862211491005462039219753648854417002303283788145222885928590077261717316607432226624999902796129228433803788123955249873312537497671540568015334924632237102625798983950470898850269159374273274122227785395017947923830519717251312772790722823672712174265629182308567352625738761321978360751091704703523201967585752364630355655524586958156295903606599002855926116645870664608575268076177606291134792002422893422028427715474312192512810577708861900907329545655188807791124120703236912060998672913407931094569175477467691940120593887350070257888177255272377677342651156463766552484793545820240338176873163372343858977423706604586995960754221984103208655000888247019093992773364966003082764706514706411677799643975019716748904422833529966816274795250813692667588268597708817381648667130804045209180578674827475863174460628122932376837374428133618929806761635529534059508260313688934918103204891094853600396971872086918732206338958351264786843406256996731342906301794033516066413851442392049298462808519704785321136536889008191228626990883863445720896945914889424328705127431581621049315381433244475648429637342190485100987816572558562305338077878595364811019321246794792471508969742987963587638387090005338426092145618537224496978359199212194246357796729031126482097638397789808959940074792793263794555484643689599614074404393341226734640445199072205137969015338872087409715733146531811450601833044071798635023121613809392982318481773384209220868861568184306587274926626533838169069563997551042245190483024158419865465373228021420651745131478603512938484122640466315977481518789272399668732282797479651491027809731633624614341909689116271108381615630846948674939914147846216234106615257566559751902944815539265752000629799983708818110639653185131981125463851655462466242250948497454089300080748917904022990819918320883729609319881799426967657835788305633993372514513493014774233183082395002365948199992332346307753710401220883849855885108579940686220030696215352006218156229519504020936281864939815879455605007563248200512547702059554804447106072675034572814775301)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [139217888957801354763181832291379290194311538469889,138850862917650210114523087872898750881771108363279,2139312730249300666421401021517,625317445856104764888358448891543644147468827528981337970342816868,1393960089749099711392450242079882007211185,1137466269021395971759111631967821764548313411322309847,696981374102783342632902305183213308931433,55832200747201812705301705323886865858,162180744597126237475716571027415821767,294996496465969952686632393,461828406732355221535452618,1862084283279506311371218120141,295005056259504555800030670,383169562495291381840084869450125787903868541998394866,210649694711242689319159058783070398137202529021191943320210959871]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1207470164395196406622303637277823234281653019742852794453100410091561583076086269250337615412002899624634668153415879955503245248131302590165239968954204541179232496044717747743239629768153275938056585601643119234624652909458720953630908543982513143040084558898693754472573767290088242755006030134697137938783766510593817605165373737168871731869925503987149505374123786316131465295423098064252221680741253850536740000601786751162473453013207086375914739769334735953518404819310282786869750605344284518811187079691681497493795743071276399083183769265865019105343853988183317595876939601608387409459838065338265267635852691993398044000919974913138342575260048695225958404735312372094844834658190112622084164615223988914139199900556337896439983372122445313133489948202299446470963304768985361682018492474313766617696545346140021281349048869289159999730268000911478106245254915776934291192446640494437050702690715184027152836114507866149036571485449777708200770870127736950963026379631127508416930990983113017873095951995656577271814441427223542261840285614002913894110893717152848279624925416216302818367324305227657712810790119939176982303792798678947429894374174879410712534929135695974505658259187877911895565885448629775405943806601177957956636382015571811709222911062681028805472907623229697479298794190308733318172865311460457123823763333157007316465326100891836212313664090662083523487047107555593248610461506450032332381217647683258987079566931532538768471334647614108547714037736257041257494998467303362783858428436096847603821772006826360653651840359120033295628498681020522906125146360646750525886997661844752562983354619566316182320092582986990993401024948859796536079829912731815588916812573939887982543623438264569491742479475174434189727526448083461128910808096396274837175926592081327951909913016604122350417395000417093932452996760479208891985291997056444891021351594414766408723319816757681419241008988769394357800376508052788100384202115989898740331901656754581878002010167674253199815082197637236284133381639465616721183184821314270608338280241532317242465084626521012628383895049274864239159028684764995093615547501070022517188002944351168619199175666313403513723812310259110163979383308483564910074054784524319350317753673538013512644418790257945897287201381457721643287297485944706827474755127399549890827852610830157801230719586810172700880940712353450667285039810903451637831703359436791046441430129428175120398644041131923188831503898504674040455976324649889321507860778419167346020707567198098563483481804626126302084215924848853171029869138476561073916655097031115340647862564825789093163477538755959137951473911657864938952308954097882524657819526864544404095320417384274942155496794906592235301256094810580192099897822037513155143456785081175858242506433666212684894397954934083840620660146402506)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [55832200747201812705265667730774879978,461828554846790351815929581,696954120303896002535784981195051355008847,661534106697299594505304055751767353802116522745982889,661534106697299597830321156536007596422333109570301886,79292173469388895223494133230956788759499917946832,5394767473410424214360686502967574729944813298358111367163,1260198792911595656575020278877834831306987762130513919]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 22647770335662450215725445795114069118523843664021876948615889719070522108896998375451069061064709820068284844602544562757914987345707260341634558583441804530485615715501157230421243014716254541542581114076000508288496499302508579052756632245564056762065514987015945073508924019825246323015640871807328238287281919183801472972303943383727554043780696870472970532837044525480922616776046160360861438915793242527658325511195468763030757942651897497429036053197513924701249626690245008844377026746194357123858138150162405980395129994772596223817318606221829779318539979134205069970493067925806673928078421531569308253972168931226823608271134817242981673015461966366467286313661059841176889046507770208114507625776170452486723216713533179085710075928659410926994662966880973528983013580712937277204382950987173374788959428742516024063321309636589973395365812438818545670996047463251842150360895477993997485853920744462223253749915089204045901127283749273799471035828540905467228151518929240531380818993600413446478994498570816693628486033184533130705625693787560930422475881505276892052539902478791020298487708954674594277276360643920086457396251349380386564692848192391592991570101754329239898911316022399754139869185767993685994029605248208347203928759102842954493207301147179140136043653336896027536316908461614977411012904605079613141269632575225730486031037415316795013321674364165219026471304938794800894906387147135557334140850466209496727718546566636161381406570351630857010160472897449488277951298461153226129120995460419993699863943596947107386878360789804787361651059960862064382804895303579100427909160579217516043532089623677255573242219010941824049180513200631728461724404960409529577128866428195030488311974106925290061948301962366510813452022538937743762351028655137271568571563207301248650870462951118096556959003307067201419518513478265370759863271985906543562981151722024682819127715201064781869587126836248482986237389234132745849652799141709803683512559456793974078298177960986809167817810143424344834335430681688622124064606903444105154411604167638693509610949822676944144666396689448339448679684930089258755109233140791879947480373742478746370136843129630713731487003817263235573770976703576049326807971422843170265831251424043861129301731755935759585400100363351960106169148936802674547763895978776934038532467260737203806876022372336284495316477875645765815581995860401684853379943438070679571896888591300108844282997011645132684481795822973612589012058187121034164662873337173708220313056681282197915311677407278699339047873789731801890285841124559298900031869048456942498714159566583176059186640058567415134354683483588641350120373374475120191847523879757881430492706287137427924962723413866919860347825212503691743253170876542238670223179944)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [6815454192773658777498249381212311,6815454192773658777491652311445656,6815523521043816917371028003549337,80425109199180183969457807803619143834,63809759251868735558160219550114836635,55832525295475704367058374041314455708,55832200747201812705355730926692397215,83083565190750015715265421924179833194,162837244937844968089493845541000507756,46406780796101584242318587427993269567272849175039]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1316036388218694490004472452382411218515268014767231326733930895691697797310890222167866277140803203423133673214566283871304415882076955943871568599807564917734596360260191475093782879277053234502811926728851078268537764996606691258594185869351011879175198451260114611277252166091785354623834725686770210760728546308348135472792745799102116182759811653652111975128506956430285933415746649663314094583080957575494740726063206149514481917909573392596858995346908881372036664374293327434664497455513143697201581061712615263297538840059341143940544338313911446404178583786776119758566282261276646373997633510989690830645787515572186928186004987892374815935317328446192875435618829925754279848849722308749381655222594059486846154708478218943941034793690550608174268284484347346720514845186165111714328813186743157311693707155761954306674148730377233461786608501442775343423776775346707628158431010497298980492006817489031377506035577013956071242551352563422704629085043058075816962314369443112516363852353563981812211505258561599586574799692329870265731705754969808931761941859548582847942694012721049220109918461137620661803563250029227879282498145982229742824451225222056864986055897256419489487297154002848497645879675804539155515174457937177789471016548256441704321496072185399023372712651360900730067276244983418480723041083897455935953561228650027325599168888069323313742292758478959710204832481791928902644116053741748436049584671885948268341674332995708566797315447384882503684755113002731096583893831947625882712646944935403155228840866539699193518104938226005922890353202967761334524600336190463592500672284552663889011129195521087613637964359637707909658005054972611533200858495529563434043821467588444567710558232464095722810758104678332276499665012083038548061539788970931724052570430598891541544101687658366598572683157362295241925524392639631264306843290950196709447592638335488577541572382730983021699893695212711721659181559316838761524358659354106252513713758515722427308661314935547052626975434584373508272136500633756416244449823881012285431386189765371722274210818089491319668795424979077110554063796196421874065787754905777929520520776096051719738811049785440163892952291298340773281704252828658947194770470615524652204228119062086018111068640029140832321865549360285540395936230204071755740436619971057298979647487266140469129314690618908693696091622543561006572980081668067336352355684216780087621349234380065445115896705591427390112526357918078938478015892267239575831131177661123085821802444086043402174157867426099229162233253591524040108101854995482054919864992897179986244356550388366409122099502807526709178524582775748468800748744053367384735627715967375978298802527482886257378759259482227006188446424350409323694743618803984738177729292147901)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [6815454192773658777480656658297517]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 174 s49 29184 (Replay.Compact.unpack 174 29184 475390294055636355016748019145575498880778120595269851061898915076818500913001783505600549412479236159006140439572573129481699757503910114853293660928238339454046321403141494523979413540304826972271461375922876188329803450068132558605202954290359684448889458769747008929758293843083430214905877456099468588691951449150778729217079661714065076772726921349301321243116229402609627387577723302468096598788942425973733938029010834760566070373135761714152028804370246487486089788322115798623647397799489037893209197902666627473034291805930583456713329158039240143171116875959446742374392962306903139292448968306329400631600089981029234232496377194609440387704292009593428704786977659098185639118374548448036125294473340847159139632461338549244418616413495167327887010673116717476295704572407552425317475874931173257562302217222830511098797801570435787235807670185613602134802210938499340322120697391663792624435206859233566500848278129978946692630898736203046676911631556222734)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19342813276035121637752864 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29357
  rw [show get s50 29357 = 19342813276035121637752864 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have choices : ∀ i : Nat, (19342813276035121637752864 : Nat).testBit i → i=5 ∨ i=18 ∨ i=20 ∨ i=40 ∨ i=46 ∨ i=54 ∨ i=57 ∨ i=84 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19342813276035121637752864 : Nat) < 2^k := lt_of_lt_of_le (show (19342813276035121637752864 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19342813276035121637752864 : Nat).testBit i.val → i.val=5 ∨ i.val=18 ∨ i.val=20 ∨ i.val=40 ∨ i.val=46 ∨ i.val=54 ∨ i.val=57 ∨ i.val=84 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
