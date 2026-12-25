import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
def a0 : List Nat := [39464374272,28589718409218,46181904453635,81366276542468,151735020720133,81367350284294,151736094461959,81369497767944,151738241945609,151742536912906,310099059052555,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,433247582588947,433251877556244,332092513292309,340888606314518,393665164447767,464033908625432,340889143185433,393665701318682,464034445496347,393666775060508,464035519238173,46981746718,62014132255,49129426976,62014328865,389272487235619,406864673280036,371679226531877,512417789546534,406866820894759,389272486318120,512419937161257,406864672362538,512422084644907,512417788629036,244108494344237,389274098044974,420060960624687,389274097127472,525614076891185,420060423622706,384874976874547,525613539889204,420060422705205,525617834987574,525613538971703,138553767727160,420063108370489,406868430917690,402469310664763,420062570451004,543207872761917,55572860991,63089053760,58794152001,63089119298,63089512515,459650896138309,486040249208902,521224621297735,459650894303304,486039175204937,521223547293770,450852653797451,521227842523212,486039173369933,521223545458766,208928418009167,459651433074768,490438295785553,525622667874386,459651431239763,490437758652500,525622130741333,455251237245014,525626425970775,490437756817496,525622128906329,208931637792858,490441517404251,552014168559708,486042931925085,490440978436190,230925093015647,525629111111776,512434433658977,525628573192290,543220759236707,525630184984676,521231601340517,521231599505510,525629647851623,31947657320,31409672298,33021464683,31947067500,31946543213,31945494638,33020809327,33020285040,33019236465,26577834098,26576785523,22281818228,3664450022650534889795930886261,66311590006,67385331831,65774129272,65773604985,65772556410,67385397371,66311000188,66310475901,66309427326,67384742015,67384217728,67383169153,60941766786,60940718211,56645750916,302267762492004626020765829,274910391472262,266113224183943,266113223659656,266113222611081,274909317206154,274909316681867,274909315633292,257312835670157,257312834621582,257308539654287,556419732115600,547622564827281,547622564302994,547622563254419,556418657849492,556418657325205,556418656276630,538822176313495,538822175264920,538817880297625,279308438048922,266113760596123,266113759547548,279307900129437,560817778692254,547623101763743,547623101239456,547623100190881,560817241297058,560817240772771,560817239724196,543220759761061,543216463745190,279309511921831,274910926442664,279308974002345,279308972953770,560818852565163,556420268658860,556420268134573,556420267085998,560818315169967,560818314645680,560818313597105,3723878398533908750322635641011,295011697808224143180173500,398064284766402,398065358508232,468440545136846,468433028944084,130083280804198016664320581103066182614669075943652,3763492480381300689685440237797,16950504684325989337030410764894259761806741736,27585315141255268490995351576252649,36011917996005155180781,28883389355891336869634975299932398,345287726633204,30830778016307463190435649757548794,111413072123,102286266620,3773396000105323967916475683069,25475914766627096899847914417197310,36750057930947762262274,113023029507,102285611268,99063206151,468434102685965,111950074126,102285480207,3496097431895766654288593293584,111412810002,3773395998924552176819246731539,696981374102783361978077160749058582122772,101212262678,3733781917667420008022474756375,236619865813851644096680911161841193243,32470161148251430588701,295005647095979992025796894,39191744803,297431763849446150641553700,2416739461273719718727813075237,101210689830,2828570663971066151,101211738409,3733781915305948501027127824682,3477198968457204011,20284875877634163164006128634532145,3763492480381300689685441286450,110875087155,94768959796,3763492480381300689674971222325,409051883999542,30506011840789485334709264214954296,30506972598331164416485742591906109,3909597323735077182,111412285759,3773395996563080669823899799872,696982703574168056091517481936670884892996,159525534553754731898718516881628860743,1911606726309908463647973577033,3458977827935523146,4179440331810156906986159477072,309521907741522755330183505,2466237714718169757560147808594,2972668251002507604,257530126738967899341623639,2468265072334999897,114097164634,2828570663970148699,379621450422038109478523232,295012731510465797989470561,295011255230437562432754018,2179001770368223919152820293988,295005647204097169408266597,30506011840789780536686226666983782,30506893365324092436534248543588716,30992789678531565498054730271527279,39195906419,24795162540335207420276,29517817253581004345717,29517817271173190390134,30107896891158669955447,30108185121534821667192,30108185147923100733817,3134852824983638395,3711348761659150717,3711348765417247103,31584104822205959606656,340930363831959589640278401,32173968282603196322178,32174472690159777059203,32174472690159508328836,26566410312165588341125,33650104160455031427462,33649960036470056161671,33650104151658132017544,33650104160454225039753,4143711926126645643,3351060798986621325,4215751927441756559,4215778316257694097,120960507810194,129756600832403,402469848453524,411265941475733,398071264022934,411266478346647,402469310534040,411265403556249,27452034198080779260314,33650680691584670011803,31289353326164871090588,33650536567599693697437,33650680691583862575518,48110946184425621393824,48110946202019418050978,3855534333513404836,4143764709665116582,4143782303461773736,48701314078768254816682,4215848693592887724,191337842971053,472847183614382,481643276636591,468448598135216,472846644646321,481642737668530,32174977212080062009779,508035851194804,516831944217013,516832481087926,4215875087778288056,4576127838426468794,20771713134087215073809799312282045,2047375332365407694500056957029581749096895,4486062474086584768,30992789678531565876379095108882881,2436561010782828160068721873351,3763488852275532137509664199112,128627398491811972173559147576616383868773358834122,295012731618618168333963723,2416739460830457272853517996493,2535609505025602480425011155407,2386981745581888718978416480724,4060585995976298829747195679189,19798018802064361204413032713818584,37635699906033354150362,20203696715578226576055978371224029,2416692306082340262381890441694,2466271564641497293737410826720,2466271564641623431916009689569,2466271564641497324523736404450,301058098604371898172445155,27747505070472248560534801005351396,301058541002038669656855014,2466271562427293443953771581931,3763492480381030438512956445165,459410703171527897864081903,393640733708785,3224852227480261107,2416744296976998177242364416500,547623098323445,4060598090105047969224826229238,3981650504696467959,2476113429001218344078231376377,251482546378110312668205562,113023685115,2416716486811801317281138250239]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 211134816651417813669319578949785610318747676165553300115160746247733276656658488485116301180554623536087545138922957449470921005173044636359705952922227781354215070964575716502053112238571123390703066525300486752270808482384183727798765777558882779077248985658233387342843262626336926898471239728351022601176588317258985287334081131213722395213537309426297945335611758365668776075924413636741060722938824501710230249883765606549873929278593821110911916861567931210451486416144873068482864992780282562759670364056940785958031768826965629886871070422209838990594929648173426945963390367489897000611052922223534224113991675616801699230091605214774415603814343066609973402173720769887030258522322390450619655028639723708484760149022312997856137679587716403647949188653633431040575189766088180061625677888541565790664759512982208905828086904992421375346019707530896009520347886970071539510477289741574565773534948507117505745181913991922390562865746518039489020598902019763675338413635793545088569523410936179400111987884504131782743176838416856083987576833540342472938498278820983749401181535708527909528406103835920670562167165117798057609089757112429235885778814543902360551599802903012209591098905630653043786714302937198387614435983316976768654233602018066810595806994694238209503492524333735434378057089003440656320917974575096131886301446562029143951582695426409137020231246081415250321828006592082337194592745122796973695922189771867961773950394551187725191800048821349280616573894431362939908340348690430846103324207038856510299752805476841739594666067493174529591160016222546990471693660900151548741450497529019676533416434575110210950342522811156858907601172002471256052684757557027324996010686280725890237265013125711994255784556748495526699444237450475889827056463161762467837882207937682823934572178007492248438391247134330987194446647729419124811107297133455867187520055374717387057553618389264360366654820785161586443785250820433421354339270886157249959576031819662295677416591543020035075149678667582878188204699565782683732651656193319135656675963728525294403130768014427709536818622224878981290920406712846662897579374967784586856223527874037312420387716628128066953714126838245932890159668189770843139509616986731532219069030472827343395776441467363202624319820696682694457095960421323427208282080873465895094255724821384004009697946209344080830154051977906157414189980157585837200606478357858090386174081088563857748281890487043294599204717233016817486052228457781600433566218891302465478836328013525839003221506294214782474388998382523382569131683223418733749366165523124278866007247762040797113472523085330880251302857920317209938691295069897345550142555866598968715915249034660239159160507949785244356121151140998210538140511680486085879126208235873267088422749930758720330212184264521654614012187715992981789739204822857478821139622019605507637190499368771332228241882848344258359738376892808690691394489928166601114155452169722704354403479579632311199735911377308074713937325524345657158864602675123917783376210797060250117249757985834701549471551654920628373977792273668261226731204876331590255299446983940295249814579022058105284134544998638893577500205154123071312857534020033747114800922587910830430567592400857577863868716513610315675917667056632688261747325140842408626827949040903914777737863539741662135211534837729830596034165323922768342341465898090386749087103982446926239301088279270321374521118600715305066620102230083797777542818457395275642503369304188707232317062378674014942261365527142472313814201139135429900557742534487207985140288363060400401426272737529408339110712890540096462723967522017331833677280106097399981136078949590839232009241497827950426800476419074552625567431746498510754574792636918947682987336199846903182889172987990856437940014946359291920598510247184236971958122165880021468746468604465117820202961561824891350300451520520720603446807520777588431255977584235198941639342023541426082189824232837252527162355823274451495911503679999235185401082263050599617904425277451522225709821815052817558649843656000800890745010926246641771167185113090)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [36750256177291491480064,309522645467146318597034500,23762234893601007637000,696982703574227489305465317472948042207756,1334067067910812081908337646999737256546863,3405101791461773872,4630230433353634353,297428516934245611226206770,295010370129103360006689332,309521907705489559727772214,110874169911,2535609509748563508814213517880,2337513710559841927693408277051,301054999245190919690523196,309522350427347328759075389,112487010878,114632462911,309517775202462680950510144,2535609512109710710468713058882,37783526058004213338692,114095854149,112486945350,3733781919438559667069225144904,169494257635361510844028435956245074506,2069153403604909313643881680776333404279371,33588908374265346747397268000870990,413467241823056553006797392,3773381491076774974126438879825,26612432974071876165585884099514968,101211869785,3535711512562530955135843832410,2416692303573204730794384953948,2535592584787088904005767172701,261155133526665655663465054,15879486429818457948230325112082577981896266337,95841587811,2535592583753909079911220318820,113021456997,309522350427347328489656934,3783299521305122741461758972519,3783298311640982981925326918248,111949288041,2047375332365407694500056957029581750145642,275167477691614204853775309866681635442,8609116764865172951459556796577227566078399097,167502200840368185860295686196086313596,2900663432448316030,37339615071783410504322,3477194569871135374,28558900526089675608296530588996257,298635670749404501880967842,684580520377540029534235308286472778378109998415167842719939859270,20771653708129330552812377542398791,301055294393100497089925968,268413411711560619584590674,1916613864160979947011366254238134029816664,17525992690126003298043480203367260,302259202013680962824377182,10200951885170353466655925169245285144556356892646403380190,2525666087502454565111929017312,308312096280054001072411619,93181613401333134115239829275640202555552254432232,147559967137095173201442305608042386410,5983515176145553587961698303743831407216922363413180421108,1911588588438081488895001269238,33650194232446772450295,2828579462211572733,162184315153001442714427095872843191295]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 18242527564748969968114692484926481398764086422438360207204319159686678281225316781962428422433596195188997635250541210217130595184829276736282048345147483790049449491881857904836396823748888015899806639713154917197686076794264326161296917081963408540516751710964847302296808134028861085392663547094473654292331919812391024432655834761282492694412870825509494314679243828792390439825142127023501889242944017668627218352920611553858768422982890485148784445402026315740959915048158537569893087344938877380236956301177567559617113011966015112392723289311891400606222576823759404152138092527703153399390585589514362103586506132753627173190584025701791017342436857776800629128013838737325040703071326741707830975440043533541210294283516919766142269578942413400413002396333363109466302755003788621320301210002138861278618715851471226019230022360785456103807985851502399734520549667914365677827500077435756819860902456384151307910143380045665748811606028865382391526331341171282058122552725863098119764480363002245897821580308571628713164106994419216547668215411882196715537426734416025448995393560500044714924399824137155090694061062138749750761159817109655732952771804862964481463906780296006010356763216582995799697617823683623396056210016157199833043855432379750261918266704098906222313271764246209287193362638495559740925056877760788469859646793149709246709018320923139001419403881966896861145892252740075023604382200816484282213387799289289009816684231614286732018567815065908085370308331809320561821216572766530980296152535424562443019994640881379573840321227018475572169818913127891841538144602641890791933551318445935148056249258589760026559980990468777439825687259795935451127757479437659699335387060794200068726121575012705154390829244981348642958418685014185205415458116882824721896978190190282690935660192867668405948188048803676390130175860475515929791401245312675655644860446384399124711718818704055126705768324473782477669294090899572123643977013263287361848202919361119591230710431800848500250627242588773525253562322610939754769906598758614321744243589706437963908957825891767610304855997013292104887167953999517692803443076602532374786030748720039646374377407932320406329694431905023848395134588491742756115110396522517482746402243879663523704563030129198288078951882244351199868665743863452416800286910214760256439932808223572116633435017111643941435223275397399415865200863599920916689816822706721279075013698079676190268076982735425903674908473902698147105364620338843489161049296799906447449494882741981075559086404578809060820327378477115049615261815308991509285896060505447301873117828972883176317162987989388164242730055912215132189928505936245575529209943262008517557631352462338095096612836606723124897338391019992922840822902436636164796866869662215976702600600982587218354891834312761610078583202715509824293254020715501105717090563713982968236415236717788692999593171512697068117894791335826497085946388434694693294613403199591041027399221429084334944869028041246883680568742559127694284268371463260046)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2139403405146746744934171710575,1245244711414775735298701984378889509604022393795417299,301051014243997462827766996,3621230590160049365,234629593484644387390327508725795362015,36750112053307322602721,295011697808224134318658786,8656304126262166553449275062318221505101878979251976770819,2179001774795568617424694121732,1862087911827564296596084659467,308312834257920928134239501,3763488853161065929439659824400,301051014243997454774670609,1393962083753917242428111509763975620498713,110876398874,1911591006289756746950906418464,113022506273,91545834786,1911605513251928095719755814180,2525631026440058426626016744741,3909566521305732391,79295429557859628966097119335723319337217660687663,3441099793833661744,3909566521306518833,2535607095586705494845100037426,3458898668467164467,94768895284,309522350517476503427224885,3333000191993845047,4558164037853517112,2535607095586705378292838962489,111948764474,101211346235,309521021829358088429114684,2900667845796959549,261157642067684695001961796,111946929477,301056917958749768822232390,20528264756611389824956225522439499,1176144145753431295097907438469287382357329,279293744178296237845058899,2505885650621626557101383456085,111947715926,116243076439,680641835962463888170527536750125757371737,3441099793833465179,543216461878620,268413411711560621195203934,305890702523649436389348703,413470488450011326327756130,3783299521305050677269577536867,538817878431076,2139417920077911419181570364775,2139414284149948771611616122216,1377628527707426860614413902442561497011564,680629206267975747251247172039073990055278,309522645665377284733539695,308312834311913546127775088,538809288496497,1822466579672259847426824639860,680641836124752875560683749268301346641269,301056917436268435808064887,114634429816,102283253113,2822658050524519784743469716858,696981374102783336583550101968687838139771,3367343204000553657863777162621,2179007815440115920856705537407,4053725690921358720,2139419128709628192471013135748,1355828522015276652745439192563917984011666,3367337156567550485514051786132,2505891693922505007149987009942,2466237717226872897385677886874,642530211840993306454961979872010243282333,78930054121324919837621354413115837227751898224032,309522350517476507723240865,2828601454055200162,2079929089491877701312470160805,278081423725371495029708200,12901137835038651030234585723999660,393664624465325,833110269578391778974583257748692143576507,528174731168527041710248818772874065483197,103776251332241759998686127121452082000767243130307,411048357058066173695497669,3477168178373072326,3477168178370844103,20771099036025932394994484458198474,4630195248981480907,18256080245173125262425025298732493,409032554288590,101698030954393527706858301231164954063,1916638458125018507984374061391177277511123,94767060436,27585225974511820179247453560247765,18255753396360871402765121683363287,115170383320,3981650504697386457,1050917573835961764136852264755159160722914,116241896931,4053699299419362788,305885389230775280165590502,3733781915305984538622387295719,309521760131528172884661736,2466271568035752169513573979626,3377255183991795019451439519211,85078462236196931347891602451451221487,11285532906956231637428958987756595660571416052,46204986402993208915685811209331506537166175743930489397974527]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4879643363476349823729055022585481681173527489900809843676618112643632143499232741431003622646155617523878036791765258567071718188472614734835049860893686195398211616368961587990899370257758269486583497565724960575553305481460131008469985739411307735328033409946954792355422324530719333715531758599617712437649837665578102837920982468585414726658265617975532361375209615472613992830559045387113473473334214998339249317901636002020700309042482069040005882126529099872924368692969790068914582719396416688487709972834217359906526154831428541000089028572482006520568904164178064477181063724658914279365016490832378773533143871970164023051067674240748860175557245805860588016036611071726241444964368394682789894480547773353889464262812469545922220957585187274169341142450205332183442479077463990873354611456780300639329094289631641571332951421248855318922605372315832900104532215856323944303759612309710249809190662201316053268199701388543392492922031950454079926285901591344848331046547953530094978819856572220848814048185647229682512830921088085406049975402552414174151453067917344576405250207960936427093702876117168260525114126947662292456388373976571714775919804292524381368305908538135588013963937045371789866354886377798882289218094868543035556746741591299452776474013023582761792520885046929081086888848211695247249347160187902299496935830462917730446099175738803137218031643487674285782008862025529548013628162148705052410137514889334816514620889026323626476000201652044680059106552540299758285071998196227752354945404309786378343210277808055137545708867431873228438790195279823620204839180297894927720147691985925247988030715438853469162322334799699824184226997735744736581704247656382879143908992172330658621088397810521099998437042199086582787312603452685611092673136718229146962407449838710968931272031538364711498842561171132598977221213761862600865121351842633196289688140585322415127050620719954231285175372000013420663343775637900564974417176469363915813898607503946763765376239012121777435810689214528638603915834318048022661405421357458437445747106852925973811673950012872701960315622831935612852994739391254021786006390054079984550485369922656300525465858622756422649707730648481549373270904967929193986540515319328338480003523182502885275399129878592280257698126992929925797667827589053423223894777843306951235112557595815226379216950134775423432339733565044148472087048611910191340953301282782609059170580532025806313316189941783267807634131630559176792991820632961608689157177139565193667814941014793825211202229388906608939358047563782700294648863577069747955268602862646160126688107999016004892367460453447305401429198074439855123038007865133534178526391013516032028036896958641735281064037314873028484136786280781173533406015712802005748837517684886595072102829886410870398881990833886008286201562714765455173423690248511132268183679977115190303359592117638103402006811314941822438827623845146846694565875488257310182244096871243136438305475299111327581000093383025136113846385792945976856937256612631865441875390111643754718263692980284622508675193497450024405294911126)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [673538885160910845210970912489533541127965465553016324,2386991418316611182935186609670,3367337155239348846021986358810,547622561388059,305894982708713084797326879,85078462236202976420017857306657691168,4053730104537191975,61151628056168053934245693527026964018,64474698045630343616505211177727825459,2525703575124884535462131930677,261159709220025824889738806,295009779743183624014009911,102285088313,3377255188124370147898277369402,85080734143383198393100473984323556926,309521021829358072054552129,1881896164038803480619021932099,4269795122701571653,308309292032646041167402567,393664624662088,253897151210256208181925449,1393962083753946938481796895512651570550347,17526111601279579430322238547596879,23855333899553465824723707632284527455801732248992859536857788459480651440,268405146561409287078221489,327668424644275,2525699940082239386080355620532,7870416807654798029927691596469941,4053730089504806594,5517624555811862370764076325980261889365177047970667075319,3387157494937428491864644458232,15255065550300759433314986623613685945437198077,3387273555357886358417650161408,83083808856980755362601536536185280257,83083808856980756100471299484567344898,1225160094902656701037130306925262658475784,305885979526554850129712905,3033349472029350013978876376095181701429816964753178728643460984084252,41525516543451018953058961357320377112271802092231504508501226328856762155,2535602258555117275268959967020,3763492480381246631094869956397,3763488851832684163550658041646,370281917825189249674232514794345130741090875355251781204401854273,2535602259293131199588933605186,24849198853464037762976280355316317930958475269015750246843123173698181014,2228519375481486008107172140957,9220166707252735801035119442904544923966622921579581708198,301054408372735064688072616,128619281162138442315882222126124879366926661097387,309522350427347330101254060,4486097655238760365,2466271568036058535243105212336,116242683825,301054408678979835053250483,4305947080325699509,23855145166761955621962034797511077412857794178558886959822356211153901549,59062478689811924244468447816654894847106460958077794412039653816461156342247479452524279772437944319]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1231411740812798590895778613361974816250114193759227835496381321720614542184482716970759085986138815671215405618239077145889507215060806961281422499094518613068444360375105058383671952253868741899987802046172528220543432608494333877417422842744705227977493212003802310830239095775873119148614830420615836112966496892478299234032317579384139190015933896466719421471279935950434758329089875541668100818530154626419226036603196401565101619953949244452660830370440409741629331088197123809407301107702775352260997961133165910591104788485632488094864961257416810548943899085254998290055760676239261223705918352316894284923686825198097506641368790382317976350209766068012448605459906498893602128058785208659981185656923674830475086892406337224548823460172082299100319687456564729043366234251956646909625508642916799800974901397147963649810534927529448892759034797426315743384805598275953411877251255654547746005684125430802122765521057081381750865053058484839680753001185498236448301961566188171258276149938623126569725602207731705807458643010024546875836666532735229225077323055971726644262626173009403699106228331747406667624588520452689107814433971966494293148325590324334675189821633742944561767797588535233203125936115229984578205366490418449143889520598725748937912699758269229717730073158238639125875727484938275687080744146093515325329209593436786563885328269653170925959905962004838207864010160141982696562305794514258608390729769375992844511589075753706471497587306534457982292274934522932013847001274129381240684352738616085354215063657487861823180890144788868868705817864194013198336830890905553816331186010601638855658234516285584642483683098619896860754842335426021951932158932671741174976824455235214848830479441751012280684474673770148776330186298618686142169102669871443378489675026079368631325383744096681413663468732869422423765886625400292561425709038693312872224004148788173371384076474421810322325803448881426518469563849025801323374175166430355639532157603774077113810420656599133101923093637038713729112190917622388092355063020720053468582159426962115726094846651177871350188869450349779734781029259182115960624902488471481314070569725779885659195824407013302352480303103834826742931852463939918439678203586944272694635145432599028119463284582863159548721451758958424617443131416164352569959343004771860632146791538832708056647356416141264571206600031915384935431995138553479037959448265502212564962587116988288531072951429122088549244301297665467383665192935580657296957519398909902299346871186895159066115823013402877245991246471621151115002732315636407984057970616868068145980545735467594699342169659479548231477120590540588897142958472440409273550348446350849408734640162758222313661394865768480467741454463533547275159920531705396894182534682616980444497861009969165843802151258303958714139412229462013459244654931114843203013651585542864621075326637436105679352630561063041574227482450361145035811146081819228589292414755008306343718326310017057)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [24738770911922620110702049047851727273026773471860869129820971858517170187,19797543371422103634332423969347617,3343402023340961601643939028066976685303932509872918000874726753704005,20528274693979708235415436524558407,301054407381907957998196808,15659604967093457588579049094682729,301058836167914263832041578,301051014117890070554482816,301051014117843888650164353,301051013685478532941748354,15117993209324150831972244581701264656445901263475186537237087353762858657487912081568,229719520333741153487624353,1050898300030359705318177883607021543954597,1845437344184687016982621710387844056501855291093103403465547763198029389631887531,225273997212611167592285184911149658453848988215771809854135845554105211984098,35274264416836689205477,165506411576917374084186690055894604009,115168155882,2466273990020489103136084236526,167501226145666956591578086739691313393,308313423688925805147920628,36159455717450356398326,2466273985887697764501454625017,11107099720120176975757126215014334220005677313,15659604969511309119721916924139778,3459030610936109315,23965748380883072349023613806891774449529356642496577011301260334253611292,123848300406178207365992810127786623723344963956121307745217980759951245291539877461367096,20203399551929437460196598840465731,370278904448449578474281539943292059967143990493278515311504136544,6081615839557789602119418549542374916779564515756633364842,17282524576943847496705151156918639,295010370147111160102132093,11106996258989318128175276982759496348070189471,225275653739633423566429160289975891867896693742563426897805808993009850816979,61873220743949962313673022915920154160371664461879177814612447,27499267237867574193494066357799794982332463938266281940252826168128084475,11107110622447792616764323315537388007411816959]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 407641495708483759526786153826910063410593858162927249377928711776063550221239525258466431941619504936568995764079465013567391791247267971440430172295063802583868801061912550556448414671335795335706423581061219727574656521471913703628571943394751731468709957507502940410264244608984975687805902236990741641684683092276063690417452345537446125191034917092148074051651272353323781016583269205841343832113515900781823663417299178908026717683700538495323859909864023941380334786585341831327062554057296064968249024570498648788378504737957353507591880391127079428240706580641304009674928077722031779170948427860729603248749354012994997924594938011795908912865986947398137866772491994929182082864015602525101522717231344138998108036028834526391223705203479473828805126429059009117019396154056903316537029750956032139301584010615805627341868163388775212548494635979986329437643718836235578140575776502433084837558246198973030196138081541945303025008000336735002577895173924128832090808682893878518830816990324093543278397178969920376284505185393234501178170039441464126927808262379058118555409935043513906984503961760266630406043313997483504341571693333755197040352432187772454649797799133332895732105874877990222926838081740566551349406856510832569864655654666922753619478001511234919960544602609765670157969536250376629580062593627089018871827817556759626979560862572059006406524156344178961154531873839305261296362019899058960231799539426071690240082344816378228557236297838179426800442300902824256680969714642047969509173685463597140456328214790689746989620471055333399556807847517016463604476012572222008745084836313191784568512034895465656808702504112001314396696647198315691167637812281641181049412641049855413052069761322602387964159155306854718643362790620965699236157553200555391450655869304776125579233586100330863878607614848422504634941416099228656434514617001244062335093429760090706165443948823253795313171454638489322140824789624792843997048281544587594921342520189397626953526639632080047059806256920733826379843659957237741066534510503680759023487256910277091428015488643110301334197779355210470096935289024333025061672529140295711687779675850784366351239221019505897031389805138329960274152644753374395943479662812285181382788432256788177742422447733140554635676297384005249521122009946339323569390563078754337251925836545726453137559674799603416425086163790625192127542170902246551731619829091523310230607388330706019724644948824958193065000205905865576248113240042795217034392937558146052322635986209058947524002807760242835543252032174241914580402214077913374104054001541168228589186365288191647231667093349164210866685127625220397532901958614457531145869297927758748616815201262113574350411510159966578783580952323517645747234289095592501447800444142052936858216801240417796240964734001107708552106851385147278044745970921793212853826418807633900211396)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1355848462382493110697730643467762588064256,11107110603837383503385668898249786633925466627,745374613014338933183828141887995082884604813229300243,6179683585938082478562044472495928548445784907526602660380,3773371812585659403318149388833,225275653739574184197014935124633990018954774220567846107671534381403161664059,123628589439771563470205092697047964220,2456345078130338049196224715339,1050894312021853799330722224496501861554770,84415795379336984914649524455013489256,2525631025554398333770639776365,37783417958417406106225,261151148903849342881536627,301054408534926234663262837,233345855052712871863294584,2756535063923333753,21251676059601557691103,229722176664692030702525152,2228553221272238479611954764514,2228553221272238479611954764517,2466248598445738116050577988327,4630248034129550056,2466248599036051936410014194409,3855518929074494188,101209512685,17525913461963341441844470649494256,78927913255230380716032310205893644699322022238968,4125695326173928185,261150558553991390600927994,3367302095947641991225313729275,2466237713389445674113899207421,3242734684593887998,222468621638926662837902079,2466248598445702087253022087937,15659842680596105442085650321677065,18256308055159443653868521228507916,3724034349964639044084047813393,1225160094415799631510333176904188744735508,4017683700299799383,1911594632919551361721002007386,3260977809439726427,78433863750121253229365445259921333084,455778612383807453159627613,355469362427217700754945247254257046691675924554348401775924779962,50021464258103194895143492619056441343453663513544074547469274,165508845783009060923389862553092299739,309521760131561166825888733,1911591006289756746950906518494,2505891698054629703074910247907,115708173284,2822658050524411645567264463845,90989360896332129837959536401819945035682081053674,27499469450638846214172199479063440822054841933476890632772064673588976639]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 36861270809870568019043991478481975641405691653469044669974839685315516886553597224288643567012109896379860180404516432723062881620582650616035087876200859390439269838647563618592271463011639895369517904279582658694425648427773713232469502064241414470258885619941886599457721508560460218576214805631871269432518724877696256451400079293643381792232349135640931143572480640721025354278805857776261774858697704670705292849871031944639984063400175295970595008220466555545521509616972623368916688486436639275750002861435649875172965544282364540804081035396368285813427030133384233919433892770172352871082094763897336849729273474441783936846357167365677966810270553260395665554300626886897655169969145953042679542066484146033923444408206537513363372245908313665249017310823607997951076105358582015312154089610275176824944263859767444583856747986549666601274056951887695963380688352057926641303063964628739165765612412532035143415301660229822648573039714164395878815482818478653668727544399726276799064554062884866291151257869867026777689461504659835828174834120291102049276568415412213592744102379407199196426081723636615551761757347741798440445798689180547305403364160406906167962720987626954444396275181436616485680598933851874927469056509904535401387225928192306317435973365814580836732562259229813273687197263974613270406482514866588208336796521163304505840644802006082262338474016875536693009593991349078646533604433810123236499681723716420593745510563342687029624303834194252599151294261982650272069959797194343227463930016740806499153797294418143575274523599257315908556656212822840452579833719416169975061468038688472482564629276189413244627879508777295358692154517250173964797941604873794325576145539141800575222962792197127619126802669243943355180496137729625298948239630763317378224640162011285444663561776350833829870236922777733987173537958088288624481200564299201061319274742855948389361673964960568352934352842480055126102027114598353769780159460446409006870447082485145931374435110405123352164224442658514110042620124044695942139502901139252421628119527274914693586652075955655814724008733100462079053962145131041621710368878168695153255374374433081110472625016872948453726050479070137007625731150955069733202956844580080656653843626484122478554709118639765723050118891046323436268431619244749116866057735008609925066770858851996461523319726167223366668281470374426366399066627414266156856819078805234758393641381119729834621481113479307061760211153647007717494040865893220939379163256188911531969372666779610679678937156621150140134926544894974585952005617064101699796684249566874628112744093649971011797543680755760287181161698672090197584632423063348005568480483453809053576894974874674280842523677100143740247428673000308540124776771480895013333846109541199004350706356811165505066148866277167324033298110168647901892938727028572176122866339519696127851970625326930708051308688233156792136769673005550464630764284741387839912431793270598108515498734075261647468410689457635916)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [170161387157154585189711884206973066275,16949922185389086792063238585050590917808757807,4610657745507829485746144518462246731017576941681878560570047659121727,43392256155666223236687617027282511273646453375516916972821737,3763492480381354750471275683052,305894982168248144163708142,229723652836803212342009112,2228553230421985696149980945693,111947455774,1355848462382493078051862744572649542556961,2228553230421949647557453880611,15165862569506312342908983744811828898358238503,2466248598445701970702373592360,370281917653438999425643996447314259371302452548640272311751318999,408130330645060153385167358632307839063916670582925586751566519799,138853985697142753081022381083885861834597658697215]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 98460105582279229669176232544018133363459449802574936449012484961140403589008124732228139831353968370051993493289301165005628690151654624033854358996974214314350634834187345138936258277860819114928132581925619316671732608695496945260971944680940043813668048752742627401478261851976757788377616003701511305624540351463429284010786228445680885865546146840600536039281120335905324422936060610320513622028872860912202958430972692621596505994347105648483885441269807544601690042351132120879617566879067936888149653514942764142001661210708894185004338966925623020571040614698996351533478050890172704746485395553393214477637294653578977804695664838470933809827887652907831179188759759394398561892691702891755558474286098515604426532634671472740330278590197873633426281172224614004617751168109843983418017374839797461144112361597584837999810189529300390758755305316313632287782017509568292791628858347469388153337055641552172919954328597792992594939554916837955930751855277759202783336379502903037472655078508085344400701710041854218595660384255574576089751652209312906621387494441166590262582632330807435329088406100867631057973500454292019055282405022621284304407478190483180858017856702941442977223252006349785593114387882935814548070185706116465759638122518687118009053035019154314928399044484576177394643204820594183094404424767881348531778061754153028119662442504697698955432944016776780138434040395475003185014516289988315506056621890185763604116284422089464712163823393777692310263530749644669371810016330952601013501890654687054248721114146166181546382011425755064934632089699504719521943194137829177403111999674026301619899771971370841961035103870806305219703407821553711033533528704858133198701565490353255404515422294118582188016873896399871157296154965655456708796215553016803582225987391034122103981870267129520866902048657462934966218254019179542941461001147879877162920489337860552244753018254632541974197705533576027033696976198634837999299844431265230741093333113194227933920730903860392060088687609818801649059836756266646944183592956218605408607092733355812032194684444533415946258478704705707804196306339013824458189048881344643895420633215066500164256308929489968693615152390895946580476022614819169225271640915041955662480899414430613318025599471880617103710884348881849236520821321652709984551525619449141607603193336051141917799103711777950323611419919284042966750418052644550101515970665446299270790940384712980135496259979879828662520769040562849454317163720284239898862376493669676470802636455292312042779994136075882124523389207139616968777668502701474459156863786997498919379744734110885483752430330237789637593892755682241457087084134678946845669534679096087308956312029774305914800265471528838087835911933587418287015338832586872175369657587492522756616226776619946037865852221971210550501520186365)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [45200429401053103545657098209217668372056971041688767479193137,2812828269813671312264406638130,9367129759438270677432274766334736958012923462,1388477017370140831454962389445131918679638,76513320535,165504545258454903142846656840391892570,3441161375345221211,2505848169197843091267099696733,538817876074078,17444427290770282246794436575796838,25070296340731645169339422460747373,6179740458813511414964546282912112128685015941594568892014,139581840724958139176262557380878573178,4630261234711535228,3405119383649787517,3050432971794649077610860650110,43392256167639940775930371910395750186882781084803058314289046,24738770933315786318447902281587237187983792386883921716162261417715736510,1014551351026793229166273901777920997948544339108711444319632533881788385484405385948148441042,15117993221085168803961765724670487828840380802528384631605705327668501486964855447526,15118037687057902035123565817207270135995148888676043003729707377401798324411043553271,564483760584325871204843879439765895476693220406492933586403275704839348164054052305387242954095570624511]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 95267457191567991810875938074739461263663950897584864075823661436159458282487117250330706518577960309336267374215296927369514167538848504273643405548429165085639678688042815538272184754515897962015294053473531317332532792406189703133234687115329562613267094316602525600241324964518939643863724920755461828291858010123750456359261071978662731293651070489090635512058178865664549045065849320636188086484032472048212901800294316531081861096470759293643807333103273410008189711753879057255544658311086295664751975089160622245450479633925972680267819702549906769875008218107751380959329122944173854776952830571688511128614658499021296105467438493809650296330520115833276076695180307989411745538166660327546892336243542576892211885132009286628303419545609082801887264988535686844081687724137674815462190110864837509909461871480430546419208686579912212167577803179949758340277558491022451191165617178888834699684194856448275519043113221618321116310519590430467478155080606879682285352495491578450245814438549157976246176778342072514698960830696773532893165257160445805116833164093477124337701500248800909529152814612490847844190712474541615877568395000995989731205228192095666724093010714083443253788890576540650462839040403409439459928935486163625639677807954299918062202748451110199110316498197125454841260094380756716654860728085623163617020296272544940700636866355507861429565757892632166665373819991253899752398334050888873094861780969896622882959865217546995477400849942506897115205464952590921727877205852404840892938114443185779282897605137261825829889125865361269589288266459207838661121628985356792450074529895407529017767127428840258338556724869311744647837023790011846244776102874093867358455724641575646906310521278822166323911848980347891314973316906511670129454429174014122052584632029029700975630000585397956492268589102193344115867594214937228603227797333646266622005780108412927397856819552376186867505560508628156963109901600182263221256377058018551206685634360880292453793110123169599466190669351291625394857575750853209963226863405008013777531036815802574770774357701674624304132928214812027068870211645679440961536730723993260094606693363597536624299258975059265542054267599994131248989704581867882276217953614414651213517035370213867219098399536196639464894816466061432146605835386052823819209028853415547830032332858346901617740315874914988706367310526284230379092440115324221139983276860009201443658863295046956430071569875418310795286501751511786140889260703958798367291713332834983214112230080324866921381211087432036796486178454155603337983154955689021559060063492591301914885493338739556603006415165836095214213382863321825700418004505314036908442157721983877484303889741815805244953047236747737531675983618117780040545044329459686237784418433834872432889714854807980299950885387599770828580)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2139229303593371400939648491620,2505823989944013423082502365299,2198814856068718034052647428212,15659604969511309263837104999997558,1094451783890290012868465535585839814451382,26418385896230087336125,1911569244591769803108526268651,673539249911855732306095655723282565349547341613670692,33208048899174875046184,2756535063923335465,4486062470865821994,551988664082732,649588160677662028566441534811422657844431005122175324,73449066212933099863662016471536427696381285802460,4550803016282868691451368516998851251718959530493473302699980844935753309212731581110123869819095229988741619,1808401973996071109724130244716545567100949955394453304057906066619977320630723071]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 15543955767217631718829703214453850565474578928876350989190936775022418089687075269306346905248683356922594088947643736790751474430369075663777361104025692942401875580269075025642121712146599678089872303128662149453649268772305885706437005215986713378003004233164605889527541349640629717371130097820779343887025009888026730964925078609966170392954194720041920075675012888204088995382718110343322054975875829684806233252874873491194010711583496677273349000371317749800811847701412647077283885467389224325713424274780402705490081706062595373581422312888063293947679537835345194699057498245059772266037651579799611626417742306925696764597247580249144714368390625727304719988232674299170823187937145624348234365722207303236300659726355737893682354962995370959302648761825701442728099093933150677491678160944354716135242870192545323007493267882835696085350088429550255132371740319666520696469919212639607386441608691190941589209570438006245080741085044616690249394630607876208772536544248028226123319829646057023094221302075013062297482262457367521089822059489124903610789992707270932987547897133315754143954739854365423551986301538838456624081630389912045473126363187459638584120845563319358244872606516012575625094584583074650712550402689611706494394719496764408150444035126099167667750819177750141504717486242011245400059288443490264774044847660251527586578185468795186947224361598389008902313390420912103529495778647299301313415913279942341604714133138304116031997216810799315059103442034624368092957143207954777123578313640401569970294881409707883575182343700695226866530816876750672244429581453854668769923638225480033425813029328922875156069825274134140018447110587219620798492613920467586365583440764687087327287432563728488740357477734696949118838507009785667337206022918380989360946721324746250806590880570233008859514758694726853115062434211439866988597341758432901680682730011804221258467853967639857431381357871683669135875230323472553933334566325945209873208417226064637064697979146937346099750640735246490345821076005168024188259785347615695026377607852542874803381135117153702716300707707602421069799196717448922913332375829510717733409603212357772703508358498735797592780471509770643013179970280811820855158982062295376939175652266621124465962811175900154542588589836403024865257547473941153660123107078723172480677542965329116974288242585322976839537555190548700211793245991342532479261363699779530664145356851516896292905183395318353198287417672024346509350206421305022949910597639261752347090394399693031589003160106238414306639217743549742310035034607374415414105818924253575986129428697244120141274485801741765360353306064758756092220277110916419086883316069305615187947296395645224129332924254697077840531736720877556551469648457142226279956649273628111898693126011239213528630574981)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [305886717450398385488667433,3405132584231773032,4624934140073807560802542454743990,34399838300349620723728113476445114,2505862676308110854167966262204,1911601888983568734815933768639,370281917923268961731664708083648516426800805720471762966319113215]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 58403327690108701231033823652523868272289758237188356875174721346514068153865292506245699110479261540157189471119244626795081287953698677912389958296292426792799893036616977738437993083756584341218439138558870555175168658773777975784192156159241160488378315296705197360687174375442650585802731358517091951810117382585913376187214113860281014610794775466052605751017857093167023411016157414178840220790293374841151642190900630136206121105885904561659687626542589204806204269719427970036477492156106051051454678976180235042430170537854504572045846700138936327053760691415576587187472616073597901030494590410464161031843552227085744582203221145044498440763204467305773113358353042697655371797858328193274387303649435892088598558855076051451361323888133218593593501035811663561396774753141223825715745569461624033995539331695714785517895330194348744068135707806112874832678252623696988088710473353274993521509412458725713760531253030051805803217277889345157275562195319074210958631323251603146347886419280041592337570014097296632520271557046260416701943788138072030792719203246849501886879897407388424864167767232149396504812579277402072372126907337563181074570150453417773814387847114682643986738066783804027963920662781438887024522930832798325485140712683720830233184182267977884061713106736560828694134187645480218331671262515077250783876037515018224459772844963546218416364850817278574272043564675532605002260357195780663260391918970320473582844349530650183527781915728353815701667625637523784072468500354442470333106270898096960364780383503946162802445605550076701911728668863260165053756563525638597780257207157767068428300373165696962552409068570903385731871890240514939318156256394606301960902116192078290818561603880565971387063735138602404399891894253168030099155523595795539594834439548999592988722771085044718985575510987025009847699049729049673509300973756763257364288484085306411693550251797802929877104070689110592592694673708054579226774253158139448597044398067536007040012782986803624942462174729597748615902193986131118054779769838697898243959252392414255325458704232740449991379474014585173117166677063824284060825365428580457028777137402711236709177537682788391759961154419920880419478618112365416713226116290241940582239191754036516462418900386641039636858533160939999912917061319996834964548184450936623228670893561173010663857927594960553466624375553883073361318728280149032196651467307683950366171520574723569170235783072982645648744353874139639306071370127709095579186958323174739331463062671671852970918170894647040708860371786289957432258174358010197548259533557817744383285482545367797416150611911068214884968223084765056609050283859797862380568555798699845455168722408025701942840494227249749220694024131062133963110862163724827177430233530980)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3525928884092087371734522668043,4630248025539617957,301054408372735060392060072,309522350157060982103778475,2466237714718043650172706366637,35274390528624593085758,111411504447,3773395996563116707419159274816,696981374102783342633197795423546388784449,276875892503038181134443842,31878640050896728401226,272040188053505202720515407,76512666961,261158970233148043407828308,464033369695573,3405119387944756566,32470161110855148250455,3367343204000643734258934490457,3367308140872104142332653872475,2466237714718043645774659855708,18481455043737000302701662005935565210318294131293680415450461,301058541290275644221695327,2466237714718043650173511968097,461828554846755164491031906,253902021222753659859346787,253902021312825652406756708,3763492480380868238557358761318,464033369761127,227301668694507496554767724,301058098532389076026008942,252578308395567444243251493329087112560,78927913233392486670733018017773478519811868894580,6081588883621233407069342348828168507154319409792151627255,459410703171492704633398776,261151591625707115132003833,2228553227175250637392877233658,850135050913724497909236753423668810183093907232269823]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 827669745010631453822397659673427716728290914828749864631493448842623016018794353204863502597763101307854801064749533217185932914478998144403502537349213006852789453251881559742616188358088285545369208284686427404627027622438587909869050465220746593764076684827954170212357746882449779194622258810982610129896248916112074767728832172882820380353444792799802407753590560381683718933664971074877923200120828527263359764626852800852707951262149557409672490016590446892760442088521170052492544004605744321875590001652787859368167348311576784180737302584156485904630193719384775493135996298061927184854864267621378256452590076050861637057075526939537155060743385968453103124640486279383084915717689495078662767612662266893343989846923835813390928115591080945067440881369691255628152319461797558198617823524537058476219386391354499794926925837953429637192502106266387199687232808063492083728471517735407190033486992082996435651655133945817356317513377332054831619840248591945739542448286398700939595059306528630366492132458889062254565712088612525950188008665879533481887369052604189683335845128820888069531812023116342528778862453573204816392131681747011841793746061780209829109774279840885918825185474173238735567418374698594034767755522759164739065102013363145454078583437104885217449463988992544686163504619176795370435494449788380448030012128687879165150369745581066103826749723599330204562892920454924527112921387499626678933352555610647762169312554015087345944082906787894115808567103770706179363151086442121406381940487743932327318523853566770172706311432728796357676892955143240683721799975023659732759090398915966598418663434911978770814624491615620777907210065612308646645735090885183269746479044887258728406887881516911518038406325073377462638737506874904409365483103830244508205052129202135081959575968723176738517800849958558812290682098113628811646065904279096405209702255267712892032739571946076159392618870217733739940220487155770990727953566487390098719587167486961948762588497980922646233010496668684736340510193195131457095115728438651867819010324130614226772820950118804850842742106768833470915267570786723156986222559958964477250754913096533884018652974365958929894141214592449248619551508592862136117064756381909791562745008724651338065395793740889758104643126736177670839004823531162592224173525905891431366907059117231153506179061380040210323770072830607776148321674247692908477926162410024948054373125022682275741517847521070144906981933841666158372585605226009670892948063254094493187034636005764419428413562647657628514335307344174869712035834446835213119363031370858571907249847214592145578483096484148399652926298200474005458148227929995257950605538076729918544557658829172444479561322520527570651428914339506635687010321833393127152555636786339920021429577759027543100786381408360408584503878054711791692393495123917868385104)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [23855306926441355924034177540550184932767868272914628982868936207892653581,15659604967093457588403105756784144,114093631048,19486281794804849359441496627918071564359002121681525964711503,305890112173789270858409567,253902021276796855387792992,2178967920740494672309856380513,1225160094983875471135156084039174276523702,1851340786573205404646491160347910930573015,5174273840196140618331341941049137205503993564,2228553227175755047148752348987,261159413819881673613485889,4540037459091302369,631625224633317973171051116414000811091939,90622736269490867840758453503318046121875413837799,3356830959515201902212563099021297180955239544927946726580199752902650,9991899052868176829772559815774125958726297599]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 134566479329626139353058188566624010578023566347922505556063016874613515616987876397933449346552669933042934569260370923022613320323900293623338825938070268536031349209860032188151945712711267009349174885010008052421896252862711856157643510961362344802577760844018729853836195909849087880233917112941117877925247757664765367633603843254244313465593082168125247031176451260250153775959035390860396353161249709142828965655247402834366639270662113453491029331129966533498725142368109861591000867720376071458915323856006199035234356464953782709742701872704771736538044303596596902129688666224399846728588097414837107806717262609924068367145579229704922967326340128563219898366739707686527065404166549929368969244845440387091453213921008527096202093375249076176117345166050037818959869777200693515389665750148661242837401598639505442560167043666151062615456081007325088872717427203157554794399186663114961403700470204842637506970100430352533827943339418246719406698292538966118448233743477456325033519600276553453544641028907237384540623137636424438358013739190811977403837612605998014080116189190839868862747334361458730743536524053648421110283398937448586008392948206787452460568562360519111386639194061724878703344653793004240403262134934301814184918814905620499344286129652848057251190264934110545811385826802078394010074971092273339936603105935544225263868421692404581380242628065570742901849054458862157738063612757477718760027067670688747561905291958151270707201195738721215203928329118007868618847672539576331804117676214117001382972552996198560461709883068036577876573322442252382047487500445348833180552413551705055322050191359734473763446926806716284841649290595302924187131276448146814848110164102295483697670600760057602351838667735594704568948056094670461632444680722289637260856463266018178046060314746862733834229711580525784749280827794341758158052354209445037087214905509549888195405535790064472102519718708242514599610192522605112221770554514704796194701635879207952215173599103618630754245073866508281861411284059173346799477948831283360643333989951492398216323296945680743057561770819332734008882836205829543489991593318282631792154999170070294384443919613942011633972444447279547846089025924883715142369730366656588238100490955726261612506590530404077868394321309117288366143135047091531647771247627180925108705601990366852402398627226566599405465485333053990475866047519049345244448077015729815054954114414862409628190568184860376891410930417132345452355730289994022804588918458547410612429626441305425466532004038703195427899137404456327949700560034783097218237770962370382573814301674766327893402949862194399588928936684836366871402504846207292613641365851379657771691825602629157437584392777414678437217859882475924984196842279303924939008766049314876336839345206881714708510350799600973909324424465443618162640)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4630248007016654871,78927913255170558153673079679429453395445034428589,3377240671420984715371491240233,4485992089236023612,301058098586432271553440070,165506411458017094789034281427580103106,646577461416824567056925836316994062433057990057830863,2139382852817427407259005037010,1845483486611124684453115835328326259079081236405976584019344344903267469079259634,141254917341101724705543598398620128273163613909917964566417988388418684149034690250418687]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 80001991061454778783256037669393217072317066760722146977266348317603157178762398668051243809018796423741373011831214977622881925228904051624458154009039992928654047860678825821912377708190440970671582014155522316352912331840998898651078737338827394901025832139788236141634756108044686224682535975306213757386771974111595046682896860762995185811987892346816748475729849281058689087662805438133691943927023501689753534271288199274462946320600695529431984115024442008476237093555841429558428407722616547438342402342056898199708245067687279623467366829948671400797713514093306528182514999118415357140435522415792763728355353465922490266870771830048313145498735528909355226477075207364280469302377903305925185819602385948498447368398870279102572227214053234496853021039807598226652693716420711009523136922345604662284201235961135095764118502492060424203624934162013042399997778164408983518899054668998119545799129843157402707068424202292993426674887138754627531343298304115530529080257976943320792658048342214469136652790132979330377737745035108269562895969611709692726446318879278832443494604651731523404507101303671719946607202221012114846313710098223832382654998017957767215809832835573788334283793939598773005979572996719502862096964612873632665428463033818776121061165849008603642503582249421731608965545770548683007939358883163388711938069159407212132551893393245418807771566616404262291333642709788326172000250921043772339020144141960648277522548624668605584976803544999193583315499173386852999367791276287014837919642341430894465465422259902168772514298421724702373792998593347543973826202413062029511622080267982840732774059626784593717230227993615645223594608513990784544707755273979421112645119659483395742535253325317093484188948520566179771457282277210641441951896206184026515264057167457134459263927957164531191558789173352615626638978997138109032069794072379811108008917143379077964179805838236048461741965287124451095446536933224338009953836880905254164110116038353072761192053877126749350708165407222698685611416804600179946030920124257741754202839131936263909331033822468233410414525347803032990772038598353889145674134992718060810145939064497165755110621660309902889001671965216312880668936828512163722606264576500087457116011405744731509854862435632644239153417689743718629200029502126857263981030882213887134451304298838056635457242400485661158663600100447237868315637041077328017498405521299685492659269680753002844479425634477233833232413019420330963442679775722065925013665822399511589815348633269178127515561270252696207884575228215459057645190281879389170075441671249269744003837022828160312636268122502769483873327654965284774289663560669282312604470959100666533093167280588488809806862387218237063954069252385664072432608488545944529441891720019928695424)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [29517763210385475906121,36749247195020614609499,301050276302176912354683485,4120019211105230444888230472487,4630230441943575336,15745023091536398202709564798879574753651927856,3981527350535793480,94768245577,1176117550645375015868392933166369483172691,90989360890887612697430911022711485025384006822749,85080734143377154207030551772196121440,1377619885859215059415203963987053088025446,295012731600610368238529384,305894244658814945802496874,20771455583313855962950521874852722,2416744296976547823874281352052,2416744296976998188235064912758,2069045075823688235250570858543370926173061,241813648884704646470445959,276875892503018377040210825,2900654636356610955,105505991564,308313424697861878548540301,309522645521213707139394447,2535607095586705494855033203601,309521317409670403855231890,2069142770024421090913625362110526580730771,275160580959274943605189786606227827605,85080734133502650473727616095751121816,27666474501114692461457323891501984,3369037809536084897,295011108088938316237155235,20528235079903912113953252200721319,309518217924320462598319017,2828601454054288298,3909592909584804779,4125765703511387052,32470161148255189773230,37783490024808610933680,4486128434318420914,30830500685096632955806379701873588,295011108088938300935809978,1393966071924207005490235333394304406006717,4594096082678393790,16771407327461332594139393022149968706108173252,16771407327461332594139391546356399613815598027,33798488866542830005201,10214966459026624975600966478395274782433782761,3783299521305122787643125902315,2387020436816935488611519835117,257530865419563517665389562,291385068013400438760287227,199393368086580535796344335724540636158,2756535063923338239]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1619483247580528213967057251428341792718804736943273790024516330480742915269439141120462157804433456044316248167402385007881552317689560437268561759983604163722219437172242347450423657092559164957935675673000108590530279173417549926213832623117170507874277872252684243482141978849588417056451119440722678906915438641617167447702192875818721387291540013253465721682779532777869348298640828877613473500183800380857598859143707772399302036045991364396063823535568739921174454900008924610412069043152971408815626183812041886715425173085103262902208299240215611981898517590836883631738477150405214897167650285878023766830201129581088649971900195859808755354337680527685407972147965609394229475225488607452366525866116473279879612470086303859035495166649014439527226690636072325924506385673389540668857229412968897604173106303392141532547369712966801806911541127381274526878066952676206698185408028313799670367574479729420410136837413987524829784147868516725991537970704143237552067358007897740308324670021565115533164957021407934315244039539036728844552110714302852587140215433796508951947356712355966270586020905001657296760403120041819436851513864146797113340335020370281404063439772441569676447488369920091457686954735644070649516690658893108698874629494160809800749996028610518302090163919546146800332074266011639933592298951568435109294408618879300641400673112026592824182723195718092528537208191568092977003900328844977016446431505170386273948163564097120037789277461523018057294386968257132617995798529587137527000236368882406736944172738050568861588918479540776046006207776056888988718792255542784858902724500061590095210419763559252318912816679756145436303701929173402517686354053106507212633628571328985443530303330943418572609589016783260349775048817371582212057532502560443460520923871381481211961043668674151579006325999592595619493529006380478122551820826119173509995167443548802521968427245683956618359037543284146188211586892172921187910357072400327949683208663271947058902699079563104398202299282392134586816373298938120142421500574376678315656274146287153310496309492828901183285897425611583282431401692282974504388775661814261872903976940158707728477416108153606441708459673067291720067766475735199372245506767850492724656895533420591938117329118371068225940315434953319722022387921596281492023570458151074966426201073592872113812301873288616976542792065495384248949178363081204017567380985111535263426266977489925823456973501802810098483024061120795669807790084921587157013294258571889704233440588447474951821376860722121862236700032902787700575166069105365010725246854602105901421697501942469180253006992899772612444742317698645722246092750409651138830856673706615654281654212382810561599024000966911184429667397589336893402728304757893887149609318408989920644473268727546892041548749637603807482601881866121662277855828868031934189065164082741239224410366749111239289255178104943194066071039721667611776959097553681174577157840)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [18256278336130116406695217073171465,10304702164991478401066422056659980,308304272806542645945904142,126951416000700902330648004648747576339,2535609509748473419240485956629,3367337155829698741366789123094,37635573774458804382744,162184477164676966329528653120705014810,4594096082678393883,251480184870609704674929692,37635663831053085715485,20771713134087215055784415351221280,3387273555357886358417650166817,302259497341747723753040930,2900667843649481774,37340551996411657497650,301058541002001273374518328,51428270743479997838819843187676236007865879743506146632543300,35274444571820121533510,37340191303813672119370,170161143768255052534732516515558239349,170161873984538946456008863840242543735,20690563672912253272605957026688128,102822358153,3367308141019678125708655865004,114096778447,5174360963117194696409208404110017364249685201,3729330174547209542,472846642589011,4269801720039976280,1916598574063458242582298936233043015183708,4558164054496521568,20771653705711036570010122649644388,23041728506159402222755218484407653,170161387157184811581522937942889999718,4486062439458418023,23041728497696921485452814261464424,4209277832177764939280869240251,168166571379957880202727583245828009441,20771653708129330787032541903138276,1017766367496576415380734752994621431878278417794870762,124604433789145928289377679669876065947540523724275,309513495017344056692616692,4467696188905008629,757359293421863801195254008797332951353691670682185215]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2816795706162601016750869126529632284488760000505727814323436039632632523998093195624939515233224974747964303402796984506202816495285783718591010607305043464036618680695476322816253488721039709233503027286890945838139420667723655947325593717859923710459546329907504092698693053389559072428040729662482660511314700652269081091515123017340606541837339539379848756019802388774318102673228324351168581608872814043097515969974289263605301078665638343988114238043131702430860072618975121015863511711239365304905969318036841778707243689920686624093185734225552362819046143881974763373472608805583282084153960892271896395799051631318202028473951236240570923554689810688884020063237016980363350884895380089154693492767016037017402880105606989181791503100588112573550850884130989238014543796364453558963393383938156767355520563046017310567451801239668221958449068088856309909205321666916971054825397597814883885119499577887662824353318260184995618755646256406205086846117724021119682046072963200670540998572059061766763452186744804598921578147378258446208207269970938899940815997404219156449998853372940881086782660497897905501737219435821243352072199136472860737824270044794441674998683889074097730283855785416308254095320700825699653336306193955493824832060986714010337991075347381396224856020984623261439878222967281900201282420595007646277517220895154851163738904666480811720327601340773879843233358552157722397214207766725396205073661141600656774194417708033080878635371529387325687735128256080863427782349886300624164005299068754764376759143425458966718650364069380462566758347778115785039082254687576554214812721111387137649132281554148208485632434391658971677068928352271875491056800813593871305460265011811414594534444872374597679758658659046166675418379589496828320354776560177783910591210014019149421678041659645846237599520994804635722742017097906489352866608526511218334196778759780776659488428392541004019716513347984830490626830253795014898766882749665542408414036178397625415981213585385840905429576941184183272341305188136440535899127697622313513434027125473003718650367470297009774953964199811787093242328709058029018855760414474564016156826125997063311012889068030061825287867700872314587914061452221772243625814587474985843031876851967859777289162687162186384578856451015233601576099587023768450670680071874077992913381782220806428685282355607699633575105553615217337223961229992324231571512553922293807211181440640369495363510968284322386222886353982984172083967470369095003785710591625763729646964918978881828962531374498524415052756554155338686014668682257039492015786025284291939422623640287550437591897015761070803994593069196742729694730452322745768464882286547859350498065114255320362677217935742456338078618842091337745737823163023554797117833317444385425655246303888249352568577881715368702251439698194551874713543714094244418519955078964026174801898187235173138008562768494147118549655844403745795168062943700358855935810115940200319919860599181969611825548542100941)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [27666325922917665504982516741221934,301058983327531287866420784,3050424506805154581182138691135,3152895787706756673,302259497341747719458074295,20528145920405013952599776792063674,3603101826064494267,512428528086718,163513948826715592325604758328233832131,2535609513438380744113234325191,35274372424054317788872,1377623212498373719080254356883194757394128,18466410986466946747482953167751814855688597206,28558900526089675608296530587430615,233954513109726622583165178580992700120,4594223630059450074,4269832506096922331,11419359170842272301159325582224107149717581532,27747218134252147846878,3387150244924393752633693908704,265991427100954327112658658,308311653612226236653711075,19797890041791246993900453969014502,2228558057861086761056303722215,1176053747539238821615696355135454435258088,2079954478262363281442927652585,261155133526670056931208938,2139353838155034741221621411564,2535609513438380717723344645869,3477168185889271534,4413996042079153906,2179007819424666690570567659251,2864621454982065908,2535609509748563508813944893173,265995560126508718927523584,272036794086725628999675655,308313424697795897379827489,295012731618618159744036642,19797969284462345950088678071250723,24340010744287881665600222415859552,309513495017317664118583147,20690563658404403856090797879504756,2535607095586705459666366148470,20771713134086034446171294494175098,3377255186353266526451082473340,19473341764272217500552294321598333,2535609513881156660471224086404,305891440393341992135470988,170159439827955186681187678479588306831,70000534797267178604899930401708309867618799968169341246663662359465822348686388760057066230651203542,231612341010545643611615691986803823997942962242050258820069869973193447616511]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1153742794950223040464183728456712413528896448895347486340953042830024374059093600315672679809796009723136456053076872043966884286716275538774222786913682973776986372341563509338158625839187517785702213110221771916488157427302099149171900139491452115047838002787740821583154493672132684228787364741814101299920284771479259538205006932333389350143311315481670414574432698130152220611048020805581644591293027557615597164810010972684187672260731568969430776683468602063657757652471849684944659727169558523576816793043052187788838351961365150280702356499963409803010168457636172991075732554164692487461195896326015394389464572766546213961808969166059657158301970483057236811989632005991784574877322321425233034287445222301139079582417597278163093498158748185427373987320073556936027638804664884183601023266739736813494686909566386317649549599610126665732800584320211821351746810267536609452291321847603125644943255326340484000740440801272051121668885893123531949316781334217791090042519018363927786582233845820119840955086194085310436056634324545508032745849114696655895944813822321636716735611146781091292389769320262703634514160352378847884917668984398147971955362700976265530177917723444662542445300166693373234451659133771693537886384049767252856026705603289271930564100316582106227684933100523895336706548828446648195086050456303361424019334110240496916661078006072040773709294064795200990042792846847311645482749969473022489596748025997521911767471348630493899234120086218065196050895045718403851470826835343880942370876102986948631161314013605214879955000701970074380080567010100820784276371671819503916735855181847748009478042968308204779595853761032316669855596391669746745530217935170971322872288458348126613603699671285405567257731501602719672969425782352883624245327505480584614105164253536717925700418695055050744268932031862741409893586830775100129539642039967361062600690728916449509684241934311025804472988400079617571923338747174832831311843676978754954453544101938951864094927809488253186202185155223392374968663508863294315269565204744073747142404623691279398407233049561544729228834246470993885848577756790605996267664355131652311715595638157701419559401961061402644073607856572804607217726192909375913538612608014554581857020438492918240613278195820670791130970614464965850923818326653121926973657394969655374637903147368702754974016306701867902827452345765740974961615919155824087905159482150131560152681571830967995620481773070259637421659825243856406838537278613419020269146399360714757595685311365636121330312451456544663691810646486151430984937406657226561115500686767536567164010571716066013804688301749254097348307519710505973312282770866571549055190044852399495388663459036911676988904119369377026322461726377275272632589510963070708132627655515876888953248541894852994925563488037504822602477489008520948964754023027295391459629014215311192547710684555004076909305218656478284936364301989898592601611562234812087699329393365503356140740882873993825750896259745516753992)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [35274444560822589337777,309520579431803472500273366,37635916048028336599257,3260969004756775132,295005056854177621121872100,37635663806857926160641,1393966071762452872272037522319671197086025,20771713134083672740419935598293323,2525703571582568830083033903478,2228553225847157128276899803511,261158970827684766871892346,2228553225847193157073919127932,1043089250969532920060562932722954733489464017464837219115793704424282482236493231401736515984,261154690570570116933530026,16772022499487229543104469770582475816322150829,2535592584787088904004961874350,2416730996874286759706403975605,20771713129248412454085742837117383,2525686645587860679074663117259,3693384937730355660,308311358410295443220345293,27585225991437814779633172836823502,27585225991437814761618774327341519,170161873994446093104884662605880504788,35569538438201992589782,37635880019229707383256,5709671415985387214280922161650049456648630745,3333000207026237915,295011697790203145453449694,3763492480381300689676313407967,4594197233455870432,309522645683371894986715618,4120019209924458653791001522659,295011108016880720856887784,295010370147117771401081321,2535609512847940792173610349036,766340952046313091216269469934813447716243418564964845,3405132584229155315,37635699906023689302517,766340952313922014989040556920975946769382365320557055]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 6756546526012477875654105681967273309395911456749149465194005177317101828123114363410395800714996253593793379076232242647931111402591111762043668233896221404561830490386364743951475600616073357410655426344334609339178624207794961178116712818909936903773144594942885737391504119268492632265015472454125100258546901438338769432167861907493455304248428131285959409262030921028202925002619437536489521677096163112999293635648777714275387162528033939928111607702950902839182218978434686054386237548262363023459892293389126946192922185694195024687573793021182466480611126340217729740585894885677195946159358667487587919556182580848946976440133723208997476725175801469053224802337825006094062686449747394945270813134120172168532981138901805505388068082996345643567569967748191435745458517092892356337984302837300087014271264887406664283665593340683595135652205331130812682197920908965474637690570230330954641119212691110898326256922868854768807643501196854948972206827668414220659029733455313121295954861733706245251680984787976265514304525463352636158722682894841113224724809729517003506533448069177249575890858970261362726546938081749463553714175853662246714703914652772636013526443168013277098714334536951479505086952679989125425774390731962281345047299390054933793063151373911350855810342003304966874496909938775959388143901699369523710453935291849514976123771165314021504380692178636947096358376521633925567294249287308255591080583098397992582310820213263925970033752263573448419930314719270084040932382770345763502270719852515511526672394015218852552943157869633677566785360343106929724912873382995254467143174308585019158614141931233796174136652028661329988153715013116027100302372253809105399739580769439027130926167188019894450597918872467030155587714475342417697153425510790642453640500312181799897105836276013745780708156594190228963305307921936689765223569287993510005777171580371996657531393483211450912943598954628946576606815446113496522298241530730242427145008164824331448643273339682560402601422604809267247042625333891799866551252617076127923460690187602612143063514398083348852960558455174964248704729215797864412775306061378000271223054163736379711061948256626341782548729996765112125658482411261652790460886804375566558101325643640642442517538338304519800720559815202834390077967462142719075725926882849023688597745018141117335797223764805557658037540000942481128872986426205441747903331852754516027431006030405432871985896894932735098422305505749811048143684914009335747073058126488468420398917639986416314025428168545986305299351737176570623318244044075879967176573107338370437051754121281770066982142258624004147396824126871334584985010007480223816279726756823075956895318021756651159383855414140910121836096477503412668854007825665296985572655702010641858464844729621668805128215007126582762569323925454506984009155253654225559049418456190985646247008571220324257714638048671307372)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4090296556919147956344774668867,766340951198835757059640799976166279067797104294540206,28883300214535773545686455465161648,3367337157157936372267916506033,3525801946881099906468215403442,421300393955105070850909763315449231207359363950340930148440912895]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 192391159697824581487226476959874388432499659230367970824496825649356453521448104985158562061245219240535066155414755963793363673278048213385714496910367295887650372268192666635994049340416864516070387613785954686149305515920133613240201749257767327258694889609903505213475502863963247307398364515095460587082350984991331331078906678344277186055606563433420210927034756282343386643420107339978119550036578092850422698131298846980876183105068881392011281777083294320827543665969586565382603122348663440430775924104207359906702152844494381594540761220394571308822976806821349749900885330310834730759745310172544490297306242111830488807810159272678621918320989659949630985515921980122599358965741232209361194668717723989068906821565608481661901692046972847475547689719457379939857176970570884725493333143249879216243780401107566595484670302251988709517846802157447692837368247464679787387922499449279756296556242122061825904203611604941460079564509454776209317066379138217385933769264680454164382185425658296743936229582569904635797124960648848116043476749931098118738377188994939295552234623203495786062497055495659260346186462745018282439555831407524049204498685587631929058300808361561483728428288136816730527478106666059142810281156490940873662252940594354580383329256587427419076415091293073982535822631813917047888707617558783985614388828284732308230280164480516924925131723925008459543844350519212346144725658863666988445133740001484392794253803464923081557759482743431470495872699800942311849957378811011178537749642224987684052666649548649959907743243326118207617071476740404464756083127055040061975683666516381596295792473211310893622987431918403841861821971137825166617007158587830380548470110390505453352850325738401685788024702957496452581255119240794520017180892690545676118827866057034696259809811266845402732294643611598101870836919640438788887732195817609501864331795045619144811131774847211574831973299259630684720662159236977760949347301979852076096512265958318095994454755688332894476078224830856488554045994629229175912167780197285192484626251882704032960497366910568276746492043543196372892914362279446201931274585317197239010320542469174049602645172484543454080294751754057782655124230434151096527929973191470013831438009542648944621316607365834944110206234010553702576775425956602294964947666925665068019211465874900668460411745811671604137813363740305279022945718950473406903344169279960970994317484955115408598438037270832786513736225751502609731827167310254680508090723967060169917303233902324361821011798060272915895031770459601884574760450394581331854299579938129284893631984398032774873926987846970950598892341655328998460093485601198468295140172211810548115998389841916934595612201931306715301059479321923173250157188666291921292006107661773)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3763488852275532122107911189510,309521760077484973330576392,93547479394389130499216394652836975892724587869214,2228553230126801542246314456096,696981374021653712680776631060793294468129,295012141214655439283827746,252568654493521373645191966818897376295,26713858069393739002922,28883389355891336869634971273409584,130939343416618824950044408346765571121,3621195402294604850,327668424520756,261151591571659518334743605,11374605211343734180565358994862634744905118777,29856974738309073029393002677154877,538787542873151,36602664210315654476865,265987294813891301225673795,85080734133488141592878647091749598277,15254164748946138554231537517638735,34831632655246777529425,3405101791461586002,332092512810067,433248119993428,19797969280835569518417393873237084,3723878398533872701730648798419,4594096082678396131,51227060137101971358322531678863304484578795670228641572369745,35569466310229545760115,93180765891341832493463837751951846654335837713916,236971303337042981392004605,464029343233534,464016995137023]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1434331465744271243469791229820781887082424087639280897700286373070396572499435535471155937253570822389367724518763427863889328129501999046490964012228014459827780290542154011675167460526384311260789608017579974754942768519987914808642476851986552077703643449427177094347832365151373162699127791313927546533121606340730293021785092319922912980877621323396270611276030857453611924066033537455542895833880488418394089840226489839771537486764389106312275671339469226711615104145608482119168634152994358185584300324622973201752529647769511344691754142429294138706790432013272680344337876961976644735356272709621596897936611741257516368698331177970684578674437999214651852630738274661938015544137034951940675722204225754580613361775104000378612883426401781510156764100268091775586823058529890701525050256466389135956923804495375745845841572877977939133493817284541400307120901142633160591284020520818035905871344082408279224892764139822373919464874316294633690265196032852244420775356338354635043965223465783129661476095102870386939632065153143657421873830877650575798828317335213720456193588069853141751770356651303258855012785539631924896403281144255727828729573524953397588499421413821258909918435686943873158021635618688328473591356814022417444784803255507859372976539239331068579478201722277590701140686431061962476778545446373707163250822340072764756232668368278371052469743649191652901115212710588748157678033487200856914407771955420466525709497485544071372887359057366592153428875483653101521622527081782261531663877686251396029167008479197325469100088735083170948781332433016426593391080986429057842131485277287480873525307116382863027800614860562053108725959900608281245844912664120017631619349146022021571803342258042145415446749900127895696934350146235823970158219773461031966306436141612809191072988582975608890218807290246074528978335419993197591987870684091942877163165602701251355035606779433914804628603717712256188414540084678609207852195452120811458929327438833190030669794572943200209408637032864333146152813557456569382059875555876200891621724300881256432247058434008417731045489783467612924444254325250175355985065955944156685671638727902031237944621175115928262411970171196616779784115383550874362692739447573815710176570446267742913751260472097568810389572621657965023479297490903188703518566731660318779362863430736728412592381739791833202944712223530642382761341651315235757438858232777449802128256233365141493262367483138608010951624143526329168030670036821836220120783859619009395975936735348600771246188995861928562291937432079669241759992243142497345516700226322542102814480605630761782869468247550608763587251608466457439553201733048630700851429526203354213740070132154534641682130442127538878685367313734554422358912941112322768744799631541851927570567198459500176089871009484935361612611451612135540433058510315831455022783862875237956142345713586097474536767096373724)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [36011575443127452579330,295006827147071980487456260,3909313615108519431,3909335605877945866,3909313611885721101,295010368921859365391840784,3909388382436472339,3909388382434506262,3909388385120892441,3909335605878339100,4017487970317317662,4017421996933461537,2720464469087761956,543190959207974,3909313615106946600,3909335605876373035,3549128999011890733,3549129003306858031,30108635455094245340721,30108635386924524418612,3549129003307251254,1245233383706187819396825768264724512138079155718895161,3693384928871462459,327677014586941,35702093374,538792912631360,538787543922242,464029343168067,309521022117658833593448004,538793987552837,4197618765568030280,4197618765567112779,3332927621004277324,3909388381899208269,3909388382436079183,3909388378676409937,295010370038993982719669842,295010370147111172987041363,2436561007091605847881825433172,309521317409705596817258069,538793986897495,3549056431244457562,4269685152475919965,538792913155679,4269863279803905633,4269929250501572195,4269685155698980454,4197601170159842921,4197618762345887340,253900693057180352771143277,3404994012745971312,3404994012746495603,551988125054581,309521021829358071515526774,393660598138487,2792522055609628281,3404848873453008507,3404862071351162494,3404848875600492161,3404994012746757763,26861179837989486638727,340889142703752,2792563859868563081,2720464469087958667,2720363298985621134,297428516934245598341314191,3188794843964257937,1822441184408178196353467168404,3404994014356584087,4629973125887440538,3404994014357370525,4629964329794418336,4629973128034924194,2900529283439933093,2900529283439539880,2900529283439998635,2900458905568949934,2900458905568556720,1584749446703605406305039693492,2900458905031947959,3332927624225502905,3332804475701966522,3404862067592541884,3188689285478364862,3404862069740025537,3333066162691520195,2416674169685748197033971168966,3333066177724298952,3333066162690602698,3332927624226420429,26612115992504192394536138495112911,3441027209422124752,4629977526081435347,3404862071350638294,3404994014357567193,3404862071351424732,2900384138241259231,2900458905568818913,2900529274312996580,2900659049165960933,4017487970315482856,2792522048093435627,3441091004450420460,4017551756753843949,2720464454055376624,3296967015181268722,2792359320372524789,1862040760768021310176846821113,3441027207811512058,3440890868369667837,4629977527156750080,4629977527157012226,4629977526083008261,4629977527155177224,4629977523933951754,4629977523935000332,4017487967631128334,543192569820943,543192570935056,551988661925650,543220756854547,3441027209423042326,222465965343991384744146711,261155133346521670568654616,261155133526670053709985561,295005647204031185825707802,295005647204097173703243547,27747218096864454391580,295005056800169633320154909,130083280787847178787715108692435880935307416844064,37783111678449780799265,309521317409705588227323682,229723652944902799149250339,309517479982482315373721380,309521907705524752689805093,309521907705524744099870502,309517775202445088764475175,309517775130387494726547240,37783219778036588033833,309521317301597208548685610,309521907741557939702282027,20771663611648759644268030440978221,309521907741557948292216622,309513052187373504032683823,309513052259448690256656176,309513052259448694551623473,309513052259431098070611762,309512757039468324679857971,3404994008987875126,4269898481625085751,3981597723841148728,3405062204747036473,4630186451814725434,3404994011135358780,3404994011135883070,27893711073366799955776,3405128185109559105,3405128180814591810,3404835679313475397,3404848875601016647,265987294922175630145369928,265991427100947726281357129,212794558642941571084334922,265991427100947728428840779,251482546378114711788468044,268409573888082164520531789,268409573888073368427509582,262354761052225871796811603,17525487604537522976166258582239061,34831632582670418065238,267204780931709796950390617,267204780931648221076174684,30108635455098540308318,552017923553119,552013628585824,4630252431102326625,4522135253719856994,4522100060757833571,552017923618660,285334240503034159461447525,4269929250501965670,4269929250499737448,4269929247280346986,516831403194219,4305958048057800557,295012584026615990945003374,4269658764196853617,4630221644776748914,4269863279804299124,4269685155697145718,4269924872050849655,4269863276582680441,4269863279802070907,4269863276580845437,4269911669321381758,286545526587043738820196226,4269924866682533763,286549955228785302863787910,4269788517574784903,4269775323435251592,286549955228785302861952907,286549955228758911361660814,4305962459794519951,3188794838594631570,2540322667446679443,3188794843963340693,2179001769039697793960267757464,2468265085219911578,3765255598414247837,3765220414042159007,3765255604856698786,2139341748600321390945778546598,3693261764239570856,2900458905031686059,24794892297952102758317,24794892297939217594287,24794892297952102496177,24795396701117885102003,24795396701105000200117,24795396632935279278008,280502669871779273676961721,309520136601859309996357562,2540322671742039995,3693261792425686972,3693261792426211261,3693261768534931391,30107626648766975489985,3981522957050460098,2540126954376935365,30107626648766975096775,135596509685301224903184765609305323467,280502669871783687829600204,280501489100014571170838477,268413411711666180753930190,297427631382417280946878415,297428516934219210062247888,297428516826132819005355985,481642737186770,3981663682461054932,3981663689977640918,3981663682459219928,3981663689977247706,3981663689975412700,3945494130235160542,3945494157615642592,3945494157615577058,481642735613923,4017692487531313125,4017692479478249447,4017692487533148137,2535564777426914143719394916330,268409573888082166668015595,302259497161586142177212396,285332469507516692287600621,227304030166014491901704174,281713661005971689616750577,4143764709392562162,34386910944130993797110,214005550966207418919860217,33945342142012089972731,3134881389465745405,288967807336567059718846462,4215751927169660927]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4268007343929629645813735947753158502627067169188734311738645236914204540994411880338952051282435054840176639063401092404911998076509752584354165598985423142633974093853749518048592731605407932546740589132093777993463280884497910682886834701314694691979217221635321353824099593716670369091752885264315912310614890394599816746861991026898591116490542729088150134633234340694311706580557445052092403369964795605398652848490488076089836996296080993461267752664107411677645193537183092992264838971645057000241001608898107685511616499508695065816467673657864940522189751444449233192442470799173609203392646268220040355824356743745418349762066064204796763384846180458184664101000713682329585033318742459103317217894933731476804167439275530020044624568829301074067085480341330446254519176444497961243344364191580486887647656236727859683226583826479406461392242315183660976663525138509314929605158794634531514196592619131322015700684431547241589787706423440911989858084672519206986076879811964675811745783982418549262555352823522725582612879538110656161751110869411626568493535053685499573733797562578469482837027939698557115727254093906806457525669929171965416845577189714462624357626127253843430353692975752171858726354411186413160481514419251028184712026713867922734825334103362964033387702020619262203392320421317163895986252733659202862545653262651025655157642422634352293251144532243791390961655307741287453420372537912836832115596453349633135689070032236118034940350434483359596210942282853149058139873851120457189451599588800094454034055855403439761170425485405517509320901969241609310111645360815078879206828237274865866901556062878863371702297246622060947195149543350397953589046587907031367054104232828523645144830111154725201805477652445942636034648125698127924473662020863901831116347594085610909932577270704562529600112572082188897312502861994362917302711715458647550020412124465634842523348064554787473117267594421897593251473245042037804339357371890440423497481219004975540427288666970918150228989576225412757757913009883781538360155054296453297661854682226506829107619775592301027122227219725422736527563314988279608489050919978519637428454598925507871225429960030879995832173583158595539018059963678619752878404946712361259148062766072056522313980610068214022225580854405503251747656748366238040360588724777961012984467772301386691711860943793105169502152308008100936367421224099385323582619357075498200113524183628006138703494840944714349454268498958691353952125225381948064993993921129044557548321320556475259951756964829218457094662146860123482429926939776485003856466343002812331480067965324420849020840219481673024815737342644205465313031063866848125389698889638018134751009711906546366920746225738382219242603794346060310039202710530585936957342780443404522018924262612558768064455733997667147987110927973258171665811801151511623469171837534160356297970881812742487963109421947527077881326970835634351547240559885241281137854093353485106363232806499894889673260987050010161184935461493095854819571513472939032489467844549161781361344607571735401361941122487372332833694955283591802224925522902831321333725102713946388864710637753253911641630924994127144670661948415190369411381222121968462700070492438648538579567642399965770945198453753539173828599983113598167424245581349655686122812557091982944085408339090633125371709128132815497943242742822260329861787122902375289383319314090115861501088452463686353139004092379070394636894918196240612589967575147026372389913006954648519745998121024871795672871525775004368359679107452417296525869219713148052325614801358490061459375389803394703595566539464051570662004410369973442601485765745414189210240118125911271726845751223731234470774327191650979570325150852235676345108340186883830201799495380556405415579665156509489639495209407809008047102)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3711403721937434625,269622632606972250365343748,309520136673969689182353413,309520136673916904034285574,302267762383909433500448775,3711348761386596360,2576369085911152649,4017551754606360586,3441091002302937099,3729294959841916940,3441082206209914893,4017542958513338382,3188924607005865999,2416695927988831702742238640144,23761586234516103378961,267204780931709796948555796,228496573277049315358849049,228505427714204695943624734,32173914188804359370786,19797870205722967851824703669188644,30506893262559937046592414670403622,262354761052225875018037291,262351219097215336421570608,538793986373681,3981454772028717107,3981632903649835061,4629973128036497464,3981454775249942585,3981454775251777596,538793985325117,262354761052225875019610178,32174922995128408389701,262354761052221473750300746,262354760872077488655480911,180149575989614603318114388,538792911583318,538783247906903,4630239227298986072,4413934498418931801,327677015373915,327677014456413,327661982070879,393665163966560,340888605833313,3981659298641623138,464033908144227,3981632903651670117,3981393199377561703,267204779508510738827098219,3981632892912416877,3981659301863241838,4630186459330001007,3981632903652063345,3981632896133642355,4017696910007613556,3981632896135477366,3909584125302159479,3909309213839210618,30506893262559937262784987995093116,3909335605341075583,3909557720916965504,3909388385120827523,3909388385120434310,3909388381897635977,464035518757002,3981659314748143755,4629946733313407118,4629973121592473744,4629977519638984851,4629964329795467414,4629964325499451545,4629973125888489628,4629973128035973277,3909335605339502751,3909335602118277281,3909388385118861476,3765255604858534055,3765464512067811497,3765460114021300395,4017688098882205868,3765460118317054126,3765460114019465392,26861684241140236859571,4197792511221315764,4197726519855429814,4197862859297274040,4269924863460915385,4630212847609854138,4197862857149397180,4197862859296880830,4197862853927254208,4197726517707552962,4197726519855036612,4197726514485409990,4197832090420263111,4197792495115188424,4197814485347743945,4197862859295963339,4197726519854119117,4630212839019919566,4269924875272468687,4305962474826905808,4197788097068677329,4197788104585787602,4305953663701498067,4450068862515034324,543207871756501,543207871953110,4450046872281364695,543220755544280,543207870642393,4630243625345497306,543220756658395,393666774579420,310712679785004512639498465,310712679785004508343482598,310712679784986916157438187,3909531332636326124,4630177654647830765,3441165780369029358,3333035391397411056,3333035376365025522,3333035391398721780,3333035376365943030,265991427100934532141824247,265991426992848141084932344,285334240503047353600981241,2476107382894164710101504375037,2900529273776126206,2900529283439802623,2900379739120744706,2900384137167255813,2900458903957944584,3441156977833556233,4017564951967119626,4017564950893377803,3441104198589954316,3044734649991182605,3296967015181072655,3296966987800656145,2468265085220174098,2468130931916421397,3333066177722988823,3909456565845637400,3693384924576102682,3693384928871069980,3693384937729440029,393660597942558,3224940212033042719,402469310052640,3333057393710479649,402469307431202,402469307627811,309520136673969680592419108,287759176700890805498820901,309519841453954130643532070,508035310172455,3765460118316267817,302267467199971058545211690,37783183744840985622827,3188911412866332972,2972668238117615917,3080825021809441070,3044796200899721519,2972668251002779953,3044796222643255602,3044796222644828467,3044796213784885557,2972595670350182711,2337513710559445538330243381561,288967806904151114130176315,4215751927169202492,288967807336567059718388029,252695900208876776013216064,3044734633616619842,3188920201175382340,3044734620731455814,3188920188288907592,3188920188289825098,3765464516363565388,3765464512065976654,3765398552374163791,4305900887143364944,4017688111767107921,3765398553447905618,4017666091199183188,4017666091201018198,4017688109082425687,4017630921591044440,4017666099254081882,4017666088514828636,4017666099252246878,4017630922664786271,3585298547746290016,3188858635233540449,144901349133823219849134191889670355301,3188933395314915687,4630120477893867880,3441156982128523625,3188933382428440939,3188924613448317292,3188933382429358446,3441165778221545839,3441152570391804273,3441152553748609395,3441152570390690165,3441152553747691895,3729418120178448761,4161781306925267322,4161763684406016380,4161781306925726077,35274102256442300447102,3441134978205759872,3441134978204645762,3441134961561647492,4305931677227497861,3441134961562564999,3441134959951034761,4305949251964778891,4305949273708509580,4305958076243982733,4305826106662467982,4305896475406645648,12982267467400806311717228552010130,278081128469113808173676949,297427630913880183925651863,14442541505098924770530442886298010,288960574339203587943446942,261158970269240612908382625,1862017788374426322114429467044,1916636463795692325614072309806430837291429,309521021829217317921044904,2535586537648440792181857597867,261155132968157723046754732,279293744088092273029691822,34388009956585591945648,19797097653767791632988659221412274,20284826289905448847676945359845812,12982267460147251430062648569313718,222468621639056402794035641,234629592840914357150179980880563911098,227299897410698060177750462,227304324917506126621850049,15416216021622506637667300021320137,253896560878381844193491404,253896560878381844193556943,295012731402221048802195922,261153657138559822728280534,178940503226575527728789978,215210638998255837792582110,222468621639056406016047585,2139341748600753815682359769573,261155132806010540784630249,2139339328978659500904604514797,261148049256180663871879665,1584749446704686358186202905077,27303343091059478247927,280502668286327467560155643,3459030610937035260,2535534550296422588939798264319]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 4558807620482519102695115554200386375606709986847292274505896685623412204661991293001094880025254984224146921515825343598885882297163829655791033950225792340288701916311755755280415290359657548037653682353374333505858861360943532305669241082781466079664017315748698261804712929460310567866958094784818409894829555733467446289914375840485282405648974724187284556345401553501628719973705940786399844318825578105704495979573064729119437222193711416567161541705568629267184517912827084252141840777823984030606615987718939512958266061745496452200825771998200369022889791944068052763327861568887229156048302119474455799067378018658248663179370332265693497202386393717062212084367743241281725411487663830134458386621636297292442078039981680632368044615287118355611376783964604791666534614190100629079006716357301929817861852517615631969183053675800987362876468026123983124409307223068553447445004961290275839717946558324512040782652312422107238179126992662840376197870745984441801935815178611097394449022648224197333675938833330024338650884724774696107885494813325387587514504074505602581741587079911069901736289446682340916990339786878589419344793312276533656979147868922745848200017384384168392105354182900952219992678869985952584759192660701238618341141151267887661654649179281813896552171863628832408646823394404894314177253358380848309792831209509893358300004007573751066507297677098452879080400880239979668686859953936438844901933919389157695535214355400854645389625782649516670435423042402962192279500293359693327240039542380573879556915408138768128516710611452202519575943068402178617452567226857148472241970125818021860526350983026441623296430073591240038819198918199016571416275938690563254084707314901067765837469006626981792822956876799967485270816823976746836264139405838158749527307872614862520214665989226136021222382752383906023021404992058300649951770344978378208380729449782783814673940862077980495131080612001766777536697694969560511170085210221064120230650789768380327351831340601014881634774844724766919071750238856197393029004586804034962826612120778068071252162227873714643090175831137996044356126983520236603199381609489095526677115808968863358143207302282973141426979151369650619427331004556945803434548468955383160761500704037826471504106852255259768731986466363950251051595581595702417370321897607390825711896993212684789703308867957119403824348798545838310690231327090752983465962607516000917453024676272861520870521214223989981685092010301613725123942881511868235349782599283582808506338994448931517227644785470350902987459141199439229633047233606299628831912406284544634624381512448577688464522504556629286621875058035940095772440290266331814889975540125385590370872916888773351605755492431656095306835426766769109978250962511475264537088959114460910503498520520875138635838159937194220545780912055842590273616117025014057882687416311651018549755969315897782812828614581772352054766518232019165157894688592446970566062933446578892921386428931057580907062938879685293166264880414643783071025975216084401104831070744303115158646048111323720694847234219744651823791985117845810938443116315021245297760967308644099847384394167287221520018517935193248747661899586110003463055888883529938066506160490965753293645311139268891824274032303999973611592083001420979253784437329513893832433098611422787293664577115502723974512726845324652869493637224896311815771265383858123929898945565050128575088629662440009119086274060439815833568482771808430214672408377291392581856151620549522819694958300236551483593525996328426581840010930115681364547590982440051971283587123424799426757934438726733515481875617153252284157338738131617102147178952191996754740292165020456687126323499776416830202180725732638485405584970020041802479233682712870243056183492080550419341592729662372402790811282)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [9634733239350887393567811097125376790943152801,89161457982718273548535276255307956977545301998244,2139339328387931393361793923753,24352170440183073258155,17526062023222714032383129681836717,261158970233207414619781808,295012731600467404611926706,2139414284445511014554293713590,16949764288381195541269676174256161663643826875,227305210361248067991780030,261149820359863701973777090,261156904197888751336831685,14929438187508089520926071361911496,2535596211121753634608466639563,4413712368079190732,4413712368079190733,2535562341126368820440664423124,295009779653006064391699158,2139312730839308187030863919833,19960307770096206695849335431412443,19229913132166454416568743501150941,267204928253599367701543648,230923428044288049797872353,32470161141624292915939,295010370038774063212280550,19797810808792143845019493331155689,261158969818808070590872298,28041321078955369511662,287757109908769475543448305,20771623968550035493797628031810291,2535598631334360073257549314805,2535603468218824695829374122742,20771663611648611601989458031819512,227305209208150616826886911,261146573588835516111665924,20771623995127216659456479262948106,193440528647535644902177551,295010368723722972020095762,32468071220708540955414,170161468177813165923924059079623654170,288967954964510066754927387,170161143768267149908631502665356950303,2367204931050850553443844569888,35273904049691459271457,295005056259511152869817122,3441027209422125860,295010370146974803480034086,18466410983133816078737676939191716969706044200,2139382852079269301783479728940,309517774391616823043767087,2079954477524385385892320918322,11419342833299109800181240124459193064159886132,34536322565486465268534,34536232504485276039992,11419342826653051267887532238575831983011674945,297429992673586770173770564,709457110850014017378176800633736704932205871294462804,34977260795473318558550,1290433157317732867077861960576318361451352,2178967919116730649118830902108,261147459050506075830664030,204716446090546360969355296932366564200,4522067079435598697,34684058707055683255149,2535552680641041085551486450545,2139382852079341359376980786036,265991427100947724402310005,106348949735820329192693754849093499772,2436527156282906741717714353025,2792522048093436803,1916577303738099044098046678018667691588484,2535567196014765604528758209416,2178953410826303723212551109516,12981980203655884484860065272216464,1393962748205616195613820747478534190676884,4449939106989620117,298632867258570470497598360,20771623995146403237001125813042075,20771663582629964478425108410547101,309521021757291681923480478,2535603467923100116571523136417,2535603467923172352289665989539,295005055701117575633976235,2198842661361722366229431204783,20771604179638571621174652308569010,163513948826649093879038051512514001845,2535523666421370264075031690169,295012729672812405223930816,37044827386399963757507,309521907543375366842170308,309517479982480116350467013,4269801719767415750,35273453658931121896392,309516888839801699788667851,93545739397176611924633655133403527359785800481742,2139276457161059078628113038289,24351954225629182442450,15253837913429559394656975781247956,19797969277208054009418049148828631,9634607998825159597825839561414101806117731290,3441027209422126044,33945288105411483810782,9634607998826701060955717088366321797215468520,464016455678953,332092513106922,233958488471912458624851263858265603054,29856974723800044570442618959870959,281706577618392367849552880,2535598631332954807236491754483,28558900509164714169729300489092084,35274372424055123098614,285332469507463889959435255,1938474340883302670392034583190332042951674,2297877871589615669211180841979,2079954476638653215677201791996,28558900509164714133691718383451133,3367337155829680722555200912383]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 67182365296558653943282160993032239702759821496513890656181616935253241095932518895123410192211571076543460777654430083619253678939455843571552132980840315334497927043504138538763459536252848313861198116825224872575211746005701886299526139473136843950313330533650095965430437426674889574358409927886882326533633717142959761549854051015866742643932846745061877554960995006909622904277706751562470052169288061176377047904521754168989183781834045108300170773864216044875588472292081698298356039755665432653815309816594453161911303791674636642767266428635083185622180927741152264435778899220656928787975435415778464160863251267886547852891839669876977300434983978130891362378892915196825903394137069602148128777118798257393752912873311076714355426640861403961223317582373880758248633036155749993202886449857428666070097326115622151679407752577484068830677826505641745978155238099935531037023273600240286395030062430831829711440622249489779492320096909552733187288230215535093934763358679914390975532567395585408331573631431772848549575825203850841785154354545404232994492711615211088837681190967424441553091207895021925330237975835728818934853253009532716242442735838847137293324206763115407258414136201369442870682408069534684552336075958334311100305792569497340466029763616290475826266556567046861080118841788484397564548186402319646452393773003777030210867021709542701307166447009425493302010314392489228045420332363899427200543842487770697229716432354469596480779831096698054017463446620717845183651944554096560852275136994536629968582013453188060765258537014117600663121621168419157837597445998228622164491429124865938231847207154788544847873140009470713930436413259233352312347302899003562402643111663088512623966698861868037730284812259088869563295986371551222366762218899911819939188335626135065272092421828150929198779822524986824921601465808278837429060578974853609715124187691468512650362803070474000517959652668138847711030449400595816429966791566361627482635247896480146568225244935822331754246523658138303034138118081158149737917058490561500349783681668437546029102950790402633499927032689870889907879847729907124750034430252385320235762672001797884139296488685465693576576230580226613145997910358910200162026397018993371123968714345935027920059112612168528801987417756286398250701425686212680312411002614504270293629805846481702213304688667095955431625100141384777663516586260261831315619484942908819602518748122454443458921970513160714050949240113041764732021745872947386117986313593357411977893660701728947599306537338645191124155329393277745752985637078725083074428594235871221069599214203312678601759372318993088192892662217827748054411168277640656900836196062828086056298924749914804288390765964571210294703391771050461020725299271996747641746792346141380601142486860521586596411423548467075921472452318319136617635694585589578031574894991782241724250789016321217561338643485681531558904459878701408439967084653200179074604483616240763968456264611331775407091944014420721379273910022399989024454622691532649426301436593168125235507017623164932134359857860074772658898719381492442819548894688867341953277308083299911956968453000069233942996619127187591360078396455125760337358881708)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93546721076488264604156801840809511795058824625168,2535530923371389792445954538513,2535528505667036074293286878226,3783433712218764044866278079507,227310239112514594129811491924424211479,1143478891396376797341141047287441841197302122817797144,696981374021534855929304634939154931465251,28558900489821163078019504096721960,28558900489821163078004110933933097,227302996751809671010335787,2535530924107241687664913038381,1393962748367885433997987246779476648934504,10304702164991035805320445764058448,1862040760769246302469631130962,124962361220194275154804646030837202261,19148912316904749350100104012774742,295012730825764712262679896,253228318989209752806616308317693295966,1862077027363117149589393522019,227304325025605711818472805,562767287681946225236836034878582276557763715895278963,1143462081718740304880207864825944119778900314371800438,12750157982119837241348612786689399933797164758014403823687111212772128199978773265797,215211524946524076824804764,2535528504486444589916928032157,2535528504485831964019036929438,2179001769039679858728206482872,2854805759488540748796648523932899509010611649,267203747914057069894876611,2436553755900015486608018259405,178940502614072778361290192,310374076620986680076585033909236245118421,122302606976210525231227183333777128920,3763492480381300654491941322202,128623563351684304423847698988058668094094846770654,2416686253778423729694073830880,4209121874843481996410426244577,5002556376946000352811540720803510617968274504895884705257,85080896402660028639841881043818790380,20771663611648758941677901268860397,3525789856442185996880531570159,114633653744,297427631382437072156179954,2476107376105762890976389381619,2476175091301586310109243391476,166173459780890634394043350048433978871,3585247971820223992,303463109778391991545773562,15253649722360938671041627298872830,2337481069562315943342526316031]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 27744449053455645138910668058355176587149213501872956186127496627512436720053981385206010819278235138284448464496888444915764317521895627553669383156493719612111803934343120680134171792989816577494088804473798109590122344331008006084478621305755977012223040643037837063941255021500063860042536342795987655429316502080913033085485275993441580350812925217448975404541137598572056698154930895999452241886757294993565979544444190664598616558199166324264052824910292837221213013839377103566762784342629545755403252236135735664148478665964815038784033362252602010039333396523736275229690080671467135699086149972635279496502260594434399837428688931446670749472661944765906652489747563969164809468276683569346697858463586821843563550079656256352869859127952943604523766559005128774993716413576861704358255600389054708142905325974619048435186612580812345672163789556003372769867998324752983150881040712592435473603543442783181828082435730374988888517735950249327623520665569991076830118860865761098394968837729283923636525896524898198023102021823148329134013581027064928654784230459041984453430265805206579336989317128695545066036996908655304769634168476909081073998494425770459181906667675585277509893760460301809049479602850066368489778928049807103194019559142311865978467835354479204198213312832555875128317683445739816058657233486913149884618502088466439893627774542909792133563148597117250317801542787235927358924713505886664699371597669506346242985423473413555276334909879212764372278083190387425342935458205975360670567956597561148341094767519532294400688682323259677136698779277380299941984711852497892966273090596297237099331313023311918326613459163219286023751818912904602892897599041792840317472256872900211281682182732886374340885021050251486667244346585759401363051633022230035066973857781073668353007071590711660288583601978283262601146004179838450579985651630772773111080006747631383317152645656303589368193855348206857854719610819188803626642829963200734488956826504408688435297956825187195436082712200916317940410230013541226793482827134957785179617298243133334695138766555972152573380096526415925717064767731866587652705711809051280640305315624138104590727321584387722323949535131340445809064529345022229802093781608583217577497360896891529056019982878956936821801542721945402639684159760279746428267628099407083116425344793961120635985901537371290777096056304228732655330996796518229028378517731495057451326791122427649031082084623346175792551344125367338434566878771391847232877462109512755316450921385696394986285829878609283390543135723476284051169490878277856074805174590592470920859717203388258192549846256935495910890893145750111981262490419295408561086415061619917173945849762274420498379589267856123910535443321924317504375560785040064921413474603105723078929652529450877635264087415502075990716332309477372388728763267749055409900709661851684341575434271901932022092530371578435124650447957547610458448706594003219711729260913605663316211140654)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [309521907561303985727094274,288967364398536516628856330,278081128271184132114955787,85080409585234804917150802399112740377,106350248047708567896282029534594481693,2535528505667036210634339335743,661532645016913278113423808008026803796681246571151089,661566994008027536322992908409903995159895176674819847,16876549540894263308899413710618398,3397062224620361103849827090223,6735522032657550489215601618445222970928086836,3464754697250837101217389992034615392645255230029840951136918933552956,295012731618618142563155773,5983425363212572354312687818856997450383815916203551768408,6277763268029199993651667417223822442459615509221935857578,20762610050439776530424116051905067547395576416439387834301552009799221192,21238904678604734015049809690194146387457010764701512383396537186345097907830529308532117201291345510273635433551120147070975]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 8429574677373496050336529069263176294881412675446273842914291689028689348208828816685475212806682071487939256389720734251879133492426316629318417339653571411995167403180811227995246246741679653614753157369663769001729131918372448029355776817511731362890647772013909174077303472344294688712102081148887464440441005961360959017913068803869034925858313143582798266394058851884569806661216086471928727200313057564730315127217391540278344450539026725613969912861402131999959500394827245009521754751546411807266906982216198897288320981875499488809778360377477059878321824983055767716948371254050859953294563019701375588367267028877692248442551241959231741907099447316988008686041809528174145332880649016315124113481872388320266879136936539164526473763309608006327792677833264166824624330675013381207656374361753986090259348498188205685841376154762949112364813259214604043410613602004992564029114295896608556878601110519234019883040409937585258406249572838731179566323972318356632606810857583490690557622000557066130065446101372963490190878252938461285515478002972493815963135851161567114064566435156313646411342177801058911334640114721270053630878582155689899402399084106725862156936572872098721519052144193900514467399422853813936317708903701076468974921167897304486202765970366348614881923504793316275095316889971064992784585524363722818608074958881029419010010389501529751498990776199903642878679528551952298122697585527137982747188327729275231366215439544844286231073500714324853437223558656479703662752620270729499196703580654607476029080190389470822682257013184157698130279264313681639104372800426433511243304464178647350716591146393895071305187979828441802782130158317039232297394718064179114143922134612719775036522431360984306537891539485255274757948255155229131455178208870985650292610086049392643216453096797647112168902767860706835391930182060460392669888776518772391266289737210198689051451523535186559485485501748016272727425680337285555690611200560476358667681780149473852855605331090646231070745947960541795089287933220469688637987394646504364721734182520464171194714987461747906276784885155425504510823133478840133635374324589966510708261819264282813952109362432321418926054782850295421515258724891432395404074890981525692104161165337342893519841236309663879349949107533438265059036280187906258730430843693902327713977115222550656010605092348328749220312464845994149565061758673635325554254895659242237596517175837368393406359076435565569307091981868595958478560584329928895811212996875638901605072864956443168627395017623241470859469090868142774003239428097045075073168461713608253023541337719980873159921340140683965993650136566754244820040507853217998357062992666763158157392453390468283987904715640366232828348563855086827516514136361606599765294110214344873142559483046056021598601798005964852)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [99064266803,3496097430124626995241842917428,261155131941134673973362743,2535528504485741876639500746810,309521906696472113339318331,26122913731888301883453,2416724941175538743136236748875,227297536119247087384543309,282921259344760264836661334,253228318989209753544558128860113289320,309512757039433114537934986,1465880602580131108274844876944,1053649150298885521412652913815288491067893018866237670,15416493375809273989673173392965898,2854805759488135070877089290980726384569270592,2297853678904484611162687848770,46042654277488009398328670522368718310716377055557,295009779274655323624325446,309516889110017677432471879,261155132914114527249056072,297427630913871382464184650,2069039090078490595482028491952406785704270,47139003643606600790853219474024506312872379466087,14929160878052609899862038583361907,27155877354625513439607,233955243335930953367348563525986173329,310374076215308760517352081736111803777427,353931549058251503559589932554929871962517,1862084287411306759111644627351,233957190397717168468999838625325597080,25714073989595263781107963767213311625515505755171918706819503,1862084287411919125514053173680,1862084287410189730055487111601,93505025736513732030753992458813416090194822771443292390969919823658964188469121618461183]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 562671379384092409960964345773636597917908341678868941201410076565306947978490197028457426218111846324138674583815807409477310945138651221594069380144722341398543618131298244262017529368569217673648660936067813407597375794364110616526951402648301723330068211044515210699938142899043205559756836204138784465148537139948344053301672798214409789116467742019178205117499314904174158728060570377084173289332585287997692408603716619621386067875361440518572489286307145822117177045781235441119846498565294881724349357745839643060953890739929641895121652348728668258171877256487556288667442079800075589410169307938968068926814937648390953296359803998758942396553278035983105559226746699741047828053352710228838096891133275657194415215645200423888903866609888664954029542905166392041332212599228254969814020151111458304791648777459524255315519446926808524093940765396118449508562247503824866430222902691561286392200993841169191979183798470197488058109006329649746748337303705626342280808249546465193581956414264466316779530937984484422050893512842002287474645846473027585984567962393391095903917715914704933249222663626527485560699318819613228567955053478995838406795226535131875955420027057651842876458512634955803343285153507230423789756164821456573771435093933482023581513115501579105071857033976230002840089870605778960806628907735581478090009306401346327023372772892313325058550927711841912902677382494428127490428390194937374053244486000926114707670125974688334981445102243010951703552920300827720554617780450632629268962758346804037238147788366145942934920019230047871969320667352298128655204383685172340654846165867920798517380911960537109919354802771116248841864746100038018071538556292840332037207952823628485018268079355945908957736977488667241503090044079729650372552150767229467678552148571488324988606523959728280102278417098043971493903296345420204288109670247984141395674146322954147052178997687085504801298484703269231546351180105332630292816681612187418973122691380006628044116582512640093750259187603852507352247042593356123139194417021471462263664316810064107192338941675828586824727472905359773248671751041360885181268576510410658066827210206512460995435938896435723290214753704388880363864897925034985625931132319630450028755116690298508918276916133198439165790132286530136689469552754405164034644332111588707399493532250452640505430933947859568525617747891226077248010384863327360296819767824418893730422036228268098581153689678839298116400955031624620491090461719194605678749538262234929109888057490302069036556595453602012907171805726847797131780362914421926107473489759906869966255629827709251022431643602533475413773966520190033551846766072872013760867700700752586138132312236291013661519786094679302881951710947095884876627008289899194220713590701030923478256256305664285844041583506451838727273887048768259584997969533429525559961292869024121371978410892237225525299581036075368904533)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3138925047558015598277786728970220209906047099232183304733,17850540996659252407963183596749343,146231631844632595875175642670782005793,282921554708838226303337028,1181540140797964283257385003646131569836619,135591316833763334302910345939595608684,80427056746302973590760540080161866355,675184026379708198223428359826430343955067,1023675710514405512932405553099498145333890,27747218061667197403825,20770772142470139824442782507385587,20771009875323865203289465878889205,288959394504172196780884726,2367161405736433252528250471159,4282244030259369946874064119932681669222515565,30506011840789780536712614140756847,44214706773290072645608343880564952870148706059120,309521317247553995839914866,2070073923553399467178153263987,1290506929471498934744806764433229389153141,309521907597321788165473143,29856974733472189069180194777514878,3644784427818549221701916836735,134469569977220532463045815274796621343597138559876,2436547709794907636436384301977,27586226269962689858565979925824467,3089849272020692701212128581115793678688296296721590436862,28884458936084541514351153148740607]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 4941058617865462336312472975832564292829149394503301705033866243468723374929106978767317722770094540904074533366754083733643181516463952421933672697845534291504117098792061302646066512859638782216109380227146116531441889906526427184923383362557391522327267648122897413284959453631890842982305828523410607151389209047133830231191519444870662654896347339354142438031366567496545511703638845537289623778379645334010480250358159812213922497835597593830437738335563396305263248648891401466036971264439389517322683712271078263586072003503531396289028970121233498842147004376169491374167134979406485897732082567344065930476059780611393087692252571308380929651233424281636995377031195875760072000966015821622046996151440454834603805322881123398738264039543468920015398111992041357689688287968827914965386292261720032210192274952462238183614299446500621197934271828774691575795893524414121130903520201725835942653667765316087582276864597481732945780701787788179346701349650973057095948623438543929971823777555412349429366689542972599906175097835585301312560818327174167721722277033331003119868859605877785422882336251923619305070334459567263921755915093485377823608728424027626846215220332499442804844933757340129809643672685421803419634167340868032559757671471866115437291662290630099073015415537128922726959036086346325004830950799711131221522185936036788541017828229559425554728345439048706574432212268319117079881572589206168723338091601725725657358562915981276544933155946064775989125220074343920716834908001521626825520778250142478657273751210936043261656225174652567226599289694361636291644502796985283391222361908953489458969963246951492232639630036141471447574036810234083936840565229296552724813754425461047649405232641004210796942043294131471264709163569859036146060349538544677739824192172253947828524781835795051424870970452377621061383063131936876458546569852261766088666592423998022286434060755128704136802773930557994690312813483031094055004428334017285676092667307109295963749892919929733395828823318853032870635284461815771316825336458029357646979479362424594856603870803919327210761408989828343035772590480919208563698482588330564908197087393968457727960612261962637320523083440429108023850856032484192286761367468333692680053095636341012259286721825291721360340417659835604409796617690940544769284697264671543723479784269945860212463986903777064554377562819796555542208143382194171858119803976098173688733823254069855102288506024045754762002271326650503133200125936872038390319034551492038613407021570360969769023492957030752675813430255784592836770247986344113006525362721250068954829520645712143952207991928694352180544746021352190629753729656323955751927673255628160283103000990112190451025229914210663523468523041099924531976652080572051182637348954411849711982668874750083160599495571696957864990779043263104223348514495560982382629771308092096672)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [236621487644028318372981568469512668188,29075095441968912057373,162184964378315542895138662998074639390,35080143095884758604822043831431377371866622772333,227305210901653616742777967,309521317193286483294438608,302804980937319702625919282609285642430362726347250740733646947615,694457719233811179777962012922252533239628869246141742,84775302320069925134352934378095560781051101758779,694479276606012826699889041963021801835941771682301247,1393958755977249834673614120318111794251113,1393962748205130845728425215969750805562730,34643504541972847946087474830394770,43849152919870176114044152827729075489802218030587,30587141450186330066371033696880124,4305823912199505405,1393960087964307098277453822588628918388223]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 28154153509186232265734614267727376451484139051013166158284911290877868818089677740408161311544164405251777468347466793504871384336310643719976301211099469589298361637877468805591561744605676315816474667642933618509476411133557293511960731187349939499812105558977901670457714930994805025815889675194717430758860377645449413977020155052113108044848044393166749114920664382400338702577776854104719173288591012859384432423385922749560033436047332940455243768099686541792900294529803389069396222778203233130713585124002472891955756279145764346810716933041399740405604298917523592946653111605997097949340236884223776986146424327499265148914953523477253554432022004475587414776939850464031753013520882064187992640814146645122724673598712670884168483134062288597852419348532206544691816546840653903923412565778546252646722900607703247630230024361080627357126640351409387702514402420237733716044284871316907978806101172629016430706488906924568396771490475695057885828059133113436355209585730335098723806589008391172648249847339582393818286521702384455642049739080577205204967334459235281375096677168309313192926851514201320676025156825111847720373879594909514106822092395613157242914937965298192532717678377936250975582905783398735333000915474683139687853832302871064905505671390249008731673547553236858414254973075850764255506748450222390181317966928191292326701001427049700940507729193866132217905104142707539198203830846783750491690828069026326598436702882600919595279849680794196759311491096938472800459779956434134749129632554375832148942860780540943479278267882153839639069500900008324269195853615318553174274194086493307983419508231963759814591426281347524440935815948270375171524792940983045030221897671418004054577250154255202133017448344277040767270825574213467370992283252760387314283742392399136293327564401571387483478904045026331855241862701112435755707661455326139578911191549384413929950409555787559826046219252219997010274370178419063079560840953924218851282969275679287299634380720847365179922815146762792498642360756138808601256830980987675154530666698826918120713939722906133112727320364982299135470377987030291578572932235551253592538257966349254827538869242518954811035292124657151768500951002416546623580905569286775183612022648710869620882645160477627125796809107415219811249640362659973584771545264587364240697042341532462332202050775293223001838544160401487117639682139972986789406435920146938467231974550387108811688860102977221428152729632940892935701867172134827467957102780717401171028063148528497240163420074957363937635209001525117913942290934720985594720435746858320543911137928281534139755346871261996290777454271157329486083908736048859257249495570187266347978802640833170892997367769387850723654771174310637799329164465156844291766449382292325905629883719486143335762778316588385569)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [20771663597138697861373962836723203,34536322565486463108613,170161468227340440968850270882579367431,170159196122080137613480484889288033802,25475964356764217491936660864550412,30830530401702795198805484865242638,15254711613433409667950555734681334850286994960,178940502614059584221759052,27746569437756197062277,4103799943088567933607846240584900124241741446,11419310161540560920952526444180803385414960791,46407003792651241527132016642165297257815159785211,10061125052635147214813601842743039,696978715322273232442685178436080498788097,17850105091843567815125831564969742,46406468460427613822753941313614174178884056172306,680631866995914133150873128832839021381407,265987294922151439010514732,691536856232048346562072438830242864875311,30830520495764186554722439661012793,162184964378315543928678748691175360349,170160332115212391907878313500628928437,28964152526570973050110250131802038,25513133243120963060493978667871211483238110648390401132775423]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1396914076090291419675645499574199690151759926040861325154432963417550752586138963200924392324034354295616722387821199704468443341563112071605693685331035584236514670246913214509641173642144754691753256603107462772655355387119759779034036421296709339198698349113402158132355726988815820900258208409213897236671501677676297074068720624837097947481021786001845623306749209890062687879955040354107051970448633329745712002300361039170794246057986743364936081443943236926602412030263054617138152215377654661894468106865377604540521585928721133347866384262367150018250619313275229735141716123506182703343490535758685384019658216098309733531552683367593738013572511742413128734532096355761399501707101908818412252314023133500130729188304967573310963439686421643183532237850040663580468189331880564291970983672703831198551377951249588290110611971890481145270194753552759690421756590989179459238399096040434556427999706193582847981074214918617517989931839545060227835749755390328143732311501206272085869037351751051116869033993587563885449197818552293882274230007362333478673905964754733225974516621904499489266643077442720139833132595687467629856403765539345223838651991623554158288825078772097627638644728215877503642780223017054360799580597662783792111017213075455866883598678286502004790607273537919061923056050730326617507961397712845406620086750972239120053257400207657617261891550718786516564868684475960002788418241250451298046310581921945033244112492182695829934274534031763107796594464087467040333749810073638693946404895661011651775521179890840803422103085036557347606101741069122256382384007857501428484621821593763896850668733270289988043474895562463270933476982154797460775372128106296874576824676326440504884871730545917120827291676471000139819419558730689915927251891145729786929589853932890171654583529544306597134249948822273870722159368077168630009039407212153775831662720219977764311650317958051576493310919998099921085714864341425948338513473589820689233782046902944521199959933918361093813968160818788571339232530907754116750678605486951343134298694168459290350108830365567166659210892219559429606981948336794048224163639344142664887724272127977747855663701172861946628946756676886098778514192434059053522255233685832817937409742477326594152971259147728643386902084306360887544196239045888305051288496836668586344438145952391065151020664952460089536609518769585235334388799842495036255103237376745945861146395271256249707808068724962646096830831535593165751146623086634347945041951840894397159320553595305230173789554173348068611309648873013793183010341425440567381409552508922436790545723899875110946632743338725877132343943715531644480232323756826197207597156466834353241348237970467461425256558218331992668288633942423009716019450396304356695896240975579690177253615575048965902321239865077954132673199039996315434859050709825285679949531583812855979194)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [10304662541237633958188501883734025,4060590835221856577763650652171,3763491271455481086040643913741,3109858921119466423308212684827,24989077542822864854470064651552797,29074789135630457391134,30507051718885703751330304679921733,29074608980639240210502,1393962748367875472442148667154574142261358,309521317301526822622414985,284130922385447976535476422,34388009956583444465864,20771623995141681014752196869376201,3791475170781393450550425208108672106503522577,170161143490926251438615075308177639705,49418764411785609129883093841447243932388481971824725420329257,1307417024586530142936145742123,3486193907448872413047189719340,261155132914114519732603182,19482031696802539784495,222454748174145162297133360,2139382847946568092348486043964,17526081796417994928203347501467967,9634270412796416713632783395542542821070391651,2179001759593721839122942970249,2535523668783436422144662129036,170160088815503791401106830765908248977,35445518390877956588613889118633788975823951415744,2535586541190810320817108830657,43849375812982633674516492263935142822460623342028,45310877450313536592720177096651425842116555885019,1630548943430207212726497137688439349752674363765737033360726850112325429493942759,39573914654257052707371625122732304734303362418202519303014911]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 101721369211095446533796620223930710892184068242813198486297119711468046653948241655727279314290694416005032526778155176979868302672032533664032177484624497479829766594035862580671390567614327935850382453453283103979384963860355909049067212924335609649456434839937044506792427215808111749222111688342296993124550010610028034343695318048701818904897082906723889093309004702975736730758868597301598019117091253135567239951179923560893627620402853021099359399158548972044305350492906436519686313209777242360813887683689158706086417062433622406336995435128360127404885049548487655160747462261980872868653930727705904764129385343598579232891691140076099986430568394546032036319556061280118378186818045514121583799054276328133362021438053643404687158599508547454158797802709604398135907898160932077473745047050761145479549774960089543576991105038744744658879524083070772187543946592786260167631434801288744818549325342204012216950142019131771958310387911196331063039549882882244493561702874727252978824888602921789819578080184624122728735138495764004843212743957598830630092352197621936586632666193709125869067027032631503961288216749712516795907497581374226874098595334206905798100994131348711224837359188984336943040285010423370776007089242444241806524836627033412225380793334893853638500680099611326535453970001590821745805749379477467647418171283043643160016375262987947348411784528567955701228292624665431777146012412803896055963136875968135377017138428134739508803567860177967836925496873544168033437694743908591383630828515935129923663699297905622360854294756409001750158785636159035782356344377665185785718779940154798350381845989686922318430990772779460089154797990602106410001438117720621958752371447895087444046424868076480286819853349526443450255789982789383322093434128902465228739469410170784193843947616280760674359741275000969761434371433635437337831050960491862550287810966808466668222532156713182354581990819157263978621481134172725765068246484303705805894114570695218761380167145989993866681307937966168856918843573566188637890136316164919585383906676354038834541095019894334640891280853080698869492502884112166648101533463656548248815430884296907315859948105879659105986621333086866485954214743619758768854732187857408953381389465900089751124304077317374610940786375656096526192244070867899700977216012865306092010924022924707552206195358112803689240511592778324920092554641085157668228145611016850478827387230423903719498473128911502215556432337211411341986411569672408749558343861446271335237044848960193066196755398780856135182926786735978181792505038335669714456478552004390121896679688815680529045201629389016690883043652366852377594253779307293797205483619955340874877965034313930569949494248240628901872915077762758581328756393254099343809650480119688058266761443532068940794000702593111723830103933638061728462682475633946359236412974700442989739878787238401360474715371534397597946473964554245566277328057291316204)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [348487031187516489353101758450650486852134,455783925712684010339977767,80425514847373463567286498155462576687,20771524916418241695876078283934258,5575534786663843351393304306620312118943206050,1132582019070772789593884838958237592603300,1938453072505124126963317885601132298521253,1938453072505124126963317885601134714440358,83968790560857883665128205353010952274606923972343530946841264,124961793134527297363079825343017142966,1188538506989887027505585638071,3783443383182509027734415428379,170161143490858551592716656074394094368,2139414289463565887338894281531,3367337155829680722554127010668,9342655576002238375921504007970109508769046582551352888173,2535523668635592042461983689582,3773392368014031749746109107059,204710522983215692695272933786911558517,1871978128940227150820040264609,9342467006118767766521771038132368400754641756624464825256,1140437865307297339066294480744298302610420974320012207,3065350301665693213958967799072813511493253651849298496491,3065350293992497293200085080356808168364371203339608837106,15542655532990466759644603020995181557777444617246823564481499803732192264903891012607]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 490920014464907589950782851103519793728814440800822859912400906500345205386586670493860674242675621510295980933114393299150883377575588012236507192689926473504370278578593163456343505013361715875230496473815856760145182891554286362601326379769297375376842989441114628508864664427786997020651815890254459143612951280808951979184142383640781734893279200519270104966406861907912342745183219211677449732854877024955951177359078575819731258156959490029452023908154654197638039024704473778752427517974539117056162908536950460105208799653025915779445114790230816368009753522379270400028955332206129966714966753201335018542497305145044487980247764782074142744648655304981704244064946593074858507464022461717214483769192785742078103274054213187843949739341640057610573318015973751562227727901583831829749507352224233218859746858201223412370210567768362811950640005144391489815369343951704420821963340756792715501204976627937120893331900326138377801636511185042233805048888770285403444953794658534284843316059557692221012110584417976526318541830089233709294242275286421388640303035188398905705792971344461083057149232154032085896277426677590312634549455801669884258030379727750021317887914883744072699466050327059855202006214677336835877891515784972154620731387294243188309690092096794202131422257776406024349847689259664404323413113586843996409108572184017098677128653328550585965130804573158920906508881714649929050265225772367463017502627467086221243396243141532094192729222395109362352706382588408717377351393024566119993052041430506749891446033557331237528437077688595288103159554264760556382132953773003381810458818389195969431271607511962561625800026216354290621303988967734471448718296763597826776434505388174370073022609770511037330210930067165436573986469817950722921405424075777308587887128426393391131048628151842955161774821094267586300299941927576886000604676667468443703522470256655714178467137747480050591889297352303357818608140419314582993940859568956860548935337110416597789109162761810706069648323520376653615146066547535848044888552177686052328354960472360218326116383176138348940228481790214819982831381518071001871533488042013488927495487313315280856934428886743066407975193546676029673226300521076675127737536064802640898133429110481080384484698151370599158927653168613539288188652343821549082090542105032712563630490884331279391347462250395485441912735197178260930738960986716451130154017174917145186249143329361946783581709761706900057688696263053199544489493614767762771649634841044111925176819901628276962010177513932494092207729212580520498013371788045446573035053104639957064657806509446804555790875742626197875493180242299782471786833609144113017563292668065440930987114900589345894698082864238114602987551788792778979568818487962016417655469528773471775081115369750625695407718563210827003940449434390422795689241437530428733002448744855946230365286068842986609972)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2307751163739633055309863341108,2476177510334591968354629733429,2535598623364970281461831846966,295012731672595384574823570,30830520495764186554687263879351463,680607273762676184310703450918034792959221,1034580697397532608596266224913880321641720,16770982599232943103752733316568403291256147200,51426529610013805852752722409454779625740061052871354196610308,680645826161727565198400144518654738713863,500954136062493824407581913666524193279357,170159196300359219305725800727160966529,6277817180637924508931015726886805504307616946857039416715,20771326824241697713866615808118225,5174273840196140836217252664178941299060690387,264951344980254818427835051280080261912098251323390184165472390616,386162717893070324871157024110355625131729471160897008,43390490639977719211366675721265351589077181209236392938491391]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 65285619076049553545032959349387228012928933611226912637229256831806959100762664382396666463583385603707320845142664416314631398997664899384653169625989857409138800812526661293531841455440936018661256317351736105686273244119298444936608084529138073631088814070017390450281079928365382712988764109375679546009356977362283579569704982609958886877883666182898169235780162487966515986430151638780890346356553590006095206100553375320642219405518244926614210099777578132336420040830149152749427261607885704561057348713647014038661105475546850086643274857230541260648482979554310637929893877669961636848490952678222387244663560755297810655284273829630904947953774017432631283892077001052099049120327141449958498233762908590101630714383029489559934949566935860700845662108543491234618734609461225779920834080273821196721620888392014884073241193422388563066139849032704162425191583028286203028516202755381226127951902781667134711333415105578229734220824794554956959277700011018448244640904164195840231428165261757565882243611316647007403615017079669916999557616771442480698651819068997334128870135582001832632138365104226996166843316354892870356120524900112199980443718316508354012602215735323224477171422935894320220640021942013464363240550636901952286392081583953171303340242354324089366392148079444505742961183718990199103976728749428357351008691880458033283174584304524772450576722065039016884372451095967561462912231560050206768453521032069260827095898305276218364081955311266503891818250945400961756007310549060581480785423648577839809218958932230337297982974780916093044655189896313973112529995605408281895281021294181151407347607941259030321127237769316849214859932123940425237457614410155621689150690589623395044980836758661224730927875285296128533349357210602275880043244952463786625228696174448463049534397018687898908534777856704582307873116166487101068791457109000576459929332979291528747977530996831799757194908885138836235343687768968199122739873959466594275176407996576773344017283941550777326905186625283060441178636114941671039584430541023202607602671997157250645134609454565424440617626824618383989658744513202168806179895419722507162330990492370472807516630899973518006183876029850210537853311721754252644916349776303689829864500911861930063588771740544914285040311512477032458368701138544187934759804167271155845553798139906926521530458370111965269862096213798857346637065765232647846036826533816829087580026963375834674077792367707988294864058812602717524832275804199117066802238978005659033135376937272679524998455954127978746543775144563065936463324841050001649912333877548634881419184071135825128522065104917345205929557356518786073208169821202394447091354901661642373023203243516810788853680150968048415669589782157184446429011974617273415856990772886026037375063577117631403871541563381493416443035624575923391513704285505957765360364283934447411067432905)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [47139003649050454047590342433715765503486733766167,23041728506159402168703226862947890,253228318989209752806562236530836000402,170159196122080137612975870623984701081,17670155843575877061231337795000532614349590644269554713550775769152802480,19797929626853561205993386574237419,5581011758050103727590511887439815204887764364449642845024966399938302,1822441188097977417226865102591,23041778062447780691442246074552064,3828677765710614742308718990457130387411158568280384044201963604332386,625328694986399882199558504554902346359338648622736847640809623403,649560388979471195651688209617630811978264973865570204,28272033557260306314374205539961879270780141904853833509184040903723110304,649560388979520196312524824756369537921735148488019914,14929596681308932978015984126218200,5321198706519694230307438629498302419053118628824667574240,166464933429563233106760484225374122777525929755779113367974886945387433873387,85080734054251509660946404087125168115,1608287000261249918743962039815932059616843510011729661399656519255948985666555903]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 39793229452454264610467267599563532772239369425937284567550505125447791705856938587772911398492681675090784723087420120344595310186814521277741409897964747655603222907548432725579024199441026646990384543857117466417626014946828677366915104927879909595397306522251524395698004947500256576858321723066500733595448934591494826278119615733073193121333286303148058987594318889664270924187170023206652836331877249459836343287999978587483602243604660104989800004783823673205156012180721935352779455770605339209081142031721919531283952768318617634216868394683187711070161948224270148350568802702861919524847021248738387847267035705389967633775706824049050266628986191593961671936707285586149387963414990601744296142237973891277197142925127419761187687197751209683146869741669850058457181600788501254798884008569469586314693414647984583240022940084635896189038457558184618848835433349768938018745633814004481790156709952310993455304418430264691289394817496579481625852884625837643160659958551781741631877073965621468671807213879808755713375426091725642964351489764604225666026606725762976774294576371600553847262990570236565140735690244989655664362358411113970495267216002711709070519233976999684809921910569975818752285760798015822513422920929688945464766979986550511475885719800933805587614225768488183592281364238829904276012094074580613907514558699705420943903867700012715686497449321304049079649640467197500719418053176120599510395820329468685031435213634134719033298740192911742260639747706529705676806669185822011995404131943215886649930972787942841944153795637207447865772741822661065494966344933852341556397929582940774009363766087045394055653760536978137045933154867548155226881880339579712172115734602333803636538515934544874775232771488855519028340273536489260563837853813930310810858881793050191647498651322858490593956613527402806438753449002568832644055879504999951410407032804289343987272762293363846768222543219360425712837210041296621688787985513779763477580526708541953168205704174130620569349191538114256288292357298497127671332442792528726400367080862389533829270987997649291469996475568191870152742738980295003346732350694318554874579815303285188283961719492946385429439441578783448962438354800200346149435402011393317275672143028735296127270468496910788179902947971087224158312068497642922722754048013310132976470971694904566376670371781066145423425783026233948400559849308240389336024931551273522476424104955957140222509230984530414356549684397328501869041477602029511993817001155843603779642330650410361803133360224703013872083756539226479439153605158346717194715448021630120918966285707571088993203682077672486782514150546996309256643692208863473128871314486988133606203205908740609153879368611417745864761793862013480304319199673652568126685703188745356358956023810156)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [79292039670330318248071408753473991935917249712159,265995558306801545015480362,19797771156016109621097509833822275,137396409470041825716845828321281601306563267219559,696981374021534855929305049270319038746730,2139398573428091102713608950036,2139382853850444941256790135073,45677323469645016116026139929903458324231468798293,19797771156017880778713777266512258,2139382852374705366970240094677,2139382853850444941245515846102,45677323344421105089120785375381602789340766982640,261155132445660990427255283,89161457982677061638470294363525962875088365605370,102810263411808948223618885030797326596009540221342226841282323210316421035426247757240856700967375359]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1407612923992177710474488963288685755514356883230175563060809425233307871530261887333400617280330086138237536618414919146006933004327834085827255906912057222977979983860553791006374137207013002066202571641504033513367535145726881694312645530790084747967298242751738055538701677839033594540394768580255380268578328659634291930366838457945519159265085824089039543514062493493934996015097377398694723593517514637741464577465635350273237418891215229225237160683127329473872987693536882440097807686295049141229194214194445418721014522000584057945219176003947752202053147771070062790847862967776699461302059254889691557071167998219492610830670895506453645116749643722160108976229469308223202483457971782840573996489183625908030460880664233665842237679665897821249023383089620347563700545162268655504353819155948030076728011716993787382685263720770415914153788822346730891118784042765915681342984768804178545854332108431221378510471376862881761196258032281322048058688546384469350201230739545820091520128728189936441851825720515842760875364771023610302805542562927413957598840523429777538745343143716527813165921735583962466943431928449971550550360182211532399062221767066288365703568675130135147158387327773071636783539108590351599599898522454148660594193736813504003597513825146839499696715653146719337676761265911553886548211934337359432023762450091509867067428092171807441914761677369962307657962269611257127737373346125480173646882832406814254934360491911045513512525408449469069960804041768037159616411100943888170893664109327253834958543566050339736581459616990635391887058713488703216325562508995723165680902416175347993146297221029440189939098713335351343091512173320357794564751998239058837923664688487828317755021585938003504487859749178811041711292951230850437884581717483344347979919315507097966886736261280198548652105577200999989509559593957519065459339671108220475310536743263302406559328926361902651830044918685746812568061288815855688832758159839661366636276945307289040264208394612243023736791503152051601902572256269913194349136265646735399523747490778799554660945337998733084327392489331941626150088884962493503510309462333655797654863825391652058975592317447713430974118749252371725672396920859376767973945050745893524249190760105132778780839658560053465503890743709924994065990608228959247038147397612257047688678996959622989850622197398979658076432690406583439455698148655019944676311389891961302148471082623702094202020032247747187470275208113810140017169043489821251462785945594716770691018341674112034004258255775536254047139384438279305242750522595588279456461706159706766822900537329335319339067757423708759076455686476270625439497791712573834130021069483100741747936578595370518198438321993180187522102663969311153748581026399235080527499510957858088258451981885668637074283302364452339230785321)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [295005056259517751550956064,2139382853850444910459190268451,261158970233154638063096357,5575845128834935521506578615638119582909256298,5575692682334554941074947023813990150750524093,309521021757291680311759613,309521021180690184077529854,401546503825610318830479725375679184620613512969198154977183453987,42388365009856058952984241292279078079973869376292,5174360963117194696409209141979780315047678758,550786261207067637419149951821963040739139261873443762,2535523660517745601351355519937,170161468306616958448945057085981217733,277818063226809448945831058095985021895,680641837828663489052670360903226650940367,127328895179653205531623676956877961157385772273206754031829912566575703253614407366923248,8544966784027469713747535400776928930619758352563045792600407897419967838681968019798376933676031]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 89579994169188980810707399821983833764563266001539228538732971684066985618213867192710051938863529528591943213575799077484373231435438291220034868284233786691311669713561672089975225599263802199177122599931749329650953179995306097250489099440286578965971660643211084219815970874836943961774702443167867784067440851332912794377201107377752541859647719978015143682554421164572786557875888478742787663363641001423979218775024092518442911104721395621284472576818444467660873467605320362853723486945860385348039544218573553932900837396398413895385308508102510362848492765956718573942598292899139824873051318035857627803097722981656421770426149196367814406720049016732044629474740676457864308535068770838338258169304824708806553925623641892353745831869258959341392958341486722129658264768753183942166220952046323086017057158803348260002381210358749907812508343460615338817673802882606064752187659865032372046712854801681853639994515133402608158753687985387268791340221015272699286152929791489773015939876653918646982789378870744683563175233254738388444402753720542336555723417758126404874767341958662233474653695951945583272426085557580133475473005855547300830341051508562386498703311462069446366286504666538123494223263003521515641498941315601724256339192137547804054597723860462780548974750727558618108081955475648361131728427006917867704504120753536861025835810652328086623491081841438297682171030584599641638325318363281919871127247067314075945241754318782401615522961408341559953789400355077375001388830115007430564268628526645200412155188403973630986105418508230905560910694851840016327841682708309155488624683603035534964905841575837420521957645885631557164865176072665718216084835285215409520478887218554636952257282328435215540928453419592808341946940964327819710277301931594823349733490080168299434588883403176605402257215993895709298089708644914643219423890348430201231337985203239720065112278053827407179825696044706814641434663742949822689225069704864837300810421447485109745420823765078152793303637680564537654321869772978192426644306471505024067442436341652799385313101038468279467436061899603839880769139976755030888410257271340086130589494540622610275134064625903972114223519930030950462669178908204297450845638062844000223637437508858369928230376129518069522773174900796128617506644541400178972936421992800799996424632353955283786306602512333695453233248550938335436404887569183896919374983342425333677972274313010353293694982711111081238065411073467955958185449772825523445239790752469149347824122520747756730275374552423879240978278130618444863015665179857653395469240250602180443808632283102612082359758301910996554576021332245488002633415423460326416785950422186960894835858674628089882204429121891998250936819202608504317030782681011770435428174166522276667102212325507782416996)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [5575709015888167146121193265795146875624674329,83085918346450797260202215567088702501,22286134879614078047388,2139382853850444818098602661022,2139382852079053137811956061496,261145687928841642823144761,5575643681673718325936208297870519976128075147,4512041048884625788719914650223905492754337395105142592943,309521316328595364503639486,3763491271455481050865130689983,79292039359988147155851775457528220314166062405091,680645826161658229675129880873460645156324,3763488851832612105955277460966,23965343838508900950038600706796531585583849684962139839246820983764604415]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 22642750079317597509569593997833370930614356962602064815737031633890887497119578800178416953547172216563283569326067083544455273896925648042003821442533742516083694792520375549282226000393482128724967559557957995677303675336304045202985241735815421703718131226068223008449359338617907961063558162779779942826611007055215250556170662527172168107624972329963376494648882481687291839420721643290198729247862752953227136722911339701049742831575436139697391511922823895970602670948223774684442534228472661813395249110735077286100988801229648175497768296102056459835731192304408604748882196297608105147420696623878315366863955954483852002995372565917434574454473788638653250574428053486555583018928318855967461835284765835097756161275767356999675442113877360141761983764570446186043442251117004448720190561155976597217793022367818893223081187825360539266471156836904314097825552393489594568366596834908624794776509592194176024545662389591583911041508780768647647390261086907648304593286099574520282949347945407160340768359254752119179597040904285538021658975359372334234198929013398481601155205216493805448326184740251149702220156459521245722457037786450332153594665300774645025418008220227311534077587811288122292956301888340283220396778870982673282269753652787447293564207057099557368666959524815997857091137970195123291479649716508975592061616673889892533784038522101937902320906113744279018221551826492083821932133094850237412366452899261979862336681246098581736326380985803796085169142327665818916798161477526843990848937100399423761271744821018681559057248006234266923671156921109703145409227014315909783158063403549949186890180422336725684940167834053159584635743153469102265434409383083425637108328550868116223908069999223475853212609657854882128299928806333059403054672180077121297000430459371440923307939361744066087944484312832360223754048433191875999201779157446434424373532447528279143264443262963224284552858823741679693373513684246438187326800382949643866690915411153533994965898257778906356461307942502743908101353721140670698430636427915806349839291962389756987454759568616508956200920228285786619941883699578677893698314033225687580174840623715216343200331174703268444099447875002084757468893989906109393482561968007202949023746016517564253166012169795585004500187713754245228404608679191209292769544767707318782335602265663723480384003789434344050547608948746470696313199975253103567311088726122409643609121607188708152191576199091812798819648965905266252955152718021685160252699514522213053094325416464929363664203742527522719042339870778357125346805372151020766653712822708440260815322422780003795968810287911892717930153784640302887646530003754082375869328083509521958440193947174418696447981207162919106840257055463502792178716562253667961315643885195033516710222205)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1053669613641194565662845018641600907965860579250034382,680607273762676184310703450904839579686668,34977260815278487688974,2535567191292615268062612576019,2178996933336257329013024511832,309519841453951931620284290,1393918876865766283916965900167154133555109,13357212315690946929699714110833902909260595537167746672676930829690433882623607756735,170161468227340441263691931287271004097,2535528505667036179848013305794,5321375302685536246974164314033382527400269007526893377475,43592706494579208591626110794960586436180367502920872091637704,1822400080781674364909269047250,213515960377118201656202590721350592469992670340017054011848108554171881543646,93547256435940465460464673011314141967551379298272,2282694514357884394455662273413501933475802137285682177510881250570926192446330868,5174322843515676861567346148466867138154092535,2535603466890064579184571406331,1197918893922913758317396873702550857603071]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 995746360659656065945765583624766211452247309387699743066978070816425854360759489868387192969443264325033264786423652485233227500040159303304976138368682858557218095165296199931320036699985859440133373858266272159614197256218155049373624768040472369092451338439252985152448145044740980808403917783922873215949491485915000778582315828025317365535766571076870609952390154076303137889663123071282671429824034249942734870945845641636404873403092016094286931263938067408669439947936951954564244899675068369454526228097577021841579806780171057116831523560038149720665292076754353872455509915354547868799547915837888928125120494390478294724461078500159787262278730551499610575918281561262077796369024561157775656364422284050003017019657202124922011319170150230716344437403764641804921087502725211747622067391690955943088510171960325192060557996847011748139573108952566896814894248563540148885297022111553199171222145059800306825887643269446170933337879100277795106806019186951568329123756659084737357235520555666328992395163140814525108315404687246749303383193502759753990174918744352185234238436313105152543998788848498009382443875868664306229991640324660087750856209800295011121467801876563354463208429822545932232064169693570808871447121899498804173600644844539667901225472373822888287726840540700693027902525196489687364353351223082505226326071795554102560808813305502286755786232986281190093815364268068413783836677101125526261005402538469460881112447749808431547133927958341245720943092828438232001128671959414623531412451862722406633506765113123610207384735150735623146644189829318517470790753043005345356181653796070461290112516781118700817925643569358876896764395539934223152844237147433640152505652588486525239157896363429606454773848708063422166046715020229997072072639655865714272548270540029676051940842496859582202513947315379202946045263488726174254647413210937876624565756632443209093955683404544184965235373920451283707970858413147158323993966179618493559439922459333426920909118695484022917793325442716918048085868092182718781576950210809257481086059590937891503514770307621819110934307160594001498774090267272508191773078065647236479368279591685086297823074892787557237364892621262464459864302169310310041338033773577736077245671030615568807403682719741165305184458956541073493855509877530808822159758962826338592583374124194801789440753572431219394736794889569297000853650766190699149586552933250352130471864306712544689935895123235725239314569690425775576754218807769586101992772582598780525571893316496277700499794360859472632317446266240775818350924592558567370323575330230187133418148102063524030702299591510374558135301664860848773475305816876950714768219294711883607378799878350179232582119162506962755053636463552389701541856966691094074550952151848275118548895681920634905753227653695313622574311817888)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [390022347641326709439216511656877795777290139085128369800940279914,166172729059495779901203433767468193901,652577296544666476773467933829741529648101934502566105,5174322840856977451371709639765039052998990044,1248234944433847843519226348236185547711002528199629062,696962762476675873783705716455694924306745,85080409585220295445897991634620668221,691534197045701838723091813104162238028101,2337467770493036663659427944774,1897351102822829369303867863920083766092770559221540860460577196657863307274672473,2179001756641630293380972435884,649581946128545603219541423753097581240740182791215605,550786626047128412298786632741748334041236814149376510,4512044054097858166783407880259956551413294826569565657599]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 89193575753663453082230743091555040750060500740501358084082902849863830702776959406306779706189129948730232867336830099915059781223563615621065436526746367734394511790601892651499108854425029598028080473885596669932551597824465865717035964340680802563017388169316099598724789001389978457448668173855529471745630682449592379280607887087681834878621554028175051281304184029194786999191773604767252762739709443551226417802864216168019524646382721094688613520014714613516102377997568555266508788741512308510308935606589887799908788017856161209058066483871841762956752288832893859507317644013908038637898339693335479994479513006750031637025461595874185913932300486032001666455802902469820851791988060000722517372778980071127934417134187029355496383632648526049889774774920589311230600921581868448810600556178401402706817345523171701750155306678190390071279754395518488050890131126597350116981270336541472512253174555060100686009339626072998283510163002070797330494619530254234037540791381252781173016197043012351861342884869116452205484851381073996860465075742448642618419744404707075388944177812739506189366201809609762187438807847582432444736296016330351263058413866379385365753703865052953837350677868656168255070251368337407358341122468666302123320465564077010259845704376756770937772519092504643250369140505677333364514130064436167517439660310409342822420611573122461157246305643991911487240526639439545835551231942356160162182248997316829804171299298645189908326368200413528921222657127798263493183837961092533268079554860479407890469658264934404478000898128333213794113991906974709733346236551428911670084464802713548220554266079006756290978996970797829493758567880584346215564677165628630504879167316891674266791238568745963328387925505937007111165600017330303166269830476581709343512999313281630780720525426510182325989227161574019800406670340612858198866734431822400660991483180491875318171980273503349564083489366572222184929419370501600480285888917366385795178054527063215484322264968214747260200772433608232023305744308433640562509845078232798578089142608199762117770720903833355733859200410787766319244811665063275515514293965898635475340020900814383068296266292783713631176060735783595969975857153149172570089346484577176414280579425174374968702931784141259347277406909423047772369649063327491397725589724954229618798805196489010054128477474170778393689318965955143890792634357928601450485440654456929369840804470956288646131659946192381553329923812747909241643579132114346528468189695725720730016003451594462709785108044966486632336374580457019343931968699462545460671767386585557043902374695426229221861283690987266488446018724046079532227586767606327652975936521842188735580361490606237317313671306625998935581679992137688503302388109434847735076572691953387851308125227497155517741)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1897304055328955822322767616095710336159243124380503019585063684608288754392816156,649581946128605492916119508922667135171648173996431937,6277850114117916709369285306512331933640334888129493654106,22342974953297567458471906817301330832851232635688411826611680448942562675864547547788,2104808913180819057287273661890338582316113220086346410738488907056362626006309521,188763438184444053616819042146467863187,649581946351814392062642935908394635665731395837418182,5394935085359255397060284843444330017403555938780808665808,13418165327559220615773912286546922769200881218810457989339545965010374268390123690715,5321375293550258902175659329035225067271312573706134543120,1393958750784358764919929509255663885409041,5321375302686071415853615752049886028564811511643873925920,24795396738501280455457,3948091678447494271466349241166617164442256100516988345135,170156112542091316681658199807118727990,51427338791590373461472834910142842300385500258139092885363540,46773449817457150932455018066683779756039619631973,1022683577309704560873420619250826249538166209966131240600940877093018891285227517298625141632,115806115230648750301992748648362347466851039372865557040126918703247459507094,295012730663685696769383322,5665048142198714030890828130839144608616471459,196324539218674502044273550730401802354108526387257046354346933681432199650227,19797493857443766677967915474443194,226183371891001883527958608773680688924962445037747343116768484831756341402577,1756530734311686662439007057456900774682130738622604534735621521988480728412904444,166173297343303289941745490354105965567]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 27485368117409881104539389164795745569950614829423856323005993379333132102524114686423023878758081870111951562138159694258665080179827362611486433419360819281044935503814631033051752498476356150305953009381150570403652339514300386179609495471852191444999860367790948277175856335547317967343943081864117720776867918032693741222917419161798944080242422936791739168767656332585042390754564160520165178364903647337789211896759248446332003694644080214440755756466785072322307816932307482167351463413204844257836868982387571981852175235835340436090094583009138857379455296403627697759229252458470781818055475387001987259110136153104595891105308291120241396666645679647894382392206688528421715445824930626080557095344365803786695039469481181602845820919930681739996390938920815254728124576453592641231328374949400046104556740571700760294978695260078770097252559752746225893762750803355341330455588897225944094888927533032829313593443278326580188221201144178306119961447907631911714226915553875177089295613617601011064635103085297119383065697695633954668395326741227562844802687313032706650904082492888104724986989986631661850616668232315469988327353463852347038307334996033959150955798897065705553483816788836463192580709752927151344340922354315106825651714835962190566270650495888829194587119437550217830729718941885663049318143162174457321540745312844288241175772651357509155869296113004923927213043156510547163936502342823944023883614885057604792778268426783568133115598194434215834573966648564241511399932692058803957415148212995538054766160378060739197101543113500534123176336539004605900729594562514244321930024951413487594895327109645429742382313376331729932790937217046290295288075075481088621350970468909362380271073920520542674417332905125120866130972717128111273554132524136308135891876624283149093373243136023703620419037589569531673508468029857832194190137085237438295312724233535277411821051689219330921555333510915402487587934278076331134601965119858262944608519544328349712790336972971894125971997185095614835808376157433748921298709277029644691454241739658235239002263661692506134615522393544268044251228504361052931114432700274876922426722152948834596660445192028930545771891897688896035818848387924866290959663137245945212960371384296267022949957981800445350637442289496725952496531940368353999880747468047377466933083277331979792071513988180447030889102985475381324942522048406076872517877600820943743342424633905114913671043611355835759101350623012389003598126190657701040136576903610770065751933054046873884707505709750661378951185571101018429686975712276858931316940785941590213527957152404771282329718877756236017734855937028035055442587697200128954348277379274092913722935668156274426096966714606829230039024987797775135880016560485723093188363158959600293826286494151792438021224184412692969)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [1862084285050087471287615642721,34536232504480978459820,32468539656637070859439,19481311094466365250736,9679182245364570179549150777805418100009655473,261155132878006552507342009,2535528505666423584736447847634,1862084279737208899713297308928,2535528505666423584736448109825,170161468306633891232992272972762733826,5620446619231996767789650052183416305921220004,2139382853850444941243904974247,33588581498849345023593159978048938,261146277720231247856033195,1495597204609294518602984873388,5397237720085473340803922551689333084080233904,261151591103100416586177975,30108635492477640695224,5397303054299922160988907519613959983576833469,309521022099644417903320511,17525824338742845138919611322621377,17039163253214665286048025959372696978743909827,2139382853850480939254598360516,2060145019929677868381021691348,195416820770774602522453246574767013253869923097664975341596774752776785944063]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1559107693327753827778551458085596432073177939677928666381335671550280658660514522764519613293987708567310247677470882263464051685443733338370901963475071301234602931406901526716761970425653846118474945488708447579319956573903894767331713050886559722368683082268136950931833660658093784048607640530745296415675254685147281236185006970772782042029171548291929598643414562077694538535016580799667952551032708456149999619800591089336481066992776755658055037637925344056147051708498394045836987850406502732586253699960027548580731288950625423908190520878642927902344968046337047893539418765057422363456168882621605043786896534137315606848972787997033727524034211111873841401686606708286890912809052715787742901293874544451414362786028693528003437326176946574549740063986016836004400513404715385101325305981933920721865274646157312985705441087027250383880083027978428890442501275686691953740416076583198166883325678956928073497085086419343311577649937431196382202618090450718686929514908734814096942314276625456367951378008917053315649336428183638504495281123529194927297279371567076919642731721010545274070075470064953661602549387292189159316478747158384103914457526845691314834840900235100537570952089072978490566610229827106552324514098790622341170362984146968063212869670673709378663652785883163823052953856151260342733226402175346934488656736561541517933303576609254906014563215344258090001517695602707716530360216387809883883742377298023710356427852949111545279648041615559790902025923529952119707564430279719585442658509630072987015877513953669191117435601576845399490208861949052586763466030536506844817064004788517615009602031539658355032891005732803914502190682368590258359881684545437188128954166678866261367593136316583895135998083709730693956274939595485029326821062752306076533085363288724849607736603066195071751515779257442969441487956972706114291845921510817754527737134664382177136272347586016608101339801666951940885889694847079207528772675998249383499742199945576969258667281783790618384094699752411534938204966256309241142611275834045379484732518827226257410657449436417970439368872781414412364356001359048759721943993174189850052404172460797467372554467600010199395385562646509033476731011975020632619257382844411300450363216508308525083389424866234062807660521359513150116696095176097606510239701408739857955432378400275084919819018965875400556856079853321756285757954559089775070454906917366889086963666190380163543960414797064033454228583678633770217932340189547839938096477926491830428653075255735761124717436024442230865160949444690355619972144668067195273021009887712899564025934705033071148978437493353311415700717831031321801416821132175969363096208063967467630266148023660930235243588705837395955817850881028138709908406036111476983012330303665782644531774697566515243400581397162519056100507573752)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [31878207729510750805576,658829202279736122649047476029206414155361,309521022099644417903713892,170160981271278016495393566037111692906,658573103800117128309806181650879747325527863389773423,303476393019532904718556784,766339125258518418349693129643087976816876020432395980,146230008974524626888741065815195410138,17525953113521151155734453689278198,457382041062540552278729708429599632973605,80387585964618458355087168725642247246185924583226,11419163081788395774153060869075326272239624101,649555636556701576066253582572365443243696855078592505,170160981231552708159682469422169513983]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1050318047407619492886792232600814876302574696210516963431633717368808136347701553063372244003330914116458242640124933307532189498490834151153292858240644473113037969672545884573066471189990741807457388902185016959978928503397750281680725772339431281611690781572890861659076670382603485338296010006661840551028105728180983918209463283204967158331450454425905510736399838767485985627236535519357720874625078914988379017725984705474119847220409373118966358022471802113227957466373934406017369900316348045726218382177929149204610354728585131338614276297199094074365657102216001511930548949009640193190892211320044545851924938956896642050503709236409800507046468538590852232265488488295487263429071797164734824181756421494138060914377703585320869845921892408535617427740501700246601157674393933192010743799759133511680765209644896036151595884661705867541783652673717695698860013481330162545912662897404223609092347526641039834297842675397866004407628701108246398724588057851660092473474522608883722470099485928601773270489065319854901351107519101329466040614119594003685137817649149794333196397469850136396585046759128086228252401327240887897006177317671079591280508800289194109338468400733452810788940869866901287016173561509168186785718552468149454340502397951483552959652734093607528302066912882772688939610495590760709720308429191278232282218997307683012849168281019875740170951153727074925097955868682461937265883565120446425343652389134088366638153054933047895063178745152988105012767034839450632208930239243158399870960630956761808435245394895109588436652653881998573406901656814322029110921988154241989621001131277260824562869043017942986324694473355589750472944968975118107086961997268935604144836054406099626170434339834566303761881924454270640221470597246855853278894456020129791614128724895552568189885933816656827539782303206205149588090297659065851328456351931453274511609855416994867214811385140167612014554929871544543832962051533769718443784955603789851895193684845011266489569636734748066056798888101050886943343759217495913958104699332213209408873571245544531462250931341061342110289901931992486320433161145517872844991301968657087451104619563535723984752730819020070939932593055152640766191653846233530968566198282936061226726945482122333719770384598447412883583946594827030608988112446646346340892574864223993661419214371273639019364441589278679243165574488119824347109653280606975589607865977260875222199622115744103787720380829359946528748629010964419976797289131449730723259425590370353371817306160461239572428225426708454801103250265388874702312169413939071886065878805313445499295605203283553995204511293173451198704244046014379936756400002206344967384107257206579642053617834046142867944968417066715961192219537376134218960843486054638969703039831245239666989198731468122068670607960951031466045464009593942724)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [40924900651024769844783955925808780285938059370554,1328619892881912108783016750123855933530174,9812676374384661748285090778423487609866215497,11171183629160588895798074426452301772770497872753380345479487703825994513836660678766,649538098224832281422222950664668154687235515801067796,302264220284781501362626837,34536322565478410051865,20771623931068611458121400266481947,649549790550152252454580767833034578111618231348421102,222552057951199467367903049250923798998335882851080351722940581457321005834751]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 16789195046024688454657838572347274262393139023691256720400011201482553207776698986521795922435627308500192550530224829128456998699110520681482114768628935641110964020959755360889697665080036350062907208227229399685000263302179825180598688769356187861651914865087443081353155185038099437263984185467670610496200141472953227420233110241836735013912308387281168397137500678005181999296092642391711487225286453223846371213257237895548145222796180039499956744746675413663331233925579367053489916114009812204066100769562073994153625274141931654619367400489570416620020368235367948828826163006551904232200154319655425728602136101607817021158308545422148812554866852364692767556613571927941144072196853175713597323520105391543695706006821432934167566062622801697922091557675720700362946991000118177627795713028972014593234985658546282116459538226297025043850643947787472254511689765337910102582674601816032728972794672259508809188933531597232541766953771880733298676505172711239812468138788898037255102688464926840430155643598119139224954729836340345178633489625508728067123635468793567294615504133586032446926924881564819661255848636045076345356081962926887067834154476438597440708560407761036565604341325652105916562435606422709448617878872226795867300587035334245746148011984290488993442192034019226582959757510933241543023569648544283110926010640012126155411595470137226219341210467180228857165065621514090684269516927301547373761713824012348755925673327744000408012836015799073106646982630639464920332060918155077929768372404557540646198235458409895131990807013789214570138515301292373249774271610611831334369687708222207885854549144476715164434926776871536460199941371836995728593901682124767381026093281589406347400248751030494699894576797788090754821048072644664517809841684293474687324561847442372702806404285433430681567935226995873774743452575330718505550730276164646073550676124458348912436450396814332674530325292855302022948415108385618824995752442256416246441702311554497546623504561416751427949815023384945923600062600286215513216598232949574071137794963482686580841524348391113364978875131077562045806039594938567916575156368235553955261612604651291712461829264705723050789073217150298681167759443062301527999370436037657861446831634716595425757462590498077771415041669175711840905941528510363365286312159842160017756810333024618584605097279572485062140460499674522503639909394662023417090400923169805393983351192306445065196111885490791885309337331725179969248082837478418625706315600490046573162894149091889049491884598632198716698044536933755271171544121937627450980073980301338682060838376799121096482640357883004497901268748010125339785639315787932911659636358005033753910172528019656388756392459832053722577876768073749709309139592)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [9634270412796416763152805032242300717818372670,93547256490385645141558626007173070038988283765312,170161143213603510025399855116448654106,28883300220580402643788181124834152,348487031187516489353101704407455226848115,9678871903193478009435876468787597440830333837,28558890605644399850649522949907344,938546285777724574690595740934363464990672917040052294902602671108515222616834803313238515799306316997631]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 102851003080814718172311013965366430973320510985273452951903276288097877158407757341435119722244575518328176237753572739933829668948868931806669887394930697225407399337398821179749832762666788544325634382421668468303559261876250219393255845476015791648751414710631719627817254707315108183693101876209903631889471239765369303669152690258953794159545215532742205228392488582844474827725539809555116462215589808566276842418552895123899980416816982043709849070143259071291645295070415768451677445099308565352272399534913841492246529558423935447560331203604323922135238408179591241149125526583444717398483516744630677826839467396502001739995878090194847738128107459247716713653414331601104911555921033636455155250197651957340239488942740762768103032011536099211039545612560609463944019459497368366117543696041102600101478719499373285180305145172511666115439357990794275520226437487376137251150671457839371153419878606392785154022047862280111996621503532039798291367280179052859275623460868716759368460378450831278224173021374378562275416812626758029642153583075070107259929594696560003176519558359767112781741298089683180066460931994697296353113065188609496331643459306913254904271577054164797010591054097463772331916980933367296571956510643985185315949307362586156847218974419733526502095265883731051025120525327817943233021626393844025620752180314306879546892479408203921831374134897447805901126447663703369605114929045092655866790048065329701747311254005513950114817939616986165005053766751525903701159108638312343628429379630696092172335808885018712617263362283142474764133230065084893905480713413931546299874548264105553822160373063552882300639292215697142398364494846966074886002305128986594874428422026205089996053910715227569360786367984092043408764109612096138934613426803862133412816761114645823008807961885788252882554101946677188598812956897309899772760852950808342807512614583442897842193680147475690142173314378481897700302578170904246680538393737557062939783472895032210362596337452393941956384701492540013242379289993354838942779955733046404768360106938950985941408244578633017160783982806233515171988586982035221463075195839492967830998598844779984736177257625462554786524843364022710964271361460228349432492774881294894816022589610917647781135975512549160611168995867490983369775970797205833938905737421226280705424603373937499555076574024969246733265238160911059514740161145355493807058723032414421186047836024909996793915986773828684934034899878555640574977596366733603528798161786587485464006402855832207734164317119366570086077213197065203337419736595407505685017098235560416442960551103221267320239292320124837432259322903240297237836133816188472665893497258791942218607506307639723103178603149740148574251670197784389320604459844336004)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [42539920799257383954236041303156778256,85080896432359708217188662077546980632,26946116418577063465988091101026412319313560428614469948216705900844606775,28041825482103433356602,2535603468218554270909086000443,265995560090341356329395519,37887460475502766606106397324578317632,236630168396481928782963299904695985480,11419342834629717435670828586998769538481218893,332153477575311443106859795308324390626638,332153477575370866648810760094021553677648,310374076377597766041690700341310986052945,615268406853552054169081301308455933633874,963791988078602979610135616935869622183251,963795975762590334357754328357050463216980,1029056417489717170894985403597328063063381,348487031187566009372524812890905069675862,348487031187516471218919244268439743948119,1029056417489717176942123294893295454578011,963754105080723109507757858434651632362844,1029096294897518003987963205903912811029856,963722203040896985910017370875240879678817,1029056417570866626024136001517370369828194,4305953665045816675,5754272869159277444592981740528710402059724132,2972677039846909285,31879288692395890238823,37783165745836175877480,21990050276291109512557,28927161102461859161454,89162126515010453505759612471599555838333161760111,27156814112127991047536,34241048387993196062065,69058584162192666200771129260718098419453452805490,2178940106148169271462215837043,36012007788691680159092,90256245953608515889823854235860101800741872788853,65043692176798119006552222910156967296180852811126,34682941583427567248759,37783183533699854132600,9812785269394536722827992556028391020099200377,37783165730425295496570,182568018140783022290429307,17710892081741086614908,411052636774753270959334781,411049685295701477432812927,309521317301383885305701760,261150114426746624975332737,253896560373899528607065474,54081805508617895405837261028006574888046632822147,550804896691162542915139107244143454458149030838068612,93543955337539461177792849590577884787335493772677,67236925528019112980568212098398468440033801201030,1137444711203065072029524416092716142960001141834966407,1137445442489232304631510069443576340984299577881585032,222464193916022786269406601,222465965307826231103481226,1257898213499540007081870255499,19960030464274294592935707227743628,2535598632217677814875058529677,2535598628087192530390775522702,3723878398533908750318340203919,3723985993964836065257055872400,3367459261470054914375728948626,3486192700884326153643471725971,3724005336777985952314422912404,3367459261469784698387616654741,152006028284446754323858875445071254498460469224854,28558890586300848794992708804339095,27748544975167638985794910595802520,30911660032861337989466492813600153,233957190387813648154716796426132612506,28884458940920835214720812751185307,70709614357926635056086968529325378987865939914791257829991836,25111177983854296310994173103459456841030337392376494512334237,51426529454346707003779697654163530742445806358745150979761566,2139398573427604529220867089823,126291588978356365786490441421923313056,68697178655777028787448356584016933888964033144225,680607938701212447139396900498136876901796,950839510566371208098740364709,67236212165513605479895777642904153621244437259691,89159985659802954417279032329684688737552046417359,1137444711203086850101656413078406982659349698178115025,4090301396164705704361229641170,111947933139,7538457708288140203383982925707564244529243605,32765308862096431932887,56274414406305558602808231851104808402605268198873,143573662046493661581461210745731737053,285339111073832814094214623,261155133040171328833480161,112539417511537351609763825872385811628115341010403,222464193483615634893596133,3763566225299019050816625337833,2535582907033158461037272196587,2476158156303965974915583075821,10385792185696870026214208710010351,625328694446961451449167253189513197172343625373203560549977351664,166213638692368060142205964626453802249343576640335140330527712754,2047366044968989874670030739734571218855412,10304424831359697510227923646309877,295005056259649692946294263,1053679842546887887496870159776635170196754702405658110,28558900509164714133658722028545535]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1370293631459705108648432486356548380100440998435503861207687091250728518471795710995362276597803597976601905729356523406261345983293513727665209255045848774559464544924226887618889154061003212219893629595935979735016568492027472856415245653174792080969372391780328731648156349740918732144173333092333950988428922484992569355981499691416602772567369771904773290264955370131200791173124584315786757114072417722947877511825092703886941738458905530251476489806128462452664025608966860217178384256418256921871092174220235003348806272073473651999022519494437215222531902353326735224104297337955191565368414183369263551245722042296407198956281010958755604474349474821784452285133482120680351384990376851611894942967263460544310287646903969921489619031239666500406076756001529624238935370029293032461891149482807055493752638234054766025912245131170454182591624151084647824679229002726134504849787104876869750742142559255577510874510996236826592858666700974976344498904896439293418750138678257431479374039295815326976686397745631149997360701551562830951928844793018943146147708015438447723791702119113149179566049752417025077904268400226609185919138038261062771405550617758701261127382468613019606996129405777678386881211506178661127477666369677350988062834049734905119482668652401924696291406490318678365488503707828066680566352993640070399197162625497197954263462401529791441318750718013146897460261059782738272566700786669201346073181834533325666932732350804791884706801649051773138717850820736448397740571340387477012209484946113520809509899792355613782740598851177199812930277064155008793849274865938211838486797655758130722480309775963169288134290788816892080520265744612493379983215079263358560632155277028300369009316361046431375377175217294986245238619998417932801414483063217753783410491542013650797416049718503624041941852900347942562885464361847746706709302919933078824561924452111609866324650468413607652898636116043992039255732442151625074867770594351545654970462844658219832225625656174928580289546414406141488327125436882800172438397402527558155045869196737368496564604317017539271838569361389846302869551630007293936446029353253222222088754276918282145107773527264117507578382020479255480958923278775210681106168905727292038325327577081472490948071091974973340874257675115150661807421648744241443103630000595059949714288701098567148394587573442971046190181402579528191658620255777456678116740903703516564519145422469080202599277710461648957642220927977326343354745940594777203433335296691147140576437081892090721947991528066158688203909317755718982303969450799460177548990016733253540648491144110570935263429757980631852437296846266939412612393289028562423390752229239268753850225359927513267234341335740044760312308853918872152035363508293389679387241786187600794004022892481568663984305901592484997921255238859179873329215975422383246658234792046287527449548195270275574015307019943611176249194928528608535794138969780967047896698883639513025607175913852170251238819183953762488042409125627725484648366043668890618809421350923410275389148121408093585157315597731618479064091980895387893787566952164224089672126188920323921341676646027800225477423018089729872021587140677181)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1339513579948089040129841248959328083928581,2416681417779997295628741404173,295005647204031172940555794,2535523668783436281407173781011,2535528504485832034396907988500,730383987107008737147910411443076699109895351413433879,84416120086069619604328332739973506590,1393958750784299342588527533447894261753375,33945450215193973843489,295010370146974807775405607,766326699416477506827677957181099462403565471907636778,11017531887496120538167816076161953476708066860,35274372417458049738286,84416120086069619604310258960319702575,43848795993607471878364332356749179770368539420209,38873115950865116825391667887459978797712738876386268166656138762457900596,55832200757106540469574751068266620470,625328694422405594700205675829222784166196483077828802893016393282,525619979150916,20771663611648759716404789316118085,526853807590844095080270852688108440504369396343563848,5394755498961063450371501811059455505831092704512116450900,261155132878085723250517589,3763491271455138766296455210582,15542959428431111948876441541756640845539065452354285027506167952651283531017195021924,10571250204810975675878742802990241647868667498,1043055927822996730052301879046196656943384639415446587953386468925201694068948574899687057043,51424959999310384419353055651678587543125410607074683778164391,23123214749892438353622262155470508,309521022099574049157310126,309513936550057976763147955,2535569610030743232707168855732,421274478989256193053095345355658649225408797098531109970152449740,386152484839236937650375091461897028222465702117959397,20771465466279922465205423906449272,170161143659300617172629675346991474592,45676208258155865261024797099359029085084970051531,377183249290937186441359077643517199330837244101715934,5136226940295087029424833643197340617899426296210780387192716994471910,38483035803362612311290343962994304549383848461480777504835058243852342562407711137254811374497790410701710485503]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 4573156045624121192042330632766498655901291454051574208004286975225704944702253215725927054721672777356031735714856968610518354199620628331774500192568044007029148759802842683867504295456137700547032184106145106167010458252392330246114725184299180006557298965814871080433158475085998499334271416832727382438097215214752812558783983866951396143376222801633246786934671726256432135430742081782462896384841378374747316984934721403877775220443321402533210398141106692303838226038145622412434761826276808323749009288494894985116501836053384994139146063769676323789277783832352357918346652661814755608943188523560453721244985349539788732518355237899197518639315122423204385467584789919203161845205508642878523257947175162537469307822804312774135475660093967922829938659312727870461437819278136642609486893561993256446640696947074078948990099456905596027639081526330318913955722832553689552418883506101597813143896018925755742228272040428687827725223444620904126145421489424461623707710938911284226385855212146602940259771100866781000178616133838393176018378204566944688652327249466957696142042547402766705639801527235015821898663349806051544854077107448289887197286078797361678564450846869818948525593027148910391772435494919676061902923606484988254262645995169649037214592786381200126248039477996632449413314998875364553926150394370651648978415230633211569995867878048291750028361657241495338862014605260578605049048365571176218819697726520761793847277772144315257288576443576531091827979827239631606821507167554141438676563399724798717714998237007897151156335877707038635963868339242977305612731689616658794471034188528501865133189772779454996563353500491865372228995793184952058797876379445654423857272112035904994825487220909813866891516600534584940850229300821422965447079656975738909814721537280575587877991362847297581617528345147359941218519708509818764242524710329983128430709478511117243787459273551355155895951694764500591926481900230715382387491222893379491603514051726204870570801021119162538376146302674484180847289812956955749584434882697339914471361170163709376060156498017132475817957077879581007160289677656464245315964608473509910550764619460682206201544000106684751175084032421424803650461198239441903374590506041243714511786270302711044694085270488969763565572643236874240691120265916328930590536656905964699911544199279915044369850471201257730650790116767887497471026364476067636041401732943365561976748555034678767483925997093475407144434200356287431190459234429270404233624091115580613439918218376742295189792638876436485506404682156569850186081968025100635370641279635259506465689197680073775768219936444959604856072820592894171394399668657623660356554428050441927655505781453808831998949208616379867146602763802935913011885799131589775907031373485941478688812905997271573533937811952988647864852162178624972328023109116262231292414280495583110622540664521712758726197655568434784517172553873871981609731047272481513859834)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [426769706041897716916348969,37887460475484632571238225297281313069,227305209928726561501768145,522716255511360737261484005753255473900000,6277475915251355865860806155188250922612158721679532681712,2139382853850444941245515852273,696981371668616877114069475052572370987513,93541680634306621700557335870244124074318936336893,2139398573427874745198509320703]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 44869938510090420702668062323574144299061115467217623598315075179661581855634560007357934449788961965359486250474743865573531099007103163328569662621394855805185601429712794259371390988865999824322306511210768071802102374097362360582242500076115168074111092281067158627565159356387322353526928079168989220583496666154149035068844230814320473017701418872184102835717993410515431324807109929027541884785315572902469321396343854395214281601180191674957595251348888476784673097275636645380568059583119401470302083311785854792001933486617449705783690710169143889415800350206206041613629185820171968118356337643901951399627555644427896821091227818310474997466803458049645181800588752515340375070058511047015063877014698765745853428987931950975773262033479050420743880619804157441359478626554675109219650204745290571252737789159786740384078827141156873854787550725121672304284539176600791677632026138396379317745914785316470268399474047537931871047631989012879139332965534505068461166816488814501558485105851395599184609592674286083575434637105191709496877708971565520184083643213715213353431326989569023362908144955142339817907738186386863079694992213820754525687220849049978306409904464379288909136336234869857130856210978925587179226189820697010513667359280771821875997112486088784728969505569022644027444118680912712430881318811145332855123899739633022134316677796480435959183171206189537103686132912009148778832056155018234943447385948508466016004153697229536454362971101003183694452517321046531222542415561477350253024127733247300816713396780608861399643944756223683781001609696831925029984045154215365356326010860739231843550159834384652939608095811940580374430151456034856370675763053858406315701035617118412285034641147783785775682553342244763225653953784814630150444743159830307493785343722550870458116534796503399675041361923779776349901645601466068507911306967302132714373208571396630071988155930448679394031758080753753693546449110917721881448548769953856800190333960628648966006006052955679600732770900710187052626217512097450552938293974743718863199291092898594984140309316115684372848327304916940130734098043372011476132641735450966934158255822738050618857076013419255205619234755598663103520677351250732291045602754686452526828130427213159085610136390252474795983855862695109218992912494634751966050611704530156189884464161009698341194876968699664091656819248959204951909338108754970782818986295913725385998061959608154276138820971404769434340295583932441729862684013845273990689894971168388403523003454948705107514862341986031008899034959477326289527622474449731549699776172602038252486022439948944206553254678922470386909667138110906693954484075561928241122886194782002804979818679745477702357332416318996739095248851260168026510861603749942256490131030494340297263037011206868768)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2198811229291168968606778944009,295005056475738919154772695,42539920799257381740608738059501104074,261158969836807070031834060,162180744805114668380779995450946644944,80422918679127484118367239277490924497,2416724952244666249195367853014,253896265442083553451731927,27156273680172707113945,2139382852078620761446905834458,1822429098544362923278727670747,696962762476675882247957647502127163010013,85080734133484514815473901388221541344,8207006386536844677048270607184345612905802725,19797771156013747356886596829604844,178940502578043981342206957,2198811232538048215144958815214,89155926728150916358423557814882124455337728863217,17039175239502735727575826860633074,89155926728141611762453063403771797805915766451189,1584713174797522773263885560831]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1489628968194312492528742651296968792488546278330467942566477922414629704919640865190451791925288501701981101644244596596931190164605800494046823701025428846503759302634268414123383508564087921098594804224729216907284516963515041780824199961443530651400042778037083515043843877180398380210264074066759926030841356355118320889332955035805119719664095706159227718925609157206411307575888497349603828963451278144315032099171628926699724362789192847680468912927406353401281543793946033760966454324146803966474355186745363012796245981432020283563812525173723309839889218847178819479144153969615508155740327475560062013367743847317727207898412771045770137155744405520166793726972230049175353368073463131932719308965079162070058314695887069414565763996098568920216979643330625205786652100513603990043533480880048038911923201238935027407480888443769378170407274359131519713198529016164543925362033512902979266926267705916415807921354458302164750770102247101643261830065100920295631716287940320045631765730357475240591565794995318146081825326515030435612538433551199978774373393726595673236482588643879888043420932833520729898271298116244497135247304069686767612049200552091307584209556568543378608569491918363382057417430528148954277227880719936218053536396155939135749932917159796094127842670139374208059240619267904094588602278028655437036282212379528729280573665027131345321986322343640724032037283257370957710195078298391196381639461955384192290082823115985585195009218863648698746851204818139930500196075140125518698923481030584041769023615296094417734025757349093007924123162103284292870971723409043500223666136090138085973174781582990976767084960692117929711422326002546376281744662581428279397312581275044008192329339938317470175701946772468305852708849961202544904243904433358227672958181472560583989419521222893941229607588581367208455552847680542290827564117679597439817428206946451975580056528143999098542534729727248065528499911189418457071301691933400620880513183763954143897252621094260291001012168707031935697867124950233613900973225307116625581249961795010096615742721838018969294173155186598507408549408317657574836974708862049528385044275907163670013105015961179989762663465824235973718095495746401667565993792683436271015474751528325613271831177712307310433181166874246050257352696585477919802429029940799766309494782718875605384770520339381535117384920677645585976195803737146488209358342619054204625710877295792041763253878170707999347066055964213600799154082887357193768790008727874749324712400321031585563689685365434537166999916345411117446267765465054809810246096400259997965421350818097243622901371491396759704606646770187741552075011193368526549880466890634628596695988793056459653635963763128587947999190916280637570916751800176827551054556414141719827537794953065387600663570341572073988790693674252463995645546095751971733769348078234858442902496441030877)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2139382849865011472601759640637,63807568731816035707069651023986617420,1393962748367885430362649093452349230247032,170158709265010602108694607722730974332,40546078805580007931253027469080587432,261155133310233358740516161,3114405117077105934807872025325532515817774861113056488775,51627396715862103116143838027985709509992726136896206397435228,51628868085198229837285868395047493552209014317812485105839521,1328520186502094545275293469932875822591485,27610301763400464829389409193122823052704816140562573537381279147736886783]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1274148754006292743424092909230479081208445898595545918942128250616542885457311085049094037391384771356857269426168001920168605491092709893149783215316552534611768146832632858990266793468664160308342625289685104315755932200978879720055296620881712009356151028799533117458321282877134452859203451368972909403968049100981444623624844859880158271422484416421253884925329751472128907237671794191765928298735871246527366252093247599716625745288718308594115804574585806852704589227496379367656233653874205297666378474665537060668707621940509624134772731073723694207376182039631505386833090359747103809330793341834574677403485298049839539607332428414434152820801791399534303185374010483979946444598647734874669103246270939611057020480680819278376559884990260806607214806578492405900474389207238695489586549232212649681626524344399723939959236010272664080541612478902797563988102848524163160900540608794949246858401887608634846985628532922759610706131169846157805333317452702299590307105224220389790110767380265351673795083836220726248577207183785653401961885657154831995894175437567419922765834288619053269217894000162071817174592477432678856144410873300359183964077269873978345144034090649206566244599507843757818563090263271188205181920824557491466976237926493915353196270600731415123981594102847505994475752669558479364531331727178431196919118025836473146990128081479861810533313662679758369874065316290675573935203848354461032031835467701454793175210182898270187367880566116462545411009360911894926986378692878628757660252066576499548796456033914652313389187176185952599542459509686807307505561303578460642516022616402279388625994995358491144651059906686843524460271709781798182314720229518213380064676259896963994092278743162764059777485153834840660305261420657895388860200836496925787646570416570784517595929805754245466509791951383903183362918056804049263264184653878688585965982309021875813200789790067360709385433637089214533176282833881632332351766480254119438519062150657980217577077729756252842780099020187789764265542444584420324139426922272744311732686393975913865512139080644478639423478279572301288419728920497644282549358488192450413360110282421464496846408277979596721147720916515681496769684941836407501996883040319629718531164498113499558565919003816406804176591391853842145650508226628258414596419209089541704236776335912160334193602971164902763981303312612528071356831353079970555978058410417391565699087186027347355720791380365448875232399840763893813262305956039515481730061737579420629029861802559556324076305720878803162531345450482785566097982836199880892863486515963636003122738055497211196124125064862578565511164007479120022438233680674389429827866484296260031389468832599398645855984172399430828391658926196861841953298378675219326761412868485383694820945732)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [57826042750783914279002519252725067290,2535598631334360073257547165351,55832200757106540469628794263795068640,162180744597126237475716571027415822053,2416724943979443842336330510065,170161468306621801532326334147916164850,27155769131878906228468,37887460475484632423664272707604901816,1822441187802325005536764653515,45677278873594484465250541196270168628087205588982,302804980937319701894945434706466234462681729632468904904908533759]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 277849121326771768980972879964799220352176188965153918470007721891582253767436050054893998108518655596762308944081228880968913510207971480086292726272029842628840504853924527616532719623095905849723766590372691769187255673167247276960357731130470885506466917936411829568238314437235764122828356755449860881026356249801880009783207283322446115093449865101696050892555540941051954335977957156347795442281431714275324090969459224215522630378960117435996833372979798715542964211247843290333655054655620642176443601721522526725653626878774633853620465986475448452706683228798069660333209906845828190389777313493113723782851421082384664733073065740708754779802593485702953583325435078516986376683363962066438604936564998017579732326438911155182138236875286276930724768453142026898417469645711216619185897614587665713361172916893110160043316013003308183501821002166477131562024633204657560709660402178809278328390981279290355150355072264397704038596559021555229161050054923700144668569707380234604365076603703333196911593618404917602235450929234841973060164313058770350431148056890693182285395519633379229408370119925718153504222789069919323299170360935139501979013102780859507229906495872572963805076408547063385372235696121731545284455275664007727977553082490500129511908174142388905554673680891456331508814906442867865227571125716644288522927053946958985849171479297047803730051738490607507572031050347064057112629734099909701834541761684585205538106182361202020645324781788373820302569241676943072398187186469299342305916020301993821633264495332223149116631046197719568262847012025191561795503379990019990770504481137365280941318180947619763765333296899338390544277906344479428768971237101044913186362979663652021345334872842781621441128540322437425183134794998527534428647913207613257666126691256500028560421538318403860770252319303104803999014775115553560139295103081147478088328786590943253270841476197752640985905722491979064405284587320615917591459936417387390400308350514667655730021076402514668630339489978608075999948321687190870835370246521988443592634756249375869096543684409290892766503256931748489906593225789573216912028912079783187622084727004323108177895376050495721985516702120055477359109878407297336544483440236918071221506578061241166613410021208187651483421075464746408125414505003988537743343029622152227976468153729968193618524196444663342386099714080154315218774940959064969606255380272869320480316569012587714846004560067575777937770857269505041156314102031754215824989623455661424355374782965066234982571218728384246045256186195397752769356552588270150827568913026161995395360486714102199609505594826719235802292653592979001846329326577275279182397031704518576383696724743429893569062051180083196190731317006204645752879484017232618385388888555821996276831204859528161963966690268295739906016)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [658845817629683434095245128299817753309251,83081374670697315864156838999542133008,56273165531907333663561655032317465483169352577384,56273478079900221077856592288040893132544502067614,1922069673816751654424236044040560577016228,965656516437215368207375457732420212285019950063924310034616248326183150564718404097001320892,1725622550408832215561957920815734542371078288323660179241574319976908,38483109204278123848946207576713385279034069590955668573199770907054904416119315321089192045080129065309249401323,199035323923444451098185817913067863684078540014673163272050137116225225028095]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 681056309080220323467813637273825681393001935622257451539831676075947190803686183892866643166597808981702598881995453105284907259966101760848494638807805850042949407787356518989711685448368334562525185532476307660462880300943373564752735466471740584490411366519891575941139409529989693052333609810462566481541257338157949335572460982511130110401524472298960934908768019941405053887980743228997868820833746881659285239305743470731331404841047949732408312794895298848131290296254753988275695466516907571497533214252684565525999893802042336066654530375999958586539324483895242587557411634810476612370373401449005508063766056331228630172005323125121786753016103769931471667362869850514628954866950719119577872858827495319948461085670977605684301546703025537658740079559542286896582938417762444073316013026322676661937539848202031069835902880362151974555861228176217654583434899581066936772044604963898522321584455387123279407358021687141929339180928618581324271989979377949245652296265618980627492426352942189617426274829623016930985240899077719044840586353219953469985802046613836322248334670138069562914438795949801942307911585769667292840255761957517654713387600859829481256849138997563540970507606429393949430145123111538073224332031691744716215325227187218424054039804259354416397702545714131273643148754274886132918093978130978522029086471239673466622217208961428032897090836538929546220766999533580959481067363268958705454508519324866943200807988602058218217382140984398517448172471038653666311264754023923363238568896537281950269019270634207294331593049236722502326415944594372116816852880508246049877312165527114918175745473085915899453897313329673666312780738763750533736302431428093807092594603626179437575361840352279652642060898257185912068922535776431742219056197726854522566171928849463227064405391749930755403488303841141196126914833459826580871671266029349476302116575609263137710661061604147849795976743764827295999123899625281915083393035584273878470833409293093804908569320552117222043300150859624114276145852910186398509632225808493809580163998406291638110670363933015231699375027511297302018451100088950977781401706700766189981576958348082934524269679944501740748179069774502296286672571920919164574490231930409275260291424773241952787565078688303072843818118425503024413170440022371739943723269267814937001320507081086666918420405330042153392506073051397569897924248034646973569048376393984661457445551981743584394388567317399479217580985083453016823952255824779321822920703677237271701590906757167185031237657516896978850099220997533179814360293179140615399126374836923474372436928334064231383653497091251724042628946610426132628039595010924325141076286211385204893888154335651806689981995419366450181710313218548570401909612913673366309091513028273627521404)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [79758304681235026181897321348841272274,691511595626097741671856186806207221265405,310374076702116301565935021037443413636095]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 41672961910040572777988015455255624295839540126467146864904628345893311704838689605018695390686115207003982635609747453810001893999359152674812387922706238973463680588695760764456715643300157858694349674675391044946638540504694698059019745602327157719389372353645688346422308606140243291261520127832056334904523254479331276785094605165548844026722140898860078188460993273702272575707937486906159737992769010593151274173260807231095707319314771414108906911523270434489559611851161290182290804808553579982603089176041314175449666720133867502614552094926746271112174164817690802224002506839646045786453390979916070835931469014045105798764881741508633366765042331182066906303849647088462851855094395085588665315781992737750914566010779852555954054960582008735222796631600539982541801893605108034980044629714360669643166310011393409393798885432162087143880013415454406870122975046719111447283296188447545272309658555990369252216448347536048962463912860604761297961538234770246941681289173605480563561107937197552396035191235521133866639538915684966600989663050135363307371115513211108967344812790667312847263750561480787109437880424897552408334039324188041616251975193880688775743669727096663892426757894958763196674863853063258679264449037465116548912504347112892952615169132837071184429670172827944118470240533276955535886875952329892956192000061007867778920729614067412565104157579956980446052058770862176471170533044088710289362733224132899505883361030752907295029886730662928131420303462133722742456919747059740413394854084044439173933153974837304200479483255130421641161601796899269222504404425110718381781847707068444932964625733985858146611088600240122273698413283906201225701368565299531820078201141842066371090218427412967301872710409364704979434676103623598962088413529874818340648158813927934463306302898809594362115277890702265676231566299281987035089031278237316285721713179207673411292884942358613207191588128458444253654915205283922876108088470943429404111173249864207015537006372040433288091255944747004417145926328411411338966313832959640893416215261550873376191760335934567055732201145835323846904711501813770575774003233955672814286097755328314491206377887553366997806829701075486088426155610070472591193830070524571185531878432721641236912344138075637956250887446522561371846601319618293983458172602577216984723591300952661436104862111182884248568748448981499773279603545221326601697389767145121459022953670125387061747108346281011011314667133062193035520525739848713062052389522494894569660408199462259730891682034736090763901678309207158536981548748753276862549656153038648393461462302280277353558554127359324046359312193815525752334976230453878346869211036815735161459762490784730002814671386813184281057396541700838359009334293542193590943391231856365444572365888)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [564567155770728462012029007210]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 363 s50 29696 (Replay.Compact.unpack 363 29696 651385793306362988740729427001173590076063417676129492806780163910763433297804543637491765165013002103702491067119322963674260261727400849540585515861194722326718871964233694893048890533550419936171602820386547673831536773002179652483202728413777527816418014277516531810273153364337399771677724855712107527479937386860160265975399780670140624475182697951972312330773283937743180218163663177880114412453558401091895978536825789042819337272769458506287143720769988157440980972710828762588473477039623194122117685015177465513660829726511051858377139812126248398524611756401681032951097306503528674699500071650042274524633622036293181769891929579649513751130745478844017970964848232018091564602965164463596108789947681169817654109412793253453278130216356025437387043822510464173823406199856480400760487421356714946018103050548261514977438225510886736550435081900800756816422256933302620433035248375789555851667402210986216137446759317814766113637800267871718211963566378375328138858446226269117606909652418640334161865010732589214642628423173195670293906575093604148581064936459506334263832339593137764692979827202057526060455871615346620789642054325495376737370428137869876621675887334253030709076841049334661330055997902876123258204560350344584185544428593750536815711298501689260467951321821262409677296440721257048187536661712115532421585439415375751640328859274335199608162102889962708399980946668843042730288644552670211379548359786715698732345542642296336948311150340680671861677827839993238730443856903015178714041141349203245133445997263802782558755636225461105947728606004420677951702482798080698993634209968643012370712814897811717352251995375544833687205062790476177677773192740259744012209892356253377106002697500425404708116594916782875690096963253327581090417869213873009364981439630682212735181780543324774021132100891716169189744115806676569982544626165837263907637809912677347251143183414044353140976987255795078870588027547672197419528822402796451583481623177744815752305511240931045798061524683247091109337468958774706761483344300398130275663584)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 180284723661373472 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 30058
  rw [show get s51 30058 = 180284723661373472 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have choices : ∀ i : Nat, (180284723661373472 : Nat).testBit i → i=5 ∨ i=18 ∨ i=22 ∨ i=30 ∨ i=47 ∨ i=55 ∨ i=57 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (180284723661373472 : Nat) < 2^k := lt_of_lt_of_le (show (180284723661373472 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (180284723661373472 : Nat).testBit i.val → i.val=5 ∨ i.val=18 ∨ i.val=22 ∨ i.val=30 ∨ i.val=47 ∨ i.val=55 ∨ i.val=57 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
