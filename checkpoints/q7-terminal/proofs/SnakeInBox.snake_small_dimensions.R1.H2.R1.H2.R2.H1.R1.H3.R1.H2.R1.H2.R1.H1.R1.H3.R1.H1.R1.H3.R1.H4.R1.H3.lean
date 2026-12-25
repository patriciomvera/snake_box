import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,393666775060500,464035519238165,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,278079800105610851337310236,107763146592285,125355332636702,90169885888543,107763145674784,125355331719201,389272487235618,406864673280035,371679226531876,512417789546533,406866820894758,512419937161255,406864672362536,512422084644905,512417788629034,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,384874976874544,525613539889201,420060422705202,525617834987571,525613538971700,138553229807669,406868431835190,420063108370487,406868430917688,543208410681401,420062571368506,402469310664763,420062570451004,28725121085,55572860990,58794086463,63089053760,58794152001,63089119298,63089512515,282920816622902522117689412,239714206650437,169343313154118,239714204815431,459650896138312,486040249208905,521224621297738,459650894303307,486039175204940,521223547293773,450852653797454,521227842523215,486039173369936,521223545458769,244113327231058,208928418009171,244117085327444,459651433074773,490438295785558,525622667874391,459651431239768,490437758652505,525622130741338,455251237245019,525626425970780,490437756817501,525622128906334,204533591281759,208931637792864,490441517404257,486042933760098,552014168559715,486042931925092,490440978436197,226525972762726,512434434576487,525629111111784,543221297156201,512434433658986,525628574109803,508035313406060,525628573192301,543220759236718,239722258862191,244120305373296,235322064867441,525630184984690,521231601340531,521231599505524,525629647851637,525629646016630,516831405510775,31947657336,33021399161,31409672314,31408623739,31947067516,31945494653,33020809342,33020285055,33019236480,26577834113,26576785538,22281818243,3664450022650534889795930886276,66311590021,67385331846,65774129287,65773605000,65772556425,67385397386,66311000203,66310475916,66309427341,67384742030,67384217743,67383169168,60941766801,60940718226,56645750931,302267762492004626020765844,274909317206165,274909316681878,274909315633303,257312835670168,257312834621593,257308539654298,556419732115611,547622564827292,547622564303005,547622563254430,556418657325215,556418656276640,538822176313505,538822175264930,538817880297635,279307900129444,560817778692261,547623101763750,547623101239463,547623100190888,560817241297065,560817240772778,560817239724203,543220759761068,543216463745197,279309511921838,274910926442671,279308972953776,560818852565169,556420268658866,556420268134579,556420267086004,560818315169973,560818314645686,560818313597111,552017925607608,295011697808224143180173505,398064284766407,398065358508237,19797929666750622442888318721102033,25962752079892577304330685226324179,468440545136857,25962752079897299832967334202347738,468433028944096,130083280804198016664320581103066182614669075943664,3763492480381300689685440237809,16950504684325989337030410764894259761806741748,27585315141255268490995351576252661,36011917996005155180793,28883389355891336869634975299932410,345287726633216,36750057930947762262276,113023029509,102285611270,86176993544,696956778759917285346620280948422588240138,113558720779,99063206156,468434102685970,111950074131,102285480212,3496097431895766654288593293589,295011403236843491831714070,3773395998924552176819246731555,696981374102783361978077160749058582122788,5223310567002586120644846980708020099824731018206223569294,236619865813851644096680911161841193362,32470161148251430588820,308312981921943310526550421,5223202810121490303839962093583323863768556966275242791383,350530438470799310399394233836030825760425604669402380065239503359]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1554012836975607700447512150148159143890943571421043255633850296769359630110320043677435287574727047252663865120704833126824318579468749491312341302141130201125564793921703580679317540345893968005918944239631333483995137567289413622452430212124002778474666565846057037387415694241416681328281813013425499259634842639188276464266588378990180876149378584452054536434408920649156835318447255797709237255606314767051988587949660326779181005876265053692056469121201251301312041410516617034102537918569923265391280266709120094029612370631940817439559042929177211263207248603903143975373176101500109180739333036410359187708812224974273551875755396364448226258466981386733780684593984574091462156169354592328283554692664766320768549467930965119702420572498242337973838019321467239669224624886325738977194716183945045152846747825342863597282526701325045692339044105009776032722063992531676950198371366459103378142818850199762114391732649357423239543073168815005551598493547497103401058238654862440612765644643050076457786058562646515196223729617421351171012225249316908558520538421406061379680416649423880796340400182488677606718400458718083976949754052528202625674473569614456120570282828343902737206604909288092095793157123761169769876738576391754494338177870136076462187027287108465086843253750523437543610659598947935694182818841634466702557747904295486698796896433908021878626449426908960162473738508902180739765542846552042556038354679188334589353654392721482674892664111901473598202916300741005738165359431603902397404237519929747678501079662341552518601319024562133726551695931095384708354876789362491922715789219034724622816730248562726640061384247885605646921113680827034812904068930074556006687748906906507676192829212727139510683862093744075388253921547215671757266337971964233604112783577031876961669104610751781404146560961066885612499879283436902803009136227394535430502461062873439533155844203923952374451681051519994499932454835598725470899985172002254634536532532828907680976891326026502560688178287822202250406809805832144231431620855348275890939865456276972638199715917210651487556022420957628740244132038258656549512074003308851221461356603358741791221871421437410129600692982433334634951231930934116679930854307146676024628765933916711341735521823710348527188427046130778600194549459048467179637415910492096273083006468161541674581130088622860850981231042736493104889592221818755154960610528874314758775089990150468424178525200726273853663395999440789647024380990726941549290072144685372192102704581525069035222965857727876209679497713368353809857681636481088007652371306266926283839635082889235099985199534000339694095021327558632333554213917511517203552167720425401884747610023076392033657466178413010144535512078281407168787511390204602044552369881956435746144071717724649112097822590305119255720644934867267975964375466038598636381266977205914422710386278199583315117369915133943951250338663451159557016398509561036152333615411063586798426360731025835126239349529019899470171520748142336497941577581419769109575293672466249598184864709299054766865080034712450176912915052228505633100693545993354113097347867093352891061504417379318402102755651500529009984696667207859371036388961989534504487000770334411536638283818367415414579802975463432916519727292147770263421509220893532566731982954056823261333197165738931980982448067111049375557017964900023415845127179787963522274898726662783279026384250174725998178916539046796067488835066010065767343969893827194685418184734621271300142450865104227828800339161767052489960333711674229908474203960524922372066745660911645925197569829696412889126515568503209066498)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [637611153198628654787598727650109866760231918408864292,295005647095979992025797171,1938453072505124126963317885607733932200540,277153449228916991009379161167478526559,297431763849446150641554109,2416739461273719718727813075656,33207976841616005436162,2828570663971066627,3477198968457204496,20284875877634163164006128634532630,3763492480381300689685441286935,110875087640,2846488295258166041,3763492480381300689674971222810,409051884000027,30831174205481346995383677681537822,1159815909783098826002278114522847874683840,32470107067667943396290,4053716909860590531,3909597323735077828,3050483746679072898637832459205,22068816671940529796077379719566286,25962752021863400039028937999553487,17850630138011716246702509595726807,3909592900726428633,111412286426,3773395996563080669823899800539,696981372966780231897218115868670189933534,159525534553754731898718516881628861409,11151728447728343269381986394721140575955850210,1911606726309908463647973577700,1053682039304742337502213669119075441477649145770316775,1548256766058428642550316641975575743983688082880344187773680767531433420747268316778936439807]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 525704217619227590844790789386064882849288042274916222530784510142133454602903291304132741015938601789703200731836771473506869918959459859251550651363928860405107303748307064534156754101829495186043022119818574381988864361795516158288842181981310667638812485059330602980492301295380135775091148343788734002314340808405577239708721240895203978664428864311907805633817289724411402578295392524452506241904605420969066238285579611696289813777417464834845641353762526935943575949763701413144976128054616215966888470212399613191876388997853264772566217428742812231188288069205958716536210307919591843759416059358652743935826468915210969497625780352938520936797303560453765143129618563732631347201370595270872819030895363536274752527087456931115735976587409969388206328622104744473114779596423627777917231009589928132099986131581246295575356392345099419918084195372242712210286993832638225455136915809947786607727206176248996622841701609310045381094619037145582241782304299027582062730052743988365979148526345305317826198288186546630080089083555687924514858786059447686055182206569183956750914473681567693246578518302598871412813449012310930793464758658780769205378169649957730856857260052172993546125133369917891294943628447020823043538170221319090573486408834641683682561386586436795022751796731526538588608334266881242079009060705762693246993873071865864816162430591128975817830319722135985009463395647508401484122558844088026401770217140862498347657152607069167315863086513691401445928386428318132929687503892336188101928578918931854593528161952498669888810225472572927921671036485930331356015419423207804793833402530020199700502267221163870200871247921365476100425297172535498781302479313361446746974934327009087627087856163821424273594738722725975399124272646536403066072028499381601639360181769475157003933467252547699285318297624384806112819825922217290450195632141514233422712147132275550795160779009312408407288414242597854919397760873655279239376051661910572794441935951972787325010596205844722407624325972711626712940806012401026159840823384110840025677651288503415437874834360735498780952373926664545006982427211058521347198888785825300515922750525026081064686679180552512279213826027923571655581881093585633395275859313204934310316812798657703247543181881077988694013579056175009918639447392460999053732412464885423431505364497058880870844415816159457928277392968191913684479603633124130105734867678087315849552442538043483301089213128296559897788260337253422051589121299450015203495108056820604952356973669181948556084377862065693780611040261718854640573658009751985749458504303811478164971918339476769329932466201998992742817040566616584919849524053010272552545322235014146820701898914058273224340949143996655414279916227532522385432353306580600663396306693324739494866675324749467668515720865452987670618923645532348303664026303701809761950401477603737449909422395133)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [637611154269124327970946396891068905207992552808289463,2738401896146441437,36749247256602929566944,162183665868291610893845926274540934379,10705577402895226992347561985749063910454367564,4110115687248704104596461589842,4179440331810156906986159478099,2228558062140731386156382590293,309521907741522755330184534,309521907741452369405121879,2466237714718169757560147809624,2972668251002508634,2109686798246039380168745981276,2535602259293131206185735329117,2468265072335000927,3855294611787322720,301055737060873274921719138,3098725050708694371,114097165668,2828570663970149733,2179001770663443881926211048807,295012731510465797989471592,2179001770368223919152820295018,4149729770867307780388580496748,1159812583548944501431297947594697519437179,20528215269236653302680787537270143,25962752096817538851023880478266752,295005647204097169408267649,2505882022072919871014732535225,138853539469905245913234529062049234633521312437697,567352831907269,39195907529,24795162540335207421386,29517817253581004346827,29517817271173190391244,29517817271175069603277,324003335781555780356019662,324003336069786156507731407,324003336069812544786798032,30108185121534821668305,30108185147923100734930,3711348761659151828,3711348765417248214,336089347386791491111818711,336094070185633119124133336,26861305980577678693849,31584104822205959607770,31584104822205691008475,340930363327552033328272860,340930363831959589640279517,32173968282603196323294,32174472690159508329951,26566410312165588342240,33650104160455031428577,33649960036470056162786,33650104151658132018659,4143711926126646757,43978947499132458472935,43978947525521274410473,3351060798986622443,4215751927441757677,4215778315720824303,4215778316257695217,129756600833522,402469848454643,411265941476852,398071264024053,411266478347766,402469310535159,411265403557368,27452034198080779261433,391706724319651455163307514,33650680691584670012923,31289353326164871091708,33650536567599693698557,33650680691583862576638,31584537260141781784063]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 312788602034623396068472634381938538180372911470616558986079898588698311321160135353162227412045754585636673902341717340549628061246447543919225685435810852588601881129501589311209494909755604930363478206524825165507430408575142651947944860431910373241331019187115735663883604176598356374917811552659910114173428068611885577273238031472356566192811978196683891153518458540404920724877266591052522926260490111496990435608267660301717051372233996302401078969084120861457749133708090196654139229727123753243599311968511591402435746008603667539629189674048592432309901535968903733074140165553240603576117070445339503784667603850414808824877882846881692226934677888262006869763136394596974868172984853240478311616821766353710962574746965141951641199936043648280116278824528085783774368064311988900433271609918020205734500293600788562039444921722953875070931890669488325617088784415010837108035020807385403242212460713319926812465268835420857402409909697424871211912576559270084103400535929830966596047799300921368552592851937003663900713254587893228373559764546511370469464939270193012950171084735712619522343455981496892091017967875170017935693419808265623144695569927918836988635097940992808900281718179154965482562856136239509918289801267413413750448773974421390301055555029220325358221880650184479140277960290481048298402576446066838538276373715815029938616641474694950370007552829272487901555499350000787211004663164596151343377439850902335690854743127223209510313558425907562269075042042651572193072307069505880657108444300695648770611557933046772654959475646896532024003492576596210563623200326110024221081301216472708163220183059158047284591504019631089802845689054221384652581001770351339627228835117123716511171133364824174658252608221632738109899964625520248649245890857122693744675719372207071617655168456666268074249303711960007455475278475496269424941430808495781116009134280358551538795111628712606508778492613844862653944738261378239703895833506658328410179056508968862186834388714729417750057438783505172948761682265705936235971847240477797288153686144423497083709468124300272796099989210211508974456438309484750073685447980672041786938049693064041538837823536695847684624838014745646964808224655917870589181442052878865075846623218369770554707891898383945182221510185443655722338336398444788302165277821946718655246521694810412918949884269478351612513487697640031197332393697651262298213932958390865162379670909767762474601508631529982464315133673763539356079868531924297129483867739271216654000688348925626606049752406936562416036458202550205136686322846249789459300076687284897074379170010842700831940601921850191722244030292650014262085490595152916148901008837303018967534177837817343669378294858111441154697222103467385450562453029046355201597480750033532947162523916224533360915092992554844808337345740217714772620357779217319067166400035093457928172571469384114635016955308016848477719951424592476902265632101878781672071918856043332101264804374902436560895644234173901171166082572320319171658531733950192377217838727831688543331190719560)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3855534333513405952,4143764709665117698,4143782301851162116,4143782303461774854,4215848693592888840,191337842972169,200133935994378,472847183615499,481643276637708,468448598136333,472846644647438,481642737669647,32174977212080062010896,235322603574801,52243088967314674128403,508035851195924,516831944218133,516832481089046,4215875087778289176,20771713134087215073809799312283163,4486062474086585884,19960307800332929422198879256614433,3763488852275532137509664200243,2069153403604909313644324564816465576990260,295012731618618168333964860,2476177509891185314930331719237,2535609505025602480425011156551,2386981745581888718978416481868,10883923469466493037570861814675700748989535821,2416732202847744546635873949263,25962752060549764298616001279268432,194660228680812990959425119,111411238496,102284432993,3773395991840137655824617051746,5709469936918560072515004448829761915332367979,5709469946223156043013043959928746906203985519,609134273762930,101557443197612856434628211,12488896484581893238355989401732141638922409588,212794558696984766614902499,730410298285138048472658930664344271352274517620987653,37635699906033354151687,49016833681418294042745688059090021713884315892578799772112750,20203696715578226576073574854596464,20203696715578226576055978371225459,138856394134090651218749632961140965422449468807032,262368338432408449831704441,2466271571725911845520245135226,49017005371816762159305249065646434278686948297500878560171947,1393966071681323238699775541481266995042227,2466271564641497293737410828213,20771713129250330392972684065052601,4169522296563682141103287572411,3773381483992414502928971339709,3050424501049752422387882792894,2466271564641623431916009691071,419653684047074223209553838654693453721373265296306092198428022732,301058098604371898172446669,2535609513438380746304740890574,1742411225127921295512067485150292010080208,301054556469100808797919186,225278746261236867945817775801390387179795348342004630591718872871353437001713,20609394428877690397256715407955957,4314012767138057484197137850798463129148959291032652649007678381365244,14273870893131036685348564040790835988530206719]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 421323562559777254913286929294328313686882232016968868819005007373836282584683436060208047669374217440691493613729228059994338063823744445860079666195078338520834568879289891585706006280238494813974747918750430759531807463513261096971865947544672148625007199805705048032136709086935624921615384393437084073874896131112992294591905241436336285622865484674935360956053334944011549813927955450175158615427870912971792793177972435939004184957718744557417301214851567512498267713573561427340446128607176600646394736914313679522091043749446372729027187182673226530182664498843115890646075774567779889044545044445701156543348011189817114584076543092071379300272203474485837421046983644753407617685101134702220319504936190372585239497227698901713664429259959265414235217783877651853277737737409527775143030506558744114044872354023038851875410864297371974868634140265456608729665412102690410786877567045287051828318528243787056279820010602986377386640227795080503620311570698330121042013935675464820460796597078864147244456514731391677351374726456268084572389776752250520526177668970538717771808568719483820015942421954935473118353283127847245247736949956713406923324316794822783864122840798175482922061010839049195277364857002665702928637769985437257291640092818316819670788437567204500170123237981227875876499500712263240815437077473007936072152728941451670469535357752919817283888531220880876267637257566191966181580297650391730794366877081678191331314705817275141257622088935577344941407883691248735363995698699154836345558225716744763506315805995678126327222128998125335792877998046820114221452968872987804061942822939218424154739405874107654931187706131935827218742237654432922249948992314549747004341566352248205807233690261776204051722591324333344827203151356559770446840643933687669682937477445231428595688546026463239656038887162654520869222917857307498960299242633774348106008636344054430440837584290619201016249598651224798114851553213514121905024531661044209235359890676988116551112450495167810890542748147132423233910560198629741380095080378556867447349570070438335626915078251962743056079342046563097897562607308889724314203507076177657695922295055604795542065923289604178802467442633585876946243573819299756855929236110103989517845003880936043580569851714588413861201990602677599285239078120970362999728321250665679782702967726922500389034172581277542225366809017842010321265105891457433212555232613701197975118572639847975386103622717359581228083488028602551253941323218879223070252590258299250038183918929154136302397002768601521271920993382635012989284755081680517309202968633286870663188028039231498446314145888799262187267264197586348616249083182888676107369442520455697271313946313918700911479796682495407374850746162736853523534197124767883423372572291029534841610735302739846332755615427534447450778698463817301542145089756409699265466489706008422726395611025202065710817065706456399444733677482161030889968242414587430505241016722398300062803430659133702351929274443026929032700)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [301058541002038669656856655,1938453072505124126963317885607733932496991,3763492480381030438512956446822,459410703171527897864083560,3763492480381300654490598873193,393640733710492,3224852227480262814,5983500205251256597014854499400620486266582948615586715886,2416744296976998177242364418287,745383749050159555478813810957275983949677660618397956,19554352559233979247999911381571858,36011990053599193241877,547623098325270,218002235469401622465695805461166823706,3981650504696469912,275160580959274943604685319674409392538,401551526218289101304999107275709643845208429610583675167140092315,295005647258146966304594332,295005647150023187554441629,2416686258943944477469627554208,2476113429001218344078231378342,251482546378110312668207527,272039746142385536235870634,2416686261453242209024809802159,36749967902938632198588,2386998669362771676685198956989,2846466286233033151,401551526218313054952173305959918463697519912893287582619102484990,22717863618697839664327755141749247]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 706694297100045907830120490789053078603963753069434891610811258978654583272137205601591402838580242787751409186126108005608651379434253645254670585090679025844710244614039018920448382223525616736249738765058583133235250137170367798326370762524532315850479933285871287430635141282059622203535943955588324674311667706153691980752054871011309064445879187569230336364450492020352675715926954957935111967978092608237117234367908302777483412838247022247944552146715277051500942307449722676718914964292099612472204277835510241964296964524326462297926677089495916419904376430458251925002129552257342215458616354381654216751432149073152807867128997561827852732993347965024427665495979117226799344879665011644183693364788130567228717036957261630778246465490344054540333270568246691177722071749466310785961613274858377100039038781600664211460864232278832108446510947532362147059824655158006279394530739968694745814564255714152496713985544326329519659405036108923783866146936476870109835421859380315509907981883237264550112952658923972347608913210074773457449813765606583390684601758797251056192415883282579622101495927657888015711243359676457339201996478296379495566210994789324510384312395896576149935455641822063367656547058491917916765574442251406685315100750557262110659787526069977788262928882955054990817032439478149793716739651123912679815383808480418413993910416783272679823965470917825815369276636338251986578781253643810205788937794670287275367762974953360207367693077251539560278551748274227191033493997704197287025534763882983301276278803206800912587278330346654540310323232322904415209596895394701366602952879020563871181438182795584756752931923649384747468311791843149877771227248741547309791772665589515259060621965967819323008334887141318050142801974220229588168231432841057398368563487445324389982975577612888061835475038156742846868938982994146478284238132401865002476389937905403210979834110190163261631581541528147505830417264646564893098018114666391684671124386946684924826326833531906983103454756570477178786398775215092173030383779584757713659980090670827666624950416094442790927229423971359277973808855412688265208912779503225462890623302019773629664847392029067674194286153189081446634940062506104392827149878077381865694197785324590734416234342848685669284171530897480479354812141812716693573512652109711644117747902109607282548467043025662824107456460366637917274598652300479092174854104309492501504397906639571458099518601620514968454044423461430533102596597336029691273450262973511854279566043155858090115038498278225883893152006926244898410716192794365039840013199410720630816689691672962328702666197799017948466384356711774694310167385692634067578499106088012149191879808958594044684460484092008533623211050013144263691612313525757821422399201919729238699003483597988083103007902210084126032601503364820295569993695662779968874506766720857620437892308025296)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [36750256177291491482150,265987294976218825673775684,2416681425749873643331191478869,1388496958548881500465190639003944322734681,2069121502376488532262019579972065099389720,101553901350693110162791193,13737890662200313272906749523541115590641064730,20284846161028591721209543445682975,3405101791461776160,297427631472515647007333156,4233764126655847205,4630230433353636646,77833704934874753890100757545585062069993149176616,297428516934245611226209065,295010370129103360006691627,20771713134087215127826616226356012,166173703189637101787670385428721015600,110874172232,5395021909155120898878139856300362924922918525207098563408,2535609509748563508814213520209,890609250474835,257528946435689700214283095,2337513710559841927693408279386,309522350427347328759077723,115168025436,309517775202462680950512477,48414403605211237171562363248100714484213470467839470839405432,2535609512109710710468713061242,3451269784189738503561502247771145262016474044535885806538362036820911,538817878301616,37783526058004213341106,114095856563,14632007292961133603048408570003638230261791803088087077690546471426726663017294076885,37487693550678535281627,19916712013698560647161449095640369734120416278131297286589138319395686546276255787611182966688949494290601579565339869223925,6277865076970832182267050533261614292684004256118585793535]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5334420874902022679389068455050061147473637917434965664670938272927969294209597310972962177461780338538472268116586878482249115631284173971684318076025144321828622863150827131256309993253126037304377729982577761280092833499046631219446054109406421393494582574833803933281055046333016775120167598284109250189940162801508504861919407366114352897486344373739493489305600755130804650773765427092436916267522229764338725937117239044678281664172813606183670535322695498198267601919082994278076868970892882306239569592962657734009780994376675818823352754824970827671863542058442662884525947396189644086592179875918155442741637340052386330588465915801626538299421160406256444231285233713898649650479573753402706815402007392732732504144459046267076372059575303057666020446770682973318972448666131579547188920985979730514822216831506588113999875993593896477565961333591958481746380740572928301108103223664511559002147872912391828990520993916738564305206196514718592178268746001023500324084277080958208044565357813454381037742924045401955995047806726551130247154796792238847818612963992761268066808180192784589917939022980904869770841560925706564919257496006119571112799252195663078114969579750295778412999769699377007078035351960757875661553607913557578622908439893351003170572269351462399542753137153285685773911194010264509471336665037930440247072918237751938953660587539311076608243310466182780455250204967553488067038798746667661306850107556943082596009626952066125644948611634494431325004674326297455771817120994182930610710411834900210012217236687669770831595167683575070070649108634648183322491447616386291209061607087800472055367306043300180185486573481251897351586834268246308072559799880413050140227667296729102940022842321779890886422608907598536446217073889986909732312181206481810298709087599556174365706795059441270099548251121264122259568007577930880200776128673720537890659134126120965318905259823966375014134911890361447133230194534435414918683572210282330013708529412952142910347011229265872479990659781080325282734292437449174031588341067929377780800124500389003456827998218381712794488742537846061581901769763919736963947301561112778364292186780603141537748338491836050525217421688966860739436366995905874859647919345451919135059778719256931294084356457549287273555482666741421801925997053390584594262836738800807548561971448740502958493310777121889155563490849370328640514554775102328284297510755395166806957295943601943589806219452737919463506262725542414236947458185001693687765138500966917092739636079541057146753107234291358625947573326185868858171531735328437360960980503417630490629947811914898988008622094236412655943608360337558281428884496813014272592585789834688473953791195166355583222056061100714877869402639232674123831388417698073065691553955313691813719098146795861068537641652910045670865268464210339650461172520562021309536804115517292564570084160752580696756112)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [112486948006,212696033321576718561003085986099109037,2525698738978848183778019122366,115169598663,721428272813239687153437751761012921965784677245656458,170161711675713076072135289223885757857,2069153403604909313643881680776333404282274,3050507925195465184623451053479,152738340438469467284614626496440655161901146316206,2535573241235979056656703331764,6277739348001381040720486189770503742218069422606002855380,70000067415640292654464032561128817634612390768323923231355433161355914974823975570479155011569982951,3451269784390483111553543950264792396064595892552665714745898895318527]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 176577275419816731472820243178689265284188828745736511051970151639640725957600636458005725538691827507177742263341341034743945935497001724651241696172459495946474058627804626194726476156018836910387492995039446515973210683643224988083889657927573942922766429229758807096047146438369635689263473703161950359876757474627863757017089895103539697181071397921688243056543981793535453572245049835918024994777015889512597017179822043162272190940475317367289405578154577331853740874434785968809190457406561541275442261304611220150131761533613576770755814963813852711480838824480839344457300155288751706446312990286170440834959869413852921685506479153918220478393047264357894565719569417827676457657016864497965195479472676062677247891793699763573075008604551072338648708063382762479642215599951478788065237974602633418243782825259005395309395733446828199430560930488571613454498268693887886656578924247316105780059341061498654713494513392286194031004341667031830410290686903355472644747739946495159931307849261913430767068101314951413949763705248950054175065450783834405313718664725698219119633797924874266408798627933243606563426310134209294550878970396288709799207018864230869125656102981192826056745211427623856086407998280940702449635651236476698797394531271715337949934085857452471256160837838448466751313369164334437410701432260434274230438716042329109076273574141741867994239327718538241023281600332208862404648126452981060237313799279625070125605998113156598264090097670563587219316991836964105119134590946778571995155153767666568646491946305267729968816888891547024264993321715607864300666354728237606624432439621961722017951476513030591683802765719912046795597102387189715831692546648450615374263166594999738445540201162983115128045555371083081509114572492096010939676706300631910018776296119903345589799474470179915607828230303926754974850936303871163591854706305976048911617733584569353034027573887448655258996457231374740380437085234479438377442491900374412929199598445039483361470829053723024042392337005465235014117307699677913646922986607564717993387207964600297924003045328499337995875103857514546514808709278642733165904787119677217810730849300647012387653084553338775181153353435196601571051816673052515158844434386568465916489900732338191247028391353263524777447429712474791337852133125926135137571665856801826452136944028053255728005212405797315843490485403138594164494263927741397912659780314974970319733992242418751266099867421560012978638580877610671214378786068010151445908366579047836518247593870846742614959068644642320710048169274293595202470626422539102047548011419173326175341195463202552299941738044591823885736712461990762145382692903797206366166864403646611482927753395330980102377078721883334337640833630503987334734559792561770961580567021881880)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3773381491076774974126438882851,51428221616809125222383443932241707869265537219372760627813948,26612432974071876165585884099518019,44195529033331898708514649192705760357640550102715283369238092,2416692303573204730794384957006,721428273705269495094662677422441652871719137484873390,20771693319789193640304440762834609,77831965416845614623776903939364117010128929169077,25962752021863400147132920974057159,2535592584787088904005767175895,261155133526665655663468256,6106183663082871263309984483888857371951384821240812412809,6106183666007301785664496280177285323353400355689060245427,8729839986348297741422441698602966192894480238668089008060,95841591247,237277583079404843588110059891242180566,113021460439,102284042200,696981373615926288814909220071280999538654,309522350427347328489660383,123848300502516320985904509140849765830748755975272257977092504364950840511246557528596479]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6212633672845998023944079123469733657018071615225859785695190693988853354001763107780853382519642452990736308844986910066205515365019440061229241960987487606576911826438532926819098045496104640742206969370239795230455695082156233130534971124583511086595691484990761108830992522087429630271475434649228630790221197827813149439895547465093451961919539651446612378987663276562195532089253344272436278437567895245733933065337689767495258456197440222557885452755372887232628739299968237082143855812891748702116559403701535481905125815151219413208350351849529863236352567096282087496927776886972842682608078884086568257481299983099947437495564583006462961254751054923606189212123252782692529937301810908921833750404497288687427792426749458946844087093810307445851404884944859808118756534894244883200230090230228051651685447715042448067573049496717205482498576735959809154264981700462670453113716831761910950687003195501182342157769446533356164763914600978616882539388371090985578475884853641584635454591712857420533865493438000838264010367499800930579814666959174447774139542640676047150914992282820745417860080179157945285529800499748264187932743262098891989918104555186509311845122133953681977735455616334851149977753319821409002027298299855717527882844842398203408041051735181940346794491828238479923659053090245768158922200093690761601882314977470051612905250101373868010401348912016576749240629014812386571084363182530048457900781367217253885075686500409949869194999145126758616893659750265964438929864917709760749830944238495850317391346688471627497365213040655167131732952618768948776621912963681210913146219887407252100500514467570751032039294815332733848569228392669542471839845666338592675147517340501228974051806819489647941965114086254226468720286964472757613907723381829186085005875734721812172108133050408371944898145077257397107236278822794694490462749143695821063886357591638012975154453936527220088061330576479402846315739324108713549459043964957122426996594341536298679056044953933883031742981029854537307968780967261296600538497975377869173195766014038055771207616005664720641768421629566849834807375533563534079578498691675053788989918933434725735078997690840042416906416688171934791579915712465853419353335039392923521893782103440558003584226706476659037040026809821894186546556958576776665976697327647325539048479845059544095668561929744878487136012631389230691736063049793288789980272417336507809318364312979103337161587944112829123330089747854018115678098733384008389715735870364602439819575267690638545071960496297559003019458427629615362817565889565555726350526649353934406525642698599479888325791833091336549884101253438463654888558007699858513187217733031180351559009058528033410008012652738155892544714926054345156772533333301271264128740307867451217396224376880)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [275167477691614204853775309866681638955,167502200840368185860295686196086317184,2900663432448319618,37339615071783410507997,9500972340923536941352417864261317605944598922,14630465005677034346988454761929330615705149844,27894305548517612495256,2466273990020326953752115192218,20203696704696418406095957775065503,30992789678531565876407676505530784,30993988149561577994042411918926243,298635670749404501880971684,1694989003689791816801141728911724143334876189392121622403091256351503720369621507895223001595,1881862310573953382820946387455]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1654533576667940750197550782116023994422250263006285820112851153988120732207235582770634152360728102850883712262427537991536119397972925640123476743370535688921453149016441226484993078619611448553501822482026173107117502490902747619937093368208348063346379825434340450657372620960585469948016844546863209087608939597700146677353664547625558939089618348889449873855922514588230715081192773899580111292101290190408980018701264831344056879475108193536632806359759139558694608811894733601856549615708218190371136545787700188295603332469822296306764692714186186736964226406964947775498299588576442942802606923189574465040390811661905143995064669810207806881014807124222712148306853636148982821050402282382904700111750820697576049922297677885117703068290181541971026541488421763157469584307620730791048173113429403598799733662152073982355014305848670576455619830923653320226634366601831302751830180797265613185314565842817919329140808775847491747592577568038328194856469075696469641156866749918310830432349497849112956151503930997342192486302877987575978727563985281379153849966250382846332049472648512834274962187421743731381453334617312729472785367622817876417060317766187243335386722191152698153217612422612311164471519006606098397017102077779030440712325295221509419411403945013349285017616344610436716631605539059966386903068700736710546599339327421664411310275785324316096515643625398575892873876904096442240867574703646690310331710319242517478111075193770475027659417493783325427695906371111020273579694710887385328632779968790498638090723180015757704974810575973816483178107721304443284167132050147681661056605285507066344868705651351390752937789309393323982121679996191914522156847789536745431139818984235683709796817157398501292703382347903987340772755776174450422252226999035319079400246719912248714318702694015199804788945561571403463844432062812723229834485124354933883648717848915183511739470763179065544646309478999498405362972571532359183462439289482785955761358293731509491121439994533297600275593239122458845463036694313216177343309223563151644887102064479925316823613946292748161534306326216119808724130446717158546858975493844730286418808150606960637329649115054194487721099207629587990199768066634952694717964595148386889367327457392593787571778402509689861307886178581807520287145607924671230704947315181686937897088795496360096506755182803747355511461121882697374133331682296455837774329463800855840755869180415675237213712656918473210295469085775612913110347448103003696946957428737795227880266750255296661544395596944620947493085277697377653926165675670521286952633935439347500400899535481808535815192111428998375686356951284386775911679642715429541487110950837686907164820625425089224769526251254863566279028968947784007809988624084537673264010458870523867443446004873940)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [268413411711560619584594517,17525992690126003298043480203371101,22581535243677882884707,302259202013680962824381028,2525666087502454565111929021193,308312096280054001072415500,1911588588438081488895001273104,2828579462211576593,684574292732428880388018169352932258447555485640807970064805536537,2139403405146746744934171714331,233350873179539882181108510,36750112053307322606368,295011697808224134318662433,2179001774795568617424694125346,562781538750157892915073116484081075600502793296814889,308312834257920928134243115,3763488853161065929439659828014,301051014243997454774674223,3451282953449309720309755490303375201628610209903872506169568457270071,110876402488,82955903801,113022509882,91545838395,3909566521305735997,3441099793833665342,3909566521306522431,309522350517476503427228480,3333000191993848642,86177915715,115169993540,91546624837,111948768070,2900667845796963143,279293744178296237845062480,111947719505,116243080018,680641835962463888170527536750125757375316,3441099793833468758,543216461882199,268413411711560621195207513,309522645665377284733543258,114634433371,4053699314453062492,2139419128709628192471013139295,2828601454055203680,2079929089491877701312470164323,393664624468836,3367337155829644656380692013925,372358007887384040822154087,411048357058066173695501161,3477168178373075818,3477168178370847595,115170386797,116241900398,4053699299419366255,309521760131528172884665200,3367337155239348846021986362225,305894982708713084797330290,4053730104537195379,388074043542374220093334388,2525703575124884535462131934069,36601799413621196596087,3169340499331282292443806966648,261159709220025824889742201,295009779743183624014013306,102285091707,3377255188124370147898277372796,85080734143383198393100473984323560320,116241769345,3377206820907361338047855207299,37340551996459176797061,233350872098610000376439686,4269795122701575048,308309292032646041167405962,393664624665483,85075865770813903167380887598541710223,268405146561409287078224784,327668424647570,111409931155,91545707412,2535602258555117275268959970197,3763492480381246631094869959574,3763488851832684163550658044823,2535602259293131199588933608344,20203696685351391520711525369160604,116242686877,113020543902,301051014117890070554485663,301051013685478532941751201,229719520333741153487627170,165506411576917374084186690055894606758,115168158631,3188933404172624808,3763492480381408725489834435499,2535602259293131225977212674988,2466273990020489103136084239277,20203716492392020086795923755148208,11107099720120176975757126215014334220005680056,15659604969511309119721916924142521,93547211785441432194737451414709401635160091403206,295010370147111160102134727,2188929472002876404135522214857,114094941130,15254194488525728526929091183092685,37783417958417406108623,301056917436033109177443280,301054408534926234663265234,25962752096817538851017276697519060,2466248598445738116050577990614,4125695326173930456,3367302095947641991225313731545,22717170371062338806881139238249436,4017683700299801565,3260977809439728608,309521760131561166825890786,2505891698054629703074910249959,115708175336,261158970269176840963728361,170161387157154585189711884206973068266,2476164204180790063686679864299,2060181287704392399250813887470,85075865770817532453831128086229951471,25962752096817538833002884093715440,2535573240645719407059767665649,305894982168248144163709938,229723652836803212342010867,2228553230421985696149980947448,86177653754,696981374102783336584288512231770889921532,2466248598445701970702373594109,76513321982,538817876075519]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 318959671557373860728218584170027741865179132204016130775675420020934109641255723784347355699443763421563778024927721648853870333170411419504784096746209063654413005214866551718066359713856653366746375873037276111099175753733169943765555576617593132234275689702792466383345752628514044905098674696383502208564733470139023111401647329873234002503421664198137119574104009841358324608515664238820594665365168158847425768000041365816916974686175018914601020011506319223558146457271758767214610429605048588944370846459123413551792908944474422704692670586943245546439842058805811784778664778346371251486380288089410929587716911336734898295140187734703988931527852677973315278131408021362798246186300163427291921057328778842256240402914694497853703489174480718346004684507339248982555940814934931230004849608348605131517718457780013960395232303985205157761852848182604794157385759665021490500558920486353733945552893035304891768326480281365201974058364750870324203551975865504768633371780268183874372133535782565608202412753306718081382783950237313841590791743037407435016647515411575765604622833049922783038977619039465825483631551436091637743159777894089609049871809981197286091580613370395864168422793096232427342363492488968891181510326573499835693618127623057663540501756948012376314948998197449728668907354474498923964998710563504301202451055080737348003410395226273556804016870570482742159197328280439990038577750121645835128179804697165373713039536167662444597654848850877468199364730429690903936903318046700450888969387728469663992174659758538006561495926242901457878033842913613735740570586870702905866527179985692150552982775143208857704889109069800083006458611422377913925814758533751537248388682161159916893322802697349536147752259934101810068385021433286672914694230955230038914593316675456774768391928824325381681035040298553531705448732622036239913541460377201737442051845399041691205514996080645362178361870025203332416116273330422905703118598004396670293898653878244133121167462789692160121910629047670345185057307438664198367473456415394851528794241150349195039404761805196573089385175705375159425762345059108836577599463587206182776986535797959500917944445780965690144182536016425236884875338931378154768159100702609249671351142788045897840991826342991374795472400797327354544933540897814354651817967402755807118531944798411304804529158527586757555999108342724706702277690065493551558873302041752468141138536497276853188727234949255023010505295636618241140579476587966306650066326496752393340080550234946790149027555153321989157557661440440084865883818294753683544389135056562619214534395808546234578074400951326293007767268879258499537765495605036673364531083538093247873867850132416083388538922435991755398842044654742802189129201486185744796721774578739072875026919480407264926689719837439450800905349282528493980862788465337753412350287135495426978800598284871903046463381330599040431490190975612706827151011768549966069767538341469479707887340675133836752341620449987416867594598999496767534062270154910245112640394292162132077684145251593415001758178946411470457943605129593345267559097426825007231707122092296441403163388816594219494853405453419705808262733839668328690790626471520889933194209004394347793482947303674376868868113125940453139153947160)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25070296340731645169339422460748806,3050435380791725033106872869895,3050432971794649077610860651528,15659604969511309263837104999998475,4486062470865822732,34399838300349620723728113476445200,19960169131705718057456368527975446,464033369695255,32470161110855148250136,3367308140872104142332653872154,2466237714718043645774659855387,253902021312825652406756381,3763492480380868238557358760991,464033369760800,261150115777978264850506786,227301668694507496554767395,301058098532389076026008613,459410703171492704633398310,3773395991840173693419876525095,253902021276796855387792424,2178967920740494672309856379945,1851340786573205404646491160347910930572331,261159413819881673613485101,631625224633317973171051116414000811090991,1742393945000874939382005333612955840816180,3377240671420984715371491238966,4485992089236022327,20203696685351390962265171575219257,301058098586432271553438782,165507141783267514213567019254441714755,165506411458017094789034281427580101702,29517763210385475904583,301050276302176912354681929,4630230441943573578,2525669720921750189614031709260,268414002115584923433706573,628619994813569410913279514215174440094128969337676880,90989360890887612697430911022711485025384006820954,85080734143377154207030551772196119645,277818063068330149456789276096889234528,4238846938763663436497638007905,276875892503018377040208995,2069121502376488532259658396730630276260964,189425375231147869802389764286326645866,2900654636356609132,308313424697861878548538477,309522645521213707139392623,2535607095586705494855033201792,20690444804067686752259173145912471,309521317409670403855230104,2069142770024421090913625362110526580728985,275160580959274943605189786606227825819,277154422952952317414545497196648342684,1742415213866376141121909435269780821943459,3369037809536083108,295011108088938316237153446,2505888071277333021739720680617,309518217924320462598317227,3909592909584802988,37340479921228655142063,32470161148255189771442,33208156686498232378550,4053593749522490551,212694735088851355949498863666473903293,4486128434318419135,295011108088938300935808197,37634835109301042652361,33798488866542830003407,19960208737324494452344765805176018,9318321265368873911149021615724841558600435135439221466333,291385068013400438760285406,199393368086580535796344335724540634337,308309292032646041163244770,2535573241531163122596215530723,2535609509748473419240485954788,3367337155829698741366789121253,37635573774458804380903,37634835109301042652395,20203587728492718965585551045698796,281708053610262798514529518,1393966072005891313583303992896390014182641,251480184870609704674927858,37635663831053085713651,20771713134087215055784415351219446,302259497341747723753039095,2476109802223597352983478248696,169497097608502024696780702366040958271,2900667843649480000,37340551996411657495876,560817237665093,1393966072005891313579614427823081800901963,3050424500902124420003460687180,25962603507745050052967617268819279,301058541002001273374516560,35274444571820121531729,4558128829587924307,37340191303813672117589,82955773270,58490900147502390790198005455852807512,3367453216250228667713392878937,37634798873796911342941,93182014858312820085505501261922931932575877080480,20771623995148321842618732306539939,766338759883163532131249006029093184024580621872014769,17931512164243639475483996836505010,93182014847413148085793829178948075580536424080878,11374757671803362813345149852728852206582605295,1043089252426756940802666036014589290927766235325694871634371916765401282457560403830660277759]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 100157788514796486221525013656712384486040951274176096978388810838114941694458316529075358339141473902313383745026114137691154162326233809324330816217020125389408582902231102679471735654108238559526921568704552641235708512428688754183703522483171823348440077318924946509950256627980625324059707183049281499913196156947919685451149536249005727611656510524282592276934072071010996200551147147180770393622374911519012150103267397272825059145608940290284557422892018674673749070391694955286230250427208473204312618427703829211554668586605357458505722162847376065778857400312936638415718419827547519483825798929328262886304817718259905484084301196866431129670009905545219853048541517119118838756981260753502228114155328509488710759383609155314107779702087725090797772183950923690944681638093376186007333573930148347655051032393584897563666385344287467277325669427599396220843431513636010725964848742467002275198223196799214472477408455857715284026670184485113879622884364014289911235672239838323144186052584881772097939451811643392782047253924693326955283950020660039683966497261141842467993719706832457204888505246324454365342029773113594083816308417233531354815189620529085689926412457614331596042577405627002332864296998317918597682266664826810749382455311855402175454496068214667085624880970256080549528891004060661190644152624407400986915816735016559286832632564121201113752683614804917385473447418440103346506070353466633290773566636760952295965933323570482401033757423837116846178708408309622937883597984373238397203383075741438693008509761279544737871533087322394880447277794732125982816374450496635513278521107833464555242095369339423785277229899476614984258235420581451968307525384327776738451565523217638350110770982474450601540210635403679982717416657875193434949372477729022502730208972520483632039888338665334775294123435296243152860904694885633299611000763647095549001417697941768118999624560934014241533784152448802574727699558665722983927445565996271118102219911814032017510559961535842954866949005955074876056886976571451615539142424235360655603402177362181168811482421099702472494887778995078885170530308244469280504174339173054699759237030495103610116454310325315285873200997539471136601044520095757770399164052336222158644911696055554655087873428040540045972076212654958761663677880305028630100881992204814954041882453015603241712459821429447414209579907813405259203553056736053670009028517701687259986226147359443311951768677792514253233255293736687246277140879108904474387370157871349574191413240186014088680329281755963596110186771648446795752368201748241860927989654656922789943053776262072692079566990892815671494850272908064171969362034647272523465867723093855964570469219120122167501490587918802685021224451426835116675530769925123992862305937591378101313438265726139835614990557433653561364132199828349879606353665114596190834413340826802251314715033415204207784428426687234680285778898709876073456032503658431341628105038750340534463875819793368934270598915867517015945676391670484285187752734128913764324109307151241367048817336895297921277555975127462797792845871342188967183083301779870230022878858)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [169497097608497178810322999433784829527,28485213984759713998427,307601010000502277798999257651686138349208446499611070159964130189595883742866,305892768649057682793670296,15165884363526664913933218418854405305583412892,3367308141019678125708655863453,1862074615562820714625625532064,114096777033,1017765271191926115415224521494822736041526684071634799,50825521848328197895517024610347833909360427984935703106398099,2535602259293131199588660946837,1911610344231813123082378913765,11285467568087050308921093580307140620422326251,864220971411437,1393962083753946909462706743786357786454003,3729330174547208180,1677079670757764731223271716437231859443706,165508845565107420290779811874299684863]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 438093284442576457512057859404304662724850200329925433315685194259207216610792252065869509978033487403372129319670365177312099641256183640224271197228127551940526269607477874593029987770568134029988529482344934033907859455163911261502699265706200973593659222569168077497517180624279502836341859885644062719681021476716034826542760652950168392013936950184436810515041454163122520976635045863643591158299875342104803148494371790465269344905000320767874257494718596019664947104292812325025862740731624224923856712944551819695267200231108039589800233814298973539623620681149093433723993023301066263176986402515390259556412264320926257907452113961533324390554620521246804594655831809150836165975387572299162695497035078994083772308273462981899232150517964948383584316563250702335228762895186466781749962324594447205613897849547171082463214719800289985814274134039075056805463172613227752710626094256803574844750183423608369202685768670236597345189815112071584588477833809545556486805706937378473789975256043352159775769286837595331933477625785072283400856921941649586749933037502195691708833184979364692332580441311385273326724800606959594111503040508979960140389415981399525681482253609168036010892907517002206196579189889893198022266427343487849435696632738689494784161404702630850925602142247643936457915291797436899066605371669707801028384619734366582196321146326009874234477974101032101783087546500872979973734458489595759113313825420584819879688243451439169453716831190461786185902970272292143525360372808004404452264931396294913883076657986383677792469627121415469253883092539415272007432298645568990447784562673188806196330851015476515343964106648363297537916311839063927260314276834185571148112136264358657676672020375884580412037775114421518541058656624557593689059196298229165083849988172092634030447882850644931748600241215330780799035217768128689720021375600472791834318301592418946414368076141649134509340652292661019087405704562358678659429242265754412220794268252477336658282141811002022185303058548525367409251823062861774201954387337991375216298478588250619325192923814124274280331148715976387352096487480674862553337942918490525307997536465626586546263827467914903053083264361613645850179540889394371395089734805473943117795314370583868138983519679125306816668175760126280260398799145973597760515662099051772939257392753892283487957402201969612915150162416939231666012875144876978382247777292083269379810486588941885260283540844781177106725022228930880604033549167810283069095963948557755525074438233124893915565808375586676854490108801348588445192638838081700807884880953404909566407401669535473798127656644049016215597585794998354413191912689802618249142935667904658234966904600755549081619543580932043430548959724331036472676959493042572501510555147942776336961605740413384)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [112912152890994873056405574150570930056462622107752,92450550317769780744679491067812547866033512097986,10201308083809923783165643326129412763877323022716839274713,472846642587935,1393962083591618358769424305634647139461410,57052504813622690027892353055289421003605956448061857999759661,225993748123297664182642430146966595888,4269801720039975218,15700775518727850061902820836693508930701109559,2535602258996902140193845061946,20771653705711036570010122649643327,23041728506159402222755218484406592,170161387157184811581522937942889998657,13738620298054461264367507024690274775796951364,4486062439458416965,28272963881133705089779885583509119654488408905687781909776054714983131486,15165900697084577683212991300057834766845225315,20284321212795979743759926173739370,23041728497696921485452814261463403,50825227534324406755493505779034965813497119781281629417089508,318456518366499024610844639528162209099759543413526709762583463586625072441839,332939805508700138580033646228263980767753783220335773335919282437560614922749,36750364030563263687167]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 240933080372943517965564442640268642364096299093252638807593736132771173909881210301664722750998152956741676113376085949157335630265304041271732613550729032296126124744370729263557357635091730283597547090213142778357168670572175005218692029000018046606573555949024115607757246668586757266467726212391937917284505304924567524235393267901553967667311704881417863485779117201073458128912493347791378572430822512709517387808993665139462592699589299619790792284500268193893185643084945866130587188691167693041526555519947360848597908876157708071120089167817935405177304080880608417621399905330064328736020973410378642434289296535804063582561252967957878718211345663950664451485196713793742383470172954075431169203170157463901875321655866151675660290743814119501661033407714841321843282784858354446020686550313046735433111112991115096858455667918417259367246820051183505654477236790498034499922686841904608780093853485112107411037248550616027263803344794749281463181435945318914780140201933679567725098095207511708535731843471546369836847861919995865464248604217663850675267648667896075617146539907557683046981091892178656620246319212966008092978962014297266452593668174139411886505292898443642554046487839198428045032557123258465970962957362618285216273459635609866455523997523496382765932288440796895578033794757111747512504718742874746322252208040223331329585571653264553611353005915371308382642408025680178679101524503945062056887829118519750721574283494391298988754955370602927895041669439660303410828692466925671792461259225816805895652792057994562519527321803086875854755304831306332066232843489912310982595617491407363847971886034962248191326823950430112745044546169836301070254726753162471480435112487372321441203271007667026736338566387344998982306117043982863909485556423974908281599874865889511083492457172941279830690486356604732172034947803922685147814003168402954143452844715843571793488600847911615688255863780790216222098151880793387415584601417184894127837951405409466178026218778609095098872202468848498350283329673001597699253400884186813486837179684477069853903466626721433574128742904675451362238963789210274516996085818933480991191683277388410017106372490768644506950485646659159501733985044142096986712185390013320626480127156486440230583293162848130699071614246142935217882400745645785655233890997920598223498331151756308725164238952749519532804967377046187062801967476238422110998847519597858785462989495413535024376050054564399635205420355485272356888750000507485909625381584871123568452888729747388900352222909247145779966032566130771187704541062520490843433602016934057934982226164871166030762057522974864928886477355369374501156812319415742240482770763235212100659241160647104310864966204477049653798674098561272083208514636182131428034295723402406015966294452821759105636)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [4209277832177764939280869239515,2476109802223759482598521219819,11285467568083885936082468273376325270697257856,20771653708129330787032541903137667,1017766367496576415380734752994621431878278417794870153,302259497341730100159818634,500954137036009880975372828121846432443299,2436534410725430138979679415212,1897366487313184540445644704067488694021472252290187343673437752055426385353255883,416362674760777338559982311146813785531543432874855210810361097200,127330109599733246605511267787548447982138325831565167375816994232032097288235987914861567]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 19546114331182699385512147435485929689222145557081027457848559203562156098952940058183988099275870141738342998589576059688686930980165710685420230371778452470700897826021376867950171309758272302240615881946449733803884550620630282729851166448790073711107089106393123313522224735160013304803466716527665831838975831763453322571194901350640307307780078389413221628912713390593025183989428341707979978202118312916191716367473904538316320670716697595461080471614419080616090490474016578123305915640142716989202266878379950021620159499202043891171766241257549245335242483612377539747538036467183854625471657065194521212416852787665236715781297084174423897869758217801663487077405006398711525725607870684229551340146930593388337929311088700245446542057437743141404343285460620674826423883811437689910205968749670116116905265831791295654161688857488962116683625593332252554535493432804611274873362712116121946899232382335840643969179221229259370333989176129113286468160447361578662126578067276110163710748644179727168602344526216991346351636697072724905369662954482170891821297431104079954149868373164442032100220224974811255614022958384157112662434017950423554153561622368675754178698926385169975129451638229094221811206901880476764974028812873557137464234957156720453219860013253960767718352070892843392491586360617806726287692725629400060291848793500357578728180386985172944121771504040003030078098976103390336730998368965602929238712904289619517179972821982452405007537605883808622354999787480526079960722049346801286457219717791652470305149155247111325823018696965720656574892819418655525307469949497575200279143077063664476451951725600958107239568373164106091905506061480388727626037475827021271032669779671571399595364743864338565612841372649543680039170807980910603845647562438070776925454538586470328980108242856184040189799945798039619652831903768187115206633960071608854203288504639618891824721648151033217472987669936067466912997700789668843350074627041397093189739462257583069542763285654514519967286567424551373366400650675736860895507512748033398292241507779269988527499701905671556718314496953495277836628326552288371262731467299235340957101043673955960698591777316995217077260929068932832575437845788645339958748509704592755930005908245378008470527020259441606426751594481238939463244839874063366481853810922850394468389009448634866064227993188890239500844332751565236240500427087593893934778084395522613593661779336660942150751441055413482472922133229435472823952467718268461852476161976123575276865994952763194936094260355940007140556416574450107288729415638608082396542249024010584486440206443108095291521067405927344985633246449661493337081284567726240467728780173557976848538327359183150732831402759507560523152602120857495541)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [22717170354137377278219939782110250,186110175490105579411574844420644285564,36750364263684964396177,115706866841,3050424506805154581182138690714,3152895787706756254,13738620298054461313885115237059477290586090659,11285467568087212568197922498234339465102208425,302259497341747719458074026,15210469481157482470937027535299275372739833264,1897366487975846569297732011777108226974863087491330860533473338513633310403079667,7552895380291110379442145597815986554250898316559756439035,93547390322093384276809230705335794539768943685119]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3533661698505626821803937126244161227206720122550080398786393322722778053069265600641506786303888424506742949001070280186771616814632430706345699028491158352116130090073974613878881369892706879836158494827862946321346951651142284935438673507412525996231610150907968804826163082475203575543910612300396301313030049691746745095266038474549483585152291281996176557370017007646827949220355105700172291551440696442010133350015762364699114176691830650967568574355275536845838822744281200929070199186749190911022085514146530359432185519931859951458815152841702704922961672169351641965057136631048318714305998950044701229733835436237612502326311741879398804955080950027183625035195043063821609882349983094991636958302828214255427760624779158539653057828240272023731752143850136864224532247680390905092667593046731185966813031648246325942711317671579716111439379140454434144331022599302980127261815322919325199258658793032186251140321735831846275805889422761928394985410989339502893103500309154853795478414156473588217445804445531912057483072134705934707330761363785002082705851491422682282957778264454979078830618769216018333370966553978886655057173787286447124291660536768323565038130653144530273250979042029836082190754553779318968973631801164033465117431722057526679153957284891338432846363606296774713895460900348346336874985876907190091110949650813211181923840984105859785071650446225248944408674947875729356255680197064222343287278271803834699422609154348269341598470230446280893320815674791125863010020288458751059005814806132432575088072760479322244026979910606789428912309710181445295777552733409257203315045248319361215473773764741504599655939102422043595711005131753111357754478618502183942504158661705198474931045327402974475280211989436031474912102335152583272867569593032008251667981984682822434312653770437651077092337158628605581486336668938934711973345061418331143261785122288337930690503445486017952903915473487162427760634406786647913227943065982286365951844603693263513756068900748604474895447613056413181661115143028895213592400038103574857162610297106334941849490271493910625746451831055716674399275061811661172842185444808053174304978186994425395418826046116536963384031008723450006624376689464001527322542861429649194815498370639066965334477079717101042507042970218792641861472114298056594844344232810289195578405053892468409805048560932865080488014327519227132563655294418589467772694974760939022579728768728381714197941714911022591950697395246532827185300708173780625757582563594304564737449505710191143071462341343946261864330971156621414086445893612646232389774245233576687254033241065657451392111755386652764401845273497110436425889088104685782068827334613262980091373982082091547068110383141139918944483168775257526778917962944955566150066413291271183062008522498982667020038968820514696)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1377620552744614982431646491709650125041231,1393960088857079794832128272835193185676905,512428528086636,6277859090295062481441245644884191931028204655655011659422,17526121502389274152722544131092130,163513948826715592325604758328233832103,28162535937937140540760133886061670118488909421835295020558835040396127944,2535609513438380744113234325194,35274372424054317788875,5040556489931438519799631004106924892566892416,115707785089,6204251407997380525206723723554134005364451591764704898946,28884409520033919664532302991110021,696973397598874853085415211177519138516873,4594223630059450251,4269832506096922508,766340221563206817309468222905366949856365507905433485,27747218134252147847055,265991427100954327112658833,308311653612226236653711250,19797890041791246993900453969014677,2228558057861086761056303722390,25962910554358576839112192779366296,2079954478262363281442927652761,261155133526670056931209114,29856974738307892383735692444315547,3477168185889271708,3773392363734387113647961419677,696981374102783347463882910898697907351456,2179007819424666690570567659425,538817878306722,957899238982232404126414458981827053485322280528424876,2525689064472805861821340200878,2864621454982066095,2535609509748563508813944893360,538817878306737,120903798879048162997317557,309522645737373280346353592,11419370061872261640899817294064238734451945412,2535609513438380735317409574856,8544987157869528653132025502527887086378160512900550698204421134858151503862865222844872500621296,3451292827882945169514979733519870083332266729510939897228947207761919]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 480081866671431739004890760134652387028230219862316357434076446185778397550950114145781261058925327310053894527207796263638558673613474297076139429397508651959409974561733285250239059467820712596816407343102348830475481721995827508371483010428365092182667149409404720185782534132687934231045583120431690184619468865095124063768020945411356183350500409465840467823996862187589273954937376209168470915677248801571490885355671166685128594190689600046462276102244172639347982385705223012037038925229315711550482143686252932653170010872050622979498543809269394606606833715359878866275001566385267903952559509328285551826948091874631039115694985458173693976177038858698928848010389915488016549149661436253125886096978917592608344157849399185049300622002775531847973187165792719806182136705974832008052178986021306441420918051925276481847057770398270723675750509867862802939043872347477522377743759969975613974927324769706613019025925497793342052035181300661683268542264304271327766936473641373841773808819301001607080536315513985834836691688209287785912479259729164249088444049725931614945224642735932996189510937957461143474255067917645441778666897069309745044752987260581404949355324277612148489736905544851195740195501865407604203230529256061982769787383724561292168071750929290925360158429558952795778250315566330914218153127208079452676661754935442227929033261394439647455162331283320490853182962111949927636609250510873487441055121990183951469033921205116090636905500928099919796385396580706262654976209038851218446061619146583696393965485922449021061231127601882259181787277300118073627308680690555577964131640653829212188848467201617352030623194998587943793736296645333848980127965285838478241445380014250742163625852548763342649934839992951265793106735518991952045421264015070433289117269809311470238763615918605653658727817726167626148165754712320213875983057191681043191437735103608892019907354720740850866704025297104266507511688092844081917864245230554250937036156959659474578824694597398685451061525448802353675610598514074481197989809014422970150637220003039871383572633703324141842510245960205341604443674055312779758328097633582190046186108523247989520876455923900431192954545042226221607717808758800929227576042156474007530570888262786758732387013339058640346844075118541431970061853665196849236667889758087729386581923117768884046359229625707542214900765791053012270786926523897438435830770515119520931385408384253991778424360717438529612003722870982394346411323263332608533619290834614940387995846385860579169983064982919823836657113922762143839132346430511836177698568653929295589447123903340209479483870414748790223725502553268134068610532541760196797513805589535258513822519391960659014147918632946725288189247625986147380986567025882799119907217695626084465390511788119888728912853998184127462620025531722474905466558951166805623705937707399680557966545171293092321277)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [265995560126508718927524040,295012731618618159744037148,19473341764272217500552294321598788,2476109802223597047312802492752,309520579431803472500273510,1388520222635203677596317286263291862954351,3260969004756775280,295005056854177621121872248,37635663806857926160762,37635807867068273144187,2228553225847157128276899803516,261158970827684766871892351,2228553225847193157073919127937,5517630535910651772382718169798828264805483869811661255059,261154690570570116933530005,25962752021863695313028309580296599,2535592584787088904004961874328,5983536130425501571306705399901841016479463172807168504223,275160580959274943604685319674408874401,309522645575243710942949794,20771713103860527412232169717477799,20771713129248412454085742837117353,2525686645587860659281306333612,2525686645587860679074663117229,3451292822257950846874852203069712625471572212872921271588619465634232,1393966071437825365387176421834016080835011,3773395991840173693419877052868,51428270734496146426620453449330462180736484348451360683504082,2525701153731020000471966134743,6106198640188238007860430002341828932493088484388789432809,231612340970130409393517984703565607011090182543402590750042020322765239628286,2951385677917973046629559022079]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5760098862371551263982804942387255527756130984963731721092960765734118015239592929725341053566635700636447326933592031136163129048645501052317303115000411055590226289198666599497292005135603205842161165028150056215440133254708074707947610558995646661626934061964004336817532982029664010200934377598028003117033280322250924719581810721624953915497463442413140994169440351826720470781800400103531386122880052180581939758650340657790803961812723256315045398514284866950187823184657268664753597018328590372051848885948119056234753617891991003860641793413157154149444812078745666822710166095456674395551538882253215315693656680456875364026971452346605161630586967026321251972229312119997665276728353455729284530738085464066924166552587739107316955435640404157354299800086201513566411513348360990517424845360960752861710316422973774459088415497841329123598550468138207852125114038436621397664970618442735549369470236593477959417070427963728674408811503473936226746754496271025320342109743853325538460966482136753975691631352356607546009326647795512398407113395410911214212039573633156718196437295826460535163026945468492338463037942541317125196062670301320231606260610129773532012372887473311144485874090715346223610849452598571451222978350457513657908439911752283774686687601329450053248256876227643238528447236452072860990237937136827402198883004802880404873745919530739137217239935417235742736711173777656844755166373611836235659316629084188119227082359643927762908683509981773345812802984019719330103519145320660042465401284053449415888101573147756640920000852361855176355927109522937811641412263031385583776436306901565426839517381137698170374161558366007174635587878248911238453328023142931937331974494176123567483742531801095006981304868227067395429115046479759595559885788862537362081566131783839575216112142969194127391930478235531337778196771419972725089881675918990023371448950882148177232130571034043057688010867410435990498400401291130319061194083395742157662427061039640099208432953298247320041982139922935668217199791042497020910164441496811491713380953206630132629320550970776416336506376930183808082687751449506318298939020353069162001743293202401583190795517825968839094777448680709615972077114135171817219075642737462789719943216945362564688129387194657972827372190219729861770522481353469738875051554288511249940053690992063327060209567906493105814345064278281814937604747870096171135395429582887552885089923869201853802161386190750237155682858488489826736326558216804695452038949722625593110463649069739011519259105415987014711458833104591866637810704329858897049680442362609867121243466391745599465281698543549797938581300017412905954872477043414768078782872889694076615571436698473281094760181489358933887216727207618798601825485190442367133956769415782832174624603338937391301582157599864356332148953085259247064012693947246544063817936716437100)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [116930613354949394110894572500574019953636127257128,308311358410295443220345385,27585225991437814761618774327341611,170161873994446093104884662605880504880,696981374102783336584288458179772557341372,27666078287756978340774833254183631,1388501613280013020013737289247012074173142,3451292826074526796670710773847976207212977236458470705124600918979415,35569538438201992590168,6277865081721872185909586697698006012002004764973012464622,3333000207026238448,1851259042053538586080511177476356000625651,10176791150870344521122152587371684145408384463194276017151]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1363238444051979542909728726048654376855194921952966172520917502348717073323149360666431661214475831664833035548316973226782091450382575154861062211288253766458858563701938082545339625485451871306491290081067875299961262043408716904081612194912468684005635528155964322263499782379825785931491777773717745351244061902638214739698820443151475854677266308444472223766340988437079899288093346914177275527154572491368493193963394016650631322613646037217477784191160824706990881711460076861014357070078820266240988864163791662011820058407706231436825152082615603660084317351639017326032827473977028728332966457450045964117580953954836604252490904626711172478400372251547876958674633272078497868877462372278089027652339246167296303268588140240328482719711799529423592377056853405378502865394607903490633341612048263506324800561679547040395193790472812198580434621689568607937619647386144778582133803562828192590559466316334205811547687068297671692060974720116282720482247489048754327313304360090605502663583819275735657924689216105615746191739547866621467534513526270194826210160429407111443182832374113000727554690529406301914724726629864856399722182851483502565601180169440250418701263859428557543010096880658445483141579641255269984942238454961931961566415083912906486914414411985706257123321590274989630819660552697238433087576513836769371695948857488275122591313310195343695788336881573996948496388117698531000334904125285944516324886218019701499918447780468477964577025227763622056011372923290314494819534448909989345424328790440073824171813182815808735862697875011783146278741151351609216262010346768640142112499397209059183614256969713236359067770426161467667160117418018532067621636872451936407685239611317836292144532829161805616179850092065362167270494977784096087132645315330502165170039054801080569070522538384849119965744404994161442939678425167378166130766795272892998653392256443019004205959781824189756951750955687400073462913499457305301115233441480454039791377626317373896696807535785475875274010388612710849590615497193410777278566066164181053541724692259880134375369803838644869113980879790301293483436131233763144099030579652524217347584485921064961171952661775809080684340706423668648099842305704277478178610608044545449003428007397393178317283385670969976731061546804694124697943005019295072524704197804294274660626824813625574292586523565331989154875470857422959039896105370275925952679787214620693998233000641207589755561345600457092593625887622311546663430863613005113426784026033644070694834759554417596321692570363041057831740523882993852452915116907886445072723599655300868989395728701528050124534903321611294530693519871951072457208688559677073049377943092758420444062786226713563958522365193470097676357254916056923694864104913908510417330598185049)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [421300393342032022331987332827655246774118648979339861321579508752,295011697790203145453450260,170161873934985070762307389259826377752,3763492480381300689676313408537,4100212171066924124448875197466,4594197233455871009,20771713134087657903736380098130979,309522645683371894986716202,58441194852920746947627,169494825839856218656144220957476434989,696981371668616879535610481117577068819509,4120019209924458653791001523254,421300393807925632531269776541558727866155180782771289085511349303,11419370059213399892184681947863272733923816527,295011108016880720856888453,295010370147117771401082015,2535609512847940792173610349730,3773381483992360453135567303949,421300393807925632531270075993366716621460886544558163409296831923,1361274370817997264504687130654354963314101,170161873717110042143558576968635266490,3405132584229156283,2535609512552396486641613518271,560817237669312,6277865079894995139247287602764854073019141612483558127053,1897368296564417107248172605306357806883943683118816280360123970099505762589095400,28272990834497349208921672896933265374181594299164458007220656886989207039]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 88626935331735769630313475172935278670825642870979799623375651863339631495409267057312377753203315942579208144582810896163722807747859976979633110170774175981016076412069426591346659224335784755088758045594532544505288662360483204682573739329225877849152354336739125096901891389716153056640496545891737383515178846442896239964684551467819012951567718673727126093738454384403140391367954888440358545124042691930297652753388536182769659552540235800396251027195116613045550336199718170319003535267515891602783362405175462292014306437282080898135217815781095705104655018138885847201496267396689113854869355956608216850342626233357120321733511999245243724571016081442383938840072270775409242922580324629984304236273970205113787926423721557173325979429634424496312090680011539109659686741220990158108732966788868637853067185675862812494443647784847222501184556967455864690723674149784821517660200719410746302973457583761477849252156082884656356213387145243971062914184386742777448394071346472790462831851841225935527978443588558552570162220514692190696808242943045079208115719206307998993430541240897105928185718431856624824737715262059374176887124531109041707574136808588816236497330599157803469174617808074475812541264151285340157375373465641392414229647277404066557017067145064957813016328794694749826663344309647594420823966084321562912054624306736351564027176768701995744228700745723775585325233533127302436098038445628270690097770615889411825660585625671298874519041159584534325641995561663185987224904697069564060047627398022336910979001985373054794680171438818824610545322047830392731378389766823831194135782937333196695810555146734649879620352240719495850311592836084186042442107092118365626740067239006290714927177910010351431838983519038194088281430655504752492415940724035199544737016751459663709913242520985956074713369506791330727905326744513162194911501845438039993594561558763743453130561942021412447399345280334942276621011128081292717213888841031175300501928127575845778468567656669807937367159073225363219449834715046938169452411744832116773304086292113546952598543379400512165164068876089260831341040130268646641995758495362836900010085512625699855503368257100981407794882067040331054248659364366968765784232115870641015180215175328999363888543077442232705095728085442798115275905311355548330892963022445588281132052995189099192632246668658861357752789271650040353227301302413021385109462741543410940814911809448519191371981412917208310295090622202155259607977419215349863458531745389997016295296087613831093593235476067469695055242530060870832867566569077546335145688829063179360250303841169033856217594235916907075628014372345426878026351599550941942797473452468835824811239077851243462921109559737481179158990873477515853763665964319974284717433040328563090840914195137085639859061562600544160180633397464787936483220123108918302269)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51428270728506546939852267644233243140465596143420870215480857,37635699906023689303579,51428270671633305778852519533477504675651948627745653762700829,22717160465124173262914251029001766,28883300214535773545686455465162304,166173703189609294426126588039360656961,3367337157157936372267916506815,3525801946881099906468215404224,3644784443315543669867396904646,25962752079892577412450061363230413,6277865079528772252568435620179865596885493062736781621111,3763488852275532122107911190392,421300393342020044229229292856972436939695929331951437883235252164,309521760077484973330577384,3451292827280318882992127886056480895424588800154149389484397500938239]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2369169372358604954290751445048697228390146970206142785283936016881550120119113523949596212897997143443160604241488801159686678302522966536293424406169206464207440526503626828737917318299937857608596568140865888949123905811074730673539045218066192727441779608098313845555434227450278327964743146575710832145560836066820191972215923152672138861906979859166255961684900851065621048558541424895902168330483380652476062281034432473170949550876251155308160081952636193468375699505532757183268933850094358091072135947087316558578365244407901276649737696002985408370822156615935505926812379263164944814487637839128955560059084427203832333282711324062285413183771418157192522437161751504547369178873858502490750941815347913003873914990842342506462628967449963074315253426815052219073822657016167327495879817998699028097607011810461801701582884963569774052181812439153352853840582850319539529200892312060801317321170917941741009156045902333166446492662565845872209808325549261156879242967217135155088647468418217623176566686734012098488021511277354148169539703447559009462062577334299534800290064642647404483456762365064529392690803828635309569712639339452974244515844524049442865798846380558218929568044908152113284331976188781394160984617319506735165952350137635586010525761970354985852925223942152627553132179666645267233485493149904620062669244810297406824189726592361495864987142660172074807743479269933872519546745966822821798636696396169628662285471733962589625897529517066821860715622668815137907290243401902621091464355330036120811678868558522075498986148244587058053707290050157829971977902888678871795858587712790284776523844916007118680670324932174337329400869517509854809652060888713677126421502687536115020315097980892348664498544607289661004505590342778875981532231985470946350358840630232914310136975513432164714882770262721680779858319155636112311226475803199658132214199567772502083600187019266231523531215749956543496617772919971587802623361807949457447984787494578020263243157779933578360438662591215812518584253216746583652173597567818321581768356922330543377457957552701251514456935239124134506330376217717945373366474919165471304315598020541965688670311255352290481164349974579784829496004418317630467594144832256832629388776166305573272350458730788961590506090378347370008317428294377616714587741960802730608804034049898943362503545527508419213495458888877078834657366552834746829818628077023197726279795033189727283203587152493561312861946581861715457024988176868574012660967055002689238365370505423540077467287742989258824115715802623999278942792329126313204051773874473767623743641300515375140860384435004259770384996423578873027281833910424678911928204105985029074118211906919173342358280336446655014991650454466174864689034043698133223660030516852054520821350889349458190470271072)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277865072220862521795364161086176134462109006302751635501,294999742732520198994540593,82219102181575715384775153772949436261117045389363,82219102023700651114921542552096072805009541969976,295012141214655439283828793,2416739460829880724130621470779,295012731618552189046372414,2416677796463207175065404618816,76337894800025359273888873720061593059943321926679964513089612,28883389355891336869634971273410640,21842746550680366233685,3621195402294605910,327668424521817,261151591571659518334744666,538787542874206,3050424501049752422387882276960,265987294813891301225674849,2069037098021378679838680594260784024795240,15254164748946138554231537517639793,13738544065498457930364320006780606677332408441,25962752079892577376412467714373755,332092512811132,433248119994493,37192617700917553019012,272040188702045547884984453,1252388665944710725471565893497861246728330,19797969280835569518417393873238157,763336834181757959574737878509718359753561838717122703,6253255345617897836134590986923575437894046017713904695465,33208084960996975360171,35569466310229545760940,460792502717740967343929578843065315421872102966890562860813007045,1941268920331401139311893330118,212690840539371939283139993321193486536,464029343234249,464016995137738,36011575443127452580045,295006827147071980487456975,3909335605877946578,3909313611885721813,295010368921859365391841496,3909388382436473051,3909388382434506974,3909388385120893153,4017487970317318371,4017421996933462246,2720464469087762665,543190959208683,3909313615106947309,3909335605876373744,3549128999011891442,3693384937729833203,3549129003306858741,30108635455094245341431,3549129003307251961,684574292339903482514606141147427107420162518936141378715708963067,3693384928871463165,327677014587647,5932678867304375527310985409290470419794639106,538792912632068,538787543922950,464029343168775,4197618765568030986,2416732202847744535641564789005,4197618765567113488,3332927621004278033,3333035391398328595,3909388381899208980,3909388382436079894,3909388378676410648,295010370038993982719670553,295010370147111172987042074,261158675986180504375539995,19960307770095616688269352877472028,309521317409705596817258781,3549056431244458272,538792913156386,4197618762345888037,253900693057180352771143974,20284846005062992234076530401065257,393660598139178,2792522055609628972,2792522055609694511,3404848873453009201,3404862071351163188,3404848875600492855,26861179837974454253882,26861179837989486639422,26861179837989486836033,340889142704450,393665700837699,2792563859868563780,464034445015365,3296967002833238343,2720464469087959369,2720363298985621836,166173459523378544448469696753676826957,297428516934245598341314894,3188794843964258640,1822441184408178196353467169107,4629964329794419030,2900529283439933785,2900529283439540572,2900529283439999327,2900458905568950626,2900458905568557412,1584749446703605406305039694184,2900458905031948651,3332927624225503597,3332804475701967214,3404862067592542576,3188689285478365554,2436561009454662877050690353524,3404862069740026231,3333066177724299641,3332927624226421116,26612115992504192394536138495113598,3441027209422125439,4629977526081436034,20284846014734398791044142944172421,3404862071350638984,3404862071351425419,2900529274313128334,2900384138241259921,2900458905568819603,2900529274312997270,4017487970315483545,2792522048093436316,4017551756753844637,2720464454055377312,3296967015181269410,2792359320372525477,1862040760768021310176846821801,3441027207811512746,3440890868369668525,4629977526083008944,4629977526082484659,4629977523933952437,4629977523935001015,4017487967631129017,543192569821626,543192570935739,551988661926333,543220756855230,3441027209423043009,222465965343991384744147394,261155133346521670568655299,261155133526670053709986244,295005647204031185825708485,295005647204097173703244230,27747218096864454392263,295005056800169633320155592,130083280787847178787715108692435880935307416844747,37783111678449780799948,309521317409705588227324365,229723652944902799149251022,309517479982482315373722063,309517775202462693835422160,309517775202445088764475857,309517775130387494726547922,37783219778036588034515,309521317301597208548686292,309521907741557939702282709,20771663611648759644268030440978903,309521907741557948292217304,309513052187373504032684505,309513052259448690256656858,309513052259448694551624155,309513052259431098070612444,309512757039468324679858653,3405128185109559774,228505427822304283288058339,3405128180814592484,3404835679313476071,3404848875601017321,3405075402644666858,265987294922175630145370603,265991427100947726281357804,212794558642941571084335597,265991427100947728428841454,251482546378114711788468719,268409573888082164520532464,268409573888073368427510257,17525487604537522976166258582239731,27303343170230489758197,34831632582670418065910,30108635455098540702200,267204780931709796950391291,30108635455098540308989,552013628652030,552017923619327]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2036908487348588041145584196569995007477079957533015653326479254767401944269742074042310700250435236884350430994557998031816234033360036181911055950499284865651650893314044103100358611754846031497338596545976257352907930636436627539575799348490831889306764140108682594788760747777273154944981984585672296949308229214214623913761663831298926878851963683913961878389758732495225928580679057961887537118493910390917392024577123260463947826201071472065545714282679215553322449706978633663666106824751043091747305031775331219632677220852114553684057279129168931730915353058112170235594993291766087353401440967823283607232464250679120813688529207791264639777170398327418265571254596533529648307899129342663795366873929758902278833204645505955000252970777255624196467754307549606225762124697441506549746508757790426429461910894873795308532077807113763839315923605666939109878399050203513518905084494610392095384757335929833463702752727367525204913943755557393175721132309210286863901710169349481874029179106525638217878846091218354269047055792678933498588950976437593625670287956521398938714018485578462828952656769845284278047454481577861358165752247076440285441047538636730764139476087578802759546843559220940285205364476775304711691560122801655526138014469733132259688226796426893554541101605657194209768727137173785042722071027015383370362087457212653004639997008972674062426780656229490252829941774083094475591025602838633039444457251367573995226697693242385266024503099879626028701608940656605342387627343282199282492275992466295438481743316341954598376557853256599710350495130803983449302647927395531442750770671386044952197034557996544328963963258534795775999487100176789380305330319630790334173838492086251406915927678565113723255735799903696763988478749518053329254926136354674313036164318268935347643718491347092320582531325970513711273431696548074215647497988950974941540974901513111319098132766276342839653687748586260664429522169090254103516216034787810262869984710113759002197178541146735664407708377375261181456432991390162901280190283488873627064739287045474816020438279442683270586062439090092020924955816338363962113947250494940189875024246069590945415250661878532234871036972966649552253937481233687946728837508194459727934144421359079286602783252589954723582166841568658827269326674372831637031427970663282157158148293054705257819018347695042291423049117085659705175375663742051780981306076680168598302010830812351103193984146592110199726293078597318105236263390303067343568708890318636941270018768574081892345201957782468086390576009486617279875495351563103771651821939520695121929620247335815261469728370669216369893245340909176841536998739959796198285991133261537203032296869386608816646549295600945252396944069441867302546181555330157780890482619612263312815195187987493785727340676301084822412714981929452623833857478152097978521364023222438673939743708415789950627167790830463518200708558845883850627248419038797716470353275284577898791424953458669726957408600770141260278869025494172965495581183426040013343248889720563297580644765674834526067185882641900449065670517870753416866229010573079222773632261764394155389830215350150599974441419754330965924147536233867890495767163478517969734227457162580197221760084874231437615347134681282985085747820696844246568252796327682191734082856837416352159665670570259938703270484828006160785122189204250119516400427609268653579391776319850369939719898324955275131721853798270233809467179197814651683744446445822877999284756020668152584513175236)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [552017921391104,4522104459341281793,285334240503034159461448194,4269929247278512644,4269929247280347654,516831403194887,4305958048057801225,4233759698275678730,4269929244057287180,295012584026615990945004045,4269658764196854288,4269863276582681106,4269863276580846100,286545526587043738820196888,286549955228785302863788571,286549955228785299640728094,4269775323435252255,286549955228785302861953570,4269828108046449187,3188794838594632230,2540322667446680103,2540322671741647401,3188794843963341355,2179001769039697793960267758126,2468265085219912240,3765255598414248499,3765220414042159669,2900529273775864375,2900529274312735290,3765255604856699453,2139341748600321390945778547265,3693261764239571523,2900384138240997958,2900458905031686729,24794892297952102758987,24794892297939217594957,24794892297952102496847,24795396701117885364817,24795396701117885102675,24795396701105000200789,223678138114639618760292952,214005550966207424289487451,280502669871779273676962396,309520136601859309996358237,251482546053851139497540190,251482546378114710714727007,280502669871783671723473504,2540322671742040673,3693261792425687650,3693261768534932068,30107626648766975490662,3981536151189994087,3981509762910927464,2540126954376936043,30107626648766975097453,135596509685301224903184765609305324145,26861179736819384498804,280502669871783687829600885,280502669691635288582142582,297427631382417280946879095,297428516934219210062248568,297428516826132819005356665,481642737187450,3981663682461055612,3981663682459220606,3981663679237995136,3945494130235161218,3945494157615577732,481642735614597,3945494137751353991,4017692487531313801,4017692487533476491,4017692479478250125,4017692487533148815,4017692476793895569,268409573888082166668016274,302259497161586142177213075,285334240503047360043432596,285332469507516692287601301,227304030166014491901704854,281713661005971689616751257,4143749286165002907,4143764709392562844,4215875087505734301,4143764709393021598,288967807336567047101921952,214005550966207424288570019,214005550966207418919860902,33945342142012089973416,3134881389465746090,230931693140550127528688301,3711348761387055790,288967807336567059718847151,4215751927169661616,3711403721937435314,269622632606906276981488309,269622632606972250363509432,269622632606972247679154875,309520136673969689182354108,309520136673916904034286269,302267762383909433500449470,3711348761386597055,3152834207538494145,3729294959841917634,3693261768534538948,265987294814071616837630661,2416686261009979831313793170119,267204780931709796948556490,228505427822304281140050639,228505427822291087000517332,228505427714204695943625433,19797870205722967851824703669189339,262351219097215336421571296,180149575989614603318115045,538792911583975,538783247907560,4630239227298986729,4414040056906136298,4414004872534047467,4413934498418932460,327677015374574,327677014457072,327661982071538,393665163967219,340888605833972,464033908144885,3981393199377562359,267204779508510738827098875,3981632892912417533,3981646117386992382,3981659301863242495,4630186457182518016,3981641709677198081,3981632896133643011,4017696910007614212,4630190858450254597,4017696894975228678,3981632896135478024,3981659311526525705,4630186444297616138,3909584125302160139,3909309213839211278,3909584115639270159,3909335605341076242,3909388385120828181,3909388385120434968,3909388381897636635,3981659314748144412,4629946733313407775,4629977519638985506,4629964329795468069,4629964325499452200,3909335605339503402,3909335602118277932,3909388385118862127,3765255604858534706,3765464512067812148,3765460114021301046,4017688098882206519,3765460118317054777,3765460114019466043,32173914188804359437118,26861684241140236860225,4197792511221316418,4197726519855430468,4197862859297274694,4630212847609854791,4197862859296881481,4197726519855037259,4197854075283454796,4197832090420263757,4197832094176787278,4197792495115189071,4197814485347744592,4197862859295963986,4197726519854119764,4630212839019920213,4305962474826906454,4197788097068677975,4197788104585788248,4305953663701498713,4450068853925100378,543207871757147,543207871953756,4450033669553011549,543220756659038,194651372802360576362462051,194651372802360576362199912,22286044954975147932522,310712679784986916157438831,4630177654647831408,3332995813542214513,3441165780369030002,3333035391397411700,3333066177723906934,3333035376365026168,3333035391398722426,3405128181887941499,4630190850398174076,265991427100934532141824893,265991426992848141084932990,285334240503047353600981887,285334240394947768404556672,2476107382894164710101504375684,2900529273776126853,2900529283439803270,2900379739120745353,2900529272702122892,2900384137167256463,2900458903957945234,194651372802360575288458135,3044734649991183256,3296967015181073306,3296967002833042332,2468265085220174749,2468130931916422048,3333066177722989474,3693384924576103332,3693384937729440677,393660597943206,402469310053287,3333057393710480296,402469307431849,402469307628458,309520136673969680592419755,287759176700890805498821548,309519841453954130643532717,508035310173102,3765460118316268464,3765460118314433458,3188911412866333619,2972668238117616564,3080825021809441717,3044796200899722166,2972668251002780600,3044796222643256249,3044796213784886203,2972595670350183357,2337513710559445538330243382207,4215751927169203136,288967807336567059718388673,252695900208876776013216708,3044734633616620486,3188920201175382984,3188920188288908234,3188920188289825740,3765464516363566030,3765464512065977296,4305900887143365585,3765464516360944595,4305953672291433428,4017688111767108565,4630190855229029334,3765398553447906263,4017666091199183833,4017648513778924506,4017666099254082524,4017666099254410206,4017666099252247520,4522139652303305697,3188858635233541090,3188933395314916324,3441156982128524261,3188933377059732454,3188933382428441576,3188924613448317929,3188933382429359083,3441152570391608301,3441152570391804911,3441152553748610033,3441152570390690803,3441152553747692533,3441152552137079799,4161763684406017017,35274102256442300447738,3441134978205760508,3441134978204646398,3441134987064130559]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2588958094261562835410861580834968940899480251475639312828505525626118454449442281657969206575559608874764403144373173058689046365052832882076373863314870618609174058079167992204896184473514161767342246187890987316328015715450566188485713827141730821569872903148302980847032547293817126333203693186593351772257057089098243067018966832484421248233250671022343258748828402943005796194886798578407094165089531920111040109597194575568661058665590077311654799268602687170961309578971933872932840576528049962588867703695610543332624048622324385093234551071140729909284854168520473115181952775807836342296163055644021984550798418719364985741399218147095484487300224027961993444123720372242484058050330495211906170238101749929017450312972612114102727833709719195060599722366812638194842309197301924073229539623352976221999802366657031997950496316191305872906751288910124902047664748099842879501390360352794282120640038596653948398977876410041804859051846064686777799409815238127901866678313144154782405740441577747832375429606522778225038962386571850315084874055681291303090700480406218734545728279498255778338021295780490423578802737755502469385898624069784611369711383666153093634507995525934971157463235216009133631162895550879153231714057540797791229299595140516153023925645937639296040402525848651118499029134456030238422005459832739052448630471436344088289721707025165392767966786866427696466977479603894720951436053401580559624147584036681447391464698387122477140959658736482946618770868820538912114294603675710793663660104412382600682084361017421182491835504699716141898327034467376217724135247113354465263546327590548239078710059258904150308519445913644482750740575299016724296126705295161289866430700568657763866572245990429295706313367842190546078993593312088908458380111863104039816447884710528913978732230077295351071267556286890110995756131674166172309414263647337906737143357505116302729400733507777513580762767460728062675595088500029022536870494810200919833191269061136917992311157780704272915986667221690921439401670131376759550295124456490803975334043336558361994059827447664672356664816490018275777623607401085601642539528688990443771196065077328504074630946707892007050915282783002973351592364019555770793529714870868465255515387645824467585102315815584041532740449581210720217799614577049313070550731048179154535539640607629652327728506472643674550347657862853259081707475821010690298416817645938218275084677057253768444790996474376724978633101034453955478777349662998315667493845036882464212095395006602324946578056032360301319997176486379552841176697010688827688840740559896595304502203168021282023738657770600500812873347353080124014598064346972913867771084632721558757937921844286638505813015815725615040114186665395381140805065950976266339015901364423803633407602328023760817972345706858527322763174382641170688708336954014821361634090249338039509263827722799002365986348270524842592831766748444616098975894499595319818874602142156846010960644116022854372196779105395322871662892796081143573818350013412578372103111116584779160590176254621018188985166857008042497339974329865820885806363554553474483099487390550126316639149550624386345943665292657043384860542223762651567752471541886637262491576954198737671667806436500371730053658598014920495207777671518654322908654739765924536932089553206304067350978945170036596600127346669248021422434457833748913808119461904499749604200573075438944756816879003932072055632250416101279835911305345033337380704129058614209496440650471767536944868795918953787301093424877144346457583967430042153577085352300020114210428061712849897475455994840974313458300159671760336835548200089325552994455095193588850404887848924006981334599127916257773988310632343300469766595456722409855234839479965202870119940129169743002864869204092183494043868776221012385409640579812637589193537771150466984823398258544487993465671254392440318)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3441134961561648128,4305931677227498497,3441126189897169922,3441134978205563908,3441134961562565638,3441134959951035400,4305958076243983369,4305958061211139082,4305826106662468619,4305896488559983628,4305896475406646286,2436561007091750084027724610578,19960030432842518935318679871831060,288960574339203587943447576,261158970269240612908383259,2139411874859382312565744090141,2535586537648440792181857598496,2188929472002606168336065117218,279293744088092273029692452,34388009956585591946278,12982267460147251430062648569314344,227299897410698060177751084,1881862307326966142293371599925,230923575185978641084136503,628617437096413976125208966921281306320816194844507193,253896560878381844193492028,253896560878381844193557567,309521022027578026697702465,19960169120815644304629995424496709,178940503226575527728790601,215210638998255837792582733,261155132806010540784630865,2139339328978659500904604515413,261148049256180663871880281,143569605772624238988365413941470870621,280502668286327467560156257,89161457982718273548535276255307956977545301998692,261150115507762287208283237,12982267469818657986979681966963815,143567333845580147722294597092966448238,2139339328387931393361793924211,24352170440183073258613,170160981231656687144048347234068348024,17931472532025100451799034669972606,2060181287704068120257170521216,261158971134057100184599681,2139414284445511014554293714053,227305210361248067991780488,261149820359863701973777548,261156904197888751336832143,2179035627817570763241108290706,538792912632979,538792912632980,309516887957021398518250650,295009779653006064391699612,267204928253599367701544095,32470161141624292916385,295010370038774063212280996,19797810808792143845019493331156135,261158969818808070590872744,287757109908769475543448747,20771623968550035493797628031810733,2535598631334360073257549315247,20771663611648611601989458031819953,2535598632218290350603868322998,295010368723722972020096185,32468071220708540955837,170161468177813165923924059079623654593,288967954964510066754927810,1742398595352313489824309925711480913575107,15165900695090572202071140444275536405828615366,2367204931050850553443844570311,35273904049691459271880,295005056259511152869817545,28188894899585663483083,295010370146974803480034509,2139382852079269301783479729361,2476109802223452991498623007956,309517774391616823043767511,2079954477524385385892320918746,20771663609228546569633141534506204,2535603468218752640433017273565,34536322565486465268959,34536232504485276040417,2178967919116730649118830902501,261147459050506075830664423,20284291499814528761914532553047273,4522067079435599082,34684058707055683255534,28189777605112628100335,2179035627816958242905461046515,2535552680641041085551486450935,309520136169463166354865400,2139382852079341359376980786427,265991427100947724402310396,12982049528298380028404998834240772,19960030464274294592935722260118794,186104982232517322365671068917446622476,15700601272223643342651373571021609548832062733,2535567196014765604528758209809,2178953410826303723212551109909,3923562772885208170331044251327763019560361603207226604825,4449939106989620506,20771623995146403237001125813042461,309521021757291681923480862,163513948826649093879038051512514002209,2535523666421370264075031690533,284125609867331494414269736,309521907543375366842170665,309517479982480116350467370,1891725927923537027759779462443,35273453658931121896749,309516888839801699788668208,6277748302985860976326939070158833503929437670888553200947,78926664255574345378931531313051396878791235222838,78929295988545639186790404301720080287332014243129,2416657242362676021826424552762,2069015164136825738992925721650736446192955,15253837913429559394656975781248317,13738544065495780246155582180547462574132313407,32617572777710674951490,261155133094205713235590469,19797969277208054009418049148829000,646567599180212491149646951167087827082226424518688075,32322586938345965370702,33945288105411483811152,28188894899585663483218,646567599180212491149647000701614359972042228929543584,9411595118275152737390557459823614814727585185,332092513107362,340888605998499,41292328006618741536157470078824465561590442802601,57052431259811711285051022803407956670926461198865071017180590,70000367894756022573915913568329323775148643964087252115018512366384976062053208044514032085776350660,1897363772883899409919725773569237147600790902579365857647267399733310684494708211,1157163764485358848365051287196736717140562780288316700317945452704374758830851244846257683966,27585225980556744479288753981636095]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3373695736436746307860044775071112928222291915971538735365000854266484066370876024993602626201980258101945579705734451354571239477003552283991481183329120827343043365114129289576061418193386338834254200507045183978302630574148665895377205496916455760678144322859546720344527410977992201560008635074167985569889685156059627283043276887826762561592085962233482895037665126843971827727098753909554712243273760084198945027826343531941201899309297989821003289576957377588917619368342324351347504513928003054969900059866802103562772172313705671779805029654994403954426603647061376017080264696506497926061040488498905827613133362238413811792614358872395016939537033449541687145410153850422326222310270930101892425919452174451747861764629829508431380043002450459007824050728521998402952636280402796376370259669863391902066345898177104542674118040750801652747345488800015786694416866249459892843359067240134233720990152959298820131213604903480302985955090517502751256490457080867080222826479970714437187352511324321729232727033930737150906030953702026828862614283701023116344767860720345293033180724808516941253173317507953559437352038077432691654637866333157103600286924895173522648419604795439755380755817578093854207700480758953238885551867562542897787044357589870919688405618819806167024835648745757648560265777638462947919854920561379673637995407812870999324131907506924663253906644076735827733640107342858872930218185743130984645483835936778954097342821208936595643489433680021866898585019636479075227670148037156149728751627249581804953212186434129197232157838802329902455792894104350478312912400808559595955023813247192065311399968735124441735404956758661528671271541972287765446071658954996602752551748281426340402910689320263215971898512042446954868783172098664225061981479047454831212014648422074068250059584556725510890974439145725634572222785196299248691806448598871033500465518347571338316616630902405415498640312880953623832835058121301394637610790858697722328629427668994180833420849077648574287857243011667878038157820760408080594917560299874593263924945893199215254601193106939348761384928338948158060991807954943516517299368811738240248353091897115858615334347220359269374745893476617679781049179345693889288544509231515810075187166863698619182157256328341352895458769731705715285922993966600694782645598207115584773718795496454421273473950042673401962470352950637383104990013894432592661221870524760871829162296319663406986925900155554692302557161433146968880469669374275738064596806110890407051263908746482445180660919486522965309589100070518307758133666546312329496608177390320071346891068507939915751504465451555534295419105287934241519434563155582536091274371258293807458911130691959948079873285931013753845754322233034837809349016671300942876540206454707062283043832915137355121485150344085578269086207326128198260966537276803505519830911124141674723738297000239928562501135600449070181763184938223899594613075294982432535297560086419160287972194763977240781786697601706863064030998469675853307755952954652368131802800826545880691731137692584114896168672822854855337713481607916079819235041667880798124231879940772621413193152399869064664065684605636004559819073100538631325915100837425121184053266745601152182870483828946213917628735176445)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [216231274312593641182152673674349435292105603362972750542184169541568068468376,83085188219319142924822189584050437794,297428516934113639766048424,2060145016977928338897092755113,383446958546452815886215916871761896470833178938694800175983116048,28558900509164714133691707377106709,233958488471912458624851263858265603864,29856974723800044570442618959871769,156867808768526572046277783571516112676,383446958546452815886215916871760922845841514910973698501903531913,281706577618392367849553802,2337443590943013993482053631890,10385831768338971542009828029906837,383446958546452816982565288445506119511614677485250718768591683539,383446958546452834885960345749066867506753878259717709553765335032,93547078051767582846765719592148222620173364740095]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 791495801314020878850990818329077327893217121758609179880315293829873394482402273616255872609139071269605079953666125790518417309066657188897012847843784613794651233208158315242236907810445386389506187623462878623444450269927587936924449581239772120413440706819387395821392903975099854572957762163538521739623777774031382933218831710194748670527500040835175635727105603502102525980194469423122453745392219045884162502724131515847887049229502162980596585344715220044725940355787079271687757504319376196050299818458894859400449427824068448746159486856799853912936915110818478283207601658169877034168327314870360384290322271457964036714601010655782670164055435451930492823273742113425269740836623212079128032735241676203549370810294904223029753029909561873144208777437556059147848933133834599532882701680234077817010263768102035698938101722234688488595527693286112696822137076962336891381881024057704322219857226596387355329409157707149742184899067931170420100541641709432446982365873859211791523053677611887708766358992053914757645952324320462476707574524270116806475562713252897650750104299869154032498712713027953965631282003837016324147859123590712141890414615546758230732545821443203792498256970058060343120867621425471109083312198780090564475247307938948383099225902283461186251479556159459381014033631468872738473875424051995759214877781976416507621774755517830379056353060850270520821267317358038601993045897156233428988437808350574482018577513714952830767708679093697139558824625239988142699381246814564281189715326370817832858622985293857125064315527644523868057132170331248786431722095592541581869677620064441151939661753392032724413504816815182526230073838995339688124251335544736568181657937401399986087140258200768661811874126225521394528975685450369155240261182374470409651082779441171128627748416381259658292821192234827608465612424954755898982175419559771184947454618262090318141174844321522138715848933547599843304656815885521568680596874520420519527036924903623332907435790610535368937801673669756227743726675187741046219970824606117254015714392763144303016762248391271094759670273685506301062249545376063792253154464431844997513644975150217236511975107994464648397408094751312424225376965269449562100626734494711593184658682765443305650819538927543598208528050086417081290633739413798934485809168917705831414451790402816353822953424196309063629110045851168614942318375549573824955959573192158747587040546316266454630814859086159972912740534129296092063212066507200687300320648961658427168760205224833305951021966300561172200058272571073795194345688084075397396639509886066709688048073528095807450968211135762144408169370335727093862188296964820383912825245791593093896184440661246278192004766669389812719117265304264512711108088672175917057325664986442154654079777434657)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [46807490056940041001735341415009878277080263032637170619924491,2535598631332954807236491755535,35274372424055123099665,1938474340883302670392034583190332042952960,5713804938591313598844646168824448031870149295974337626500,2297877871589615669211180843397,20643228633497298544110423173484121958327862542584912477801316686952626404087200235934,7847113564378030807636852212948810162004630075193984696738,20643228634401924241276955950230770299535304220572033093941227511959670992709826134466,295012731618629163450253763,10151956932135388810852774296193578437441442315921503470030,28558900509164714133691718383452623,5871885100131384727967580436304273711346586986052792644580741453171569827347907681420483752125099556829544946,579281887388080982076516913710459853248834447923159529555372032511]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 30002985589618706802685543120997388347800422446279254478200897204843902696584191629526139632284791669979034540805448570743922338967268966873470237169809566342976946955513658663738956118294314590947325845294285100481024499659534755309060008759742672825502265173331415145762962553380323653596071684759963322414320978012748098273190492525393194831690674421440180454851674968375139306562335479824877135748776212373246738182279977741781323192999087502581207995798708657346059937782685049696328632439427258657295194315823912234708906636129269199894499745177869257431149665896405274308789544819106676004403989056679397868277578349825027147171800559119823389929875987080498650535993662179530188555503831854056243486966805715878407034863042667057528236846783120383884421117298032000094947189178016678430876980407953894252374193628213871122715587287476120986065125193908381905892399053130152020944960355085963796628733052716405657722966383535615473531382870427094914575644856725473160247952499911376267739909383804674696497650328971611896515998238804446239962919700517841468946544800200881825428080402565816301202502919092050704841013502831623490472127824983422867946213350388740881079845664770168523828481657406913676889345302413355470200354332458854173259305449735276734800360632791918664015278698954268842185555754342297355649042476933032885246128608757465034058972485674937585120877944478327806042807485651132240770174866302603506055408322998998199190616916021208100469322492670966166698407101898378693323420973092472081814043525638632699450646373805168431672660286846192153325014837139585461799474914686299989536590042931045199919750390541409798301135727429678801197620584827752256572906213139429006532185896681078911580376990598983275439974134569776984596840119196228447369939991420418929789133406278195574874527501568229007935729189444892775437846114571187473360248738711705556290788146127496390140380307356466428842772365201743312248420814335095193210946024052352417110874784576024734985643938930875199948680566544683365663750157277272805851515065103636760582495385904569514901014778772277305781280810212626333167523123535808061982269391062883337232965422429998566862820392746702415794664389574207279353323205451006267423100393169604262814873439267093565521771725747102378569455749572849063317323367473078636843457477336654166703693897848771631614223822081213988169796222243415266889368769117717986382639859913407450781025520996081991419774149330851340571233467464341121903897076310633249315635077292066160063899768635092320050636537808824539304229029732720062670111335872794515868727453888756918670261490225660655223727019179214071424346088639705571331362012612731246711849303274042973847381794014157647953143584884274716933833966716990274592728935828569856542305579928507020936456065340168207520936242619415136)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [363697689491940642467585307799158534045104397372525199991016407684,3367337155829680722555200914054,2069153403604909313644324564816467725271687,261158232363435673367757448,30254822219833584403082,2535528505667036074293286879883,28558900489821163078004112544547469,28558900489821163078019504096723598,28558900489821163078004110933934735,1203363411144443282389293368076417704149653,2535530924107241687664913040023,1393962748367885433997987246779476648936093,1862040760769246302469631132319,3496093804675423790061449003680,20771663611646397596335467165926049,229723652836768020453737122,227304325025605711818474147,215211524946524076824806053,2535528504486444589916928033446,2535528504485831964019036930727,2179001770810855669714056528552,2179001769039679858728206484137,17710027346626797781676,267203747914057069894877870,85080734083956028926662957468696232623,178940502614072778361291630,383169562495345834331331028656980243177949344041157588,3261533680525106825521222616775436473039002991271818183679]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 20876725078421815599468743410993469451919363324110139006042213401619385829823802484437234656333399146019076091458540513640519358638634419833699106615508715602326732660463123449031252669311952573972271242969406906063985274059651079739229981704221411166714541564244554676397590138118848775485829263352393085691150029659573539349709820692003307235108124177956576013862484168908496818098455137001633352309351425032205203967514161789668376711705990242441722406572588230590508516904004188757448148013925531302646440573390457767479080660615032827171721272386230177339685584725371817391383133817193102712241637387235531751060645232930015499352097252323854775956170336734743247439634221034702665892968012140900364650820544977419810233941496540134771924194724393627164986420369112681002430282755528889130277849492291379420411526603755900343322695020195368167474173897862974984715541421664769681788315477958023408887207670495051059523601501622365037656281041887385004146193498173462211439646939965106515980496022013081024229239795802460155563023163396953617287888867024333548990162546487693278961466750046540601060334473598364241595150381213967289727191548492814928383667770834952380687957688123021619041041401170122461056449782207821496756399424179172304956914790729936649734052669923356504350099078688092160319176526760521200588681004449945577654090828494067762017965842588122852357114262796796078751268379655767131760549101085280703544141636029648854624108723865562885680568708592775970041994636370649795599892180032271935778128745994797728605515820337093310300047547398865771070257175517486025175626132171805430522231802290523690587803325644104088791332109715182497068383524272346848960244115216618020930598243985794860542335449343790585381101364215924244624637050454998218242410789373404958224230568355401153221095521518646053393122786133747952817523798463367452085765404762157445364635030144742106372911968585235311510501150157867138715598001856790171684636056609429209469773510812898767532980151299194584851911566808227692927548020140136571094162901298726083386514208024354613487891447545341654809891538386604478328177347324887287474148207660480179417599103918538323435960970837019643169729083220961495346489155725239196855290960300487298645968788137029412262990929240391847211363827434150308101787834964086939723564766308560555596830003673854772572061656920785885685166063701887971738859978683943872152608975889621723409438446807396784213101352535491467133188484126419269153194964137375031100226367423019141099077990228473261509297784868257548788487408446247854573196398684270092217298017636376619502348347961425250156732521599671241170515817739696821123779506698215541888462834279757875498346034992726329584401815866042745622429076712724002432656051961208448301107587786189147149522107845125965976736502727890775109491128028425205)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [285334240286808576361907218,215211524946524076824609926,62868275123024976572204170,3763492480381300654491941323942,4305947072536495273,227304325313897660352906461,20771524945431133092949891904718277,45677278862720069988275900928869951330766372881882,3525789856442185996880531572188,114633655773,297427631382437072156181983,143568631692001724794939685649423025632,2476107376105762890976389383649,303463109778391991545775587,278081128271184132114957796,2535598632218290407782499501542,182566542401393464967972327,295012731618618142563157480,20771049441046023515519247469790699,37782823236946188092909,261155131941134673973364208,250273620558495683493512690,309521907741557922521400819,288967364488604090190808564,227297536119247087384544758,2074449048183475609865338184507427228534271]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 106284162022120527188238194973550483670211533268073999592734408849875100690137472349018122712516160130599885897333654234346167391747393596387142547879935505593494332341464610968951042312357537099176459274575926924580612710092061080333798517602615088004642128795645315441653344017110982740371189485189182004735618095973894049448796105995377576907565368051289489386211129885467523798631483705447515008536322815065217475619053360327517266582625640777921085187624449233767643670635324514015641957532351276665767396992441864901150652415106798022849159815686563088452337746790350751655732226028681333803910966494558358106866576995932898882089637644057931833784810362806277644665515234703324592229326706585762029547708204952888600963144664133171541455991281964569836539619768209425851974815504842314887428450922858378158989599595687026424178069926249051440774460373926559839422509866641749444617290049882515022908462836870183621767576284473870814342334115160973766050425103877821187938561347879311237616127323203333163814429051409116082455127489181245352735309884824497372090572493307633780107228381213575927526101257673394528782012725444037701011491182278788416485670436144270347850728271290984782405914192946533061695082210813164117595104036509361084787065839792697260560402630906915272632925595608297380218977091388643857608403494258208436977721708391796518222649945624258811997927177704794858152406097451493073677523510310103864319574348419395596659394371136594949695135078653480998569986446472506874748265872039177584454757580341225070617513463628161711472198930322296832887427980337503616073706711501598973737421308341019179926877994738104104852404496861188859012699094710209039641590216504288153152752806608488478641430288130626505433357862997358132073313608282226080484740308500966438728577356529857029828970009687338244788216286154487698735536424942385803574203901886582637843760745140982500787168813434991947663087958371721598507260498410316803313066397141271458305287365568470128564184056094126609652797923415728913315347845883045638711950528019451293583933120388359154380164956247314369594471391770730939619900805394139886339738116592263464425945185529005084892399294602753597961528833660462460682426514041248116541821347304471637437032801295672018481486616388552016864180305266703134779249267952667557105919557076947236925367443312774741230996075651296302051910537403068421682327174291549878927825082874193053133512452257140716054666605937514628922224769391806421367052308075512270403094859202864871598734824524070861063654954865054138404930869120791642163564607332609704781441682185337879130798269995918902345845431930799891082964172411316178447383154113765938871857505894049824980751719584754318053859195005901794010804193501602432855855376146080573634943471208293411866881827333168767080725061569489046698110532892426436486069665355937454890952811659972469142889044990)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [48235263703330463234400479173671653672062548493824,282921259344760264836662785,1624356273226471383263620122115,297431911243254758980142596,2535530924109241540995827779078,236620189569810057298193680805070128647,374188268443402821319324155118797878724493686081734234,45677278868175224279452437480356391915429543691867,377183251788833011460498129314940871236476588332828252,28558900489821163023960917016102501,1862077030608663110708699842169,295009779274655323624326778,309516889110017677432473219,261155132914114527249057412,297427630913871382464185990,2069039090078490595482028491952406785705610,1862074615857860480610784921433,3138925055961783784735226351771597258311190794737257957338,47139003643626540995741072329305439059577468504030,170158709047117440191325819968521390049,85080896432364540968573728845349570541,43391250826612581660370599454992138794714376915941043699730417,230397155568049414695687155027302949130400860422119397680004351997,1393942807513286930466972572878632525907967]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 45184836829463186055137541898755108541350196210946949411524541250491967880628333114352341277231084572284426952270171567956340413173280811678929520965880514995635547961289250074053344111893579542499048698295069096514446721643433567297393183315910175248780021556188174112836379469966438745108750589232495395604685544981740183303143122957394203588131634440641784642987673296102361655837120790996905378846234688895249931192339293298578173640432043919270711458707527870593833933217853982491032147176571496695957197145727629054863885623343977651409164333478250473138227764884445547971524688249700424753651369152705092503863838900183854750870218845210529849566439841788263850035501901199892707345590317654073211907084915554669774564315247863632557757847417234756564939271456089230733681639137517022173493961679640568021363199253137549338029811031177079473250114149684975031748958434937809685412703790455760676581149396223165822202741271951189142690389034865666090194024235585420518433542015136565612551820578233004746486171250704683691130383066790820283947867859933307406119497546016737141927248414063101590955966492387453714231535557981058761641811982877166123855973813429484598989989523941076886636713949010327191132305044208403963435686941880263406919273595831960703692240535305546814736447941353534863888287182970276468245964851846080619621134713005088181673369767834956044776160294138504313409196414751487408909974229321653186223211142616186074497207958157419250173339001496819797545022813711347069516403708233889778781703318293004974565110721094279441573264863595730192703649936287634971687686995441105093547396852872678922412321244613320509722572505877451420091923792502867752703972235859582471133581356774046502990669564149251263771094791697099427871305997706132275145557612502955925783527795105244183983460341904110312734564432996417209708198671502353397635295108009000165007386249685940407268440757699472276167119619833020876644227835228581312146609680449861095104134211023509521118169272810935711488887773649731435875550047167998289690521999826996240371695078883530677054681578130864170866857402635036854781215229216502948801533088119706399943201686861242597892788009425081880390965699360657693480603930711030624188130444391926736476029112472061644579140892392218779284250103998047683403849889307757575582248630663817031991881883927260660727359418521150759961540260831157890740345796150032631482275510014424339145698141507123380709051005673310446689996598601551304921198667257913119947404186511947749209848002677352347823889657099790663788294743867223522792849425551707192150063487246297589062147459257429973640779658987664472925125151286222768890151625237158457200928746860184988683969832432351435503895588970756119386679950434013945148662312691909239001658015485439044847403826114691524571472736248550839632086093927560290527582632739809229996347060551717017)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [27155877354625513441538,696981373615817339210677008224256149932340,233955243335930953367348563525986175290,45677278862720069501478259771905356823085059295673,210649694686737729365431300985181392833660237711893193451144104401,33913100087572523981766689873873363,85080733846266708632088552369308715484,1862084287411306759111644629470,1916577303738237712725997750368848821897695,210649694686737729365431300985180987185468164678484714506118384100,1862084287411919125514053175781,1862084287410189730055487113702,9318279337439620022619416028098549835084007167921560111599,1677097603246044683589486864945137503226355,22068054018656829022738511508687348,1548282624680826644745735370948741943944902460033012368634815711344817530949655737853003581951]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 831158329194546297716521090078968520165603792318210387524476209133461980891372281341150526706456379031660210009301552738208826402856092445904534217324313511596092149347695243549974125054927525180864370749214107416357863178872174760873176505253580869150963441868306540884876065599986412006175894736637809769131562774021919211691531478805562005894175573764343325694237546809851693162778438729330584754161885169660019310064154570045143775505383345494262696371157136502762772096757908038457668516464539755687777443914000374097458134740756540787982219630549640668670231384601805729668771468436778108174474241917135637725031103350825080691952685535388376295024464211508236167355165283642811465236684945175036492832525224022142784343169005026567715920163479837976624802295025906442765278461936029375519043401510422947187461308770782996470638950980547225539235970797782158892108353061264740977893285215758683440871698914339702287660170771942956471802529658542758649148372447612344471349753635082700249057884610002948997717420095760300949095984903406557471575360471281031029183590409434860756716967935269182464988362762545909136302097061160958751862786767418624140746076931704143655569552850645529423075180588699138504417230442677802212920956508672163044053135496070389806997111225824983860389196596527972053397503209229052958306430092525063920058840347961570206132656960807277038625894238640125609395039960000458179123677657860764012141144613837180996692235474208409945593983954503286359556005142904560851898866615695055620252615672583783765050038632545337891578978322673757161462524565601187506128070799303054267562338019187957755117705052863149728956180348063469131525075770157793572049985346580659357257431753017590714513144289292518354805844550137368682714832942463603519954225887119558610193860051489176460741938172997833985854261371192741384091847016248829010004526541560114535060088943396758541156146198016948077433544117337313927493960185499450715913329690716319941016780940942924021979425351457697090010963230194616938640244666356620733298521220509071151030877659949277027092673390324984441423436474524333129115072797520936793357977876086580042963800998962493306686804014806120440580809232479848449462630815284686213510093168641955472684167298044753865987663153908016239884460890183865919052909430939578418627390971445212428588043873334291542707185020849794668707230985938846419695701164598110725248540214293879052493121356501600562148924512585019804678012304727240849685429407572316013456226620411392660105724402262630332029773837616778271963241826577346342125887589490519535749991507090043062368033199148888897311435855825541307419825017582782891935555255668335652972767115388936787734245522904457118666471125271846343053644519127605978464299875928198827295530450092416022829053935901051862820)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [25714074058439664229178625608542462323085899763236892982790817,1881862310573683169057360005795,81488440516912331826547758967668107009205654571688,17850540996659252407963183596751530,146231631844632595875175642670782007980,282921554708838226303339181,1181540140797964283257385003646131569838772,19229903306032594525466783772101302,27747218061667197405879,20770772142470139824442782507387592,288959394504172196780886729,2367161405736433252528250473162,170161143778169461150926210684360346326,1188538504038317881729277807320,309521317247553995839916762,1393963412008169172878099115097922611333854,2070073923553399467178153265887,4197832094177282785,309521907597321788165475043,1279545450722970522794575584202046189521659,204716121522546432317279392719275903743,2436547709794907636436384303873,27586226269962689858565979925826363,8251945478917522665645625362517447894324890433,5620468434525028041922345946826015395317074848,236621487644028318372981568469512670116,162184964378315542895138662998074641318,170160007675944926353579140730567707565,694479642070652368125682205306414360288229966698400735,51426529463336405225562152429926016195631694747210357974551551]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 62694595830771966039027824832613616178093789843549166563886553569775232007314600903912629245705251912087234389967259589220517493621242710169067819041974747781605743986497958423381728565967994236000956409616882972488854457225685198821839234366293628937744561901851695261046107804273266359698753545657706507084212853664869572851071876999331987257990494251760129887808009511529269042286659219019592484809442189975629583479745711446811031576774073646216352532729402932047926017749375927394329995716317056092428574554828075440520855186988469105743143723536926770689592848591649652718644809702671128858812186685489502370490402275222724243408358594826760457590992803671749349038003737485778061438910076251986122601665393937941382910794079846584611544778437434454873380967575929840595767758117237034158360708146443122118255596406564063000461861699294126316561971018084947404916591475082925502374548561801585006585106464875227928409296198263319098025127261522427445153223361902589298713182886438005348965381968653487532688424759399834370682116229418909017393285721114554702446865791074309362390877854047259119133896153261187719567160435718157215329345441802388988432051531085991597898475328900776884025770953309910414715310843570992752212480547179434401154675249311370888823475889321139210092391568906841249836838404424099054804156468840670338198467325621777660877603817043253571046870156860160288586776383593664641787662286864778680091953456265304954288058015528431558386983968012213112862198442650141124126900300306564875054714165309805217810759584884883738047588360011963686137733408364195937654022208576986925796690991071217768788654274068116285565363727653907973000002618976875370638882808389746324248169853193402817139009317715189138253536173866758909122061488144931787731453997197124959470007303682708056521621973506054656670748476702218069260260555737026854433687636311241618224516865466503223352674093401254725284131485031486829705542572551033068754459881092526279271420560534215953088685765844216034663369774187102807623509210313973647848653672909889850761004853759050853128069620616811260931997795213919673787383651938016697511305699415979671141534788904862623386279912286415779845441264684329154723095983155665969106521183392842477902067655384921297296311456345918200130995237442999273446016385675583571178910529874919893927818193423389760654247977337382116725199395529047773200011067548842564911742166135681060929883210830994553264269054647893082551858669824315241213614588629823622904152645463978409503761252053584278480077926973390657416140247921716028548563036477182330345924388336473748968509654509458181157845687984392369677776600437127846119989925576001686350651887929031658634926542331618628317284756665741206648039800028627634995211504536267755514181235156241527913787814369356019976552574677786375869510711952178276017691971253340931828586346377833928455152961)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [154870071730134526129472186684343241772,227305210901653616742779950,83085918415786321121067889502779395126,309521317193286483294440580,122301957820233155179824795504217967819,18823264670040915058189967370767567,84775302320069925134352934378095560781051101760732,1007320886820101421965167302425823148821727,18823898505014206671286427134741730,83086486234112658435523981346211417373,34536322565486463110432,170159196122080137613480484889288035619,30830530401702795198805484865244453,74901998887,103975590020780489202355497,178940502614059584221760811,20771663611641675229852597520715052,2416739460829466498525267512622,2535598632220308038011507199279,83086486253923325841548909632121523504,4215745322583248177,262355646910292372688457040,5665069924922008059497945726070953843895094632,93545918293216596827508197420268712624887538699626,680631866995914133150873128832839021383031,3451228644365971396440667665253716794873517510363698349664596056919429,5665069924922008059497943807357368598968978883,17850659756686621716380199540248013,265987294922151439010516430,691536856232048346562072438830242864877009,47410214435157072168689673856167147255857683445925428794641877,30830520495764186554722439661014487,78929295781638672921896128061436211323411003657712,379072292285693888689317402255880765644435877926297315072498778980953556143615]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 4473847612035123156641601763571959692045283621127158964851610756059356819229101198957415925975185536434745781515942480598524172877106553938670255128145733836966403571262671519197985191540635654294781593541160356998502898920311283718758138827155164337828823418356405938401148656621810796846454098673744264176558668221302489898280612309987092627711906771651416081685725345426681104657895385004278548760511275193091920224581468384807434434639081685650182351392044374216607146729804479241096869867346464524633959706919349877600846066977315993056378900254909897900745920256744013163909177769811077121876636133365467867663843626594989743280895594651745433243904898213481837733871100317632981613861536194464586130757672314507805924710438963180433748584031644275367675593729811236657324227086677726843111732389374219658379272954107669964451417132696896195260458716661963818864228909116983347077178791672350991597997100906020540557764432019670952362349528198501026533385513948079180990694245086173047833318781847772888752802440608475044072843587876233914272790682456623725007026882623283604470666019101981564774589085481973565176594139873307522359595312700129187370379016624079151504961414561106908125252898346150423709623813263155528035615794249325566880136221833626184455656470035737539258806074459280303580636069074300959075589812216072753389061292007625943565179569941923108128358407434953720019401568970649733225251664056842165904156704994314653304439213296433393131814270654321709150782312009736905796505059147029391997718047366596878032524226459364909303958476048127684734087977295779078889108700014861547429727079560306047972629486828280499567561370103682538301153861159872122097435747233688963617200298202043413703774558095677523284460679511080275695674203710532296696510273100680419519156537259501849277928150522848468130819974164138122792843728498427274169639590753344017263394875294940304596556100976677565575422023475852640161719729485344129409659929151905447262383132714565705509858359217832255922417126422454415820760225734598295434503558143480838468659711391273724819810137322308343429311907847854052577164719646263433556199859284208011644374485911143133114311041576119206683246496732110819993518375327075926447780143420667631685819860367047332041417266901199713495521113548120027435703732760016408105469483551401718080157799582419561667968835302897223600295537578350444931975479498115639506400443437382740200547271340755794017243977758138826987130371837099188036831118837783069591710850298821838339586032160851391668424595160096833623047602236578815423106045813999889082777996383803859690026633616077575713901032342438542145290742276646089990933141998393109352278849712015361842739950524146342188472003562177871812524284060433655975452098392044095337134235676281485574513645907747394075172075930726188574675640586174923384195935840183065559552090287455935235419296)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [170160332115212391907878313500628930177,28964152526570973050110250131803778,691536856069581061950432593664956445544073,2476148492572930182280358284938,2179035620733156281831045222028,4060590835221856577763650653837,29074789135630457392782,29074608980639240212111,4129915477421837873158001610385,1393962748367875472442148667154574142262934,866419994676887,309521317301526822622416536,9679155044045136116434819746128889754409291446,1023652446184417002290686210518362219925330,9143986175892785269577515857836467596665769906,20771623995141681014752196869377971,9679204060657520224974373096380028272809299938,8544966771096155615503501239275174347606629711694934743095457015094341520192285478284396411277291,2436527153184304128094847913965,8544950482765395216362215293015902091287894440188455541235648869951555876970336797325306737774591]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 3230489588033531029209181937709832065177951111583499731721526222701216319482851096257205593898800861147184205200238590789951155270820675643296488756404415500608274369853363032562901014111900767332519890984858106375995260700554336254771927537673723235598759081695807258940317015103664653892897776008403076279942096420247721402844481603376515794306832343091951124914690575636503961338618441336213953883410468857206396873754327287390771898417232894244491770093796415044691153168696511858515637691476044371625740107681060043285211697848414254507329309692456026818446588299682315895588133658251871143764473416240723829043650775989696629442535168603773942608274386803179873115622745963845750933536146489813114754725768844834535480675523079382717612488309623630444360989918080138384883300124351145544384889193624045912022497928290444503062536174517642246514310909634868858305597913595248180590076501310444443999177261409137795885676342741063912491121201390283536443978288092713096111397338521981687799456864667979122054519212299443745263690327725455180444655913730556976932859624926759127323191149754480741643109323978348667549898875645637161613469686809468276889701113685258641024363709456390666547272028330075401635696934512949476796256652964260434944375300873648760219928166115598455502351970613039076516176112425107692037350896083913324167546219185186046387565806402085815809058314184888900266285597752836798019336565195539776879891578064769654584922355745824821296701164909926047080401105954136806079045448273610268597039763216349849932873491082684742474979339217445004425745983797537443896301298143722914257074634705140818390120129209808439627237027253384060604051132315230736446521650449474838834828168792572717779131263357846479098505033902234629038777474175071172597300885172060752674974689892991213780319294630351248453574525873257589555698453769539959184122252808878867208930917529017433705268639594074038700181675153251397288293765286353826028897731777926537553223934137649568556045880887775661271765096718021500048913906359537646679585340330446445510631263308247977835766435075633722341100215015252329828485721051952659674274322334024738625555170065433956173137225527629432532809954401477320851232031556830394702932856578237389773875172743630983446252762010600892241254285570575566864681829957588359539459898969493293335343915077782967371016416772950396951725645466851089771110162334270558774855621573581784238028319505760290032101492398497220740325856778392442289163806571225018231436905670541667921682968986241783730873886332192550897440029651008102354746656499150286564801432937798180315887093296822598545937904268607588989931380203096414578798296850416879171693436527456140011069057907767282138973408583693977834764468025120565359057816424125542994197739040351418526624567644272630317133487677476687568994408343310483971360851691930110312188253)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [51428049965332635418029739799192005732835791775666158239371321,3316437139958560440256311363374036579604132709640703923445629829926984,265995560072326963188617289,3486193907448872413047189721162,261155132914114519732605004,19482031696802539786317,2139382847946568092348486045783,17526081796417994928203347501469786,253901430926938898808393828,2535523668783436422144662130789,170160088815503791401106830765908250730,374188268443402821319242995754106145802583549728149689,2535569614457565370476894113978,3763624253295746788246847115451,3644709474417733114699528556732,2060145019929353439854069305534,374188268443402821319810942852805833097697424092319941,29858014611567669525966297534845127,1938453072505124126963317885601132298522824,1938453072505124126963317885601134714441929,83968790560857883665128205353010952274606923972343530946842835,5575839705587795932550346372113817370877907163,98373581988894220216011728645490495762,4449820340674089292,51428049965312174395107107158337154145177763813390975183769937,76535034547454006026780604745777046265535631046353105694380465,83968790560857883665128208676405539518717547222981931212231092,46161414047528699354444614981408874542261646490743931167174796803271971286,2139414289463565887338894283229,1101566312147279249863993509174112529458829710159434212,42076011633560483227668506271505346656825682781377395775590546356295586303]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 682968671392862044769851810085524856913084266947856398109531312470918580843141320284289488306644704708325000498704099361293350532020779097781384245895813389064992359594911222533796143839975800018200631702677715001262157655058042338739051870171196638692630895180617077610427732785974169488379994727458852873326025427528383805620508376568595838630318116376056299316900829540005968555757703449330029622791470799754551503534994930992333637598462107532032373178854959441161915526522905077615167742737051240803683248987122412423259760436619909035075475762851597410787806487622774105843625308661840664714985769499007673268884616616326816471005985222135765910698708107195450070961234382731154422596101624239694426965527422695352200833769477484541288436995988596394789315914477546104207870786357816842203177713375048310239046527529868118684628832090017150847053715802055127284702214977439272651911251941751696542628543008846935162738514111233021685642219669303071152252597526833050146694265492028613765762668855645526960071086224787118361079754096912509249568700720942379090141485041452127287633768645183362061654772502353524432195790870907143021796575970953683660139193928613329463767884480060538005992378731536819970988984118696281710965626417134446322243746651861345919380496837491934241967691534385803353227074709524046864191564099617265603026232187384680445421233673390486737519505532219379220482387950168444683088867751614648872053817473848675662069791540259827365571106311640893302421463304526563860518074488422581245448590284213551092502304183948515146433530185903491356545197000065320095231482437520566723891325407111839127021050715691894185088690149620212588574992038381522096730882034965277675433034679213852091560023729926579190537344901766784404570529527497310741232049796558518742371054700621025915617098352051338317121199743712968498810961441891316524326519263101012997948754973285261763192792629948970678284368752230029484636290915931854299174587053653979285233128352952091639924657836038993403736948186490220614141442190284370890538189259337601498675639483518288607062989797622167481339433276702429212753901438101883497188826980007497043973895110849309164471640491088472435986611921452608116003374708141282464544021242267608568801458510116456920144531496676662770054887105165615102037522094371354200477859203459047704527247803411577089070229548410373444939623983038835663936799808748374734971016952633310594699049144136320494351809224360393392745258307370735255863734894089656547913629926931072071688360476287329399513996267044965961957877657486605289975623899234015263750865849766995943527435017217215088533871918642616083410936385710515316395779092235211036775806793210721010808632060144897769875790704260584977896621944345946834559366526760528806695816626306492842420332601053644634091275170980022612948383305213016652867538467822680271297328923600992)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3367337155829680722554127012449,76536456906872050965186231678750339507393312919607144948060783,2535598632220019807639113585264,19960030355466986186761991059460724,2535528504486714880661361873525,9342655576002149036837732894878971292633104070893797266189,76536481331012427568182660354109538763592581176737302349108000,1140482081574953997029245336077173447731457871003308862,9342739384352040140134674366982018575166583220689541682055,1871978128940227150820040266650,76533489708130231693149616646964907666411528333704490846933994,207904244640354867786849283864622036710724814588825801828562888649659494025125066340193279]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 33854163971088221486932173531787041245563109605374271540662293192562672807878920462152771185321470403570787698026272047277703687611416038739341858035348240077274150343394421756008361780398861997335344843840177245272897559993619977800519088918177547387230646465784138470799436077216761671277264782454663086306981043418784651988761672514668817654564877163383940338656862387896346889890226286611584665664595527035607666360555876100471926644204020498714352139851825980584514763127783814763922171886440241457535967512441772928918945844477785096433541372166777447950307772381341127620813911951158556673612993369535860219648473822135115007638438031323424753484466529256131274331681819407927273476528105424312784882824756406557114019207996958791080528255366225009643954338339146732575011748289474649252440108891148774979631257532813216107459137879097300311914782050135792384431686886705512872598600647424492776375753745761594802815988534952817888719943925891748064170444222226672134235844830037567422430048622704168119111935691122806616842860208645257071011643911336355561750469558849070913783234011458313423806226898917737692667883996473777217709154138537989653399176264262998518010239068011858192072523883016041241870004739220159685218303064487656880807936807521514278832146516999533224459601140109882069250876718251660457233516344276658931231443604211336740087540781457019385662746742076566726096414674416810954865399058636300119095251466925901877615179015769960698765074289140227369460891003402728698151111404324033196366005224162838496194698424967687983423729637284191613789513219605761110345737664441643764697971638336432347757891003268124889103846218856745259894947573854302183273460643895999207378182783781821802352851865493512653769042035339385445795264175242860966096777096106986791759902780767165632014532239952203632838790116574549986002463332075059737946589811281265761153410895367954780912617856707393852597531035686113991212278027111801055351772027497707726592848836641938435192666516629222679453506002659794921955058854155643940150756027529795217766190436245150597044045283741314521748660386870129694389281946477408966288902983118414104156787914648794297019716013685709938181978617409803005408141305842432062094025480406469662505865213394835314542256343577514084084996011921795268766860605630700320196632057097188269348976464292643604625858527686391576343163940208736727174844070607920447768729165829251188651065647211421023525091525013588776287771666550288148798018464706651284465203147410435866648096950341893711609261329632598169143656232828941531331234964729631640790741939156335082671181157416606743989626782303213175238024633995632246202009402554724578945077841318242294147504259204046788112795643817569362774451237502292529357541561128405159694880718070206212930416762070271946102)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2535598623364970281461831849155,34388009956585592345925,20771623995141681014752196869772614,30830520495764186554687263879353673,45677278862720070961821654755139910376291131610527,680645826161727565198400144518654738716066,2416681425307079708164027471267,37782931523471180518821,28188894899585663489447,19960169128078940508553665413698984,17780583783483039065803110892652198026428414375892538139594375364973057454,23041728506159402168703226862949809,28188894899585663489459,170159196122080137612975870623984702900,37783219707650662978997,18012602169227238890350156438164922,1897304054997618115635715575274189520101042507026918101217162150970881254560519614,940938405446855746217008321983,18824235340775347997534425465771462,265995558306801545015481801,154208865959525474752351912087390705099,19797771170528532677318195191371213,19797771156016109621097509833823695,18824215495042599661584784279754196,2139382853850444941256790136281,17525824338735171113240961443452388,2297877869816926798284115695077,11151712112845340789462122867077162191831750120,19797771156017880778713777266513385,2139382852374705366970240095722,128621779008942860494481291656733814726598719198703,261155132445660990427256306,295005647204031174551426547,295005056259517751550957044,261158970233154638063097334,70000167592999019248061324317372705211054973970514891167481269621259968228361137266147833650862675455]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1664827672818887711154975288525367483313201512169871008769211265597992621048453806211953639141796948254027411157319022233471204266712427270512472342498185216630731360529501838055613081609299546051233286545460730784516122383962892036142642511995540107659163331492735361226950289665335709798674036923795862592770005046205825815468506180827515950968646384528599074532652434500876243660301866270890719927937529523543895146821610698857077043330226376005594984683398643361184040899534077791471928703714438502396582728362950579713946995251257492325190253838993909896727289499921494175637813167058814967827227739201541076454488099933195696502856146295606934426840388527369476434150124716207462859960138655555293877985058902596122985046833594976157438497551900036408796272643762599208059555428452006031123097138569150978143684543234117568458680980209982267144747886572955696365598923560635469513067534580068205414212173526726420437976111654431607983763498025179822043659991084219913464894719741322481958063094403561360806970559948625182024393649593550980411514734494387854301275909889657371293563665818171151277771042748834457255021186798650695240140752472401960351451141222467455373306906262162709413249597935567209063995348341043241827726359410801152808955111612281196709528922888833891525440247361330518358428692974447102732561027593634701691732338127605719305294839484244301230903024914558684578314802973934274841817520719188679210579345540839619431229148201085820707049017991917584392900519967530871519342305408471858026973020532479339835491983570184219856881182887081055606028277829012862450747494150946732320730209631957330013093295039560600898465825764970373883228396074040184596372426032754422410283959747071108000685783671627148802188294347886686579974236836850454418800305623310688163823071009035340059888405103595407756117158201350247531845756385228519841000910970558152082662290553017723246103018264161836878118581543050760899161378970428639538384548514716584386117588206108663854646881238999830256323832061566287640430161530050984986748511053723615024799407446570370501994736946813900713807464002522253418632575638238908294602659972705840703712472519301962517792800363410303584598739096379080983846198689881859744068365718028068703054630649863500268189942751135471179587599728615521170831747635187795707509121729964043600547162582956758962401086534414842865131419532638034704019879062532170690354716035307440483953087157159566278245086321431279332052899828204443359696672591207657326276788340788967766977661159744848080961510690508051631772816028738995742788445835442845271671423180625775364868586046821353904677225925625818274321260479464994153594198229810139009446510080662354885344565181992565208062484895756909573898632574581216418874858767494373793755311623687100230104428311794889128123812518988928273614194397998118005279073883243994587441860453047350222115426671996)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2535567196014909728527961314923,20771366353693719840076122569889399,374188268443479054540184767024823891991548942021187325,1328617233046934563349871148308126406170371,5661794512680047361401035115842525132291461029526590125112938058635064,309521021757291680311760697,309521021180690184077530938,2925359925561934429893083639265298595614439005099793193705021242496850,26947329714908363191965385494135293278379835149862281331441912630422427478,42388365009856058952984241292279078079973869377367,2480520805553948873282174016606480838278670841528437874440559787136880,1822392823095244477371259836285,231608033390585298253971215975385207532378996531590315591001797208953317382030,20771326816993160454655685795010464,1897304054997577636219387163138702666180772435869506206011638282308166293873907648,7209705937645053038274826155905885261803154094950515252257528046160730202689976247203903314221055]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 31324889723543088507684201030467226471996605661974258531346901618707170767684128263122732661914206975663327087017059149396189388586142095956117853934291821284527587332059241970591791708470677951434341111248565514110853674982509473633148821583855353144597915149133459368516838638305158633585621936546094704165415727410629576322299331036743223148263495708647984722917527115418923610822365864343419562046450998531763099115077059387696496962481642623121265811710289909382319497154543446245355745619587922937521641604987218233881799773158454597965210993598997743735979889373882875985089249224483053214236493511995660449916734655016236053603428407361063958919374555220155261992529735029757700685281998508119688846754278626047217241092956076172417800953022237379218852434358342722735149290753518711169456023476982211473569811607092231499963545541120269568764176628909201086514402768392162018693869969987651982490568294094663577172665860473568260577900226705613311024942621038927676078585655227952321281969740034344578137262410439091859967677238593410345346642657394116028550471865975699749697416028012242641473073402688103074609686256354784717352224285183242503578742713791776124179746506801895029891994561523884172627518792459423395621948638973643475467305553676785433473871532933100862877587405098738833225219945497329124729301981077595142605334032431821735087889413106746733998336762702035437056743551893607952854172647031515385533917356151714732586862351410483240381168013134149991170509002842349854070949767508340867628133530673526934459002422764622592390399070857452300372916744655206271806191727958556011127135297392928396606822522874942298917376686879893314495034785000672190852516549130249662989311613108186290564033607332347545273942477971891568727747744443994946232598604947983654111267827877903442843269137817630984522368255669977850210271980985683528719561715061833678531985720495150146180561163847795350686632708526109568550990436185988370153716068552275738360750768566780612215688815731011119374989649977181031635900316854587227633425551152082441786629364071682652026229837883242247000144078080272422164183599722754935246296959764942075469155782138754382456035134617631047174948963144955774514559452438571826205015375583025395702116504054378966774996147546245030575632992575280928554061900984118890674450661765963668043710636526923902421842448015789235801609969478617734891601161191229218659974283049704574453450913530328617322094711015193833009850327110443786260628022150353971120738628787748454290051422523576936635604048339293640373691590915166752174561447115378223236919528825953628842842895400314722038719078710202779045389365150072717814372395353114010419081538165437748100317077198656716730494459391630898540314308697172499089968131403622531746294168)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2535523660517745601351355521053,277818063226809448945831058095985023011,374188268488091433972987483338726156524283481615915261,36962640374247311435569253757591121410421740622072079107250435,83085918346450797260202215567088703751,31363234082168528822741622641385613609897518094480329443983161653243042067,2139382853850444818098602662249,143566928197389286861783172871189453164,3065350295088579001379620547038548525989710412621031823732,5321198706154809546274060226417759570690310310988865493390,2535598632220019807642335730104,295012141034357510748789178,3065350295088579001379620060250809680265987372118620396031]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1206733906470221820747854166494043578946380456336193446927100486600905132632422532327366131402808969370505339952139093278364293849301687057643359530846478013722452524653989853175356280546546162426072735189083101652407029402054803775469525692225134393907204738129672558554658411251418213242776964480639130261434589302183303664178275974460297404384540390569639071498571231416242555244426169280926433569471524660890822301842245104929073402190872761435998492941695747059770800003940131158370519449825087903675679569058611675587788133175857029660086222485699487488528596945950797299778012232994409526991833494773643640619876721997792511676619040556075378005250391867804644033027923098045862262478711992182959852659433098617779794926364221166659301564371319707444491001765638584110391584119765186553802967072531121462540063546585459932722583247685079689870383963611808897451308232109270907571376742743278186527053311653435811521748623797512737599098746731459225488097823333251302747828158937723689737817600397022449431669724502559461021889436117065342786524779238522279464234483385615682202622187670548616201894385616582588911390954765865575748809673644072284901537190995864667471155004895178003096177790770170744833194899146551341389326146548904503792493286968089654634282669567078120736543122467030554621967775120315198208656793627559391681561862018721892337950268583259778602830946158931766039291417193695125243230417356926241597434101403954884803892995181786010451606829082532822615934867092005328608815056412237070646969282588951346947255565204695761829566584396613568118583969778479755108092200606236852651253420534386081700704880397498877427011543289693105560082484831915038819324279306307250598760083417375498736245444120282831654185356650301105105989969700689096665553734815644800918852014311096448563917388691848874779521984722942549804964349186388092037603593514950774842152777095463872449586683619146679686633058861597785837682979243036327870143975196327026663906254130364556270748261908064712983143727990092465137629951060818941439030990164458691903784828375811096373216327172807169672577695841419598656652073187339787218046499820205482936215575299181159719010335176591405601596697898963163662288768259706973192382721334818558916263943124648675331768367446253002013839098082707332114903116239825886472258153382741184586492722130868415359449452160165342389353873945467488745500984340852026042974106555335533325041028416717302032675725591839642349687840293138290080161060196439944071600187610655660124769540292095904648351373466629249287259785158319802879499548521335723375318224623809977219915390846964189089053844198379915545466829103050994914897226150387848548348108110149329677601517338582593500793453654936295166233865703563894715624568839897438215129811904931396989720677990996)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [261145687928841642823145988,3763491271455481050865130691184,252563461552855428174528744739916143218,680645826161658229675129880873460645157558,3763488851832612105955277462200,78926753485793679753416824798668993786960187022225,45677278862720070961831563113075933260672816798713,34536232504480978459643,500954136062493837708127184733071045352445,19481311094466365250558,22286135002759380360191]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 8788848764035493899121752530010629296516297746292372726846336306248448744657713471706210557652132903953438925579198619594697539774024079056080813294028637423675068574647503913286641103992450827146677711004229092075050663917181956369017281184389458364202314513799263259751087905537875146874200048509331711311934916171790846982635349533963483045280953251541616083687299799543740964866698372813340064249869229605203345970894083139558260657621507696174977082072308852709726713430345332807388185278395463170402861853850243201752708599434453364572175205990462269082450515822801404882562738428940597691337348164611530175098493451056877615595231741482422471885987741585218795044873575516057702069351997458628579925803290245736678581187260479260241788109775916207319004997893747360270426979153522869855341957079545851488070403652403945233824491277836359171297293169514134011559481939195389460934819757251334154012859812475971666552947231588489294272730608626559263978069530033543723929819708993817167615003485170965284455077654783388140073875303603987898336382111547507711477139784497833567644412683328865314234217247874590888347350400136254939701297262381733471933170433500426973557125909521205802167541463345656309511378631232136180637414731127105646839428394716893751951534111984085872249991474970040528080086782738039872017071277905547530269755299087993796805189085125911947567733892403311266661108669822582887884631414184710118841856185099421755875889734138337049330217807757240425119093189392504452960929313638550830807987041066068356442857634195901658137655680033917261764335462308740664298441977473532982728908260720248169236548659782300924103220104001884193336497743479683752928890394518449254193044312490097138212498249211183817773721780335556014195663403236657956054330073753820891172277748923107840045314003439877599742785098913387531951528799874544069217022545824899563099456360007730230539077520254335525512748483839701286218527272055935591292856658993547252388221196579663310046717827845828070080286057984542616964519892714258871488132616207937438907060181790282872166786671974296248118196090829175877736034480042814569425353880206267573566291532466845066116433489987105848681475875662224869401803384100582617736009350508989757335934397455379855610043511296205089079586360787094643387049150471469163464257852359199942157806648329195182843735485281836478611325726786969493153477432034761963456181504006309602420669915055261303306644020795283735231463871807867660042106905069218172892719190944346728855473787815013237275207700953074415222019668693534875862397155173002027083679211808980460336867062926487249786301008473438601994835870756537315784123620420205237414603040674011855742515243257769545178770924512320521797061730549247007439424989282459118660903667003640779170663158)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2139382853850444941243904973825,102314928117172765154336683786472114406683960826883,251482546378110280455740420,2535528504486444453575875582981,17525824338742845138919611322620935,143572607906006375960495949711672105995,113022131212,3367319021942404517527900806157,11419163081788395774153060869075326272239623185,34536322565478410050578,170161143213603510025399855116448652309,302267762383839047575395353,2060182496629887734886076800036,613532320291882,85080896432359708217188662077546978367,3169357431523880574146397101134,1685194149944123063700832486205842305021237570246090441538544827784315,14273685695107717237237790073166099473943780524,357099600288372958333760207707210819979566173537739411482397007053,1916614522040920727313632393975347140386002,2535603468216824822681478061295,357099600288325067116643564611118043482195366269048376873095159045,43591259800822027170740147408002618791675889762265218928499975,8631972789416359234935403332695210550756578634606899649803,3763491271455481086040912354572,1725642298873706415156504787598117089890944736594378062111043678788877,298632719702742254653103374,25111349632335801164187800245775942405044197066506673741520304,265995560090341356329393586,2535562346144171509243148295606,261149819783372163344784823,4449820340674092473,1339494962966751908276563427338598570974662,1600825647511006856681967666578167820325715582420339710429634346647729491000057343]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 4783555725375410324881393957097631665633638230454142385828522546806060518983115489254728340130927357840219294033139786804098972096934986571605460801113223802190622589099794653699248684621155182970752393611436548303379526775043974860505794607926474540872194181869590577368587473536815371494607821374954199223034256664678536065044584413725107211426821190832292579603294305053334327445509080336513194545419227800411061246476291473952777919192143478836044885845970874844813826784490790617201885650335074860304836174705394017943350982060812182107096833846513233451733565455420615512664086459470821944538755629379184567355584177272357775340587378299037810719746935375407636408326164792780170619381200800012762584403215040758352250345954823995827614354022678845792249912880040289741943868791852782136729731901870821388877627321682699251690753304286149935743038820536256117663113888131273921129603783792369072454307408012107084215420258178059674900114856746974957128766917365904945482450579428076739590784956078746764359273982482031867338011207427729902318686874573235353781590080434325678659950197144369667265946438156127482667030734508997888065919361882977263117702216959512306485039133269989374150897611637244020025947745980874018367428308661230512006562607271385636929553269008254340041112153459980703126647102549696193198177298972365603596961424568653857756225630073945912992245786628182852904674344027125856522396935911964380666564144097545688085509217500556175186022106883195511112573313806498483441389456200896979317729150247482071045953253742618410576390720218914411616793678977651703575755702648018827893780766406071532661669419380487111885394812398347125756308341256924585103568851877516611616727667048143094870612620621637911481778135129433993209152227151472615745876045475563377455913354069424144254677214407751795124255265632891718279368317809280645466316756876341286184982845758366974224259929882936761768082777686898182044359540190646272932150569974078762324787442383231672448361553257682956029283899173812944081240599818612612696186897759443475568245051930365681790314201133887458921151721908971464463212740134090332230802024957687273628873635896978350878435999649218381916264547322746161160753657030294859207870405601471292622844541749246914719485103725202641419510491461672253282797820561215346251761427997433479521327285061494602450142646888232326577100397736813594519996381549061386076613641040658918033523179179524753266812787035333666148842926091555378025107666567407884121190154742063693913990850804280776773879604160506320029364537765344572637616275078254443549560779423300190130044399479235874556738359362337866542825435166833741708161516936428750216931291936916653993104294420813783995066676384626459629631138255482845431094137015839517819270344022967909486785716155590741707037309543191462615757665009020963139762586420364511701075506595868935269814983002926912037371497)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3065350296915946664425653248583198261133555906963270950423,2139339323665582931502223384089,102314749226622500637065001474959386675104700849694,6866346351972768839476850896023021729844276401777173749283,10681092355305156879810673718799679607708110660185561637778908898235446558842313124518168717581878,1712162325540278238774144131530213841556074501890476106194653464911460,170160981231625243708859417549986225769,27586226269960476249261733025832604,3525793483219698919150641635118,236630168396481928782963299904695983922,3065350295454445027094750330379513428417272887307338407750,288960574339203587943063368,11419342834629717435670828586998769538481217397,9317947076733047661628106116107570908617547900501270618013,25312339547380397291362321316376505242483979557044918224576479,374188268443402819325482171344944531225764689317355488,45677278862720070718442647869255888173305801367521,374188268443402819326050088722204566446567004362137570,374188268443402811350114196635448998492885362673868771,374188269246316770721811725574721477568890937742090212,529850251545919919807340705137457883479397665486299109,529852443798375916161718010664706957903927149385113574,565752039043809974425898527127432555177679611599413223,374188268443402821319810952756326147380739623285317608,374188268443402821319324125392520752592367928813445097,565752039043809974425898586554600988435389618424274925,529834174804858271746968353065617509689946568837455854,529834174804765704308124768678597035950528839114973167,565752039043809974425898645975722874133642813582237680,4305953665045815281,2972677039846907890,37783165745836175876083,21990050276291109511160,265994673007201200401833977,28927161102461859160058,31879504871771583700987,4634640703846891310493638232195472259956609865427294773244,265983900108662154023690237,4634640703846891310489649980290740252302677641931408957438,35557771199711707106528094607680400021402747958153564477612031]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 2129219881509331273148882841622740408476307608236694247104563559929092883590158816101608951728604101070525009674116716320433044263053542594631815533490301020896667588919863850499704573488340666166301730333804231940904025178859328963981494794759495322928638031880141301521869890003044683950979790013912128917536619978529888513359216680371839294235792067174381410729223297841922018104107660121681253611850572032180861684778706718361962382917941474620558192907620957858558934415359796534701736878666620887528647487270329805150832039058299551087110707264085432149971370215211780841333209709962749996440624670798274522038349853668023881932402337868187302404376679657826517572089490947886116807314233411502786668718563684849448539042814582744207529617653155081797354962021651970531881096962355767762033392911511939411899806780453592561387279401301452554747679373802400505594120132251384815827222458276722115650697394314618569478021685559534352496455756373375101715767267074348362660256714147377971392860870176471025152561888910863941185312556671922150668915423513672367947260533714363887683911933292629326746510168462005875856129207448460271087577906707069044089829322848234161800140177881017262586101176365671300144288558969103296506211391686676728469563267070198045381483749493567024623133949336856264503322095645204658597308492270217575133629981839322331247327650768858723709619983193401727427088744095223491047941336403952929620111398174920919775004323390561220514833870708312122698308124732161249028500694185470701213442743131180797267080649884411364816238064500593749315926998152559461995279509507550232886720141520326407960698008061769110771154673055038881577818128356510326166302485517279019640452454278060740269590597504310758738514467595701119630005418841386881559652419377848513378788798196176414230394203486803677631378535565249021349773052663502089669882513421362511995634479610204952511973429749950326600788934954200965409249921041625239088089061733632705291764386704909815870476655975613841376944606468908868010460343766663914945703684595622283525801073308783949788409627616582894431599391126541915454093724688995114722905570307058969286402227758833974085913521871184197962034138934262017541951690946480987384547807790633796937331808780017981906819839810496644426117401955252878113310086511814370298892163091054693516925540715286409870556172340990358537171213046446524907501729117726646660714888487052307517022981115870187365109426643150768120602260223845874237825717221490285174451424394717188474957438842195239601761954370853088819192095324006096590571511394905867485259173814071749038063906298357439893324702442315192676077864869870052016358238131647066772792711845249603738729428241160202775465712175930266422896122483363705510478689365389094247546676780557861119133578374886526704911768762256434495553649924205738879922405429675523513650528496160044469711369512921230724752563704633012177948191061020)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [36012007788691680157696,35758147930958478969783207829252180387284626990419974138519553,17710892081741086613506,76332696027358000139724011880409459385268306733354715269193731,273246162682239038474313732,297431761831604795537121285,411049685295701477432811526,309521317301383885305700359,265991426614281858456248328,261150114426746624975331337,253896560373899528607064074,227304325025471571130572811,36963890902583106469317821536661609248008913031928077392961548,421284522401087643231809375172460165713254122995297329754130243597,411402656873382078966644650269740264395806547718898117286285172750,76332622452603704004519074128994581902669755236128811286421519,76332671507429346954622637418290943181244178255630545176387600,309521315283707463119888401,309517478252862543549980690,222465965307826231103479827,2139341748600771847676545261588,3525804364289945213765622587413,4313802116438789152766572917305864798941031487801195868765799047127062,2416732202847041974098887893015,2535603467923406563660082733080,4313802116438789098883929793986577332049332323455287075270625878761497,2436527156283483226676721901594,20771623995132234552164490220855323,2535598628087192530390775521308,28188372550208005693469,1267801729533547841065360973854,3525783811222792113375952396319,3367459261470054914375728947232,6277838130530245426958182988153678181252549595800124153889,3367459261469784698387616653346,2139414281789306021509197717539,35339327461497424110070405472308268333599927160411761860429348576975544356,28884102429907475285752259675840550,23123214749892437849155330336514087,22717893338930337202840706654822440,20771386279225018552927245278470187,28884458940920835214720812751183916,20771604146999492466574563649806381,38873021591054192769192102412610725904254186527609452422984325354152419374,1685194149944172124512785562899423414627578652214468224541827199557679,17525953113526168670173089349001264,236627572248052661368698637317915697201,1181524187789909565274829165110598243508274,15879306736797751089067906475286580788673011763,10883967038906039251530185089471015302858563636,15700900757927595275205235797941139492991426613,45677278862720071043109755541322680204078891556920,36963498580729662214657805818203668512552252338345892548599867,76332622452603704182925035717239755203050398614732117175853117,855424878403647,59621786596798494793792,4090301396164705704361229639745,114094039106,873017064448067,30937186675614601672402184162651797423219969288837232559546437,35155791405552071104223957850884639984449446605585874073837640,47408963712242064351670489874062783283097561331265173756993610,309502720497291416730132555,21842746636452204699725,285339111073832814094213199,309517478252838351339839569,222456519457936985014427731,222464193483615634893594709,1267729189557044255246621925463,5419517896949226575695475573636320864872235217520584450137,2535582907033158461037272195163,1725642299276053966345427411671931332197810760829962475822507339440221,5122633426544454779713470000249032388946634928302906382011292662784095,10142353727461674522191672728608865,1712162325540646091589884249838792770747206760928641257153016386183267,5122692664909508210272675156462531449860962500719773684405464866119780,14136461715669434460100675915136008428783810357301006967490130286299209829,2535598632218290407786259177574,170161468306616958448945092270352195690,309520136601859292814434435,28558900509164714133658722028544222,2416686261895964027211686240480,374188268443402809356191033691072215614037624969388257,309521317301386068491067618,20771049508738785756103596741288164,162183341349698050092445177477407367399,295005647204031172940554474,2535528504485291532071268737260,2535528504485832034396907987181,170161143659307871615044882826491814131,20771604154251276929176833787715896,205712176482334026983500307551902261608898927212444186772315988345,294999743326995349807456641,205712176482334026983500307543926893634189431975021344410633920949,20771485302336689307704715984134618,2060145016977928484033164501467,33220135117817633129866805898549259628520695958496282485324328992865823721003724350494659578083252407773304087017,11419310147574498602906571063192827898444440047,162183340676215143111669282402397381115,1897358343030129514669841012691904963326964513914035902731332759603154489243230719]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 16969739958561713652855025884030080209331301391962284238512782340168901999619028851321382669413882148905559614767651397493040215608561980566523723104575320235085126280846143597564342457966285305633296771082001282564158303029965552950404092449838990124823314152990889691811324679361772935741974118054106964786853279192588204620078403046384103445241393781908345780876407161133845409522668350474454886436489890319198557931869339304342205027984614705034869255893638678287963923554676307279089547129389693963799100186945618426744185534475103625773323385764281398041249893756402217553773418609017762181489167073584308001652530846147406393113558221607572997301384880715665435208578178725990088358134447021852087174166886017913987174888409823432824778797891760005578797511527719167440403167887724390455888279070581497751670993072149836993953391953957312969099358253347879547097067537602694364901036944963960692863229424375191244561826658025014126097167774991148331062173813887926757112938444670113448869035608268453776125401740679702736535362685191789017591684454774332816942833629471373769156137608641997519378548378898969876802438901848225213620593960764439589788616595914691545833763860284853033194031676260104044033847474191854239223667493693833264711481991344097245339464372136505556100822853598437039557778952876181109806319757283743529619717384719806730296159837574667058281801713936637590561316612521857212673528885986094068953600639551005525784030147170315698086521496130853687202757660077233407140040616686482769039227887386033235982974900692248474500939952469954519629036537296738146523822021616080305998934115061026908192116246188837076203939288856595711023014611197349253614755046547738646554291662341947144561592194996629973571866812544759201274485707787585286678300361487430530581754388845209677866300887870572123954891714209333258885333780706690724016644735371836921309516153880893617052948064300802202579186926835809857018325242890471700165681830482886795229432212553422479441116783576239066568692757180108993673637935398866245332709484217925917356891094349221191812873080146105545062718649803359861328541423045198400296559261623842650604849453008942154418447482458246920573657537311966245619454315179701765850167403788413220830902331340329009753800524752210312237502199062391332946953714536796594382725216993543059457861073679069676723129194555073037023950049848551204091471309997625862929822162003149618219053731111937348867024381796439802999189370545060366415621076835122794855943089370481601005945810482153184510930342653134939234101476700481930067190105747290410794014713746894460323914881018056262019487371086902154133805442082864256984214664192316049791669015976644972162633263781199518502852182882384646098196724953613515514716507705980705221609533492018835628559134358071633418129793451221271617934318182872119985010666490155174123828436275918413149315821894350548519843557651770538900964568361388473442262840380086015036303428906646127717694760050005993802435056475819672716090134753462331608316265301184849172548295302834030002065325810109743301171372508283253465849459541756056583707884547736403187746411782939396704552971163278315250881112298560837182306)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [49015239673528242272249257701976704069028843785583688849449498,51425107301486343650996517708491481015346509644271762169553552,33832327020620519832999479015531173,28272114535831184028083751574280662346138856393999670110356313067569177281,87498173057153401908209506676771472853855131810821315616198174804949242400929881543343813692951257881,340931101701722538022363930,3065350301300451603662883699929419362861968072756156326734,2416744296533159259623604249423,33945450215193973842768,25111349617365639179301851521339749896319340858756733987873619,421274278023846110603305310895523188451757112849175425166977688406,295010370146974807775404898,51427314250711096134030210934762567629881623928775306599621477,739374049276952823966857370125329649743311466712425406,4129922732009881355041239884735,1897333003240810287727934058091549963563301476476820192422869055538437616453182463]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 2331667883055416725512795678223847804247376886078911947440052755936822231975511778904234787185066360325570561019971680414286176369237278663393547906275898930621567969025443544063683039993069384638917850773105499571956749800427538529303033439956799761938434188873900864459376482167044386306600416772183080697969449321833040506077359990790845471847057575823669470558603957544825744552459951342352923754201236592008249824475006503847044459833429186639376667767426561896710136218143178559687796641985945260398950168155246765246702950244359129462739447163766689138372119200150489860766495555506149158680301584921094577355496482259027120114701640430528185752263074417674902697143964535468276468241239826502643487853762501328979855325432477843965666129641101023911703697884882203375241102852168173699348067528257068105596926896727763526667312784541297888374503412896033030879701565095403743139555236446749671419513294531498126375324490146416023836982390331933893101009846246862588930785018507044436312925153974836251332402130644621946055263264020986750976960061913520156680680539746586605819334947062339188789470260300991757215395154411843845587345340142857326607837612544973160709665462650265274373530830274969456521147296928204217694456935161832788508501986739133570770468167833536978552935694359567291930631561497630625023424848334179571511268217813045219969162327284444479223507755925145807690837406871656397296373597744566662684281554830873418656319553009988001373997767525902219041569557508824774800708532461967639312259662795728012963059324880011745825838704265034184837660478604635861361390780376982399132451381877009258159254040503945797052070372375938238660578350224520936922353139199302795345489559193367466931423676186433184360663571141063451079510228460272484500457575563139296127299225901843484067145685848007421587851860366015950203969795747911633589860838094590710157841599544076423248052733214369685536827384813637486204956898740307747548162143179506173139585840874504056841819641083826035976135972536759583661071822810585769367879092186039747713644298049856126429563453978556212484704617716798819513841675289494616100334199585267619357013588838443729427457516953167337053957601738759852351588675557884745377314384453969837811572436421802147464498855688243067367436192625876455900982587606619153507344139947591238989573673570042538556366490083926039337856037817364445054665310833140388320047399054662713569630227768253784601687795646663781824776470472792253194392162556569106962731650921552381610670012874007278614909489268707061883853164664556384092271734026609514125523707058451036924742304986686981075789681214693788457403532006384983861546831955833397734823856541430792831539538198609845045087202731273736435884512320223204925604142062318694456007976497582358994697900920993409615457428)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [35274372417458049737775,2654280067161604426718857290839,175068950511058892281597237168843548485672738859579446978865266796212382896334870438634587,3065350295088579001379620060211181091899019827771751949440,278079799997469449261704325,2198831785457429230917679342728,3065350295088579001371644692236471596661596985410069882224,730410298418681158212733080619571239235108521703531900,29731419169086774542580637980338622826692752220975799879230877,696982702843496172789981111226475985135008,1725642298873706418149294765535030344120398216530839472305947868816808,5709671416649757793524602792705592132977190321,1110807936732143673033810597252000479995316,2655760458890428031947144462302900785984344270449500313197308471829972,121360227133466637555301419320631359394564788934998610023246458680920311889953917223495159,265995109852862791862312992732430408390263304856397565434151643771087098967289910817162477725472249957038512463308287]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 26779593536424093962738083913399444848172069279266282531368122544484848943285516718443157256338039524559684461014546438490337710014875155957004121360239412460475150792398962024497626477086344267744225637627214460036080561447266334663926173095519748932958294536872795734426704371929216644494228416311649882323108346743591015168513048774301269991319425750747275653626835307261075423988576123163874137002757960558407420379577296434023925022344873595673458375943153424601777367055713555725225553882200575799065857273162905198578071524257127380509768744261307179917979947918562885917962589286617548931277295267133560872394624139143342629457276834831064371596073612841999394155595552298370589585148935201429934790149322192425563316988347611778123661293500779283379779516838608002286296848540248823948868620697051656714146143319853926826641378750389808660299114203688622110127747514112841304438943767147081652608980726058359026112415709656922295894047503755979386045806445576788839353743826522202444288303010618026849683808432772020596194013115644922978744076108292177139531690761427087492704641736993993386678434961361168719829469814373209358983961487992001905683310623967281211797204018627707899573584401972040404039332987312751097497692004739535015435872189741528824529715940586007343317702163427285912977547671495158686387137303573218107074022182738173507153054666280651714050599497362650459735992567793350592994677483465790049301388709068733430329285134560383672820816768464770234247604739527929032591386953286910754986144537486186389017580879152512374663214151523458755339470461985582679443537125959077735765177741044002873982674959672981980448988702783846914516310684050070680981159825325097133841831595150591584762534928858902561521747727199848406794703963342741672312743437259496901031051099553365528833865140577005225494909564368614484174881226343225600957769627871196341988256538223057325595077413596384404216377412185095269873131940741138622970952701176207249206607487959853458601201644383793852224013706475343242966914142937277376815082907134778348041687655929101727951645157314149122196865622317929111230039867279229754853827530249144687882796035133088738109120114342015431253479186088285317477710362487107760484470162419697123965808950861871429665738309143769719601274614771895632257462005329361231053184102740910147693575512215455373012974552711278157359558946933465190134250829366770165444516066676224994023346552640108924819435361244382257824952049841958238168518642869343835725960729620767739275637313858492652960766336897261221286645919511748478144929776531487800954735987354256382653889050428117574950857444987716135311527148603860518750196361099769089397492535409716993684932433345432278243079110123149637535996428189076599913509236629480544671740491552193390899054532089640644487214721)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [525619979150966,374188268443430053877887768857675795177144450057135747,12668108303944599452461950083371580066676500101,35356560536470671225491997372882624808055497877525538346788488,3763491271455138766296455210697,25312339547374185195698158833869105535705749699188558741530328,231598204508403216003004985678067898119358415866246486446154771947370922010344,23123214749892438353622262155470617,170161142599478854146243761078151276430,143572526677257799496838896751829084052,20771623995146403237001118296860566,3138925055961783784733897123746087274237992490947393513441,3451080532080853986041503119313715633235138877816521369960181687019496,170160980914684789391112714023556114412,205712176090012169519580801759549648891417563903106325807112546292,15542307230386040858582548115027325499445263888831066819860160277519258248480251078655]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 223500824224269768456399831429944504962935350169490968773222171091441420716890328874713140488539305040558603838518553656662666849575289397452789334713794121713251209660362039398344279616332541944435989616228825790822478838191164857518442160939219275837597477132560121459651404768388630921206815799183595014426750807772904588899869583959013976030789490694096529073073074331032884872929146486484014651707737949361942593347826174083152309233731958492645561275399406221461633236239952839485047582273455343187814273361265611378264899852378892419877586577149208793306023482249196406085963269993722252474484655143302209720187714334923150512047440510318800250802147134353055021129660461552555672280358531827128810725190084511251296085941633093926384760754812980559299455235334600459614377282852739354759064862414534970094540044669677585209870657727709771138284890269938906763431638886652488255736468691977537761879856244552944591295795578237790380226987743556725544551838072331667730854061165478087773626918136847886714575824045762814735023279630193979985836806413980481741260812726659260122440703368904993767164842684074769790724639724542510801942877861164991538118987100903626266039204265580134092643458093777199453056352679123430194470592351447274819886991909527809054241920047199406568418622632564257284424513769695715830767315402594704944763387323998332582656228694442838819426205164586303490950473514004350170569388109282296426887886080067923982675708221107485179083978792902688241957021227515364467103040403792860085397496308288113028469193574794636152192971400956440520348410135295228705992988130266773436630628296320087865258775552001617627083999256612563842071770421818269752044561757938549676857976654504782669610979985361351843133556379840106103454184194706749417567830757732410791182121951895580154919164903420834214261522850454501833382693086268302258254285332018396064144624474711430325099980008157203004411623896617125494244971209457833365717374123452720678422993479845700790913422670469676526504975287263449185567643393274148926083722928066349535270775324699572036366322288421729461482495461613044977817462425464204660063021688571467517846874790735558510053619410455909676810516039341786958377302910470424649278786589398592048557157239836832432086019114846106793830643034005832386741547796078987919532559847846386186163707646134830048221571272955343465384100917220002828144660440899573585379011347797091437235247159821612515845634711835880070496874055430443127957415281772787148167933531810156556608314568358043293870678158088746580227224619893632902069820006414225854032402690264602575432426734489904876060828869138587346901694836922872090809201709226666069200151051828518283191453567407936045730400695644870312149207194165331843597924658007627639779408764186027251284738850860)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [559522975822507974100159328433941140901595751688101692879669979206,374188268443402816002412142254066186814768715376257188,309521907741452369405143227,20771465466279922465205423906449635,3065350295454445027106713463471216085880088846638866655629,3089885198654075341271746930860417043853808067278639622636,14136488680552614816825442823884125496339044047881816521026479216115476973,19134736353735980985415043816314288849870285297,4129919104789538490809800616434,1043053935130373117007523944986741363738372079000371229852336029444879361730113275773182962175]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1555095097758308541683197006149397991671837011095052581667041991174217274652505129767649244701214782789174556479881751765996659295522541812969407454576822818024032599899435184569781462347580772043034228122709183151437872450054278517298629209447653127334059527020732012680618482082621004972136112605647470527123615167594878052183865902861162644294877778653804025482422571556391582357597001846640763121616165592345253943973208722222622705401348321651185212712752088448444271961305587709410300870973108173329416681284346328361669654979023214851945934732221432790435600027661793212086491564042500335845131018810681656165932125114636076966814856553903095267375144885874848488173402057355762907014053713921369298025415668847091485346151549829967061292882368672030158702971348599838174115689612649524964547898425720111729390645280918903702532209822542082640912458146514335463908995190258656815332212681099387403189234915630966785279511187390491274349771987112368452969411302402053849401399944701275904068023882203320839891726443136127594715327241392636455723793811107367798243967332706341000513054104758247262036983776924197827219837283573040343511214022858144460505602311786531919574822604982057277452290096251567099615615466120051618812370508740572789642316035479619484231009282342467905598291796588152519566620347440712725384907355505332069130070439158378365493642508044864806306285204105565123861496291871415690246374759477999056933404272512470967464753484344422037994381235972855865743767547437577231768450019928964181063206324371248975615645072413574294523635455130731680620833896097027189842205773375947711091956274600164312164328342542853587398938606054732547180895197259134567730212412346280338641824324150611242169654225814836635498918138248944150349281247588670384124974680974437636567305569386182784260111537547604712234621698725864700801822063192932316123393523498533250977769782154975341384753437783129504880847208819063017980144309518445739070669218676954820167882949302750505750687276728512464548220166635050795602575459289901000099978573223612736785395860039002495610882211812188179494605361206596559282516268701666528718105190885430191883321257626685973577421209123706172506358622945288920361139763059283386217322834132419142949892474309953084845900924854515518152321323708129703197560430130444855834686711718122855387858808071300704973300198902780503208195567191527397654080151481522323278098782482140153855118347344152301632029971955999905191886560316576542180104316943284456024826405536113689372198419316392032504334491325238721417933322434083479793446151912439502182631518263244883215047438268663681335894383642486847051275468682070701080639431763081518149936227667683602803575706740166195485450572566525320779899045347513101539593543648629723026233895927602971414180)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [45677278862720069501448534703705062326355475196466,15165138365542693555903529611171308303022189114,274495480114227357156723864676680788584,2198811229291168968606778944172,295005056475738919154772738,302267761519007177605376771,45677278862720070961831558275601767371080001022783,355465947585722090920723716587048843208376257239000237706626362184,2297877871588480788506247719756,261158969836807070031833934,2297877869817215028660267412303,19797771156017879625717491373468499,253896265442083553451731796,2198847497065253061516075756373,2139382852078620761446905834326,2139382852078620761445294959447,45677278862720070718442643031781722283712985590616,19797771156013747356886596829604703,18823541949264540235793133170355045,148226447592084869775325148184008682342,49014675700195023224542516477108160247794843319205439075412841,14136488680552615282704088708616002996086535509393637104963350979955288938,3289320852077950150266656694364628109205250065745595610790487136562037,355461126207615979999563184045879224564794196919329440355621956472,205712176482334026983634139255652820337128342682078702847396047769,205712176065483261399443811506965960783882344874521546210781850525,2831000112226907190612480060368528386174331625451057285802894423124939,195412955725418890848248025688128619058033567196647098695862537460451540888531,39315312991164614410459738400544038428152956815706206080593352479949876190,2804097761434046208714180906139963620224325928386620574934577090554849,25962752079892577412450068074916834,188176833612058937827190116380801079636098986718453623051324928294031397645304,5709671416650001301315941044966158455583075327]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 7607082340485385836899016809571827888783561269561048330986294281575464590233479262665787770982363123087858062002686857673227907074614936634246302398880594643677113331574391977196556565810622222946121611111747482428949823046039385809218825676937199907724898120053023001161562892320941973646748728850396258062691935124757101149824341934333969518084757558082576682714312576418985522664900670798020555206776176660754059185116515410780598924983309259924031129103142505179045304392019794001841991556252040731019061819548611797374459194188847031584654230244902992091571160755490361723897011317385325172943665304155380862895789394963203235327625661663251148034425483717553145294245899190159094950744094994752651740582024343689377711321448577689850046987964545965763347235490994949910170209090637022985368413255465407780859755414530594299152940127191466215018778188836491376926481559346179013533488273937599729585867980372009049872431635329371902157598306490516933198599330475675452092828133158928831571579970705976022757753795428474702250489161958711899197101996058057434001621275615280666747787035339348187245677645140280816840389377395009221833975309678857213402118310875841356468525680331879650133591449356986742323785857109295920304270703590903466256384006145025577344831413748697350991106661172009214568957809146847831025130401827640779679303017953373180291355547699315552299455415635605640218299775621430616293643005620081165790434601319252755287576347933793313541287099659089079461234395281693134505354038573013337730076324987245324440528962899450339053259701485134913094719439243030426542996535443901481648186704617568543328346524744792357216765732692023809598049751412256115273637738153890952109927980182121022512636227472875140597360841109114438582002312970850677753813588268028264220412480658550280174303536683360051110020591155803824723453628522457592739388755835020745840870277260038233712963409933459144850893783950787163207127436942896945522743278794977887464068238777721818525485798768489845272762965438404634958602242142349876231080622761036096026525262395983937669493202330692087727939127766776119458852393830595349683647175245862418824339607423025885072718222995606608880711905557163413097595786026056428872164855220920071543107566753714593499622900776915255434136940124134799486102701842492382748650471807282400000272343225797904737409049744825795959869493642583859059440069207466355065849493122705811056284904406834668370879645711254160888571189087741644802157497107997239636804944417076962648819963838396506318675251022277033787364730705096493982044896685668981678168081928860743442078057323454589868511107560466149030144770689104518380698033069650760786921882819675901082613096495153702570066632756246558010670839935176623053034586124537317769562324169562072011125062200530359995820655735165362064298525215876872585843014734495101474879061963250598475698918092776757614870889608146668329501480)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [9317947077464913604691692742501780822638457745961272896674,170161143768246595071960188640453225725,2139382849865011472601759640833,51425082766583143262408015263172615354169937149176576202665256,26946129900195901157237550709245626956015163029529953010299334300518214960,374188268488091433973717650079620142493655989846437172,3289417937248689280973733802348175352897817706671036430663217594920247,2545499725826064662607147330873,3065350295454445027098738095496507799863669552882731085162,3138931043003508790519422430402189660149239801114950004137,6277475923655168855275080539618716187376554503429033192935,422943685907250147491676164100327512354621285876979942800041864700,20284727295819214663316008589946365,16877015059543099038686765916909055]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 720332498877908185918517820742280175237750875625290105579610291963012463569706026017729824329424663959272031393656421301884831875809248940470603628819668285749790770766120444438123541611433139240583646762397007672599413957788235609798266416120886269466593459593151188634774677330416844032081380745356479203181692848550356159581344136597860413270734578353406276617365952448232560651891699323198915600802045583056414740142377512531725288946079807305108267616990357498736771983961218309124710363432156545920873335240312313389970309911675548825528077874549915394633273767155233302709266622583093351971012119760771884150317628045287741545130570923729914804780705975183269750332663766938224075042584739217532702918569496343011498101372914040342315249229975600748474263256261671995351157976712131637446816227424504111708530018940859809140911162307437843003245500618872024932825619008257165600652180629359633886567705143044365718903612779098407399479122258930316641440379804136930632051139651371619098922083498738180272314312922429773115894604171623482297340590180072583685288658749197810888662576616307830479795715765564003191428726375905112525216795323299831677040421504431777980228793282434266000055177990020409500372737195040050145368940176050285413759132958662283578923919116840072253874782327159087661045201962820745072119528135499574584117393322816320719965728830383899189278536944957918881088980338721130289511533764921334658861902858685695582848113369141856840558900890061420953641418315371688167128679450184729921974929012714270149260929354480482527143367284361115832653340550307198580440569234412276530354481843763746797743341737593653199607364743040801968269078002050894127637812118516334256435106742806329432862477454092035222952475531202279512096678328618016610712075717862526135529400593090827857801122056101308336202346777402826754597226595537343076122975210840839522762847077786891766215579765507759944511709383130498620724440944552921814523078993822147823476825254186527018713752016378357044575255478742359363550757186168749860149904730713923344160197211795394481358235744205635214048418954991492271768567001446751153394530171620151081167620589852828846190528921946325118944426840502566423148462911840789561589421052344147794058970103076895266702564119113688226846185905370615961114095496967617607936178784401362270189708198440908171177203566007720985047645987855697644109503528021379757693308551818114240816159238268134177356089301290019390444019853903823725646947428646782710826711897702268313013728462290326555895065574647372315758177116039538925305871700683768951167608894637039540107079579347603716974212940766565981525307388279257069305082256412675134646405034682301740136888988965307331223853390853908988835567066991365921749245350044053071140290097909)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [45677278868175223873477429237099216983305612324554,45677278862725389090759274158193608036156199562955,261155133310233358740516559,28382461500454861724882153883545897612802165493098948086669823138924228322,28383270394294341558635953616199934324587033261959093705333514553327251184,24407230847647842577174693473467248468521256071936211253453792410209513213,646567599180212501783470966980940605098548582166982399,10618069070441135398666672552786045367008793674755295604483,1393960089749099711392450242079882007211783,5575839704922289459071785386289214770636812040,162180744597126237475716571027415822094,1725642298873706430123377947828740071194759836343121813287694407724817,294996496465969952686632723,1685194149944172124512785161409775292448107716970823722446591629618967,25111349623355969015317330387108093633077584826311449625390999,2179001769923538232430102605721,1712162325540131071306620053792297852952177239730162819776251995254708,220742696142404822280237134983159293739490653962108594973632511518598523678669,1808324166798580333739387243330348641645965284053649049471007454117148510314983423]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 3054611458440317763775731545256129325460792584997120704138936538028195317169944043019762683875816299572075628015395931394900088397114039168660747123180526275465516417508595485357363418918212741428184871965789073176016865604003159012247153898431010249629061564718627313581762714642080605170297068212125221147622807380472287750661610644174641483310478545347789331541224334943470255532925418615175380693459760646049569551369546635215132126501522826545917214662193959795546748646309263059699546652463379430279021273760415525061989839041999935386130776453867725929217249883322849978624213020415612063224339402488368934197696666950202191150606889165421631693283262381209255863485321147245980324158164950853116060945906267505772519222988470603694836372115978421257088995725436975721099140632619509698309869005625014440202902362372922210523854091243386013754057854517462921564101039272257452120967988824507844844107475185770733470922885840782126929035639764991081870245610996612690822689695671172298511927725561755431677262531929725125374945746973551116123041348371904922719994790670456669694314136746924935584636017929245326673802022875559657172179028992047281684051628558229454960059590557529718350972423123222946496589544547133884932722417953920444343826426477725780177837770629963758121935631505947120250331220438847916498973720936366142174416050186942944622986929750826051774456291031901580699039816116873633565973042832923848407458493058884937327943891911797934711779209005119926486466382314046833076362559044124099164232524154104850764803825114568695708557359755177999967596953086545682894520948680809495633260436611628966925617673627483939486773316892539551753542576576986333457501128507631584079162294762949120579559840771492941441283859725959400165286258954242659593834414282077938730941953532992596562167368700084586621306135363643113050826222159851058331091519070843156114443038388270041528811369537645332378698340549641724076126347752558409850700090132979544746367373689052169066981418032685427263979116578513685601077984199140853898412233457270572931726107137904553735322391918775386005024792077479085401790791672946221279502143081280350393885506564371107147832512208999442812738469553892221694381796747787691162955377584780545199344347284084553218075044770616876210296895942688017883627994420212611192743697390232016372219802409107197850897904063894021698959367163882003170004602221921864456863200407643264027733363316785969973974111124296069122521204817016573737062107620236671732954179561378824758406836200702284154054390233570471171906906394933680611348065325698666245966792774543908989934957055426939438498305020777196142436923609339614889160934903744496076257826708164863578419794580589186856995785414648567832282184366046024561488203465650245297566016980836516843823149593849973)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [294995610878112840958046223,2535552680640932999160428195944,25111349617363811677774428649166717670955744886941104535138535,27155769131878906228969,1712162325540646091586595157449266173562299988355109015816200131866868,25513206802906558980146340637021926668710620431759969026732384,904507638516957483413545391076549209808809006131388896194574795961665557063537805610352538016,70000234297733341095006762356127195334155728648271417452190510054977124718612041757114054719112901119]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 32529366543190033457457112307669939533893333735987817811543832845920607046004332383140548694803026660260137533939416173156198162811919698005341224501589071950742048101240924074898912032913718302376807781606749366508428943763818807162573812224802592308649740937126208453504180111670407390203463208906730026211439456175561302270026411072092635900862010800485393924569979490729100108203940360238967084723048973323251991148546664575364096928565212341151832700647362360299683470605727944341560259864241781879260871541850309563712819830213306995534439906992948855743543739449507794744638640947631369799988852884187390445068146171431516236537600995096498021717237153755625670971482316025244477244477188874989792162818560237354254185708085926524417648260485468603706700764517795239389349399997642032907027298202501345352497271390802546407021598684019604452932037651485320185899591641999489618864698244097359610380533797142809691275653348568861776106500288808556962975564977187057466373040731699189763190374320299883980685375769722708958311755847239922355328916600476615010961959854411468156794457981459887359412450470892476337386333935328798774283349989758554478493784193405792581069365433632857922634826743787302370136009800634005369102685933257589770346389784099388801384218852596020116206062012755047187958918122857926347328367941252679968582000880750156290647417293565443036022668366274620169495606604831975756304484286270991355149070594301750342929516646014087138234734657188981854764229398199290390395493040345177370403154087704955307390484866114653841510700511018444350661575891594962259073616425081844071108230492207984690960590838820737957617842283542033806911294502159360511343497866283442647341546203904733476208063265080084060694426063885017098590039144173843190655687378912148102269122492002807996478934897654013250235646050321211487272842664428118831424188928115495533290321934140443808046654953730801660466471719518986807291466149720715616007305409147900017587436418031543241518108752486855272585449054680668979780141008203086272958280795490208862599829157792983878071180126067452622785280737001434325259431368076437025486989235527317658655269957523677325367016731086786592803848304257584456725639310794331815622214601520564865697865584891089286459890470161149858963315800563269618739787796776912424382889667101106435798832341691391305103695984872311345651773610503209753266821643475151665903230114983991410915896292204075254994136557573142534916088439373662536890998831170806961199355738156032163478892725828930757861575034797256754628191929460847156761378731965699688770902275279690312904101641739496358684271759760193558519268708863458840693671447207642068852881456745338648171613179365372004331120420772649787476238870219439824)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [904553889577943595381400888657211705057186923561954736882661371878968174752497027559666643492,3050424501787622185336264356481,3138925055961873074846253661265384763437382580014181151441,3050435389646270299072333771513,374188268443402809355866406197481405954175648651178815,5040518369665793692715454110888896775879979845,12008147234439217248750692463309640,1698682352206997164012814435132528337647216354157221911216283113911201,25513206802907290444665082338196995313879613500271163858908157,10618389376428351523344757638312274341207018263157262447615]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 9062300756080134492455372645878545237892948882789988719557172904804829903025327589018673444296236904774875267572825237750269246099773811820411648935912711854092966120238375580890954956290267663153711523546789706156623824984148911174451567184188368894073318399628758545828711169388383035411683359975232174206979581973651230700335599669135004504948271034018866486116873050686052073371543687354533234034706040966004112671591630706597945321018468880439210258629528801527247610601160561715345689392303008729946266634183740298583146497165682859907643482220391186116449129010391480204588340594216858190902393477757421530464355507817573502457148559021783295038641025524455587731045768098167044684415301989333968721093787719347805354019658638352693433181253867782961214506891777019861127711528361573673297782371963650551814474619183281994429454984991529382598619777711187245085063386664200496630856444748319070795430861717891970008025184393817012278506539896003436624513141982277349379732280672502211548545435860551140470409463137672684111552440794914144804347962543760265540789145007241376164341273970483988831771054358170815161302404574375575300498533892374600281212927061037619305382617876531456850418996795137966076216459076130924963978626865601903307800027157382586163441066984273116247585359670625359564477880478721717624845189967887636246526401836935475710809288918669275657064551450480430124656513444564816390493466300300244605497059588388953666109881549549776154713660678399058047371739151912245320687189776050303733013211642094210255464116837035423314995806602645268162426201689406681704794677487718139225665746468825150678495329367983118364066891236997301584940754629214867522165275818926026030488299497806124412592888710928860204616636558861347840575382871435600256039278537797271408166285466166727624484862852177718169981176053004901976098713414589175382109923818590687307500499012090756251340016713816751377263721152051745703778558370656819773157621575364176298093169538305714239393473359797828773719983405615193477163123955645642958441414686561230471596733179026412720666740288610457428526856527663904215937737165455802987599194804843100838277085863127549318409687129303452239590924430547726550028419430793592820109534187356839929945205400592808581525025910916786623671266052537353555582795773932763984547757170086470211095537660493154267575742131122179583871218240435290905057015657219144045684717983000521774921160987840555586475798090454906236017174350639716567151804734854395456283483445887445381592449359153483152654418451357699588201411692490724356932479252242277027564620797409897367895248678639321775490977983584814140916953647440197714100289299733697623942175428993128906979144249454790178658704440783619923738505957219715863720772976043620)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [1881862310573575060661037986911,15700726517404022051551899102898339218983777376,17670465892841402572594303689509713304376832304441610082713413493729686633,374188268532692924368588346594597295628241903156360391,279811905220483191107787495941193790706,15603882792093363931535280423384262193470310892871470298728462879353768852579030300103,3065350295454445027094750005752019837607595010932510717439]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 583569941905141998944876921742899441354803930798143856554544981395334338376509928596976452819493322165295742811907321924240495500159701077050591377036912394352400948951341386808051212240846842001506800479419277900035032199191551360755310961524488084012158875659702231907745029484843466725508236865870650300739827277926317766446181417290358421514405614937925368651929357706056037124007253728163671349243641997476329978038972691470999216510996791390782230589104187626056885000540570313458284519752468950154571369179861626675311217412249629895809943218733320684393087061315275859772101422202890644318839190186367667129857055357558505436743974738461554947553214451534167300927647070481367560016210089618798722394643693634325917064357852629456946171045312046583649205764331963023000753115829429525177657719992731670749684249832938034615064572593334395990588971695096336748698164091143566181561468466886565766153042382509909833647756215199582254380707006077765332385642669703012974625181938550945645179409806445474972886473869784269787959636052110998379884414868587654088457139594208711869037005896568817339811823355108710509457872945230993682771779048234172888103460142932452697902903861179482746477005139797980392408214619652607971515287771641649673928453563398043953109008029404660626924878229431806556169727926749200368638589312051435481052832815874118340515072592730777129231993370658493699366447436504449764498316443545097137822282959712700039872094443606067337598876671823145388374759632786283652776269137244934126432880055637026512541048649049469275792455984863165952838491267944374827864759362140391193157322680823879528906420192482633375184690349715523748363710524715509120209577523008956952722167216727659684502881040060781656972067006193770642981248926016160170954144118546042458155950957175986458164273280078712051856089856765417039381352981601543466451832532839201317126642094379691106278054027640970631629959849727892563335409153581227886413383092477106800127340929690172347915396963676483784335074693747216929510055165394507818072135539313752671302026317385604792864009901060580509546587760530385658648511369836010145711656510770633594490919597660525180427096266750492658470566171613789526526174752021751108825245656461890174958817193204214448060716624874396855029324433346938613534096005070908800497933344706284192321428468498879139126187195498103832396993999430667166153493582709433157922592984328490110771900048122275395232292571410975028160281608121462453980293151056659534389614638048195776591460819182789741476269855752284345072002059195002323350337687739542969980262483637645162856683959566279864938068357333476451053233343738956737094241328995648162617528084646770314455235363315277170918196536446281708438044961286641438278152751357)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [45677278862720069501448535912778491922371345282561,45677278862720069501448533494779224697327791011538,17606716251562299090001936396482295,36011359208764097853176,14136488680552615282704088708616002992098040176126261368069276660849080059,3138925055961783817416292011620368285616161373514220337028,380176407142081250802196369524332394314512997221037957,24296722105250441700452374367975800883315386605623454803676290517198600076,25111349620362813662058204668529943920550951027017501703829418,421286934009735298021435603235531368013996404898050120430949398443,13114363926197783905202062736789180132945731474595913133107894484197186039350412081106,1725645590887770360388856754842898618922313061396242928126432821540829,13114423167420261786678934104643052921816577820482477452301267667790060491009066956780,38482485249456035569414618909060463222881422249222302832379514398292169590220458041558028112991515064104376236020,69999232658621294384199888647732175385327992959217793914133334197291965147799478946203791553904932863]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1717712852484311011381479741910151870583611761711464462594893344734677523977093861378219936503972499413655136765832700036475965605277871021407085548825660865146896931098450145387742699858514927500047795903665142099316348142053045666281508630307761175017922818155462570125056212008154275051593747693272416455976282369572361457217228595409432670367225411272988978609870674402870724673713555775666907882569726709657530295505338001997532886774994981025853082090838857709333686690026293883061053255136950278197853479545713161825591190819154151633548190290819889955948215236809958236129874347795206190499017415683509671813500428203712895278021822233999807125478784113621185528745200615223788480254585095780903397368224719839624344810906504864046222771020837202036528215725581286810819143492811953972752703856910794034966797480196210036451236481348504749304608951441218324173206614473997940304347211299738332836832021767801425682824622086561827359301679461806897659845269394338230473398619199991628986881522124475093655113525992720731825091358702997141969007841000102301835885186164996135523654354712013437855095904750513431962074678256476859146563653383947846792642019050671630346011612610899713971998005256499032287607147267560804818943310365586818164688685676191856796425782055416918287840357217976577719054371565559179471142316063014127214995821011424480826630509421477951450416217709958887689007016109847900505438421717569971278744665780018263636468658894004401864362695718363086621852565609536777690511128464898101367295951850291563879291762488795078409682492472016616662640433480793769626895075201620184931492108575495274478229833706240126641086911752271557480332973976263671363425599724916634131631257801567056309804439980278508954892637362675756030171560031480731551524742521819861779126042446753164958722214597562553566782120483307472369062382752795637162060936914323567752740288870730266515506765648353226527961217276658858578137233746935358157915216404447726649158456976816999058398389853917438543713333503020099085680098852083882364272002186884560832469960024419850173322840319447587768768671206525094990228539735039532168066760350279045832636602284822238218900819080007228670749912685110431089422341120645242406049349023663935824635834920408675700074313706979805895281568195329040278113866354894870717189266731660901038908497189559667701277026063583527578062111583821004946720003434124332966731762914977685227491404475071886032185768482203426399403877461408440131558953866993289407628290310762649888238140581602834713213048624480725726545517069075398776699290679840729443305371591937712883243464170958216035643341867565433453424309830341498586732845993167180718676065510194660798180066432944864900593860070489651313550928920700827723180891246363629924201480042950012358840166575996636062983010318765459561480332102908)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [18596479963044756944987,4288379048182891887777912223909,46773628234293815266001978188607431032871938324842,44193861567417687022485523391124076281008117201565627621472635,24297072500628346466200233718854394895212013314687274614787192945796872582,44193861567423898449078337232812098317111081912009338095040936,13805110481278769785280908102858367898980478411327793355347969404899064252,44193861567417687022463741330821333926794348971527767542888953,36223816105967787003270659692445636768914790662952565553313436091436792319]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 37232875151574097864396168620235658631577723934589776904840132546464264285554140646984253860354369812856050662903554858525662042680204554254073034635572321866428715054857949754842363264273985094517280010571205497351748297488436765657282128212987802508098435360010596296204067034526700941728848358391821787534320503251300735468776560091383213928634227026381452714751491779122960777806592175903121754402697851628183938001813645542105037180980806511212322251836512444366710577433807456086441535680860401582499118309267665398085072528196867032818321204145075557620011335942310070483737291933098868692542969845562982296333336290314141307282750056923544445497017146643305294790267625707127386818298230129211682001428062576681455551525020913919175943944811440245135971544477682606679713600080816988312883542624175260600767994168428918253599597690484165516404210780716416544946317828899537812459816961279375762031039382245117460914058249185242656938852025807405060454407724967214293072867599522972074091649718986506134810525877013826055543806799838247672795792458347124279726462613155961733915469193074794048713554777474547065534984361482609819076369851456808366185248011490689802244248688141757669335622467761428087865703590965486607498719017978182638865211280824210234639580565775617287423389490586838847020890836305422396120015564641916156155529767391157340138384460017890423229714505210212399293042720975283463182342299227264812933946338214178482109757078034572989384704311120821219134878824218574903588202622958231778451232218038096692340407541992829965513769758911260758280272006379188262658910311282153075867661717781197486261008678390836783987003218514235353437450729143157556801704208310960664989422307122913035327865542445776755378274983659378682667853271845658110334894928301527676411940162587568110428094906642327826089601212723737525554405833415531492345667484484128203448837606184306071331557709200250497902452009708889951569346505733078446676149568719558515298920469829515054288330526986649725095732111044877389863536463656747586433336215177862515623920327075970977242305961260908446389216027870870004623658075186325015474297301073877246284421497567694162953717669718024995622585276300780204847629048511495156135136064091464438761823521511422850312252334810888263604512975432389296429784325531108538985600585465198901601855380177805900187800351244746427704815350245411914271924205700125692327260483243041266083492599525292046499449450889668186018971236318637832878188823918631862496883388987475512781962677122542840371279487040233759096867322330900062674796889278366431220681333823917257857225326429101994259111316257010379131545843874913705499745767848171910619476850939895748946353698696514681178128942318166089325370871869380939358948408428736598026907586839243936)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [5575839704921883484063541686374403882096950073,5575839704921883484063541538764422495401573178,5575839704921883662332953891028620279237737275,5575839705587795882992850248633289421355121468,5575839704921883632622392948179493681658755901,5575839704921883484063542424244166830479014720,5575839704922532847993075458727819579173796673,45677278960732028163077344003548526276275955989484,3114405127307929595682557729088548295965667037664254262271]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 40933415649658043811573323501151988827597910954226205117424102603574915128720130116076613239261708257812589411854361048103921841446898359562106090429142325402219584896388531332172301312397316236933360643309479899702849982868633381308806203994620351210463459881260130650043633018760868287008842649127288982141486206430178179634405426271940757725748401209653909578710107196339128096017157723940435108584973211763852721225796588395159539292170683206430736097851918675702593265588206021632748441282300182630726441214849933264336918129189818771415808551147305911990812888416731520396484707125859372013891685495662659524869030695849406398722490976925822685191215658310826926933594586929767683810007759979497610701706705194402834431755086986449805028139169090276176194460750309989819601711285930729801207842122218262304580528004096822667306340815702813340899239791292239865719193933682220142383989262523684299062405422161378091178036323044940513160556810224304060475518706993250325265766210792504584235118103682120544658551588709323932098976164567498354319599162241091020621111334007537009507320001189510583612869324272589988439227731238449337734802601914929201377504333169072638912715124059333230793986585226747828286091235299042528194027876317730798600533592348744959177901057033909863878303177931401403643869454158530430420228892894850744129158886267210593221156529238486341556944464573244175312430174885918176437473947459867214673419196496368501819499488863012775448941655209374572356868697644908797483419978432988045343773147860491085653653375019521114515196265303210296793466035569862709853467363191993990771517217691568052339030159211512578357349435926723471948985535810841517279154045271437504451211413576225290140183259767331151472139268156535388448942890852062812429819368863619335075908962715819212176471707789449495468693159027117659549875027060315150723902792840299460529609558849870039077506773108567084403156200943958785589508555681218151684788536416307156634692708560690539865256814304273887626411003629464682952855787540408611480630785909958172945341458799857206778744086501075769499227624417696211867011464834812119525234891804680574571996684260452561061749277431591963432451656419510172129644183059873965906723615093016973776216169338902631139295418461672653251109734622797807927049473711106606665781317518384705690776617524161350326591503559694328605087068431981170126294074102113181150442982522828377422073045675777007904722361431794463191702108011689953216766796130657814557994332218478582263660790594162065935203418475604357973666886342001185193786064014825150009247831349658061027231752458491273442038012836748879003965522349552156476294994396693554581200507799909381619101134935721231030061230794497801746957758557934555505410483961299057)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [680644495229722104988225285478309681069202]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 147 s54 31744 (Replay.Compact.unpack 147 31744 7879444425110630708155922704718384848334959961267847557830432486394128040754685395368689646207521984166109856593144949832875766960783966247405094153527136566475153931899943374679913362024299110470284995270114636959797867238504256806770295511590113508135998954977587959014375568277618097883044697383569531566950431321919094391303739519511511762525209888656962637686912658021551079724888193427561654508006081438440986549933428128811223465901378789595956195220407352328175302399454177482666833336641416134935955993201747211266936361804021573585894544991912200405634834905039307529003246810021873113006729856171137868458312519872238961343149638565434614665852323775021517694749079190128710326868554398871194202273323046395245615943722496279516668058643596368211284087016480175939705610563021840168)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 43864523900516909525867681668512628752 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 31890
  rw [show get s55 31890 = 43864523900516909525867681668512628752 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have bit5 : assign z 7 = false := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 47 = true := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (43864523900516909525867681668512628752 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=27 ∨ i=41 ∨ i=46 ∨ i=79 ∨ i=95 ∨ i=120 ∨ i=125 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (43864523900516909525867681668512628752 : Nat) < 2^k := lt_of_lt_of_le (show (43864523900516909525867681668512628752 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (43864523900516909525867681668512628752 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=27 ∨ i.val=41 ∨ i.val=46 ∨ i.val=79 ∨ i.val=95 ∨ i.val=120 ∨ i.val=125 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
