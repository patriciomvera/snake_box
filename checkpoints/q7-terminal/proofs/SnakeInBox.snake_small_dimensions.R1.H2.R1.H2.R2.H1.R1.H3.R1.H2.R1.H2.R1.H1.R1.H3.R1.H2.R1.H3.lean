import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
def a0 : List Nat := [39464374272,46181904453634,46182978195459,81369497767940,151738241945605,310099059052550,327691245096967,362875617185800,433244361363465,327692318838794,362876690927627,433245435105292,362878838411277,433247582588942,433251877556239,332092513292304,340888606314513,393665164447762,340889143185427,393665701318676,464034445496341,393666775060502,464035519238167,46981746712,49129230361,62014132250,49129426971,62014328860,62014591005,230912744001567,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,406864672362534,512422084644903,512417788629032,389274098044969,420060960624682,389274097127467,525614076891180,420060423622701,384874976874542,525613539889199,420060422705200,525617834987569,525613538971698,406868431835187,420063108370484,406868430917685,543208410681398,402469310664759,420062570451000,55572860986,63089053755,58794151996,63089119293,63089512510,204530908565568,239718501879873,459650896138306,486040249208899,521224621297732,486039175204933,521223547293766,450852653797447,521227842523208,486039173369929,521223545458762,244117085327435,244112788262988,459651433074765,490438295785550,525622667874383,459651431239760,490437758652497,525622130741330,455251237245011,525626425970772,490437756817493,525622128906326,204533591281751,490441517404248,552014168559705,486042931925082,512434434576475,525629111111772,543221297156189,512434433658974,508035313406047,525628573192288,543220759236705,244120307208290,244120305373283,525630184984676,521231601340517,521231599505510,525629647851623,525629646016616,516831405510761,31947657322,33021399147,31409672300,31408623725,33021464686,31947067503,31946543216,31945494641,33020809330,33020285043,33019236468,26577834101,26576785526,22281818231,66311590008,67385331833,65774129274,65773604987,65772556412,67385397373,66311000190,66310475903,66309427328,67384742017,67384217730,67383169155,60941766788,60940718213,56645750918,302267762492004626020765831,274910391472264,266113224183945,266113222611082,274909317206155,274909315633292,257312834621581,556419732115598,547622564827279,547622564302992,547622563254417,556418657849490,556418657325203,556418656276628,538822176313493,538822175264918,538817880297623,279308438048920,266113760596121,279307900653722,279307900129435,560817778692252,547623101763741,547623101239454,547623100190879,560817241297056,560817240772769,560817239724194,543220759761059,543216463745188,279309511921829,274910928015526,274910926442663,279308974526632,279308974002345,279308972953770,560818852565163,556420268658860,556420268134573,556420267085998,560818315169967,560818314645680,560818313597105,552017925607602,552013630640307,3723878398533908750322635641013,295011697808224143180173502,398064284766404,398065358508234,19797929666750622442888318721102030,25962752079892577304330685226324176,305892473645230301950415059,468440545136857,30506893365331175986269552153202909,2416735833167861125340178551007,25962752079897299832967334202347744,454574999821002989960433890,468433028944104,3723878398533656513549465063658,130083280804198016664320581103066182614669075943674,3763492480381300689685440237819,36011917996005155180799,28883389355891336869634975299932416,345287726633222,336490557739271,111413072136,102286266633,3773396000105323967916475683082,36750057930947762262286,113023029519,102285611280,86176993554,696956778759917285346620280948422588240148,468434102685978,111950074139,102285480220,3496097431895766654288593293597,101212262687,236619865813851644096680911161841193251,32470161148251430588709,295005647095979992025796902,1938453072505124126963317885607733932200232,250568889313218673551303019961871634732,297431763849446150641553709,3723878398533872666546276143406,3723878398533872686337485443375,3724023470665244109966185074992,30506576413988409151515739703447858,19797820673622551787526058064613683,2416739461273719718727813075252,101210689845,33207976841616005435704,16771336546733791791863159814881778714424381761,2828570663971066178,112486027587,101211738436,3733781915305948501027127824709,28558900489821163078034899139006790,3486193907448872443835126157640,3477198968457204041,3763492480381300689685441286474,2069153403848387370242970064074012760346955,110875087180,3496085338062165424393195032910,85080165988320244103218655056420966737,3763492480381300689674971222354,32470107067667943395668,30506011840789485334709264214954326,3909597323735077207,249912470448704741061580556596462391646,3050483746679072898637832458591,25962752021863400039028937999552864,3909592900726428002,111412285795,3773395996563080669823899799908,696982703574168056091517481936670884893032,159525534553754731898718516881628860779,1911606726309908463647973577069,36749247256602929566065,3724023470665190046975689232755,4179440331810156906986159477113,309521907741522755330183546,3763492480381354750475570647419,10385811967347694962967165753135485,2466237714718169757560147808638,2972668251002507648,257530126738967899341623683,538817877643652,2468265072334999943,3855294611787321736,28558900489820572764194748492452234,3098725050708693387,114097164684,2828570663970148749,25963990111823803076141878122156437,379621450422038109478523290,2416686261009979831326678323613,2416686261009979831332317598111,295012731510465797989470624,2179001770368223919152820294050,3603145811899355555,25962752096817538851023880478265764,295005647204097169408266661,33207976830610420044200,30506893365324092436534248543588783,30992789678531565498054730271527346,39195906486,29517817253581004345783,29517817271173190390200,30107896891158669955513,30108185121534821667258,30108185147923100733883,39846372423455736304061,3134852824983638463,3711348761659150785,3711348765417247171,26861305980577678692804,31583672463447323906501,31584104822205959606726,31584104822205691007431,340930363327552033328271816,32173968282603196322249,32174472690159777059274,32174472690159508328907,26566410312165588341196,33649960036470056161741,33650104151658132017614,4143711926126645712,4215751927441756626,4215778316257694164,129756600832469,402469848453590,411265941475799,398071264023000,411266478346713,402469310534106,411265403556315,33650536567599693697500,48110946184425621393886,48110946202019418051040,3855534333513404898,4143764709665116644,4143782303461773798,48701314078768254816744,4215848693592887786,472847183614443,481643276636652,468448598135277,472846644646382,481642737668591,508035851194864,516831944217073,516832481087986,4215875087778288116,4576127838426468854,20771713134087215073809799312282105,2047375332365407694500056957029581749096955,4486062474086584828,30992789678531565876379095108882941,3763488852275532137509664199166,227307561616536822869829575170562134527]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 25657725108323997658792944062197466565251040881734181456975245454631821856087207183524770067108879814734081371614751677657963816284660635342448633534209254023969137948781212971281496140881813652305038410226026556993939245120664892060156878350402380231510849741576571210018780626220683336718956348827836968108769904281289726270154452182984301637179224165777690423486145555068603901509122525234748134744815066750113804281094582986029858082724635829883724587666469693742285566650599024914733557332888598585704296404391449032097469725205762701561063205774002669291881608063151926976469160274684714493837902913935314068019938315237056046599338497126027898237576976371931749155644710607165207043457406660220384802098610125981532845526508244213373641299001505306015128103448506150988713682858565200287890247562861812721525578746983152311788233109849690848010562975431679231101418179687034653667787047873117993169179334862806945941105893023283420884592861718893488129080406379177944743805585559896049944657765453922540030751840535061761718248638697742933261056620481286682178914651465110071979724805780456907203094648090612667628477556614753697334265394145304394058793032077072123681041706602092131910486367186096678237742518140990414292452995061383656912145472981882747455850893655164389038621363629551795307516929004250505847540714819234010038177549607146906338736608805584049034568795125478912692432420889019619638908629121838975553416099376464999958764182497409554882608109936682800221712691311218007984370945387403453258609364553049856961531352687709800133773328719807033832621637624988791518412689166778506197945039861724603008712847584002723445691973962778140594217647953118653486579272186256013290929833859098152486335389158233438892287665495138342567842312583884460974938507489527624112509247338080201471902337008256149063032639487244124510513477375622684089522268954935728402902212163453275272053735718860756724324695347141958339581839241042334570152311870691521562061043892539144023317140597826927644967235906591891226510224161402560735567615074678042109530786762631480885157073902100028491167016664233774184562459890901067347359121822710095724859445305291593088190781991527979620556506246672581534180312721899310762943994075479445016677762536665150838123397286014062814316704638886695902299349690662424010052297708486038713100590860704522879687694037479054624759855221307439709496738444868190705489236591140632771955436965404429857358648179370824444486848056199759751893001911251306623701347212572271722123369948465400983771534643900650114092707806946810642510636948897177735056923674606523611590271536811465671105317206159205335542299713613239250803086583648555792161857046864493522682985073067626171877013204412972377452992643720012299059752281644051006948902483191589247713994681642085898169594968797367481895104066947832767883459985667579928395001577948138993057616745147621943739163738459565826240275743672177028924921876461164996944984141094082817158359699127404493783042665323740916661307657179537911650382129942090496449440840531520418013943755572920319036132661228128250826871332022886909450305434680874109732415185085844081966865006155445472966664768080871301146875688293197475040542400889669181679921183889392661426279131303035923477077018353320836076058120357761345486338309453199650410208955388574978422635511092728408229923891581454011690041046414603446783919842349439451088072349935794704318881757686770169246084968991391433465535293599548507258153109458142458925784588087200063966261934861847934714360551861533077225824602270909580696558669706194546991796161896781902213425310263945147940021760316076575415135647532392013348340988316048336019561233011956693953252701816833040812627174723623442687582793643579928491872144421499089915357174623775027415399561378499477956475595353820654726154657658513306082872557457336012849198204839363440991381543900762458184453561609940814674331104436621379666807564462435825266342419695562769908945165206132676852203317231347396227303842763867471233178773499347274696875661956831440889761710898180175484162050)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [128627398491811972173559147576616383868773358834176,295012731618618168333963777,2535609505025602480425011155459,2386981745581888718978416480776,27747505066844585657975389919941131,101211410956,111411237389,102284431886,3773395991840137655824617050639,5709469936918560072515004448829761915332366865,5709469946223156043013043959928746906203984405,3724023470665244090174975775254,4060585995976298829747195679255,4035508973682332184,37635699906033354150426,138856394134090651218749632961140965422449468805663,32027385062549857800737,2416692306082340262381890441762,2466271571725911845520245133859,4139811735620833014505708589604,3773381483992414502928971338279,3050424501049752422387882791464,2466271564641623431916009689641,2466271564641497324523736404522,233964330370480523301738883669832733230,301058541002038669656855088,2466271562427293443953771582006,3763492480381030438512956445240,459410703171527897864081978,3169357424292756897252252848701,10385851615283155049269660640612930,393640733708868,3224852227480261190,2416744296976998177242364416585,30506893365320402961618717065876042,36011990053599193240141,547623098323534,3981650504696468047,275160580959274943604685319674409390673,2476113429001218344078231376467,251482546378110312668205652,272039746142385536235868759,113023685208,3496097431305398786334775841369,468448596136538,2416716486811801317281138250333,2416686261453242209024809800286,2846466286233031263,94766928480,1050898964644139659874939377718158842172010,110337495659,309522645467146318597034607,102821302896,3793203032468739777818262508145,696982703330798930958641585321491863442035,98526663285,9087618921352024811394728581337719,23762234893601007637115,27894593875670116110975,102823268993,3793203041324257920264383107714,696982703574227489305465317472948042207875,2109658994280714175353414521480,39191745166,82218968284547720641939886652459172747874281853593,2069121502376488532262019579972065099387547,1181601951116881242091386101238852461433507,162849983875831552967326372924772225733,2047343430893508856516154993875841633620679,4219006047621419924979259282120,257530126901150262483522252,3405101791461774029,309522645683396082896179918,4233764126655845071,4630230433353634512,88066000787961100660617647260485692011685762962136,297428516934245611226206937,295010370129103360006689499,3733781915305984529824146789084,166173703189637101787670385428721013473,309521907705489559727772386,110339330787,101210493668,110874170085,2535609509748563508814213518057,696979375635865440794415236090391373353706,102284235499,2337513710559841927693408277230,114634298095,165508440075380148787892417523900486385,309522350427347328759075570,20284846161032871924516318848422643,112487011060,115168023285,101209379574,114632463095,4228957926297193634582754235128,309517775202462680950510329,2535609512109710710468713059067,37783526058004213338877,28558900489821458225909292165796606,114095854335,85080409416844732296273599627350250243,112486945540,3733781919438559667069225145094,115169596167,169494257635361510844028435956245074696,33588908374265346747397268000871180,3050507925195465184623451050765,152738340438469467284614626496440655161901146313492,124972127882464371788381006669516845002222396412697,3387146614605051960193750602522,119854553598524151624754385337469342149332842484510,20771415992205140432098727211340581,26612432974071876165585884099515181,25962752021863400147132920974054191,2535592584787088904005767172912,261155133526665655663465265,8729839986348297741422441698602966192894480238668089004858,2535592583753909079911220319035,237277583079404843588110059891242177345,113021457218,102284038979,696981373615926288814909220071280999535433,309522350427347328489657162,3783299521305122741461758972747,3783298311640982981925326918476,2416724951801295813707712205647,111949288272,696978713942792046971073328147257774084945,275167477691614204853775309866681635673,8609116764865172951459556796577227566078399328,167502200840368185860295686196086313827,2900663432448316261,233964330687431858985564340726730330985,1785945435263309837466267668918462792864628,27894305548517612491640,6106192649492625049894424277013504384630213664543225451395,30992789678531565876407676505527172,30993988149561577994042411918922631,28558900526089675608296530588996488,298635670749404501880968073,684580520377549009000295259952008107319018234850963728340403524547,9220546842732479378997592127841668824813237364536503473115,10200936920124873212982187474510914152813252264070746379263]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 45919843534024738761033911028172829107969882959795149270602444416571441023135770481125420000608139442036946965533013103850116296927330491537832852859518144962094678649117478428335974112097355721858258468899874743487033210832876975869464929790574740138522306977234443073508585607493756774934668547069871360600849292502757515572930121279565943950433878983448370184901209836874529466614110022898156983953271959111571059395660194378591147944588293339444782629574087300353667992356708346622195697105375544418723408598868328520897933847572739575518994018165527760468819965865177304066139793447902079581448133712449135121809546052727878995343998149041573188207584503328042400525573045982241977630025060882946100921525708514959099578717324355773134842336643745793357221889112211839729789841644076724999775742024487504296423191651686804981825920748693253772853350425195737817163411863925645006056904408970728567956768577253689643182932538510443003352913852730002217171943143994520650968824374711594588927028512767203531694850251740999051720882609191072914729302128502383106653522363756820803583610541680021623343060161641947961978470467331096714683900542948972713462155048063465553345624629648100026416286962466800697598156274070303456034357081900334117501533815810292007600751723052977604032512154579406128274556940772011671624273533885034156469605174115584828811985714975140626376560901436349432250791275887531082711376313517617287181093727884855073873204529452809553084650101553325370547035458437304615425440993781939716780609705759853946859333044133432309281693993544242586805618740229635582163023036363029721244038175827763092637090186730217996954323794073847356145260690131658893739431938821082279364031645295734352369570358249616417007112122608072522283136945851250092585251647608589142241101017723072880186340347576175188435081865700774110455042165836161813255102151580031004013892208430873229174866411745420536036981253688016707661848893361389532237013504568871147027926426324781012477507323989975551232465023364400844004064730915875097787284750592699663418011346026529341753012875159148122134434916089657691780871661602228607098491374571325406888974445566515167991067107650969465311818821077535016326984785295464978228369159950763528746035410589466765584786890849257264890450552820689761485853554365010478961674908783445179516631046978531257360562385390553847073999270978812961478264922670835148169139848816096168985555781905115034344730812762587888342620299426179547529299671954912951731794383218862548669123871542698168785240466322773459949904901063867042180283812866280656763152284039195198732378676104631054372203582496529833239600440078402289416932289408166754098783924475899988223549275004438150855530961374441426858793338582117438437121751969049896915511066754845830915049566282160129384472861836123950763389416402459339558998471362958368779456514838106991384590554263950009482924437178257603000126526077453772383975441811248433870176589169609729457808487410751516914583239136071095659279524892370421977722512098004284872389667128030754082680659382712926612982095142012681597849267535000183775673084088752789982191234147278111660026658457537700117748720728896396476693327617292399533236322093860802354920913798457284909339621)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [10201044684313834153625895206428658640058487630106795873383,20771653708129330552812377542399080,268413411711560619584590963,233956541588431926896805751359568647301,302259202013680962824377478,152006028371607563892840224046189861663525652567403,2525666087502454565111929017709,308312096280054001072412016,93181613401333134115239829275640202555552254432629,4575870552166602102,2139414292858685480646556489085,147559967137095173201442305608042386815,5983515176145553587961698303743831407216922363413180421513,1911588588438081488895001269644,33650194232446772450701,1328613909733387830807173509676222508078482,2060145019929785945975986460052,11749322151533531020139477202779984739454955158291440276030204046319164082206801393329486346491306,258610385899970947587684769633538421501519378465379341547102334947523442280236781884996383148995501162239929879172112773907518975]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1420918991498489860528827262288183228332146968124004554222890187064220603206646864183618342735720931406270368156531213652916969801174386684020605153815909592443539762729566780779115331684494584812777071603625410853258335374817710803625515694299689612296062771564920079908586182636694283586520284769275475978626526618479806340080229503282177960398240909570937229704758667169079254374072017252471442098137279403419552265109108322510423992059166833936024169429196605523632122377756789694738192049214801068643054623189191074652488273518960349562441712058973772767148501987957486777617397872278125567678806745095163457355872547806211082001860278130661260513407910689424326435642358769475013426480646310659914459449956677309408185454246672690149358769886482276211369473944555558641781179863022458035263799223814233352929011274094045263633688489256812381056907799049117387522760161352860972351072286849158323695731735879377505131432645763986592850769441110998985015445180064730651235911124960011504428154335675247342350981854051664986561050330292115354592882860436331525412021225083730094766094427835283867042387284693073703158564488736076078622571542818623568917783435496939574496379244694985875571840525192880563942497151585605139240956284929241287809710029357985641171505252629675801190581662588738373067099382075471070852485193033849829507785567027925333524179888175636431418542013637250697826630083645052283530057115065417193416777874121292854615736293881646469459408352761696916070892147356992281200536590250439043296498488893600724662938858186040937382180572797233587740136368853565169226232350713332976894386097882910663540134241099000990731588042661946924391463235618711534020106163136409431186305553491151382317871148559164543900991087412034966383332049812517117816549538710918249775000021629177083282653508273191908573565590475486687941072576458581677243806158204642343064089572554538650236682830753505691131064964754479333884838001521637321287957407289261030009379119860889445325303821878088941759663700099022388583938569618905132789980525648677817112097913496753688914211739258453762511614615702937489531244004226265244498623052831847404896731720115227314067066986168350296418124713171719807367168798538649658888267990076565450460404144429558471350639847787546719232611483382696101801900573953172238923200436836452468227077242416317562999720845186516030989589633356300271051149785455232666691218907934655140500308716937763897438322136419669027085274509072106066562425466907410753552890094187849608579602739984882347892472310350905218798854596544030624394085898724496440954312289059123291365298824632335049196202821826374383877341694346096602791022549287313670943766557677396322916593187284071736520922927493175880704987908259512168010880051068036055631875214039277731557794586009770758317409272)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2139403405146746744934171711186,162184315232253784187805583845217179355,18555592170577879776041239267273090913227937659,301051014243997462827767676,30993433484732839216586597277996930,2139420336602033732033748539270,28640030164507824100883262134851473,36750112053307322603411,295011697808224134318659476,8656304126261988136593330431906608237967186823476545886125,2179001774795568617424694122414,15254224173691406717715146692794292,308312834257920928134240182,30506001942105612290022095569295287,3763488853161065929439659825082,301051014243997454774671291,1393962083753917242428111509763975620499395,37044989691937404327876,110876399557,309522645737434884141356998,110338545607,3909566521305733064,3441099793833662409,3909566521306519498,309522350517476503427225547,3333000191993845709,4558164037853517774,2535607095586705378292838963151,28883349741810079809523764511774674,86177912787,309521021829358088429115348,2900667845796960213,2139403403818473021456029194203,111946930140,279293744178296237845059550,2505885650621626557101383456736,1377629194592925852690858708091605994215398,111947716583,115708041192,116243077097,3441099793833465835,543216461879276,268413411801764561581709293,268413411711560621195204590,305890702523649436389349359,4169536812676609585301170165745,3783299521305050677269577537522,538817878431731,2139414284149948771611616122871,309522645665377284733540344,538809288497145,1822466579672259847426824640508,301056917436268435808065534,152736556182827011896477696010168569419336030361599]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2350763428454988574271541488445269599427312190010875905579287780325792508973619204335695448503336488808387118659170611053424903367304576151299267088940092690969257763642470272834083340597205473624402800147890607266157047934907397146122339614869653468048709874210987680640753218698473802119251638958738414607345297086715104269168175180364287577529671075911834949292724239357684757168377462032041827733728363259817436830915752870310790578779438480156394202925372492625965532494129601203843235614157594950099984390862915818568507302350971052097401247021546499543804573604909575989011227055650264488475672751357667598279537248026433033658005699898569766250532103981886021368896789866735980801619909971516825388896952986967070965569501706239892615839106115315429819000056551812632876457063494044275729843694394178655061269001040569617681548582235001031142285265306246301053984035840205425059024647942274188597889877944228250841188281937415228332788839442982470910015738490357639436303721346397023807254193490026922333803209372240397253377713833807497637105389235508282218397611882159697057296372300302211415004044837934823526680886517522940707872208947441496373832304399468894815939409191653787470923924983782452751520324708692579604515493098942755216838452750971020450151866719389652338705839301594413083846848488015425970963681144555360583489678893147902338491028004982863962092317627354730986832570765579806317850534007237323006924471651506316230812955728489485068888059314904284369187881537505086571224765555453666482558186113592757974082943429001477459939029896350036966152016530983388791768730362244416726503352386465305180929226882408976637608320927723797025948325389005875961455681048191029824124993246720412516524601961861019296171006835397563855923702870742973373995380741043187178416063023561803831196596973365503881565404918835689073308476301891629599709019147317803414276894769854453367986846112705782457637129891376495168679400985239027662910861054480904090326611941688259546306943261032908570934079594824409559839928941565223586185673396072120110297745942008043658085191830214495457101309761743937281555108280922993668848656187717810335402500098077519146882415280272186085082207986806428877618709361630156735077958901332691757064135524001207990255538706528436160241314116591766877380660581527655625492787860742468251560484039010650609043972456828912182909751687166803383514568433729650325902036532673645465853481657162753173683010245815212390762030432834601742505170577531238406098624740797929906447565411982904525009143933868382155260971378790586339446397948720659864490354674509916134984957172661888061069722270269756587471521272843035299276271567801641559135955514471106712529930360678270017645977513909323902258497392317749600685759916476675125449372841279392048035441560499928784401246717995761734772343944289097054536459697036074815689839376004980474995969439982490386176997)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2822658050524519784743469717506,4053725690921359363,525612734584837,2139419128709628192471013136393,3733769825604958437173826885642,1355828522015276652745439192563917984012312,2505891693922505007149987010586,20203419379522542775383481527212061,143573906237714960561152654918059431967,2828601454055200801,2079929089491877701312470161444,278081423725371495029708839,3060342529211794655077980969000,393664624465961,2047372673909416101696358834950747172673580,3477168178373072941,3477168178370844718,4630195248981481519,94767061041,272039746142106232361490489,115170383930,3981650504697387067,3723869932510838033847187839037,4053699299419363393,110873253954,77050320963,305885389230775280165591109,3733781915305984538622387296326,78930589676792392598726231320005211895698190997590,18554916981897254793004451798469615983517800535,309521760131528172884662360,11285532906956231637428958987756595660571416671,2386991418316611182935186610273,30505942512520507894589773817059426,547622561388643,30505942512520507606339600282032232,4053730104537192559,2525703575124884535462131931248,36601799413621196593266,261159709220025824889739379,295009779743183624014010484,309521021829358072054552695,116241766520,30993433484724132335303426693503097,308309292032646041167403131,95841982588,393664624662653,2079920626715974224237244029056,20771713123204816301605542233118850,2139417920078073660926666217605,17526111601279579430322238547597447,516230216621349077870450824,696978714916476474264982386933970236348555,268405146561409287078221964,327668424644750,2525699940082239386080355621007,305885979526554850129713296,3763492480381246631094869956753,3763488851832684163550658042002,3723874771756413820453822175382,2535602259293131199588933605528,2228519375481486008107172141215,301054408372735064688072865,309522350427347330101254306,4486097655238760611,301054408678979835053250728,113020541097,19797543371422103634332423969347770,20528274693979708235415436524558524,3763492480381246611295070230717,301058836167914263832041662,301051014117843888650164416,301051013685478532941748417,229719520333741153487624386,2535602259293131225977212672195,308313423688925805147920582,15659604969511309119721916924139719,17282524576943847496705151156918476,295010370147111160102131917,25963356247833783017090301526055118,1355848462382493110697730643467762588063955,92084461241037882545024819262265094300306761750748,35569466286038946715870,2822658041669001642297349118175,28558900526089675608296515823442144,28558890615315806407566541582211297,18256347678913287934654244387068132,1125508632103991030462686182256869025419969172814436585,37783417958417406105835,1203380024952541197647945583918601238223089,301054408534926234663262451,86177192180,25962752096817538851017276697516278,2466248598445738116050577987832,18824215531317459691448955432081661,1176158104351267937225403544191090550905088,4125695326173927681,3242734684593887492,222468621638926662837901573,4100212171067032228439365916936,2846554257901984009,3723878398533872664338930374922,4017683700299798795,3260977809439725841,2139420337929586730020476229906,309521760131561166825888020,115708172565,261158970269176840963725590,170161387157154585189711884206973065495,2060181287704392399250813884698,25962752021863252519130538699430171,25962752096817538833002884093712668,4107557767329782045,229723652836803212342008095,2228553230421985696149980944676,111947454757,3179160593728676871366569761063,696981374102783336584288512231770889918761,2466248598445701970702373591338,2505848169197843091267099695404,538817876072749,92085308712922206744023357077123405420566986004782,4630261234711533871,3405119383649786160,15659604969511309263837104999995699,4486062470865819956,551988664080694,305886717450398385488664890,170161874024146978508079233787874285891,3405132584231770436,272040189170404508719323462,4630248025539615047,301054408372735060392057160,35274390528624593082697,85080409565408419409273415886410094926,3723878398533872664343494793551,137391190420599654524171460926016194129685206800724,3723869935315049426208776001884,28558900489821458297999871284517213,85080409565408419114035370538346453342,111411501407,10036511496778679863754281144069436757753764207,82219102181609616216117009391727182674141669792131,10201343989618291216593736916584403235322006847096797993357,3763604910925408868345191471502,3773395996563116707419159271823,276875892503038181134440848,11062394778565036960462012813493161023825811864,298640689741153570307316121,2228553220534314620686386731421,3410824923857832768382480564114144388249747307221919966009557777521068,464033369692589,3405119387944753582,32470161110855148247471,2466237714718043645774659852720,3525793482629348993020049103281,2466237714718043650173511965107,461828554846755164491028916,3060342538067312797524101568949,253902021312825652406753719,3763492480380868238557358758329,17931789507548154728430298143431099,464033369758140,261150115777978264850504126,227301668694507496554764735,301058098532389076026005953,459410703171492704633395651,149555432050354591664331365840530315722,3773395991840173693419876522443,305890112173789270858406352,253902021276796855387789777,2178967920740494672309856377298,25962742186043669650287302456285651,2228553227175755047148752345557,308309292032635029942901206,2505885651211994240328923126236,261159413819881673613482462,2047288275071379202564536148503400390859235,212689218214041012613627259220384061925,276872497293144161027922411,4540037459091298797,4630248007016651246,4485992089236019695,2466271568036058467073384290801,3060412656207626294195643914740,301058098586432271553436150,1382992619900797707603209543515723709520376,165507141783267514213567019254441712125,30992789678532008598230261161761278,30992789678532008598214867998972415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 607193399786420860570596899714392003430614008563111507907499020067762389026602878681928068000039579998399175887737679278779238592378824893540653747611938864482042360209750722720628024874747689316126855135139864265440043973837162882506867628287168387131156505098295043739917055362244251014408086184386535596472429896192549510545117606373969680326623173577595768306348930591434871257206457996929271372613079821488719539453395915909719913498765152306747124100628910323474268664096291987390626628688605797268967881865939029508203726078181579552008940834952088994390828472648480020705666013971246955343489805213261928822630843148603452427877619767420813923934153364343050457888335701496873097271417335035852545238828162245916354170314274404888417654564175227759756934305468219645316125922147833160814897860192464859143553027976318644158123682819403979001778259403598387168216810835371590092285252729470246668430130462591299501968465990697658896049828128194861641471963973899180094815788536110086752820722896605402345086410288046217407279156006199927139401313925528257363913907177869542250276766813206328207212785470234388806235681401202940884297564897386385259535450086543557825807510644161279685941467533991028423368293829499691695882364516003154055405505767201632593121850360518578269970221964863681854214898926558441003378660834959373489967329844153192098715440891736850241082784381153218408383382433660068673855680249560185416606659587709816584012611925866476113560048396303086083018182736690937652990004707473207381072180685020011620146176551216188041004711667907676275034705792110219702201807567013436092548045063246774146613318448156528738448822375910454412013036943273615052025118135211813769824383682876393483560136731863154974597417980705438892983603064691508153428184909188566804540064017906448761023786417076312100572261707344137217144791749597750636891526892835030057771136713521056420035740235337594207800308756062791577685237014529719183668785784001957917435173161947687751692405387198210581563417142479743193601577955295381263537340929408614351404384540624835501169246980111799066209188489145963550850476381228472684014059269599867969406599451065131528884251354721828101320938588620589478421361382019789418577245878524366356231355287755221247787376903382938964326589396078499027934758229740613060872721747868109337338779500534278951716043218916373176600315714188126266548544086814322344112564947483772215157852518404547642140452002030899857878130124690628653398722104595889828345808733558430455659429209819196763174686704912291745375710483749974942331799343975814203366366336308740611636862836739755004178641716963651091747752643767869062350703758300564004689689433417402716385840414727006486132765274025561257509271097328747621743561660203143821175901138108098577692727765788062112906507454770054086781811346337423685317886235846208047814090515625214442943934907977994472593797225600090536635175179738365348939949669241956914856384825321355919969230935997483222115541092551063882688320832759365684854780454783975975634897817958935766918460276926563903914873749689760569904664570195135884876343693940022120655925139467344080862153524620926331679076965018225229332618056232475590580678973786395364285394647495340591343808213650397891953680051879192421755382742226639683523971038927085029103826419708024646036631750161284011313258350441874423827190967243576363371523301990368474257193514078611105106112129926580986905809383080179682027763788830897278159695495838549703879029045942161662)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [29517763210385475901952,36749247195020614605315,301050276302176912354679301,4179382293777139200836807956998,414717170080877451567700305204400855803208330862138447928985033224,20203191567125899737033670284450318,1355828522015276618891826768423376452753940,80427705743796209186721612236208445973,3179184782133857213492353767962,45803153812212018874504323989431710922491909462046297550887462,3073789389418605591108068645082763334076352565537865020444795487001146,696981373615767782922593417164850370845259,5296942204771285925367263320190181344994273675943732452140,696976719776339251570046730901849897638701,646599390186290168226448590307631455496467307429239745,5419550830796021552959839837841738820487604361680977533900,1377609918271978099787750343574743568554958,2912024772701162518222692163779606676568546425319397876501986656263163,45677323447882897803023700617724596927442209610751]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 71357463164237893322750756043293373535445266356109898033011267139425932795534934381846230952715167406641502018673518647919320972997955668774782760758733234820089491614499146921550905130230309288354210237665067526989728571414474588462097149348756511303575905674706978044931387151033552246060834667652916919446465221310457507781049237842432669448168610776750201152400747607130067796944303606391993401320204614667407875629366989221417613579118224558761741692483468231730711374800331309874531707781188938729101914558359562016927020386552906645945264100785199713298438084480102785119562418307956301507036099029451151438714830396615048382924457524083099852617720726748012565130631404062430779669254414306788383987540287770243939971007019306051601161476326818379088934449052217851889970333759085296476588735300082206718014502844638875731470959333630626290570038074071455018760491378791186550060031382580492210225585426340974689663365294359291927294204910733819837336815396139131679889314037330005039339590726768565933342578029872671711945213537191635164457876525887791582725688075895054221527924162750048115658915837939365408297783021009250774521036559281154276688897156033874076312966156544689504810731780035725876977332394047993244803958883080968660400651718098167623545050074666492875322354988889719624126604532995276506320310360243222075571367777854119962801992855303955871786690237853422516450412263732496594468142684595652848854797575615583805025995448782959775293717318549525501758696639089835221249784806607895821025168344256359667129059853191599550198820899832190897786739049984251829598512059011736770795875891099419812691177416494501343062595203979245913006726172107665152177554355742192294923967601779049248805652743232048929140353413390254983767127131147439828471216014288675769290523041524536782966382018404671049848487956181088817326470774478875239148887465828611360722074483671143048162067837008598810374466971356566867827693432927476700953038476048980863897063732536158428265032144683294635133057663229955098902942422011905609161207669150043677667241363983374696876838882620072013467616288320683170098855695309855588645953601184787820547592750370875895516687615719029580493966130020662399314499275164885778990222585838593366953389301000206708825342460926732215777690480120565656220368585911096632290027613220984325443755369552576953751004582486291021356283784736048740303305598762853579841223497287544337637331429644260759478965689104192816896296535221885472126204472345990134739208995804003061450679798107935388421901471417695316586422946596877994553120839159170381085236880025663551047977529721695849439484661688260351797847680848097708232223849552376089832404176840639572478080200905656344782392223610368266379154669118321307623931999284649100859064731358)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4630230441943571456,15745023091536398202709564798879574753651923988,46773628223418737879296611076523108576694528318485,143569281283748493422727492815609306298,252571250958863290673269543918372560061,2525669720921750189614031707326,78930054148549503033161321991856246025501041401068,1377625204962054981138424988636404317822197,250569863037253999955964889059223018742,9858089164411542059226198778671796567923629307,8609116764865172951459555762766826943852715267,5002631209118388828555875199375152339539756622835629399306,17850659854619059009275737274326283,3981527350535789836,9635016396158636867805963199893958623680961816,124972127893364705967815209285264568880633238723866,13357449528459344740454269494832734680067910202588534625336742816251801716547578961208,268414002115584923433704761,33650464503393553620315,94768242031,696962762638974782829834699979537490386289,5709649634588562268607797672161985380414725496,78930009568839173487973010678672462025534076001780,78930455823322535880699412203699457027491797540351]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2868731706404170899343374616615618505335649011898266980175056648486013895477121666205969560159667060030175302713502782055879279048228568708061612906741734855159222679283329148209187471129664155201778129191163265170394488601885584310163456593654079350459302666703619282419816918252952358264375001755299427139181154365924139458508251560060884328190415872305179339100667058470854428771304413994781132621206829233501598358333272830443899479943412264029894317011226339881221135397951378374515970939466664928891273257129866374363976722121712609561337115918463879637389624132572063684435379226992296383653334286022659156694130931729701330087566072133876935901107333641411463490195599339109013765944143884346809856895429078594535040840294538126387501621554185552863331870548775374363824496572290891222129652347177626797827686582669615219118192861557851726366544793898070581195502806868490458246983209560468324880661082544315040656754342168998262598503520981263424061785107588156191253293796853890075548367665448173079376130328195860428593406615374486409955913313468096453878971048471723542673250268120000410810593471643091689794404369821815478899370790664041211744587328727041675664746444885405230931991875194693998671990785968602194435924078703596771084053725199195595873953685507828699744620067654378590973907438153240447240728001508192383065283270121196811587670049292558138110067264498197182324055702025030138163404237504671939306820963677205807866299063283364141307205430596596826587562938040560794274840912709308355108138607066087917461054434822435248872471164894268784697734727564197684634125599252821402958834720851245949595139772177753370161413553769877107996414122373655080516685734266213387080770945502909552992315189820008707103748609625974932754103763093046047063193312125816040744986885715986743811757566316810620706223681046629338286153680384470664533854850563306292899814140566650078967096238633983685720379916857068061166354732915640067280685196016689326228042014665190782403460985452053072321895899285804947304580838751665066771273055818706229212031555253658137389663651688944258441036340783925898784145368767591306272278304957638250800065447915303822758361376197032533497998105523261509995453457480219010461770469155410514081175287360880008804546207154998491311095361597946816761533548458547958787228231793280501536630707260910066092439799956130014359718841004617047330372820115962547665135446943737662960446558241584755896670285563217581899187785850915487656383261901474944808863430040234644124405647793579849057482946961636473352516754639430680887347820305492132854634651957223010344253581315364580743287883823471263125921524819186194967348418457200837237404145927289602038781563826312405538674780506411183568279404305648967303552470999271674163249406803150315869495411896369150)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [102823141112,168167706273830821572112055185643937534,508976661703661302822215424,2456334188499559260167361175323,80757600544266084901756893431337685036722810920739,2139349002893325032042703003586,628619994813569410913279514215174440094128969337675717,6106108834199218327046814864444867074194331044789736349678,90989360890887612697430911022711485025384006819832,50624654517959267039476615933899529016871111819422779035525117,4129922732009827311841416454143]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 39396375366671416146526557021834235733634067789148583583857070875946241873130151285069428227828664150923542529770762197131587973895290276337091980305387026777497778385323421779134699748189605089731256035931424663879429720908778034897066637965626160907546699951115933535819029040720497043657762798800770383350431194064814976489193330956406659387064365679835232865686585639683441141492260747503923778029966972090820148762450269707504873746164687368911639760766317656845217975779860340778142480605266140340191798430177167919895115728575431147314053019079354579393814398415050812816091030081204320026394928229581035730494104817410121960951432149577339532041840281690811019174166636450483144602465258408841639517376429045576915129340308120327044559730196603649660001268567228019807848913701901897501914026709412911621110949706627415219404054219007566351634102025865570055209797109995482074773799868421116383051473478275810224389231816469778159413876992409514721317767886867339071092507488151823831276037500111774446154840723270651744373827921322156067653814012212454556995482768241691328834328351065840663579964644162276481035863025855114745379837084232037757667761932085878674846268883475323636325536248043139819730976056954776431847507319350762462659703848728166321359324702536353099291551744670224624141178921632833007524147949141091527156120678622227996971628495335895956000996745595633438679094914977358974350826956786032138801322332512784070500612180085198684185577163705509379678340202306364843235284639960445795956852735152186407620759820193812642888979249360205719616303240360708579630695693136449451264579002063580854478618920123186679512467779800435898902874807577796735071944719193186179891670321205803780834759791686887155660110442883262347369484246424498285050511022386750593036281665344667303473969443956060415274238762790794551200548826976530198755886977193813414879859495473331324640684582669095871894327662128937402110725851823848242769947994352945118330715044499566347463852190454737086457777832712728896164153714234895924592308328089771884529919677476591133934930774998006430760981469676120140151142839683734915420913321907180077379278572436400942631174764039954265165744040350968262053403005496640753428893595235856249439409924067735451942333986523034436818453484999121442282195174841116185741837747490172497592182839107360078985153971973674330240737107006204604844999609333938516171682771833028175204581158509040034722190835121869665064084494070263452671772601790313979901794480216856427612925964546024322082372305269982500768927524393060220322642671769118384833005598124097268621626162552049382308298425066519314800767781906562035373709791870754249831180446313345427815595883009335362248385036065122437917079242750)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [696982703330798930958641621352485758181440,2139345365932488840331598667977,305894244658814945802494155,241813648884704646470443213,276875892503018377040208079,2900654636356608209,23762162853617411596499,105505988820,10223433859156518355135774653358294,308313424697861878548537559,309522645521213707139391705,2535607095586705494855033200859,309521317409670403855229148,472846642585821,85080734133502650473727616095751119072,1742415213866376141121909435269780821942503,3369037809536082152,83086567383553278262497110602514604269,295011108088938316237152495,309518217924320462598316273,208701534226686264848368706165713477877,170161711527160271948743985524848075000,3909592909584802041,37340479921228655141116,4125765703511384317,85080409446555291025315261403993481471,32470161148255189770497,3783433712218764044866279121154,37783490024808610930948,33208156686498232377608,4053593749522489609,4486128434318418187,3763492480381300687475947512077,30830530399284500837685474016796942,30830500685096632955806379701870864,295011108088938300935807254,25475914766627096899847910121709850,25477232093217512236695174521987360,3723878398533872721521858093345,16771407327461332594139393022149968706108170534,16771407327461332594139391546356399613815595309,272040927093997319185670447,33798488866542830002485,16771385549389606205713556529441638531110543672,10214966459026624975600966478395274782433780048,137392037848919196018428872005521506458925913645395,618755717671935898827764357241747026850681910987323943722783252842,9318321265368873911149021615724841558600435135439221465461,30992789678531565876357098164429174,2387020436816935488611519832440,1306833844408533277612963004447379299672446,394966294112930720182535660555571797037913097085662219160619491732,718439503749197196593603008461291973944983794472886682,257530865419563517665386919,1393964077190173596047091837218573157540266,291385068013400438760284587,1026787493574709557215508456266298907619152233212792799624361923247109004480648587582913782194,36679024818073375479808928970702933264583548486228196177425391431022220251359626087598307075871241873370594419199]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 80101081395306920093534586704168215155448295615326629040596616691352923771172884398295760106865943157902541381872381889422741482973238011367358246235554916028738111462770407629583483009404891700266131411396205073672602110411042654230358427380750498698477792859752264110881778568599130414758656684452293614516274700564952343136083611611544423781437623824640772978928523895193797542294191602710162930616507008539227709525694767260531923009492375290470855744242187757300069861503146269711745496164638176806409775824286197050629292927212985747285497031231785131203324528908894265664262236087453456774021872212473424501408584635427452520533530408842011640163392066579644363461886598971728941844215088167617823126849727588503265465708897667258539822404161046629492550530383517671201194603285375409688293479182943125097956627978708735857946688209302148190347291397870709417878337348360070873193048585834258310054298408467595543690078066435100933535226389394890997498695762233531449783833423727352293496463909632818916807183167146037333034140882914638593056538973070387599337167975734684615515656236404437042987367471140091157740196275888221969097194527274673515075975616323124119648166894567970815359084309400399845518830771996836806022057656080357165892951731129337392968305481619483088211712860918873501317792686687824681715746237950466668769161532187250292410591061409318931131974034619309053951598909281499689932198641703869521838193802042558250696275145858482041565124612227309609164788386895569270337805740307616883212783554814091385018143988347820180884576223817078008292840926694941032376842366244652243892794369155313472711455584015191409964066848119213720251922118526392306646298752448852677424050504285719912817706724785108362863089508923338326342475903402460494943744119825692918194633022344254393475562257166908631499391568686750704414587746850742488960596918123944659457272205961059424292215844573675868770928339441264845214975891094027407104496259796539192450515877031704644145745344640827921338427067575895693419138194967224572927842576307703260952246308862606803832552633976637048073938733853895515342517189349751366545306199790285347489791481711287651431849257902827821088508722614754068252070608167944278596679979471846781075527382531262365081532614355686133011489990631582969182296141966484562719771873169590794114928895882231525235413776096068320450122751462481005195727794332575273761824618445452188785245720779737353982861407262969519153501969637824352460902596763148691544212793230293589342224842220813347042333165091157081557297792105308363758090436449528331150879974645018381402753662349286176513288651507710442973504769606912501582667468767914903369770873199347658219691758144180271613584259645012899686723300948208711202157330185385358841655519183943879599249914176116776684975251330532385030571503415722025975352190833569019774105515440661901591085343454343144219961213027442402596797182033)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [121360712867446556807935826220387902761045047458193710885992268013922898247622312281547270,199393368086580535796344335724540633609,673540711948754501456311403909522107041419808863330926,10304702164991478401066422056657521,1039985999959138827778778063984535622296299,2535609509748473419229479871213,37635573774458804380399,251480184870609704674927344,37635663831053085713137,227318677565578017557153854616320647924,302259497341747723753038581,2900667843649479414,37340551996411657495290,3050424500902124420003460686587,301058541002001273374515964,35274444571820121531133,305890847719349529428534016,37634798873796911342340,208698694095027766174269825506937119493,3723869934872273547238477406983,102822355720,696982703330798934589699265315005591986954,2436534410725430145578361463563,30993433484724132335303425351328524,3486192702064917774345849053966,3729330174547206927,472846642586384,1916598574063458259509621684160089956557590,4558164054496518935,20771653705711036570010122649641755,170161387157184811581522937942889997084,4486062439458415389,4209277832177764939280869237535,3152895787706753825,302259497341747719458071330,305890848944396805310423843,163513948826715592325604758328233829160,2535609513438380744113234322220,35274372424054317785901,35274372443847674569518,33207039987321870983985,233954513109726622583165178580992697139,30992789678531565876357098969735988,85080409446566175637804836508893455157,4594223630059447095,4288379048182891878979671696184,27747218134252147843898,265991427100954327112655676,308311653612226236653708093,2047288275395967057894539212131096501953354,2228558057861086761056303719243,1137481253383184953175525144040494519763598490136322907,2139261943705165371181631710044,82218968246452046282783773123435032505697576330160,149555432010759853662818533548738388926,1312278362846898468201512376664808138580941,10036495147271978593209594446773883152854328271,26043851943672287253626581567054804,14273702085158630955304063585424427354117284835,3723995678507222218809292891113,2079954478262363281442927649770,3723877190198438995841274094571,89527011781667734823310327461525999567153790100478,261155133526670056931206143]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 40754990173400594350026504195002185189016996766012780160951085664933569290899462796776094091858212462529638529904599027180353152204167919711270081320398562951056227139606453243014282831113042427943620838614359028977560413240469123785739279587364409783218343742637786666907683773305949577047442801736094883914057385122699834956755377122505624961223614937050224660263996694367376221122307146862919710723289782451285934628764075801655631056039929942706912290209775541564310818794966277712216265306497409104728782297908166647284605054601001094552085509184378955577904402647827136106660085497538275998882267905653902198931714407491611118713498690932101998713441354301189231985729457433108618099004370655061267010638708413896136097590597051787842124968678643352128124806275391970055997910449388987647755594091505092871479104673638666953594895452965275705294037233897186434495279091462584043943860418482178849855992162764559121223087552474465154711671686498185258374827561717242545079416192700664231474794918719009419744821630032539947793229164550298537646324403692427918892273746868014205307623701185146207792751452504046592996922484367595617627371434830541277637785576312961634124952916569518155932525393678820652680373819024704518728572644780738826716184471276368555425876722297409120091447199987434894127593637060275703907603516448995974369591406017125103167348061839538861279184023365934223754257676328822637766847546104102207442459606009764896633661161745901222570357066444523375751347001931578692240572126081024882805000475699620697575451854870959903357040605700096318890421206749110647623314820900868506134013267464636740533368821608992461056866087619348488342260250015215915769483467480671172179583973259024263944667335218119988177039455295435627776877313734721715323086128970388847893174222872286896711697945948165216372128150324743778887482839255196668650005382695080115712830024922345826760430248861296892776903660770939633826857314901215900087120166179064131402853183970104331233309751604655394017541931280005650657820558004224177139421106357250882394183099889729348344252759438461038435810572721014902832005346779540775801456662839845266024330060124593547857194536560238661803591030353063901752927119503651471161026449618343263752324183772545531439775144808983965763292663427220963567052611919097041724393873630015476467435278332459909086314144750031842424731214899674575754351870258592438130687150485229312593650549556834297980754837204875622227108116505380472947353219308235454341213303008771484490326552084348753639620288124276673497283549979027588998825974218703197726361388299103074520813299090243244258078697262935813229981818593153925524491185081319692322455316119394298795142227346646169018478316266969987242583898463863178060781133711291323746935567161003143647138170217716054916125910002505344043336670495852543398962880447643078858737262232580180790546117994462943902341044187054574601380561918534797412632511028)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2139353838155034741221621408769,3733781919438559667073520116738,85080409416835059856608916077070034011,4107742508908586078,2535609513438380717723344643167,29856974738307892383735692444312690,25475964356764217491943253638816885,3477168185889268854,18256278286563715567167150199841918,1334056433762129096298912171418458611951028,2228549600397287194608514803133,2179007819424666690570567656894,18256347675286510475810356862952895,5591217273425335895042050147151083206089134991192260519390,4697656368816718127454348655008973035419230479494132689596767070928845410016312721070490968927063350614762992,742392054618734708420172435484857623573740118457099775]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1530825254806590785157269688094666079313311046986424115112586528407134998454863352185361960942466896122709038749969702839084461415733888778958074927501300955365237413569115300407859781467576058940197246119322033916976758098008765877712650420695815685554181295286895947835170504029621023869427207208698464786230674871478810532845439652878362163459704658381836355864642255483174498867996885025108314984231933965456298328775014461318502903743787828374386155552243580697986743823897272681477886795770945150144443765871760523507700676689839690037739687972632261359516828767326467520441565909271773440663263712073074378370998557687723734095452272259252047431620950887661052888442846775985972616151305212971930537670063807672591919764203578769166140120527273954407642701141881015104619829415803877258247573545806339182416046952507627274706428902353800219778362791727057194029201658645640346756689299858159535848212503229123052939230506099267662385692254982686337814889774044002927423389523240048670617385537916728569895202763910879616314976274337878270841797219858413249318825985731188563398910918162110955000839729799572694223266328303852207403319336955422270473903875565219170872138902886271025631097239727417269826508169304626929059345306474687481774635539377255171359413222128605180501850857439901482745587734410629971027987091049304766193167941242537957659591420579247394129302026007522159769204668790934651404777141297660495022216709867924665295383030982322980091615055678785141188557649966404200123674740631605223418474128394198445157317177650071898793096333136820492340249555954923371832275384442290069506112858048483713632547697378872523390378061176885530461515588187165939962924605044297796301273466447047466926932301000457376929148873223527986175779578467337581204480871818631312057454877742281908413517281937325173794117315239983330956667195392959616646681995819028628652217786233611523961479132645782738925542456711717040591505389265007336273110576326312289910267328815109409259966139582867263355430800777782869171327707237564442118678806982687388961344756036656056045259970181365211364304281868702435326399510548983053706867523146913416749419563732334030419394231411720317239617878908044331698207269493973617575655538534528484826840174453760413297724891118259415852062025223112136078580900453814748667731578561786370352108678956682116425355252808020682082254374060896927482019257310830266594361831248214193500701611848385630021207446810444963930748934236155319505803750127288681912485259103305964228554620454851937856316122491079008421665668285118025884032690656485616279482642122130881231279751091976135469077617328901259785392245346637194823311091623104078761206568755109009949702383285847364544447622750058091720989162474848756768612446222526571993257587602626728)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1040026541656399182956721675187241188238934,19878989961179033564028586831292036,502932032605588156948686469,2864621454982063752,237277583079410889398664550437978121874,696981374021653717518251031100181190551191,2535609509748563508813944891032,85080734133502651802055275002784917146,5709649635920062280552764076766525960737662623,36159455794406506014368,1334067068559849161409123179769901166536365,19878989961165899482248105630541635,30830530399284500837738250574931780,14632392699701548034680843914411699735276416032053456394575255745040070363201553246045,4550805256847896603972957044967190462848699980587457755417725129567966686648680202416460427568178333154486115,673537787874804494719667029057209850401398549769267157,5662214156116455816082209973495467093516777311838392745386610583054335]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 185129027565101705801497719048276764505409465563973514078234257290363113312547639828002847071970555219652717624465512499584403943830457245220498033370959668781973852956131155387712646752212232584301727398269077276869933176627584079988406437342745141095453843649269598562434561548784350772203530879379484692180000130326638726521531499278908730236841959157365365146193718922420428207621857043549547668412785328597471037119895082506581922762098712856137795760517631910879625737101723734821048343719131959254465452733117650730776762234287279373994596374159401976325173471917401076854145439849565442715284186572073770014391320377649490279585172300078189307212025567634468148247612376172060669301121194873578328705631024167636456240489182016595218220118419756259776836049066244347790730628612681724630203216567594674951762650892248781692911100328995675969144376892081530203665461869020220605827436701466903479664291716880481886243343925420409483906416677035175591212223985204587686188949516268534584023712496161168117392161424938385693256889353155344907187694006826237277139326717415511584781613629392033297131182763138345536148993452679913215212763380820311099604532824449484402897999327343639247077495307040837335216997776492921652154996065955991904260991364249977686934448413885855187886737337156726646741720015510534814352590079289309809380614759907457571808519768650819356400468275079587588071172176565760607842578143034577807686267024707538968749810087529537315867191626725369627914522269822950372220822828281459465584232572199130326114127020969276145161740710771343686018474416600158659037972340521420669334323047029777556785500720479430841376277137476161549704847562397302143316349672420138964850125535889449423237065481058918920131054193505986890093707062154816412973261270064548193255622653635032162241809236905656421402177041518873138292589223567727257004571585571486572482036793808842806417991816957989887212521552019592323782466843333879820323132620682360852940910586756260709955036857179981552631023161160344703046819083282008908107795516855267718815519685619960589418250005507561999397265229491134856372701828931433712174663516898776973294984608489711841598687051661071913986087149587079338712071667886848148885511493557538858981562874697122644302494778623152109930125943322926411403922114439464020061677122928886774924791415393080884054048052791953120589340944383584663494290974678208131170946531593122711046822613344060031853587816206390069075110959337939210217570014263993630566787735169015002258092897365933111789828605911645778156449330968864750326837131781018680582713268207292816141934544204411043140282238308235793833825380996284067527353188991385432386335271984609271277951529506207581530978143941063823813788898877914452824402629707775336629080310336)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [162848685761846864434373990337606756496,2535609513438380735317409573012,3837508939080607894,265995560126508718927521944,272036794086576087901055135,295012731618618159744034976,3525801946881099906468214352033,24340010744287881665600222415857826,168165597774697088868838345176307116196,309513495017317664118581413,19473341764272217500552294321596582,2535609513881156660471224084651,2505862679702257599573681383602,2416730996873926539914798475451,309520579431803472500271293,143573987109859426783292477270082627777,3260969004756773058,295005056854177621121870026,37635663806857926158540,37635807867068273141965,20771713134083672740419935598291154,36011359356102146697435,2228553225847157128276899801308,5709671412660369677701887191893856704822552797,6423311598550435232545209456174082344277158110,2416720112409317190752677800165,31879757181105272924391,25475914770253874358691797645830377,2228553225847193157073919125739,45200429350180059319359227246992001145289327856701314941495548,3451292826074526781696164641248536668131004382809578798034421610096940,31879234688781707258157,18555613971247211487010452786793927653337114937,252570844993723508733944871143557966140,1388501613280131897320932553352704697346371,25962752021863695313028309580294475,2416730996874286759706403973455,1128513115656149547521669260328633063972963357056575860,618761141823445106982210535533866802511200255774419347151022893452,6277865079163396843238372564955600948962186247399402547597,28272990799936128339190254581615383575657781983046311423002808655466899905,6972809236990576132981374127275661825298702451774645560384784079683898252271846813222463399337452409448475135]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1132580949531652965937021302393807180852929801954580221509147872248484769069220438727880030901019969119402680139920976820264447250328426541400911179565400089884737406647116580660279154717024029036476083732895811137909959430372443634707512244504068545051124971344781495638077894065933505813586078030316751791993477566158515218984644739324538936500310836773148424991630041530678077888440636580344655901741173768325105042093357095995242475480630007210578416587123643295254916126632971460089923858419536517939392105434480136557687440673892986062702118130382195955554878393947475822050899911694328933869503830887778692759955997251603091197330826035152141429084350927155500750464167289535030669618120652109631300632107915314022892439542940787846330010368571862670471933066903249126927777066088122976774930153569565730353242536143317993425598537239470855124031426981122862654737813231941734744348138786491461565894521538921465942318195711088788422791906762699401031346353757599129189604853828941667155434904391774619628210126675020789695424214932555287752915200074322969146398690409355118827414118030445384314955346338154423383320569701582568828127121103994447253192673921970636389050959086179132928352644464005571365643199310020862354035417261414586821180931357227210441413934380256334382740455824492674089994619988401311050945711639145698087066076113420676020099031114051762692088151301277853619853235660741155924547075563120361466854879834785558551422290839983751733891868412740214502954478494604235500311954728541826911861768285600236473186433767310458699374372859675685883926989858961386132705882345268527956946081802751342204303542453601281308900235416320381525171597336887409899100221917336139490670668290382811432424838652609746453688076867514223601748142563777285350965072725569139379109490103029835780490234111795468965570166899739037525698465934970918570894584590148496237475144761286066087729633417213932273001321066997898406324347260095492953022179847563074751946226550249081007111617300511162260199239342346241068514882650189572674698661023133621624604769379668399681742594711530791008622748997857184307144539396063701934753800781902481607483017127067234553201981382643048822911824476011338356661331389176328524611519096842184099193544985850861928676445926416159176580971998584862788017097501951977352618990306288766153154934970105894129063281663111896275779442834901089742058777856820439033375588190924841306798039214013767541254901302879562123116826305959615535521681278204057134750090567349688310861004797891831801977862426245613998539533863121124369737174899039726624206727937799705639368811471377834359719644357938544892894419704644255259838217188390033425929596218861815339407151274791330005820410077527931381831099960283853929927425510381838123762904761935104249846306611486546289806429046868642741345170656347093685240890525046906022038144337878993673788822393564)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [766340952046313091216270727716952063055630557046286956,20771713103860527412232169717475953,2525686645587860659281306331764,2525686645587860679074663115381,1393966071437825365387176421834016080833152,308311358410295443220343425,170161873994446093104884662605880502918,696981374102783336584288458179772557339273,35569538438201992587915,37635880019229707381389,3333000207026236047,295011697790203145453447827,20771713126829232270789476226214552,3763492480381300689676313406105,20771713134085296324112199046671005,4594197233455868574,20771713134087657903736380098128544,309522645683371894986713762,11419370059213399892184681947863272733923814060,2812770241374834219821772384941,295011108016880720856885938,2416730996873692123992802110135,295010370147117771401079480,2535609512847940792173610347195,11419370059878013721671350785151107366928820964,6277865079163396881371266282262390837068603089689432468394,315254382336954518755905018937348169989586079816883207401168663257316504313018184538065321978600007033015205487619071]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 772942876680570089600093727491705712179818516537996298881680068674433853544179319718905464828855889595069747995374555324824520614131836418613133176477599940637919569794797185125351576318347336111691315904130516049975263130424757386101543154204740683249001135656837116032130785730686286985335539646352712864757107268475293401931931480017977815784687296476128377880728891465266176803447642850518724319551523685980137226251169037571928295584033221225318793673665342214501211920156700834602268631234927742137231398322387014165976035918565179165606406262331758184442148928602662916427459006251406863856326924618446036659798093373225566137288361351946195199474917491382352741681829084716809130135748378691607499413508406037896147421571066541922964743326317963326022487411555502348271249314963770600281835917048715278038128249059776710251265730091250293409934595004169862726653198826307836173396466537273509224920614101360157433503176889939482489839806573023195348672274721183429945914783058049677957030496584031241188343032293586169031651045702462626797663434968006375777508766526494859774881764550777136489604847810307171796194446955129365291446934758230398579774331958476218443803284288426840892411921105864842399711165731070763140267047801800824009588711673947583029675377633606000834260686691305905479255460933754043354656419370077617768304112255303175157584662738237290142910593873911193788928176865859679918764050712929276121050853403710849203265872455908698892675679965651573106026958614911135970771916753714172549338245851108192099429380326783198512586635128792068178929866825786760533222180856248262536152289394162097339703767904948899081419957654247156953659983423485834497670231645064770017008249395625805100875258785291135504249942113216559981742988558764722326863921792297912325101766032891036378574661493700294583257921360498327849487976755841830774293846231538596471076407210371692747144425927452919476575581315231329813592872576215806368458940783459461945338957362564172791402142340261119777370453154682593788426931300448340619752093276015344124810674440856008851250208462551543942041045341813267331895316803254529928280103610781274134326918394735144179071501451253190816796952985244282488198843755445928375690552062469264225566608445714728436467445751132400665427432165262775544618090042441475264909864016409016069937483032565820223702009964389283115290102208221144007058431649340279806488646777243437774425018696968423110363460046311920404806979620242903586723543236020793958954135570755655052755738780806497404453018548666538215686920677577865093761820783461065145960777140598435787689320559272870451749660160951863818908389406627341083847783154874493491887715311785614563877537970938464172063339265936247813153640489699189256199845199344091382834005516728893799512951231283272175941297024331493498463472)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3405132584229153829,1125515574459775812213600940895481980455807484165893343,3333061792829811936,37635699906023689301356,4090336455013078189851198172526,25962752079892577412450061363228016,309521760077484973330574706,11419370043260391906675265969251054156068859252,5517642520225549996311261365902186389116741744899280514428,93180765929455457191074367279736578204601923317144,5581079242821672868163193593666033600545699654908358844836570076458400,2525669720331399946787579735460,1225160094821091175939545824829706233621926,41523939371763858928325902361180374025761791937601672495764113672487742891,3235563881976024429549300977156421965685855034809733757071500838612423,19797929666752393258261807511514572,6302295202925606600869160734652249910831099892845114469845,70273573962121367832547707987377713753182031784773461366667144752972218239243405509903472987432201713,343793105302372773836107080468804248232382039084807784495332692536657009356287]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 196495939387144102741683759646669882932665490402472166485799227926973112458538578601357644031105565752481476086449899556609307792730843476512969632615552220458790270060269946465101396936693003707118334157742608165071540512658145595301984305806794902584575978511818853346634004511160611773687854584103520796970265319671970610067053096342004917221674524489200748773869394222707285089986728255688952131345526601698995945621405631509725262059423937190142019973606216722189036908212587417542293041021548323729596100861262113748443879975598263650754272143115355417772504871406549275481404309121960674426521544428205070838557670151768118609873805604681317290546952345071116763162675302732262618749452886812370592903891120335754731532631614132042106828045508893155667077228451083620783362490980655519861401473123718508835291400495955174349466184237888628312234399003789492977747068663129134409395438904645252584887669370499217280842514658076608311892713175329497218677399541526027307739187923326940763022017051864571812115594564591112042850909875277526204223001682324661064518710574215819449537287893034296810929397607090025349380930287362518695331159917848199360558304782752977873270888298827772849111550709486311967933524033197611700862579463292137552712887583548743757058542202667085642709944181791823031276686583499057946593137021918478092296595775512744956276086408254428184966196047185316146379370850225021279976751616230323431040249833622987026225505960301018518871506605710742259666504233022574386361850904172028183166822663945595213592699580179729768449358862170242792851414010027849817825410060838816140017192003516129187319851207091840969516774621622689446478308397842864093765982796061544198088103662001674174753662089537266987798927685658212087845344634035092638185015530668999526430301819451734036690480360803536897060741484048616257507504661300701202181739603085780150427484598151781592074606032336496375989409756245241757055223469195482920119082676539524252139264019736735199301588098645271161814065458664541834803791949428701687057937909004564160076188775080695345651230745970737880045848957976546852451950859603338717314487838817415943751818987497414838629207464685441564974684564395838981317234455176640604176823681774470481830498768847630695079908562450914743514639227030107641834195820306521719001714424862469291712584112733650911239696156964352385955174916041303230347800426377625625971576417460864234301558098597367869787596832623876281262879856212730744012407144069205313579534989312395575001697801018127280981389111202701990862377501419040355628902643048332895877747740341765709834039993754559356503148270438609920258923649477599210806733320580330601619444564960713808561333761842498159691771053575375900673452352146281105432136689252236879935606621864)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [295012141214655439283826234,252568654493521373645191966818897374787,26713858069393739001414,21842746550680366231129,3621195402294603354,80757600544274061323891967377606375058472657890931,327668424519328,2684411477176921762,261151591571659518334742179,29856974738309073029393002677153447,538787542871725,20690543876752105810274801710051129,36602664210315654475579,281711595204945775912857406,265987294813891301225672512,2069037098021378679838680594260784024792911,297428516934256610372693915,11374675996059528165130132494812535992103382962,11240800740152550709118446578410775324032937911,34831632655246777528249,3405101791461584826,25962752079892577376412467714371516,332092512808893,93180765913121905446128571988174804255640985448387,11374605214004138620467442430634672533614538726,19797969280835569518417393873235945,6302295202925606573606686832916433541285218678023058010094,1531978881454214816724321340421303207019475851082508753299953906131559700116570919277087076346,80757600544278713703006852997768220107559946563583]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 12314562627420455852891384436034020422605194982612815374602845596613511704541790899080168202451817603547108049003670931028131436580273112263353961758039237718079315951995356949041160448856789274539454097399692112524030154923417766942170119032985741208597586103822347016478695798969541629045176962264650995896694751742853496965202875198165465970828777403077425021424384125016056148505847789354415706499335823416870199683419467161340757835151845763108888035394683389814418545643206024701106502615864507993245521647495456207234241458590882677243958606486322899632301542478344818326664688704676215334721327264846011077402280946941534037876065427553514522704264450445390966713226194682749098688390924471498224610263222441411962122132796333672666390368224641219840627083484452145528835153948814558632018682320413345626233440698576363173624398716188930746963638697918122953213815704194009230609095531770873314797780147386892193835750331552716576494949993172808944270318928881362032835348891044726030429222836855445673553257144983702171420590380137762363145633511269848603574828638405370189661677709918384900249094331828839902988915362890959630602820712806244294179769751520509501525304820853266409409666152236914627943216082239680717070548618109808481323071504004987281878479989219142732118585726437054754540729213819091506576495705986574105027058727929487148836025682054677015734014199156441045396631578432712867744029558917735418628864393290245144447327238288094523627817850908917774833206880524859438500426884530057668703824186763474972007212075634731366120023524105157422133014547737947501001474034415624492145234957654421680778251254238379097515756091046438916670600249570275699828130059502529378428599572790205042711701316030936232278098546285161176381918311863481486294849326346842321622625689720908677252539787350922376783110677580156765789009248982679750542445014131898594560988632135058450019498986817325376891257744947670831057119729141666852426890492919388700531693695374496662706384049118862836538085021029946046529131550635084096835680248371694581663771567227293414656238868318639298906439081561772641240969038162327378747965056544952794272603622454144226337037222393547970489330599078977556618956661592096833853930762203997539101693570044049883811373084742781043606312893629370681587355122143264789889119411274677560590305489154213407913685829204192131166677693350070758363584108866915835539393168286519886430815711454250977904032782552232622917319809340476498776610316987008305049188996579891043087173205110857900016050816884851684152063908482789931082532643821034536660650540382321279187778920994652151507563800902245230077077841220467540738041359815046291834561345024787886459447793713200413780972014580847056869434838301240561231901430787003609553159636685226051683633888327507073981182406198365695156657133010148808378576842037152128060867043860157392)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1388501612712858208978213655093065006887053,3723878398533872701730648797341,25477232093217512236695173716685009,2416724952245188607386301280477,6253255345617897852468810673509521997638345185343662371144,11374605211345438170374367628362277062176846180,6253303239392330488076480917830025862884040933835746226545,33208084960996975358323,6253303239392330488082462118965688155514040889877618405778,35569466310229545759123,20771713130459698934467073844195734,6253255345617898141046203617719470863812582432102301217269,4679241180163559671163479952993664531768539375979342089458416074437741484159013265988109113433669873080381951]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 193502875276700923394151940855713485273070862548902362041943387965878990607677543051626242564612015250033217712820009556591348087095336308318193967969469839877486595873334111203505183882116493121078431390583697283687790933220372433277372979621337245268074957678444994742075113669009989431764328896593890728345412364622321009647481565658488196647031324300632897492394537286439006032442882740666605358408651085360114683554265071659460906990522168497140901392196043587378635072167406440240617234303286075672309971863655495376846795536951282582830764636606053357217876490454024617040635590861755614340701859454106588551794276465142748576764015669017684288930672234449063202486925854360524756606290349844190723881606241445840297795519190417930598952484801421648926163847370305783889999203851815588382978136842115055799722198476894350130504797868369201252997909905368995049712988171682744854205140916609918733848230113385666249629819180301041621126226657703089185666578173265387458713092856010517482660800969520194226723419824664340180955393378488298680675307458619853399948938835511265747535736126150739433335228360349545008573763625348237779814741280118636520935593320561841853115512622590042486476441280012932268019172427117742913115211094308732062538436964799363890937425136698672686724539641689867605399592095874397705468851028727156221129111997620881606761643520093156111545957305529717301160637316677761050907343880314889492360805200084922882224730972131695764991994242877329299103416282779431211314908577004767065440943763673227213018668593847296173155414096468407019387986527045683234352795154279501400308207868086413907762994783037837417570269802471606052811865799124741307864474788211224131372155082147791607435974403908922794068066240104709830377017993685735163790629275131537213824454092613020729492494351567147316680777285020618429490698510063346130819578306707432501906463970850415936376539523991585356708791075523343601285767451712979011963778143462419478416946733678702016194982222709955289298101845467810556513648508942060167999510771654877244863529325432332074843479567996658251762414739366771515556354950286617063753784243500142875936757276041418356994475796942183508705755330265632722295497031504297907588210208559197163215882906247202097561637463044200398765558339799891158684246864703617769747154119186030393611766967880524757292430670466091278188891048594958788656178194503287893475412264570427310507213597595443674218638810176532260733412591950159040449953469031560927747891989611438109157863728471997943118948383604526676491960238132095105869368253873032882568135033620797168294762919480605036264061356631271004849134316814516902829826352748431704556068411592685517613712781267135779128585303110808975556503303135772312669090214232788173794)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11374605211345438536832424550685974903335858928,236971303337042981392003825,30506893262560675186602127021322994,30506893262560675186564740404753140,1181545458683631847794867498575861078471413,464029343232758,464016995136247,36011575443127452578554,295006827147071980487455484,3909313615108518655,3909335605877945090,3909313611885720325,295010368921859365391840008,3909388382436471563,3909388382434505486,3909388385120891665,3909335605878338324,4017487970317316886,4017421996933460761,2720464469087761180,543190959207198,3909313615106945824,3909335605876372259,4017688096197522212,3549128999011889958,3693384937729831719,3549129003306857257,3549129003307250475,18555423374566254308772471074234250669647377198,3693384928871461680,327677014586162,35702092595,538792912630581,538787543921463,464029343167288,309521022117658833593447225,538793987552058,4197618765568029501,2416732202847744535641564787520,4197618765567112003,3332927621004276548,3333035391398327110,3909388381899207495,3909388382436078409,3909388378676409163,32469800785501563269964,295010370038993982719669069,295010370147111172987040590,261158675986180504375538511,309521317409705596817257296,538793986896722,3549056431244456789,4269685152475919192,538792913154906,4269863279803904860,4269929250501571422,4269685155698979681,2416724942208124122881864774501,4197601170159842152,19797929617176841428231210399314795,4197618762345886574,253900693057180352771142511,3404994012745970546,3404994012746494837,551988125053815,309521021829217316309447546,309521021829358071515526011,393660598137724,2792522055609627518,2792522055609693057,3404848873453007747,3404862071351161734,3404848875600491401,3404994012746757003,26861179837989486834574,340889142702991,393665700836240,464034445013905,3296967015183102867,2720464469087957909,2720363298985620376,280499716879306876570186652,297428516934245598341313437,3188794843964257183,3404994014356583330,4629973125887439781,3404994014357369768,4629964329794417579,4629973128034923437,227298716170479831587107761,2900529283439932340,2900529283439539127,2900529283439997882,4630107279459365819,2900458905568949182,2900458905568555968,1584749446703605406305039692740,2900458905031947207,3332927624225502153,3332804475701965770,3404862067592541132,3188689285478364110,3404862069740024785,3333066162691519443,2416674169685748197033971168214,3333066177724298200,3333066162690601946,3332927624226419677,1328587322333023538364013871832126879609827,26612115992504192394536138495112165,876652455650514257689344222657597340955623,3441027209422124008,4629977526081434603,3404862071350637550,3404994014357566449,3404862071351423988,2900529274313126903,2900384138241258490,2900458905568818172,2900529274312995839]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 183470005238754181582499038630825257169778082777807631319556354157938878946239133196109497949422115711001334572544138795142242217258517890677809184890535353304058698327498124958272059607948026091660332432559129996559861765881292018683633982941821633754500842687091119451226934243150224227308778668979601711678391434403556405350377960643645634169453177417142499291229994272418697483592565745224100073398756168733853443957294542518698546032598101379754653638637290747183323983387250720318703457930403370237138555184972140998011227469667685406146540907148893278509232896148728158942103401744007486585130759524734854086865841157499868020188610070694395634410743634731724062975389043015855290148114655297606963338029682224712751632903508916463798712267502306021413485920179805177949082057355194721884389548228622759206614375851394332349771399988112920977171040941857006083568529188192350186390844733731263489728821669395037881362757902913830054881248690828054674535882289933132207269234105918791669131362372364999225610158139458486385353472720509689131090832230312981271745281581973958310391571908716210828160285927575382488275491722351736005455914392414239832731195766143581495656770717716556370566157437660144765541957003380003731175852193054835878104265484660336647712870882703751578957922922220178410623729226123706694856443507794913703573262623106894167582802060967455613876317170911286290307056245984535962738323588781817812643625500552250253187288823501611938858636132166263433753477648261310833746595542822470659478236245076496911422448536560207368290387374006002529629091011049845369481081839166375763032916621653597152534451352004804120028576052932756244050174922595112334448218848841944865823167749078164252688760282577939584729633062626369867529112844296336823505376864406506614595301500617494882960327438004636643050030256208951875554803338108167362428452832070889349517166720469456864642141984615083878253489549701501525264390491073288770974218978529114461508157202258986535476378328375252779319271305798462794709272262704567898975615078034875753748809263705439092735694119060554098603717181827934894125275687517664058945964797572742083098509140468695991229269892003407156104696582916498632552098318639510593710690466998444094905281049582485202270762574479871762815807952889704915557930110971782604059289202873676732237680506409797912336772583867391856933314446518885071776962112158099506568085630484519302121441545691846078243565945072198999707031205552274920795460634277917863813653794289762020347151200680601081831353909365627310868268056257146413539590803478848104730141254836206386030502895342583198006516017476561792648392213157805369036510787758294253516118804136115292357615650524802727249330261024236456073448095478234062274618111455731567579885749049654074743512471006714512892616769600678009046183767578190587921133952426213284598642659981258850496895672142475798754753752577996465037632067317353597593225819037047710001563208256006220695882951681556193783542811859587100106011863805095067529532574888518085372338488641353611475452985421469989944173608467338216257813937769454802256251646411885751778699576298241061902814529032741933425998738648412405969028040125282723853122832864788221)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2900659049165960192,4017487970315482115,2792522048093434886,3441091004450419719,4017551756753843208,2720464454055375883,3296967015181267981,2792359320372524048,1862040760768021310176846820372,3441027207811511317,3440890868369667096,4629977527156749339,4629977527157011485,4629977526083007520,4629977527155176483,4629977527156225062,4629977523933951016,4629977523934999594,4017487967631127596,543192569820205,543192570934318,551988661924912,543220756853809,4630243639841207346,3441027209423041589,222465965343991384744145974,261155133346521670568653879,295005647204031185825707064,295005647204097173703242809,27747218096864454390842,295005056800169633320154171,130083280787847178787715108692435880935307416843326,37783111678449780798527,309521317409705588227322944,229723652944902799149249601,309517479982482315373720642,309521907705524752689804355,309521907705524744099869764,309517775202445088764474437,309517775130387494726546502,37783219778036588033095,309521317301597208548684872,309521907741557939702281289,20771663611648759644268030440977483,309521907741557948292215884,152738340422134574384338631923097239920279353963597,309513052187373504032683086,309513052259448690256655439,309513052259448694551622736,309513052259431098070611025,309512757039468324679857234,20771366387544971171058219896583252,3404994008987874391,4269898481625085016,3981597727599244377,4630186451814724698,3404994011135358044,3404994011135882334,4630116075552388191,25963356212774343754119191192188000,3405128185109558369,228505427822304283288056934,3405128180814591079,3404835679313474666,3404848875601015916,3405075402644665453,265987294922175630145369198,265991427100947726281356399,212794558642941571084334192,265991427100947728428840049,251482546378114711788467314,268409573888082164520531059,268409573888073368427508852,262354761052225871796810873,27303343170230489756795,34831632582670418064508,30108635455098540307582,552017923552383,552013628585088,552013626422401,4630252431102325890,4522135253719856259,552017923617924,552017921389701,4522104459341280390,285334240503034159461446791,4269929250501964936,4269929247278511242,4269929250499736716,4269929247280346254,516831403193487,4305958048057799825,4233759698275677330,295012584026615990945002643,4269658764196852886,4269863279804298392,4269685155697144986,4269845698623714459,4269924872050848924,4269863276582679710,4269863279802070176,4269863276580844706,4269911669321381027,4269924866682533028,286549955228785302863787175,4630252435397293224,286549955228785299640726699,4269788517574784172,4269775323435250861,286549955228758911361660080,4269801711714317489,4305962459794519218,2540322667446678707,2540322671741646005,3693261792425292982,3188794843963339960,2179001769039697793960267756731,2468265085219910845,3765255598414247104,3765220414042158274,2900529273775862980,3765255604856698055,2139341748600321390945778545867,3693261764239570125,2900384138240996560,2900458905031685331,24794892297952102757589,24794892297952102495447,24795396701117885101273,24795396701105000199387,223678138114639618760291550,223678138114762767283827937,223678138114762767284745444,281713661005989285024937191,280502669871779273676961000,309520136601859309996356841,251482546053851139497538794,251482546378114710714725611,20284846138062690803795623184708844,2540322671742039277,3693261768534930671,20810305314711457543411,30107626648766975489269,3981522957050459382,3981536151189992695,2540126954376934650,30107626648766975096060,223678138114762764062602495,26861179736819384497410,27303361114260523234566,280502669691635288582141191,280501489100014571170837768,268413411711666180753929481,297427631382417280946877706,297428516826132819005355275,481642737186060,3981663682461054222,3981663682459219216,3981663689977246994,3981663679237993748,3981663689975411990,3945494157615641880,3945494157615576346,481642735613211,3945494157616559389,4017692487531312415,4017692487533475105,4017692479478248739,4017692487533147429,2535564777426914143719394915622,268409573888082166668014887,302259497161586142177211688,285332469507516692287599913,227304030166014491901703466,281713661005971689616749869,4143764709392561454,4215875087505732911,34386910944130993796403,214005550966207418919859510,33945342142012089972024,230931693140413786476229947,230931693140550127528686910,3711348761387054399,288967807336567059718845760,4215751927169660225,3711403721937433923,269622632606906276981486918,269622632606972250363508041,269622632606972247679153484,309520136673969689182352717,309520136673916904034284878,302267762383909433500448079,3134819809297478993,3711348761386595666,2900659047018476883,3152834207538492757,3729294959841916246,3441082206209914199,4017542958513337688,2416686261009979831313793168730,3188924607005865307,86238320838236439354591455693865199818165680747871,2416695927988831702742238639456,23761586234516103378273,233959137509047581510133877564958717283,32173914188796843177318,32173914026069122266473,267204780931709796948555116,228505427822304281140049265,228496573277049315358848374,228505427714204695943624059,22286062947366245021055,30506893262559937046592414670402945,538793986372994,3981454772028716420,3981632903649834374,4629973128036496777,3981454775249941898,3981454775251776909,538793985324430,538792911582608,538783247906193,4414040056906134930,4413934498418931091,249912469606897051128860797345250063764,327677015373206,327677014455704,327661982070170,327677014455707,340888605832604,3981659298641622429,3981632903651669407,3981393199377560993,3981632892912416163,3981646117386991012,3981659301863241125,3981641709677196710,4630186459330000295,3981632896133641641,4017696910007612842,3981632896135476652,3981659311526524333,4630186444297614766,3909584125302158767,3981659315284620720,3909309213839209907,32025871844267962447284,3909584115639268789,4197832093639914934,3909335605341074873,3909557720916964794,3909388385120826813,3909388385120433600,3909388381897635267,464035518756292,233961733657485314798940380381366465990,3981659314748143047,4629946733313406410,4629973121592473036,4629977519638984143,4629964329795466706,4629964325499450837,4629973125888488920,4629973128035972569,3909335605339502043,3909335602118276573,3909388385118860768,3765255604858533347,4017688098882205156,3765460118317053414,3765460114019464680,32173914188804359435755,4197726519855429101,4197862859297273327,4197862857149396465,4197862859296880115,4197726517707552245,4197832090420262390,4197862857148478968,4197862859295962618,4197726519854118396,4630212839019918845,4269924875272467966,4197788097068676607]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 20033701676611644187394630892372959768116161254305479478571788415845051996659386570524864545186428138590883276413015262893113796779598723994232014489364022004103872412756454351512772630172209309007576055102852724711755508461657691762282499219166622387670789083132296936776944671188999637314780992805521295705566476574967670835213688408220656671220915213200231232669041063724454560834213221026875138130744410086435961491668172625014668646560423339301402061220236089721196453811263388716956947753619569901105292805209138594087608842555144827683189438170787236261056001343378759477432867918340385081313955797702961548525429000041810812299459860714608157346885892341756351627776484996092794883546321157515198794690350811973602868053518941746459488546789767512458637034690904702659876081530984437296897532196963547753549698167637079559774616600676537856052218854258460398930545610035533873331189593403958826467580609994032526924234988801493869589116104559598367490336607025766095388905615608232971733456954497314366288209609058713805863354511774380041798199540331997043754183541886853123828715256691733552982091007408610293081733355822499163301001859565390405866648075686063658451259287392222334756444730251127096744497751456129673823884664588004665543803600796694648217830305080614230334558011819732523495800117989919798321864683174100430077840843925083042304481113498718190103805468338192834870778108017378833270289017870182657324993667082891684967716322722338510509664766389594499949636513739946131270440752727729105247094363469372405731644446028461267482541656929690831452430977604870642122779533668684847784555369791333429981161973868257610450185437931948229040520571384284834238819556871122505330993797849971300167056588508942517710514795818347443140831378273457783923010363251226962613853317966444351606601813292785989560830853364071086508256680953847532150538742142379918181768029457523353311621359264230359953475964233157561140418736306205655211203729038425785514741509517685784101070763989929073647232339422704570486887661457424964455796984545602960847394052156784671407142784791119328326239346597710368628396324674086915864796257354161343674146028458001953836531617852231232164761840530658333695232173896445722255113041298367409162831583829353875685221513312435993544577554549940524160358721213294701306807561706599033320930565741885899015511152101644726121318938181299563353624623057119995528507721706381047767284120457902180246895941127447926877362670199809993942934378186099751247357590231758714547232267799219523145329069060355375223107671823355374403490969468870865438053161460406405418211388859756782079374937315460859430055913850177457473399798718770704575429676213475341517577234502331025876196619940265641173632151810646636183602643339288912610529229255185844686735147799701437252365493242633555378959720769599460401629808119521330935998021179920436139293146951139251597821162088359108517490292598545627021130932288696047545461038124935223070563900642109633532204647123248189051950768481997608323977384183883663505525964704574668242949431321963633151338710809010317915448411205751156928130136381302714385691682394608897823710127739274369946480636154052182827410784400203400100790825641581121273748261849140862150021066458623226233490166026410668576846371084689470728222515863072255761017376528876371486195883640037913753740593609880394778963142923879147364755231579837788450271444200022793372301349056986040102422801268478641415013593309487486088785705327696354893778255822088403820200272732524586817934444520921718985846469670785669885805217858759949201715414215455823610170887710624600409243758900836693991170250679434461553053942542753734030233668636053333585443566534468539295581824131545169328242387811525944141671646769527187981375073480657322109069083422850803293883748901870642487689959097974236831896030232135644760670591392984319798626906747018205173118221641463599922980339454)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [4197788104585786880,4450068853925099009,543207871755778,543207871952387,4450033669553010180,543220755543557,4630243625345496582,543220756657671,194651372189866627919558156,194651372802360576362198545,233956379140965237546609251377748915731,393666774578708,3981536154948089365,310712679785004512639497754,310712679712929322119509535,310712679785004508343481892,310712679784986916157437481,3909531332636325418,4630177654647830059,3909531339078776364,3332995813542213165,30506576349909879917184437866739247,3333017807532865072,3441165780369028657,3333035391397410355,3333066177723905589,3333035376365024823,3333035391398721081,3333035376365942331,3405128181887940156,4630116081994839613,3909531336394421822,4630107283754333759,4630120480041350720,4630190850398172737,265991427100934532141823554,265991426992848141084931651,285334240503047353600980548,2476107382894164710101504374344,3405110588628547145,2900529273776125514,2900529283439801931,3333052994590619212,2900379739120744015,2900529272702121554,2900384137167255125,2900458903957943896,194651372802360575288456797,3441156977833555550,3441104198589953631,3909478559836288608,3296967015181071970,3296967002833040996,3296966987800655462,2468265085220173415,2468130931916420714,3333066177722988140,3693384924576101998,393660597941871,402469310051952,3333057393710478961,402469307430514,402469307627123,309520136673969680592418420,287759176700890805498820213,309519841453954130643531382,4089701713528895095,508035310171768,3765460118314432122,302267467199971058545211003,37783183744840985622140,3188911412866332285,2972668238117615230,3080825021809440383,3044796200899720832,2972668251002779266,3044796222643254915,3044796213784884869,2972595670350182023,2337513710559445538330243380873,4215751927169201802,3333066159469377164,3333035373143799437,252695900208876782455666320,252695900208841591641126547,3044734633616619157,3188920201175381655,3044734620731455129,3188920182920197787,3188920188289824413,3765464516362778271,3765442532841109152,3765464516363564706,3765464512065975972,4305900887143364261,3765464516360943271,4305953672291432104,4017688111767107241,4017666091199182507,4017688109082425004,4017630921591043757,4017666099254081199,4017666099254408881,4017666099252246195,4017630922664785588,4522139652303304373,3585298547746289334,144901349133823219849134191889670354618,3188933395314915004,3441156982128522941,3188933395313342143,3188933382428440257,3188933382429357763,3441165778221545156,3441152570391803590,3441152570390689480,3729418120178448074,4161781306925725387,35274102256442300446412,3441134978205759182,3441134978204645072,3441134961561646802,4305931677227497171,3441126189897168596,3441134978205562582,3441134961562564312,3441134959951034074,4233768524702365403,4305949251964778205,4305949273708508894,4305958076243982047,4305826106662467296,3729365358919300833,4305896488559982306,4305896475406644964,17526081815759774970297492456748774,215211524550189711525492458,2079920626715704056644019042028,2079920626715704008259601807085,1584734937823747352389596231409,33945288105411482236659,278081128469113808173676278,297427630913880183925651192,14442541505098924770530442886297339,288960574339203587943446271,261158970269240612908381954,1862017788374426322114429466373,309521021829217317921044232,2139411874859382312565744088842,227302258882196275537262349,261155132968157723046754062,279293744088092273029691152,34388009956585591944978,19797097653767791632988659221411604,20284826289905448847676945359845142,12982267460147251430062648569313048,222468621639056402794034971,227299897410698060177749791,227304324917506126621849378,628617437096413976125208966921281306320816194844505892,143566441062987328944233539029914793766,253896560878381844193490729,253896560878381844193556268,295012731402221048802195247,309521022027578026697701169,170155463524823686767427400600671008565,178940503226575527728789305,222468621639056406016046908,2139341748600753815682359768896,261155132806010540784629572,2139339328978659500904604514120,214000090081355298722166603,1584749446704686358186202904399,27303343091059478247249,280502668286327467560154965,89161457982718273548535276255307956977545301997400,166828499292906827820227497280958904153,261150115507762287208281946,12982267469818657986979681966962524,143567333845580147722294597092966446947,24352170440183073257317,212689055726960237283932125160844867431,170160981231656687144048347234068346730,2060181287704068120257170519916,261158971134057100184598381,155969288980203687767848816,261158970233207414619780979,1328608592659095868902732495505557891364726,252571250087309975635224767052653672312,2139414284445511014554293712764,2139414284445529079530338072445,2416724939404651450613618489215,227305210361248067991779202,261149820359863701973776262,261156904197888751336830857,1203318877138182205433531314993798633633675,2179035627817570763241108289422,2535596211121753634608466638737,2426478546275393372406071605140,19877712251085366175603927787157398,295009779653006064391698328,143566684570773832231301575968441939866,2188940354106518711008780498846,2139310312545325488148588410785,32470161141624292915107,295010370038774063212279718,31879756987588809471911,1393942805972002060325963785051956774320047,170159033932141251440337205470414124978,287757109908769475543447477,2535598631334360073257549313975,2535603468218824695829374121912,227305209208150616826886079,380176407186780748502862732828412899033623952862918597,20771623995127216659456479262947275,193440528647535644902176720,295010368723722972020094931,32468071220708540954583,170161468177813165923924059079623653339,288967954964510066754926556,2367204931050850553443844569053,35273904049691459270622,295005056259511152869816287,194651225210441966688057313,25476598186909184560250470242629603,295010370146974803480033253,3723985993964836054261940631527,2139382852079269301783479728107,309517774391616823043766254,2079954477524385385892320917489,267190906818280197225887731,20771663609228546569633141534504949,2535603468218752640433017272310,34536322565486465267704,34536232504485276039162,2505877175743163772584858269695]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 94917429763029334340058168893585820437812848863238745670505728523922756061770695676818015405548810901438349690819934172618133612414180251092774269625087340445445306230941728826523303467348800130497574576518083431757902667853734598622241783934468845951927042779863002044072622554546827814405810663306287631886923329070187702002351650631242504935433731150486649223221514574883422318696064647233791920067707518743115086158017915604339081721914269787768157762181343492040024500388232224435668645784761393224288242191388792876262993241116458979133644460458944126913446132169698208751014308045380894056294638983527174539111525631352722043133964597465775346277071057290865904153028739298219590301961382770981311547758442084688342734158356898632028228577641648003956838856877365728321944708959264646686189012114020070795729282666611357259780463781911081249221408555357234976016642935718772345774926544464800276778683899169626905640475248679305139168205960945868781552151444326300030463818346107067660146313375323054516171489010924670044295837532107001465365768415781905136929224904889249467287617863880093206753788474431783940998141047022163053226671704199721453854676048725963069221349203727045204414087944522796367200304505097399624277173957914224766058042430638368887852282486133877374973577356079951294915024792789121151368746685172699174472691438639293703444336255875187353445713689103745477142238717191881682802798494701029277227730411533911299041387539890801808090474455404741192270926121873819007129489355677066715356059280203383077148606193611712152273009418427397534621144560558491686909172263473582254696676762587030771358727352659713160735183388153059515091403529965333656840210525516879003963842895124419118897342981486543692463425523733072155638166503254467810641437977009129211230439710137216212669975735715100687795740032259932966535176336815592333596561544141908477954444322461236776802180679975654934575278032387614159109440498168159831276482062043425175307671005847052080785586022681755430538217883935914572936733889323966105668299675470356954766373661554062783143076118552656887007813526479326745476680578689688753689570004628496145026147151958594145955443668213913194479279162967101906808904208296926315168445622436867063569725003827065043574120771240828974449926724796326042955460066568062401464507568443771329656054675090618452579173320367788890959624519907030142373987081172815336071420333661978237871478846915672344369341548264075342752844001150158869157203866014801608387416116742971769729279854880205099911360318834401300723478908090966514573419816888079602405270265124654882152721750274166446325425163413194851870036621434070284099518589783911903655782529570577925786957554027762518266248663468357544646860764188254034176151616281058878861775498857024545796200970566103790525538376460292069370642711326078150899197852155310766625460656003192305119546945450017613053110964688474762504339326654639654211307451417547831697339799669039975562290433827832615661839731226271409557360965734077970995797021711438678206518547866086651824689257483797415853407068347048044971151799253945913758728355129742751525572311371525586164965306481651680524268578027221354769770477986137708643081833250437195447009829848876227101977698979643719481383150923515809568055706453707906251568402687051351479717391338797553460522678287384980505489540732358792012628376749388570388430289843176597185851308411978372419467775491333386702336986371549993421556285030688309676474702815871708092882525053638438015139893622806669558401886733258938973247639766317211318707373127133110818094819049015036246672687193339447453752287260613310706898832150063271192522807613523872464709790915503379303761918)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2347304792507642404501835003904,34977260795473318557698,34977260769088261109764,2178967919116730649118830901256,31878351864505069877258,4522067079435597835,34684058707055683254287,1393950783449644545547652123200559959685143,227316080436573298571631918611824424985,265991427100947724402309146,12982049528298380028404998834239522,19960030464274294592935722260117544,208701371739604289151116393565360371754,1916577303738237712725997696316850756925483,23761694406671751460909,2178953410826303723212551108657,106348381828349008651560858871329372213,4449939106989619254,265990098719082874792458299,2047284944861694322636779961655707525068861,20771663582629964478425108410546239,309521021757291681923479616,2535603467923100116571523135555,2198842661361722366229431203911,20771604179638571621174652308568138,309517479477901026290972754,2535523666421370264075031689302,295012729672812405223929949,37044827386399963756640,309521907543375366842169441,309517479982480116350466146,3765442532842059875,30993413601521029019040276230551652,35273453658931121895526,309516888839801699788666985,11419157641256910823507812779812837101047822444,143564412822010039553568281448337815663,5068825432140194405750152369342890847805222360422046396306043619686513,355458715874124352753532983200281161488726585990185069560857802868,24351954225629182441589,20365975776477002337445484609943672,2069015164136825738992925721650736446191737,19797969277208054009418049148827772,1176099609231775041525024216876009985849471,25476598186909184560250469437323393,2416724952243531265129094723714,32322586938345965369477,33945288105411483809927,143566846830050661444664967546452228247,464016455678104,332092513106073,26611640623529107078737551063005338,281706577618392367849552027,267202860308439961015335068,2535598631332954807236491753695,28558890615315806407566541313325379,154872993189477661422858073060745591213,696981374021534866810227271243581487495606,85080734133488141592428278340436244926,1268719560208201002381513931047415979358661,170160332115287353573304142090535877076,1548274671698805862712629884559898905718359917972983962414772824751923176944888512094818548188,682946264116809417211234180594341811193435674398855841711372024319]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 628133588702347576413373683328375038656963974254771471915136802359419516069425519197379590518926015624329441164011192734649177689130035970841919376329482070805732395748195557740806355139318097890809802903050204331538598774981208514998199958984706715696058019548827396477971182686003825541333364797055562363523298342126432972468944158172740249105357278120201418605346126514669181123849031112839947960768944366090218148180217004117703295640790595485810447495354748932547606365832036773991015403341837813094692050217403320564213100789166829605675016087052217257238696965679713162527592024065525457799070742775510555190938799084312149573737533113094592267284703326926096085158612229120380686798037515760251343778160755120803001012753600623093696882717188043477331760814065966798855434530132509274363671714359794217773650015917267923458868115236876256838971440661978937980867970518337916541932033300698718525399898853082866595925992456663365104308818198018626557771605261096481630867309926274774011016538425719063084823164366302969460998669512155803681819580247228706423772898263613313877421956614988883518476078719753602119037771435308534165549797892841745385471586977575843887554381099006890726238391136341647414145048350975218294143943751880230844602909012321370630045067541921589739477020085916344172641260391213637613798573862451662774622081011763033623208758217197485580723791474712849810969198936183040540706447990454038778532093296600253282653440790251936927554098147895077544340720005504322609004563153086477139666265777148428647534218932997813159008230557569946427708202040405380998682268789585420396247902936713043021516594456517250757709037868810773955902896794869840893623639265901011322100355242337645643401333489634182696484473068357352151008626237721668114646265062121562453584186963477603603832648860458154864996464589267680768945653201188984092739734640790589574670772528177426532024563416412451628719844919417977810689391437441616737736699894298533201615490493426557694680310121442210330782941303709853849408561593565398896725901132490444839849026902376143304267149061649241943069933336082356571180331530384102479929477570256039929022313608299256333839717310977218321934302783331249739248766161097574308444307140582289564503669351775471754937629335081812923692850438729427248183873182158182846303515511887500997959564291790412611590629848904672620307844429091868613701516477606642142654798302764186585746761222132611320911138698475130947996573276772751837881961347071921786187488797708900674831028882009396328110712577023940989208880529208901303402336593829084985790794291683157198570065599455765876961753504067962609331280839218065220307078560736839587006636484982162226000480385867317603445743511863713931113817611007718491725029194429854331127902457620329568855758972939791529713371118314423671579411869427138707153569551884554207145119252118692093112474163132963022813678831397371279789594632640820463801737374414843340941067757615934176996137250232561637620906595236001993958999941972387176445)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3723878399419406515654096599594,2297877871589615669211180841561,28558900509164714133691718383450725,44396690611809160457468902331562058882378998057878739130432137,2535588955499953958034035718795,36454964027177931061901,222465965307936169381313166,136253658845193002252525285022757993105,28558900489821163078004112544545427,15254115192653627510328088735529625,1198452906013359217077702769314,85080409416855611595542364773040044707,28558900489821163078004110933932709,227302996751809671010335399,397755486299115418749254312,8631781203356565153937626084782490309680453157890682305200,3723878398829110705291095980721,421287335915909808588854786220149999753107112686852586446720121530,30992789678531565876372490521918140,1257898213499792208667982183101,109004484931623989146370042267225471681,2416637891875068176522696374986,11418673059227021716615004944170674942332025616,766326695803560758095292958955874679402802010195671980,766315003790462110871947329477212949138644762735328193,573441372387720819486472467472505111069434924825840393389531880682265212083927841505734915834457706642431]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 30456349515327552989519772569132418884159839256538502770569299039205673000842098297324730752224211223306939441837411346636320931318730035908308171163933928147651325066029032728547838092659756296077000896947530315780659291028769158171514047834387382331014949619540301347469321725480621104078518763080711000764394332608192138057237844457617686132455714007543156473036093333143471478127569596610654073519298021820241628465975797617473480210968433664426255025897609432211696411232812554301116429886764562153143665801969429281917766417545753428735330077527951407988560179970140243883712886078136166679289200031640599123008124648146531587566839432788836346454836668490511468083463314844701045502376106018812301594851722854102290250768778939276766331036919740123756526750582250669225234985881261068779782154962426587421000679639411459381661032461489955223410370329443623442943419114345598780999283448665201973212826335464819292616415306666775755308725537652265623877285044849686375676478029590445214866597897280486904516471853060217155470937223279106806976874326699856047544774939753881655040280952178126217413717586992393737284745929838851239644093679141986039910554496026428773089611053110638591824674807047775115885033660674177846044250030605706750792171683886330899553109414087945494366054816560243268856557472021304626316646653952393626475836695984677059551448744304382173492249297928452161598632859674474969075112968917664889430441584412377286107596011252308165763314885042895287817333840204040482054809466004554754872536465090695719362112052041119830235906194999985166171299560141495728778052279762908619697098190650359445331466636727951601870792381392255146691378505174310355951822071752274585256418066085158540346485352796042365181644070326796437479164715495618019958764162409662868835106362027003786216560368009810274420200111998493347191760355129559868755365614065535599950047795519356448604602956071860258748429007268246196309558162713554328594653082165185217257579836916264653698586781080247215236820283616226445026874372992607225062186712622934028516756240866496417941099678146503081864647783747298742381870000923865242847680305831236284880796472474916945086402592161413440427764241663971419930935915015495355675173248232003249399298024192285541457409060122421530324755018224353842716895393055439392110125483089188507153520211467147334282958280616563473785536736428547267046209143462557255649821060852536680740557889392130586499679325031391057607863209083991992664378125270126294224999473824874253727256452745695967183220850272021667287516516889867835691791595147796826580204414693324824011583367612385995882500352377591086519548532327065059443554585069749500570362937424271935683017122455476571494711672515592276539121807424857487742901152622837510864695450348188078879161822090255787870742737088679805)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1862040760769246302469631130683,3783299521305050677263134080067,30586745259798944622336434237521032,295012730825764712262679727,22717170333582096497844900738546864,20771663611646397596335467165924613,253228318989209752806616308317693295883,1862077027363117149589393521938,229723652836768020453735699,227304325025605711818472724,1307410975825811763841018510619,139582773647307166123072249124260756808947792231720,215211524946524076824804649,4364990335613596728830167833987964686400248217827969645874,2535528504485831964019036929332,1465880603761299216141966261652,2179001769039679858728206482838,457382040656803224895499961885619598310822,85080734083956028926662957468696231364,26517616655329666794866641871502685748555163898632954198539767,16566186478999613356824100663124064580809741448503682657165265852153642495]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3242021734764359967540836116395013537454784315802298483357622629782873814669723416928188589252922104616961294834071781282483173681551067993080432745021593232008629043608280982487064441127054662752065544391655898370750584401434636635275574745755550673115182616112035958667233584505490900355768801600296045461494137636987957540297383512532924409010251284157031688334986690511964608556672439636704034244450747259542338506808762980471282573514474310293047151466463515451743064830331437481079648655504318483741705927261870315561764280662621277655217680033393483759867055949509026320867792718330519312404252696416356217195693956210613120049978391821577250688726144651198561495204380181118856225083031903953796963832719112552097414266675135885180851086989938017137210256519186088586688778928299636402841019620456295085260499449023970393829974693503270621612578357701151576544170386414069151852218666986528185088438997361446449139913467447283624587428261588692973211936775186258168690898892294241761644519472117112069665926312914453044302031244614868944950306415754130720590969250978521665885960671827251448114209000583865098640935117103181867224720024262062497235389293387579078807430124577329052752288969837270193266960995049835260108204246759653991169666449854532987302287645391688699524366892168728898505156677198454983421986322264526758017265896611281842288788409000392286536591881444724290495021988907311478329068742795552014366811146425471813107918684882407946916389085670316853218525041386843033628934379457366174337585586397068491597136390375828102850711947099605933588225399728880215037780085657560081029362738182646575135133308309137170423529893053728745178827304606298980924317921288046896167171328718027932170942521523318183907042067182558218979770067006519576832120244272082141099497176239949148629701155535978953880399835198364770124292383449863705429968441454595152973502100573801945382408881919080522449335925108219947894868180930467683262253742678802149825139528738391934405720039031003643759136868682263330414172727020764261841201283974878498297915206530682521918162281366667076630329741904959873015448303201017040768120959255882872370675737030891100087335350613440640802447072397740807276132008533483446760884505085811592600054008024775375007883883135577802833148320804590171977814426615370659426900979198995624370997645766543430044704123292707970214548581742830847897115468399360342848643096178128445290985504220943782259483125682984015310808300625164464755396277769318190298495483480688201436441148114841278160891556067305942967805052500656829590874139390539494112170887136088092964239898322664723287759278463461072662763071403092148811197765956376400988795096555686387797045110247488219751024751007206951146189971219699390994285856727027538197684990029847564593514180225117664443069253294940116210160321342658124)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1328609252161371889694249463030917960187572,178940502614072778361290558,215211524946524076824608736,3763492480381300654491941322722,227304324917462142935252964,309521022045592425207644133,4169488446050004713983294324711,74543185243198306632924233252647908188835010494445,5149711867820810685215043107603707638237610643080382449401885788127216,5709671391389476420939230080540412007879458808,295000774993570393043648508,20771663611646398244932978344476669,20771524945431133092949891904716798,5754278353557152396277895142673548002164129791]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 25461453333939182452052585401928309302804134957053134273917383377496173705682644219589394121947398313897722014170416092952642212202684874492385621493257186884550202235514203720338217117371808560889305599526343396784804025124327406018654378577824270431012241728092174713957184264303809380787431235306207078227852579635267079601840330140817251013974722169375858752534416490390453043032195663044430254860840739760804971431268946521982402331732088914134960099020719079213675537802889821674944997647277486317319749643418954535363880283140278814552961744997941277734756746314171712747845514142840470230924813953055289513342097736355406509198160454456716236770653580997471193499977503991635401177201531283317717776620183131055806316701344094897205212303222709959676408424813118898257699216161194705373996120291560195098304644821805091951140983506623846700483656171876749698822476319844789934229735459265285218254899390780091586549504561944437959001343899850844394340524687741343967266121046751121224503995537603591472902906483401937128392497183100425606765774454277465690452536126368925982176911825345680840165083204876665681326758957294250480077604236448838927481828511285517840466193766206631632964483958508237396752920676908844087388577531359969854675233173870018561814909679759797332726435068139555604510314052685006732229118380369883212942432900599582417638067022590346739612151819826352300853578493595111637948555087331093152054000045148013828716583657000256575401728888461337266747202035000803192492279678129300976587440547751163799568786360909156047206503785169878961314154650806645007189605516855841396918562991166070518143473716060307153838012836666775649073956583857349637798127767541720398410149705095327903212937416639155546948482903898703901721327183324530356416890743018147247223269342293210323862229927726425865141865552179749704841705897229231583796363771756674331049529038268096249332245871635742956758237825654389196355670830952277024676808404565886208587323067520173581304281942629052205008921346372996613756864476116041393971786595489043126135961183941445751018823285073971944935092463503441303042962902001484966805400287521226976798639023177915114626955489371711457240359600250654513297661216585080817829464990677681955011590582321659931732964705043573330268223579480444867708482894680234199243918419543893492270883480413907699040073728104592174742582966492773983982714055210141881063754952513702581269805087038825669007920178601218731508926930117403339290145797086300076343365421528104735869816471197674675496146260423992006700935330824962929876784269082050917032869985170355122718107902579654326414857089597838676621101734108687193335312202315339711058399865920210910409911291711257231383480819756548117223183498246558753982427968288229155126987529347572700801917349372831930932805480)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [696978714916476474264982386881187235283026,3496068412215102958068530692186,85080896402660028639841881043818791005,3733781910583041515824864051308,1366659066207492733503746379583384257020042,113022582952,696982703330590948569117677810396588458158,297427631382437072156180664,30505962323187913631267886192148872,1214212565989171578701367990889923564487050,55831795019779159453527567925925560717,85080409446566175342656931329540637070,696978713942881193163225410263440180167056,143571390723706983691033610798794293651,2476107376105762890976389382548,166173459780890634394043350048433979799,3585247971820224920,303463109778391991545774490,3733781915305984538622388879772,288967364398536516628857245,106350248047708567896282029534594482591,1049896477030808308177187357090,20365975771641299059039754670260645,2535598632218290407782499500455,20771049441046023515519247469789610,3496097430124626995241842917805,261155131941134673973363120,128988983101170572015581946255177935021575626867129,696982703249649489134168797521464859279805,250273620558495683493511615,2535528504485741876639500747202,20771524945436446259663870707122627,269621304405304169116254660,766339125258540128622677788609202236422039522379841994,302263924560206647998693836,178939322076552430545453517,2179001770810855476200010039760,149919198636931063114121684,769286237734345556223360318458544422363679104084132325,422938866637956695756997174882775281277998340523646124022000959987,9813351563063420482256588892616276024033690111]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1913389841307685542383109835685199859299153236755790739347754206016210998901579001919149032680175237845318270293608279946242789983863097665112817325508991593383819183991732635584539070546236139924080796250784650150057928699542354604925980794443841291258765605895394834776715222104807109295952587559586873584969806264793657345295487163405899075529221926125876576222003939317892223346051354284544499004756450418468233346591964786500657946592687272685291054104702329901916645268030197826002614903552297642929610468163197144178374320116003426079572141280360834505625743398609180973647524282996809969822634427631854441105595008276556095835875388621201060995063663631412450162042713846443807135141985097790969409141695185624888492488627972515230268507106372572125463431881503171401088906167470696262567018683501536234955669212832277541731834491111284539119380958501968441947205271408163861280763140871932951534895128537295427291140631135450500989163289172991985280421947060065392738628437641304461681621614896499693651554129080946160717930929281887273414698637601362739233654901845218944567945628684527220660244434776352170018942786948391957802163369818101348045382400437909559736214696491466392394640821040403318014614006751357665677746324877200668960827254654104537191889571150023876412281595213989424353360023388309277478548434769674556891033539730081961204229571385968164329425206013419363456228709881902817745600155485346709819910832452454203556638850850089684736137351303971635904437521413245387077286132884360748319556872455531633667531918731314651374386265863961605418331344140663093051244137060250782190757387239434221961757378551882563952920362303546138567155647710997810758290021608627748711945957121706638057930813865208527017669273868186034216042477135571195027392666078040178835020744919285661474203582899204290474814674519231314662751624171337300906834766445570856851894536990088541052508926415906331324253806954175699263893978366080002102202351470738972848910531280503130145688321135918322702272372822308673062052591065274282379724305170784782294574326606460765747313252022809467437715807272855877747070952484704017964244524751091409293408419219354758714615986077700384338777311579050798588373340549984821155024780479194867917200350390899442111487507438015118253272434896263846702307769477538071002365010818712514851890914382261837029928214819063589234322141750549785081378091793232848157432547940516292734804695735753228451726274008264015734789792191183875494999306880429016403740702280673419956707125446551097506128675478700029885358859067018334282260154411313391877738509679959583828563396744094997663374331475786685151535199408854483068347563248417458811988154760158317364433427255855501624603364407270693184899969308821014685857897395737889139214658902358256461314125132012255043822056848422660663537046271578948441254809717331223167118982040415076572657054479135481736953248983904843342123902704556)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [696982703249649497592664461605806483161717,675176047279364049513824100168274284823262,227297536119247087384544022,233956298011326825301200895395265823560,5888093713785456937789395595372426417846928209,1247959625923871986751011308488,377181789974919892957990960749771933149389712986915813,658538393180766675547218735265649009829392598700311535,12576401373706770079071150592115701,253437433418298274414189351899525857378833574919513171629217203199]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 9045522473526994565075882497165541096780083943240881413471217217392209794487707601416632508139116356009341287200498314914569365398550524169785183208579355873747885849620946790726177250023916682996877839718206622049071454367957969747301457559311949004319461295929178390684855490524943719573261279645017744408307350118095869116765790758458767437520388661964224400436086356566348529231201440990760749695512045529146871717755668030025615858616551188631228112693256397529927903713268491665977233768942789242313889083247565063183610474440562877458223875166821459655458797437038315832056903353827701675053714717372786793691120442216601023876522652630097288838655907105538040501768706835884285819063120134534635640045763301707720447138719615074230937563153043857943028132982073264294852411097142242991734297374553481670569437421623709092992593445764536901284937808090096137633487014998877585036133020337296487036248481846097884424931684178852092625034011104809240837868484977804085135390989711856810913972341880945662780535768138097793139858502178584145677029470565700324013197278571579915214084373374603193576300704444023179381648307642080700259162765182027439360583815686129933217319581124394254978582107679742947295423280443833443324356344271037317942617683799726304976002754760053686214658573182402694073677066306412844207255830401174125488178052266609018278149823804407542112555328517002395582717136921732138705519384052015259615932552838006948638635650004424414341461360471869424084827020135680198745372331652898431514680779114451817139487342633922452956844083093505417421794160034445954911129734293992660914341777969859464599770072157131029084820794788488302710093827360485117876191834499011265894522302304727791850607468874679317566065919836443196642475473614936232999153646948298972134230044888347121660048907629499324242290493527241030329030979844269184740997252768142610876714173796539554323388752674031258046816579923159197809749399916041805058789516855421590123041264976075803365479881509909447184800689302915519492232147936495904810554711932411403558322507327034653617215953066440148862828019180411791996744164191180294118851988459463134690142316947649075866844175465860806663795209510215427436251304592453642742208430802296116687674849206083864944339906130984141698230222697131894312184328639739126151820962443145155925041823770877034975634329322731682890676481319900402182790051528039112430809990302020734653912255618543606690971640219132765593722585381801835005366564655041252129036425977344173850289213640257547127057713361782632490654570811086861886891200002600864169268179117681861400406787061679479553183088061880834200968296910338079510385190871010141469333705839803027194461339685078682913404067913773133691512281368435775496630140759013634310095296808)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1624356273226471383263620121629,15416493375809273989673173392966840,457382040170005583738535313341339826046399,1143436492044498122803382376224633691850187,238176244948203254122694092,2139414284444898456829077341648,680645160006048644860298470683227218691562,13738075797077513346929188669497377082757531119,377270548831975137708096370639618934719191857550332669991724381208141688391167]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 42317925443918874073242358276918295420353593757472841815511349471816505893493371638491155549187846553343316347619425680716631895753433926848944138873098110871549462963554360207739492161852066931120670056831783841803868435214720731186946820208999777420111021048859892864339337380986228548628045260585492400152773738449311469646412826984971636168514903779221309209481476463268901116775061043557357980640778688467372185956573043208050572784034232286158848477761400543440586387560847416635069278700481638076615205590600217665275373039642554887740609974634035329749748044738189766097955632155315603687390774541082461200682271800899002071583597537933873643665219499941089231395548295929956237993990831537092043782479032664182857864691676986812789388691256575394432081792694396057937860093562262050415214208653667098156955806427054306833863090419271344103028606957893546797673760946455169989907713554108257583061152599212156593558554543682114465345388066313517832350699068251260684735183370835403320375290037228555343788819228003567371597364723495392948327077097141112750659868748646835607488798099393279131905038524238402113554785103084968519259803770745414628226468494755243265372479332452240322079357527492291784327254973681902386947356744799640400164782327556575973920881148864216626933229010203356696591885400752338555782508547706813329188275135204925791424931208233774872143815485181959897173698853898358619152675047675710215839209748711008620173252766889272806181005177729198031277684247207339279912684121047200678962344767407608761985380083158412518649383790506110201793504812102511870864529912657118201029112965683303448546598955861848747297339794958559978984598841154173686777002366127115082591983201020439345237633128275517606485370971050481878952719035842044117405903246705950918715837249364883443708620111028710781250527808479774085463293359329790946525284635239532699129115674803547093177487292665529236065577165424482477841946199539987742576505719693987752728454429777220176324951747429591437667840934190526279805425679722034351390793368357668553046753282360183755994354156447699244678491037267941217814285850526006200433983316382815967047515427570434711055307238829992424684717370446700812359773435986874669240652447027514726139500818298092700269182401738106406211845496898095519511992302015680343518093469050870086182005924257384200140632585790303272980536701423258479953608448677893118436099374883204077905558481401367726571927576414365209375319258776536158033349028488154914707066221570195420782449797479349393908558943889322947447923413703994703993373050821227925545772972734719775869601541767545908104808732315408482573696177782274136054475232391107578506359691699348705759323700420700455865526089489725863744981982039671364144931813488618908549152512762917685480)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [63809759142914293408772390388416824846,1881855053772030354344215725585,5620441195983964564604076611663305079223666195,1862077030608663110708699842088,295009779274655323624326697,309516889110017677432473172,261155132914114527249057365,2069039090078490595482028491952406785705563,5754272905715237927949358466113474513080600173,3783299521305122719465619834478,2480532325291764807681846013467625045441576344146548021039572661225089,28558900489821163078034907997390466,27155877354625513440902,696981373615817339210677008224256149931687,55831308222138002488879023646153295543,1862084287411306759111644628665,233957190397734095791747765663678088890,28558900526089675608296515554821819,1862084287410189730055487112893,146231631844632595875175642670782006977,282921554708838226303338178,27747218061667197404867,309519841453954113463633604,20771009875323865203289469905422034,2367161405736433252528250472148,309521317247553995839915734,2476148492572930182307738699479,309521907597321788165474009,3644784427818549221701916837594,170160980954254134046122192900398434013,170161468286759136441944545004721194718,95842256607,85080896432399607344208680686349731553,41634785146401074723900131049406606682106027158714478616211396976295069437,20771663597138697861373962836723457,34536322565486463108867,30830530401702795198805484865242885,11195671072365865904995880461569725013209106182,178940502614059584221759240,1056650345516787314425273733771504416367061978777569049,38873129430841062361678300125445170856661309995758468989623610917106796337,28558900526089675536221329330587443,84415146451188945028490618664210974519,17850105091843567815125831564969796,30830520495764186554722439661012806,170160332115212391907878313500628928336,3050430553942991833956418373458,29074789135630457390931,29074608980639240210260,1393962748367875472442148667154574142261081,288968249103578110230054746,309521317301526822622414683,34388009956583444465501,43391863663182095083986120000877331473603835337887787585292151,10142403245063541571758180453599097,696981374102783342632902557384794052544379,1393960088856990648628169626035272303167361,170161143490926251438615075308177639299,49418764411785609129883093841447134981575176330359692589189011,1307417024586530142936145741717,28558900518836120690575755157489558,1197937505223938101509312914254782700898210,3486193907448872413047189718947,5296687743811939161337598927216961359307933302291748276143,261155132914114519732602803,19482031696802539784116,222454748174145162297132981,195419471324469316881755860084278559606211134316141938330074443328804935092179,23854915933162758359389583453849515716965471648437249622415663009246660568,109921549773534260769059152260931373597506139431098978339131428563417597528924545477691359,8211088424440884522168707335489405658331212166860415653131157403019542463493356551288483433596912,3138925056328096010505821650782135683165049636937588197375]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 3805223582273100756011262208928901311199423795178615517556772924523574977368656153843151759876874063848352629244961658696733623552986928970682027496260137400218517940938593985277529758372589550719960444180789584109609673961613123625156639351273800728572989298035690289240127900688867212823834951114215997798698074087250359340534602762589840840733105540165427174367660381961936316574204789751767732974455694318482965513110613886502253443823603394149084356990456176115351883840961495023162133039849312096629410170267422635515318041663631396757826008834633440971062047934962992349738199477110499573401552690737286702007211469685695468970386467907880747953270774423482431643612731544709051217877921075340229978607684619602329988233122766542667124113665572344372541183884372112366176396506055684999079591369682343014527609986205133370757791738816847563854253098765907382261199521244217772850462619491136118404197567209081535927653314689920142042599149104614374378977086572361440369993444878631425074944873858504641895875946791880837609409079250020153179474972210719716361757493830368852205384849219285304062415817634871871113186313701288373776839996316432013906305557066034516934127182161563288421495749520221080837013559769508800622791678489638108644602832552244369287497020271139399940488300788841205703593141262189958018497223235706311053449101708919922414501686466039157169767447567132493533732488011813245528767688340268116756163399099361515447663011893128895188837397930236442625691879117582201312853031670722731832306971261169720991683677764975248267199300373537671117002917064981102652129746867827268637105607563913929894925910730433600042735985318947262034693667917057602771389813577003009061267478037474864631353535720705184495904545601962083352767067132065136344065544536514059604024829626011053759332598436586950315694169986162627644074794629016115279682878982710686897491842110814089720694941146888584022829280580621687026387180010871035658689700665529414648656620210720008996659831884166439863304104024935186508621539608855244438526872943305710844643817835513520219698038544720224223622844582314959116099361510868542914695077339355715330199544646795347767543414617671767642936276662125177418679983380661088425097717921883412574010885131744162635898505056159077918966399757255547388236859723454600791762036529078158530216382020956521414959929172236017978709843550309839213979103065560545720999956095575989746687607058021469305107926448565455830013544737713629723867003781087777594869473438036632199532662864938046709564837879803043126030415074259529564022673088627675724139443605536267420933645692797581652283276090368767002244263861067836797170175124430011504261663115368598522258507879689885524105242306562448665803077532235490887610554269881434385292404583796712576911749378730229238264880012422950513662163070663814314292175276895692550932554635084628373649624006110581684540833948833082886233542174598655942498942375446141203440641265081065715372962490884549837239639560347706728275004495229)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [17526081796417994928203347501467739,9634379307805399212630689143326425916735932647,649560388979525659441778090145202040904732021880965380,12981970284415254559863040861456698,2416724948111604731999782226236,1366659066207492733503746379576787187255613,362207243262196163319789843912781044107756251226753388,371186709321957230849233283524989886980522300770797959,2179001759593721839122942970249,696981373615817339214071695524770775615882,253901430926938898808392076,170160088815503791401106830765908248978,15543159556964624497799500615838830412298842671563524657421957279448788547904559401380,20771604173594680392864454817106344,562748651930193338144026661918778534932864691043748329,315252728669347943186184455823716325517917582096045115562084296320934126979193538491435309491198039552276958835657215]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 32522410918228412546761679707792211822569492840994048837183517807883745917652368248116224601108027029126257982910250247128408596062260012345896601404135221390573098906305638319541162210655885482483001322096694601235720763411827398345312322467223826062179327916008739739951344246889163654561136385738507383686029235634144653799198438669684151735095432823154239567998746375653257588977893457551263985115384247071129930769904790681493089200423813239421287722200412668440891373203717763905925586261106989702495738797758058248251994220993491911562773279620024330662274161241051596262768994494495839073120716260697269338236883442377038158797422246585350716887616892832771305115589271262951830331528846316109015228430634808263804591194688956544385676095727900656421431041599967795870045026271313092493653807119168151064397462539049934360200241026825245252629131767521045634175480549334801511760634646221879249439963569392015945371935026875328840425048923204280416865498656621293903310807128370977442581833610525244381562908478614058385795649809995523257014547610321062126693309487269427719101022217229469734123435697512923430687465264530443434929478702209526809654122357851544378919470828978714911273863544665130244324402827301354553497644276290619261182547193149878606323147768513907361967530757320939468564252722884702037318974538415403472573051065626864759032286571511380898350085232537677849990022555550694865561451601259449777685430956670334913759291977822690005460384200383550936742742466106486683584965918643890578077986798948509831675637169412152940257427909478207276776189101088049078343514062424425479668769314691899540792452486929230170384925430226077561703521791168895539252963266221190798527988039802637304719890691866787243710070055466180370443743322105794431203464908807878037825122197895440903588543183817616403249208911825911578544721978791544118322199713894609348078159388434874566678134492826813890594251957381165834599786684667794039096337496511058613227120878612455158511503180172959010322982398351144055748568313155694146704327822453538768507182235799738380300326771693596648878332217169279377648498256409070271764329904769613637037086299397165369660811339870600424006092059920932971030878518320624551909898210676887788366627000338610468391630089981667557637232673665809412791560644503303658826647069801681285975439870866445083053787121608343270561295288293016893937838344770785598609898015408850631113627868811718791388090692727534266064287604512841994154701183964178858998264386802998329235512152692352404927242899198234638478483745078666824558107072563687271011228107607707629151230204643006375543609281191858042085431840533432220517748905001169496428942190612525726027085952731791004162041886843550213087932483816326577131563226853958488204783670822397115172472243332188268)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [35445518499772965571112887024381572858919616956977,46773628245196810254692401023944452720708119480883,2535586541190810320817108830774,275162771528850082796306746579377605246,86599637076337731674655655907313467708191131093632,43849375921877642657015490169682926705556288883484,7181536932641046921678070412270321456357722909,45310877559208545575219175002399209725212221426499,1137457500011566535841231949994310509638942791622118212,36907243144555853795547987214280582362190609304445,35445161578954779368457066939054172782258712398767,649569523677100094744079137326949580602766614644050868,104446986855166675135909493365443798897122974678509122072725298551331221499807611421477827,170160332352998438664468166226475535300,357116674691708081999380277162381883311272757022970493282868710364,14814480840403044099516681757161462697598486917239785524018768851125468786424541268967,2965847570820184835116285530395058381352677290054136617313622014086139,5608185651444302401120727219796107493969253475834514576614627844836351]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 39952073553891842136009389191153535999148722163042544450170321984009656466493814194912792586935376652079180769537219114920186047731829712157720213283325087008487763541114311000220085833954052119872654840549466980570162639749471176767896005165775631275888877302494075771617555953002958525819429846949693455677646218867216575616279911518390472590797138671178686312603625467922286469720564362842912958971503259635437098744646468116938563824771636334305548270623577112411258843655880074072367116509329030140435075370389510704290066893819907390919113200048003427445535252552611796055080192815005157517663961273494372407902731172713307563641380758963929350844382289993106596896559234906741707858563795583010750595667449908280927999706285421372143806300352907820669917546652256694506142728655569182255541043063336565002956092751390761203821304266842683002429699377238053830687261591064439415722403345326456683022478325215004303586018884379370369474813988966536557694406665429331661972437583829301218239750571403101550454979011535434985105883443864533682545763172778770378347449839715722668948912812641581539495787668295782644054087026112020614081149587166515982409796074060059078106395935973950649566795987176201049687319617897222124879131325455038775783048037248786790887278234887933344390784718351481944064486532236899048171707269580554020990292921390118334321764438493540173144436476502638258452183078406360802023181447597313328545694142890854729019166923823060749633276846538997682692569421310456000320691864553529352454244331173218214481869286463222121486387575961650603605815356047946062300573084005665703110364545252234042062411457895989206071924264339929359865419050313040542239462802994505398142840907821731728034939126788355386783066439344560542631136574422879742443472462538929845552952300195617153579570105723159651655765755170656189673187551268712412045951535132385581516590289581415159999620200161962306984044905578202877941434404009661923066814564888612668625009234041208034212836398499429649442237051892090419865117222592907758162294940373205315570135481555035394339638131587196627618560191702522768807029189567189826629169102734218757177065757686341021338581721941531698445950669568276532348653385225451583185008998107203723956355335290429231113431958902217557810891317789982244011398876510335877537094585684702934203088130598954212546693750615803121150127455621534620531721438412768017664741045550125435553731046326887494244658305996558791176242108614648967804137338237348400329215223445047256724013623926643274361073477613831829744315884011818272568056776407473945898335539474086047790352275977415498334326835615645776705006547275802957911494849124337108717918997619359349674732828184528131429196369492925421463151373941266196107223007632329986862586454939313710664)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [457382040170015487258849542333746152393858,83086648750906403705342397664388893833,309519841021538180491889802,1257898213499503969488221260943,2535569614457565370476894112912,5665069925586703216749051504324589887200709791,1584742191379025358923307437313,138849792481880680644681634519461331263578047696130,1198446864926486436411248659775,1584742190787900855433954872640,374188633328114086592974915836106051371777686795111861,658845819820094532352946867067979202481590,20771524916418241695876078283935161,421296575956825792517252420140813795382567846041246660244359925201,1143454042656799264086327143616326876607224961854262743,213512427357051498497928447395836909587116984265270347824615505857275828030975]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 29098751234778359733852748461018891699630765358932218641709365549818676641736904520380603852167081881715883907760393307688050334437744021724788250712427737224437491072953558285942415630490365579364084318284916798528937071804176883024502933212659051200770226888821281931207908869064195442702111785536239829147564330191586031099643685094561281034460572638648968308090907657781608942922349931752765483817826931613695365512106745641418631679170711316381103050709515622821403283555449712219274031362928735489277487988659312276683851644323549979168403046228761328220562139322304721145052141313585272471991958343898717287960405879921555439408059167934517128993789134196890987167141723661908524024590679612204137969187153069483727990419896880524729929512242535989171977093705262077688447349507506810008913609802651626046784114877055458857556491518938842633861691350598963248543015766807394798127635528844917145514906834287113345210696540410517415356430578423428977797881284272037820686817595717491444059377692437725347653885538258919433007523062771064815215940452820080673346063063021234495710653521887960876021791471741282889520963332782975047337916251150388645186885704246149260748503949978819576164687924371697311526060000912741332258740266752703984827934491575700952405735481499579810337996731335419591059114803848480092831551550638846041719522126867550188308346704805964366508146819941028564573050764329747333678290793215344761250380837050965660070396115218138193897817023350702593879619769150154213527666962323395130411301017806139625888062384049811073266253909244322215712638271466832443027642361230650126428071843144537589460450170765168817259032021326709142680254598923562302723955958804792447418458394616475313934007149988350468434250645284557335655699877620993319051807602343196034744203227168195560128207847882187165785193132022056298272394640877608567369171104594036109158392753263006722567713544448598392929251244558288932875115935900337133180968281545877807290858371450116405341047554442814266902308026931152708251736907844009101425874958261139479389865957618915800624051751835705856067001670446377048549264402082416877350413682430213455277940349865299012555443476508895602473920718130607310620432217825655177864722338156667361212357023655261012720678665993004952747147553997248472119046609057984684169778183372706503161030206533833375511883668231936937569049526497325752967841273652842300927661887162004425245782421643238316703881419158163369680407397982863937515767599460585239959817160681809823866943206371778639333376702337743948670415504800675648532243568513251510478987170705691144507422059954091842253799616605985278517443406678756429853282297264694687063284646271290572347590563591963524115434603000163969437319239427361129689335697193260122974401377257728586886421788)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1393934830117289168279579051821067371826721,114737691882038942499511123993601401563862595948262,79761469024334077654185542554881281767,3783443383182509027734415429396,170161143490858551592716656074394095385,281710119789571284071141213,18555423374566254308772467531756826975543676767,295012731672595384574824324,170161143768209113647870513212121173901,30830520495764186554687263879352206,3783299521305050683860203851693,16770982599232943103752733316568403291256147893,680620566610452368270408742395559584911288,262355942148324517217062841,1393960087964485400333164543738041089019836,1393922865928957491712750986820302322749381,421298584678426962430782797399971196261679824985472507184639299530,170159196300359219305725800727160967118,231608143899433015178252711939675855487607361139123649279132296902558009708540,1007316233954169106283217115588449345490943]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 17496605019552415034961566763457026927283852146916040858636963771800928788759825029928185443777329930921258783189923601532592240952024499483947207599388660255164365454603442332709170005762300634705473859318085859887094710728442398182697130595394451231786294064092707014628325701580972423360427311122549410814172035930245706340471105582356541751716925204371041229682977885575865329403997851090946796394410451331355510090887614519883177912358601494052986233700096370660644627869796914581289667739782797523694312874694726124543629357756998472985922692946886293955548744166540758115322570470373371476147556490423890769059508783510226801260736533825540100749388249788093237055415789649306362112686107583686014165195472318699636348984536735863715111513106795566567885247843601441624120242381874760018715988628871148224090938238728223425229058365970183106662175559951630242653727712522580390708502730227856888552479092433551277449571022785012002956606813276395850934236290585987699495927738597336623172569080247288540980341708602383790900065867393720052712906850075516809303610117687572046801136814401200071756505909361746253307114613663902951524284719261279251672425839041340808859644933750854526255401122619802805288869182275820396167426335217139602695890368277901764896003432219407005146021513051621409751779696143061528050214817671255661251590045693600950073021020772467446268917934230462571565629799784121802158154429854500577613481804897421439592629603740588679960263116848894301243051718994573661572959062660181142813349177188245322233714901620058880929516279411357285605073652333340783333366491817842955447705741092746741932035158545384941732704833766377071368026434896004065131874408743971239511440953096845442687218070043633300177165942716569262306308970422970965437283613155909995035864671329167168257065725769826289160078041640812593503534025718398707760037213494282863204789759355228000671599509507215589478644838999704195638956514246282543512058671828543255831287950235413653039224664452457480014328389267006062693718389341784273337766060274180404696749828421384296014641216340799629869184598519602558967388146450537493962189743476525620429679762189103881856486478658874765022609446379555829727018919291849923194554087864487752045097754601232844204605978803461884104312873073050393860494609991927836405330734149465930350407305760446410253973433908165481923198731330783950215521787089578964326320366120306939683684089993896744250357120860556903307705562035489543386372299331079901809778884533090586477332779473344376775006374653316691099824786045249919301314825756523555634763200456407497527514910289855598180923099911643716858663371339892914796640354124142158036609978082424007792476963389050702766722020531135545337317053849017022255810248785505484750009591916805218955824127029009006323417660870955559136451124123351266035587620240443888352)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [37782931523471180517427,5754272906379851915938296678884390977394626890,1072658424582349537143467203701044407619921,37783219707650662977875,9679220397535906300379796911529086679696298325,28558900489821163078034898870522198,8251956344022941074158817571670154680459252056,76334069212207016870063307305897438427313888953849369134813537,1709700914666808123218949934679173360439677,76335589549566549297405889044357019713593262335067367876252034,9679204061321241588848583094870502602447180165,1328605927468720335677978780196831289594256,18824235340775347997534425465770391,45677323469658308963802323889608695771755945578976,45677323469664292112554388878343895234256815968755,19797771170528532677318195191370229,19797771156016109621097509833822711,696981373615767782922593399146050593640952,19797929651026764449570996613698044,381800851657153099354670464531911066544768757972001596823496020479]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1034467079636175097958208638563761061348100059574890702703283404400424860499243240586909327084761747864184234290772736301566992704335344189830156719017706183190286403393146157710850752631026110276770107360486600613662370733862899094516154269234533251890219949029308174067497108985007308113641563074909901668898486024047734144375754126277546392086958069913698464290643925208400517196023246475417787241787715593173561772557539904968554488797083179536100475522785140411247545634511195413426875406183605593266306332525964414038700326248179217028819371816002733733083984827761178207486934621387867942404762744766144647595973046763981638591721852276494217194599448141407686835387923931442257557460596570177538761100131292228500230472476219887638876382695578924160744351388938183657351783754586270630624709498402496256148646800539868420342549942034723964911772299951825899861600503763991818594557369097639260379282736462696747005054494027344534460789218025082799280440530238125121451873300910755194314238523831437472836183510924390332057099515731306574062786333378299939096388290742773615510988661414060141241937795445383994209526661704609640621500804679987196795020934036318809298705856724392968072109191956839967443628174009085971856691496393850439170562544950104659688568909205579592554068287128318508398160343677517572425407514973686174115995796918764085572211233965576522806764086059621329370614748683592779072384858836906153809136078682954712784098389050090922936739649342489292922482126967397251118098981472439373007321213774198176913266374435550999611063946529088436925175437823688889298739906696858729511430101028167372257052965127262259279963725353830791911533103053682251708950561746040065940705001715464644182978751007655747017701044546947053642209771036889309796262879366399214787092696948103583017916874478355623438889317114567898001989422774555393884975084819189446251886052916438659303173889730717880886118511932854154010699193999258708300650517405387240187510298277388431644532911760997124842455127208818532488942869910372088322934557390598381122092575941469009390699246858829771616316477567522102925885460233092703699075175059959792948035956160754359979671513718699417484839086301825877481947177478861830225533558155608074245484271820634444621948994947971070465026520263766492807467814058699800480139941525227569686923097102796288950086266928654257031463794110578008297768860862401872668677869285393694962411593896796914063703556709540109482933564422157151953306770798715778547639111827599157769405276036277115917348787140310475430467730034469081611753823585810104575687134064208822185978617681762921090441188858258223542470788179574522361690912105454490599611307052982056794677307318606833060799994958011552475764221927123795842806613198998370239454574412262446227873565202489659114076209774748248836130588816919141423444)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2139398573428091102713608950366,2139382853850444941256790135425,4248764971648666662385050243795,19797771156017880778713777266512667,261155132445660990427255631,295005056259517751550956370,128983229165866174076626465393364325508516498068323,261158970233154638063096688,680645158951145422081364541113708851680232,213996400102016809448690665,680626549759204433259143887814864926856185,1328617233046934563349871148308126406169599]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 22035555898026963864886853945252638910405198361353879460902856424112481166378670382529583709536119388923628464313415233204223725240242531165464276361009617017872387679539933401415990278013342366593261228692518950421059987962844983708192073896603635718345602975002176763533627436382047436731662000490401739122361997004406872927255211641509554004251774089444743077410093234282801213086577847651596023650399569068792618511760881201480998050198101433568897069506193443821626910518786733110902828343444867136368636030764618077476081498076246469599468371633262406525050974055101844779331114651961429557227565517133104323652031769668161418490835595884308148764431209828359267748272999773067087863908875680778769374899805643526597939659417223288839171746435432675646455184104386426452687946379224331585877548303844818337274082594166328490909195330258766910130804698345958375480173586397261408359376178388585155274649888749717544553705740105127205405775880081311519820936544655755819209707382660446845342734100260597020560403146697200729718762007794270274637263107069601174675665201119758429298943426983551965654308303020653352056262241396672504183078347008598834803771777611837775388244232909877307740257401058567766152588288244383155669067740188446087950352584085326132028359868213120504056918331658666241743444901922326424199955008045276670684970948000654824069656174118925648251189588634591202567399619759317755435689880689610623806713898687952569121686384428627621935918531050131572440402628787076920477711873163408711014180466446567643420090862602002827676023054327758307911823666647822559851677572983917446649722530677731557674728080696943428448875531503877004823562806677042115802815158778558144577992565056744813416009732123192943830776054589998403585647038903298928934299290235763662161892384929526521353816044318089487023104793123700568387061771458304119286713218552866765789114945383165511657275940169438657478035425850581742922579180825382068064691409651302462713083146194613528971665212766746111184651542856449728376907954139017675718392631789630976930227946287726900515495898144689381479043939793176986158061915262949705008250827744795326334385264843084661120205613092811129012601724201243933571237350480219087253340146128902526910543562206820265454493745007134940473041580998371768475489357879442633208217040456101208731109959582788116670689031074984534977490056471621470347714317631016416656722145155083874211238986094589844209274090194869229034186370490425685251781724943489822946728752080594853128974175654080107983958408156329894451213154004704965468022287037940367962805762798672946245182522118886495893658551703355043352772812484413190871275626134007961977529056281945474431682037742181936115089104902015273297793784907697392082550644781396241019217920661574905785147788)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [309521021180690184077530115,20771326816993160454655685795009604,1951196625802976387225718543460,20771009826961372542746455079441521,83085918346450797260202215567088702586,2139382853850444818098602660997,309521022045592426819376362,2139382852079053137811956061424,261145687928841642823144689,83083565260064986361133864292989457739,3763491271455481050865130689868,3763488851832612105955277460814,8631661474948665881919332286806226122509584748165840262484,34977260815278487688534,2178926812096224198437343253852,2535567191292615268062612575585,3549230175824270690,76736686380840926742871622967522740478845898068676743406998896,12982128803609296297551719360386419,649581946128605498898213308289589539438156866931316174,2178996933336257329013024511440,151275232597508201802004494266165632487641767925219,421298183679513737201676458387917436149949540514862889695737304575]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 451559753571174383865822599639093090549745381097820174209022098566214126815746343868545154013412991257161213395204391151985763573281626885253620777889323632011091732963135463620445059218194017928083886937264900500448481384450064233459912388165764502099989869903875493705929057107101329444579962727668418429121471241016727412409515578019055731997094203915142804022286691662899047041468956765687374725640680966103576294545860147757734637540438195417147890492147388291373080227331299050259175232210904277081409638857569396461533817645024966131957574885052912475922892282747073723985563999771451369098120152467771594898838366394341286133859977883271667860052487328450118101636417236499392796244835915570606566391157554737702233571039407001602697080706549695935755425150921494943279069876235678428809264977942795816773802890821743199233394362642766716639341065291842748674193057093881407285565889343097087206409665688723948230353183710598320771956586874448734815900418894840766789145342818422562613249209021019589005452705690374401972053633311269342577337959821906082716791120141538959403037108338874455705838448275162414916868147655529891859094397449863676231924613522154687090532116584560140355895219823083057228158017817407201275794471790114633553564475317510263519229803219137564437967211389459735151747897068497717350187383987119288197552699502432790491978158469743906170526145037358172679537386110976743688410663064576791656232268644241642158161365743379474615870745112100754415339943671656137941206906567492547430621389925818059103861573334268307289986036262482823119929023683163634449068819600093749196245898838290572479400467036185155153106072740203637343261659050159539577266640825174388112749356133810324054361741048151582745688282861904962067548581010841861063628083181708925044469705222626341838706311520641296911171649045540702593267317347240660399740303100893503283623579630836929723472144722640065673011502832030701195508358551706448085833129583854679025638032604375898913406855638320193874335274577210973023670004326706924112036350425056178651456579348209192533260343281406746327263591484020642800019943694279322171081721067858349508011625063779566579269017395479367291293799844064876105457400636494844455965115228489677471310715315408117810789363120366441368204059932006430224331746802988877426245912776874874058093300106080341155318531940170042287745828008583570080801733756963690250428126444704217617041088991638092534078471308463979394291333097390572012886214422785774744819854926043695943985182913970431144460125899345888041158807605917381687517720089294931598770162213125836399232552721715154250381425028042661353639754895446240914388581606851594461076614798854019379462436535769202019873662128743925503150629340457106541837212016999885378707242831201377673768126107140265855076107524910817173417584155490)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [18596551996449538070182,1181545458359034043003303061285795555628717,309519841453883744719460059,4512044051175434836738620175118982277633142179609803151085,28272033562197622989457363130088304518702427552365888375101721125582985008,2480524096764347616000058696136255910944059525360625502568622021859132,9679525287875614954758092520499918191638796142,85080896363045947382709650666073937776,278081128415299336834930555,34536232504480978458493,79291861128269076082546497373485307132401584101250,20771366446794585816978292242798474,658573469710880480681491672326555817839437888700995509,730409567712768916040561104438254665990005277121861572,766334008263079154976102724429464922250454769005516748,5983569058787383071969188845670426263829824788212698634195,85080409535697858171204295729114798037,390028374149400243427074625913587537397118785465995389066546042855,127329077312273453895600901352227276334499290833822734203024611877375910421259569548417023]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 40437688845777184440946815653076362742838588855231981736965759780917066655574762252124763143307162572587324400742044106271971240273150815003288200995700923156933468465490788316063669566953703428872648415659389306137002839583716889671591390434714722137010082979484750296765892483957004868587861409207621250671958998108362215351788300483432851937058231442788690487838192132819473096068290423927701868756661288413735506541291792256355752424677786019311482729695068866354281623464091836753362591341418710243786394970331419771236787893299895703890001496576245033290575070281179128067110002847165211284525899015594875371721048995219037471230079574802388606688433655212784555876100284132463548272690333484958133138879571078559055921177623159664877341929342148140420151864696447960300587916891313109753590121811536531196544453312074140133202651977195574209831398747977343877264991063319111177763770070403554867008901215030603544121355922895453539368827881516716016754143905405499349010498807928142293417438752192325725169414370180853505644820103306978263726238518149800775281748042807819551947846684311829312144321486198543180753108643108983445516943236341009743919433346078955879183401629181762045710162705376134526851778021418332852015660296130425063174193318955969376707690883918011253811046502187116210486454447727189193480356145252182656044231129319178809266571440799120549293586095708764077013801841448195133252218566569082122582274114837032986796580516162358228151629403128054709725079743056285217976479657105702319029074054717608573108796253538849808329984784066224685372519076300382708346411569706599470410638912245704217316609387196261910762251482275185648665219893453805227489033399502206541764435324517898481293436383092353905108350312819472586435838366228903493152957722752487156269713037906403608055939272970899275454660016936969691458007502138480170566067869850035191388399455694466345597061051566833498551308364315619761866120060304741146236601161927112804329380747617119432564155371537966505012222064724596223043309469714082165193528182662134761643083132262225091894726036682518925258006687358607053034349310329854644705206558014096664154157913960728658916637527677249060397129017685221678998270961896004451324877460439207687996731230090612560734156046947249123650859412715164037366532302057466403462301895999015236599972686009925053724361757548440911051209706582211200613190532408259931818269887729699144634431585369138856441882241091384617665495639675815463049654039739246003769449596012392113869103833854750515834482978459611040011315263964972674330669003454308851216948227360638755990408298493760999048265066864320083816797629285098833282876088051349286536597987201248683101212820062782598110911174111668404615674818101438272690103897909544000946685938263900152192563403872562974660548104)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [32468539656637070858269,20771663601974991489778396503758886,35445607746325854450229238430531578844671835166775,3289459087116088877920214898790741600087979877551098589046869630048349,3451274723916747042420069817227365309917108769388303801294927419988219,85080409535697858466352200908467624264,9679182258657418015155441885144774183676467552,15254035992299359008612283017779553,19481311094466365249890,262351071469149170661251427,2347417236038132338854605052262,79292084271834008157093875784615846737758776383976,144231542205185259799261282044122290672,2794063137261837651058374725907206431709835077406291370731389032898856102126082559]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 39411594692566792627059276903989196652035647738019736953424021776638099422345767070037982318285809918719005665793511136606751103404241408214904761549972888026711098786989564229758772977180741598069413754161083920653586418190364285220302744846317963008455794682898075296335096387177227073776549484323420180558570183420783445614802214810574869160018113000663716667833525708658883172832360602089964371258332763126870747645928520759831404760155227592522642551268782602807943331443970002436420808397047979698649555929396560992167479864124508459944610463907952667929611172326279297673752978568324948994739883549756063424972599391345876289046460605107044470129142813369103851194045607999296298513607680293945666646431640684584543101369153005204382003833534320827846893192833317358028024062888974566097175711866427845229145468120739648638261383812295641175893804975868387969729947526982764654318324410196736310015240615153816460942579922974623358812054782785646160592814800780027565943649928164431728662505112175200648160448026256579501154637781137991546369595090468600101745288217335773693308327070174962708200418695619806546311713403502908304675476581773628326938359581592710520096871265309599640459382127691398914708781343077328377903129981223083596763750990835585535593113374749656233102377771822237287483513911593475915125715630841262569067963437004159104128816082553603938961551976409516579242308307653103841242652277521835223918445191585371346164231731752786762003328058344476492375128393251572524786190749949050589819290554739734707371972078148669115958263378090252073825848814515527851011271712146469118020520305797774168570945633550156573698838236136363316720775398860220364349379963453977659483006929371530769178162729922132160043222172310415011664931571743863340517160947729341665739386915807854045898165588876763303742822659240914742427489081333792759497265627994823688513017407934805346128665957241606760119947914867385662759247665804583452043225356212081475012508924409760252121201814854372332246046160971509016611018063368117444892541847289102038529919721487128252206443274964840673410507304805740080274780991164821536839240185384196070246619036737489448813663867560408184398004951926104008831160848839964324122870579364369987806363139459989602683361250269014940809529683598237547685452316632533376900403936640685083594215200751434592768431961372913779053024465628540656029028972308048998108832995597345634927510398755271757730442091377456176840535939995339774214367494226562096369313419697235422777885040034866627413525982366309732777443952054985261439331310064447993588500147828221673345796274349847664861144655749027125945814319222975120563216453241047496238011701972641155720366834217598181553846938369063756027000065842456694621035110660246160583559351248)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1181540803058766840299451963253271658945144,1198462580962195445604309555834,261155132878006552507341442,4129908222390964493297386674976,93547256359714550323128355225456792172783081380657,78929295961323048859411079594142278494795546254135,5296855383898468566515554498640733554190554042025097583427,2030448966096610019133438319429,686089676821880437496778534832617143065415,766339125169064921934856523704126838155473483633548125,309521021829408666232445793,2416697142818636353835506490213,44214305316306397774103580663644190510021204958151,44214706729719971325320128306573098180528312605645,20771534851374907582130056791612368,49016441278748192588736720895044415956904021915487671966424023,143572607945603528713495913032230296540,38483127509710808042928386530030033828995073769650514158181189039984303511305625167916027686020344116312374303743]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 51318093629325433944874790237796751328943657929738517619069733605093796376067572768083539552224871423271001827353850888396877899639682435051233976969361578301675585246539063886794368071900452151260621043760354923528439055064084797382653222431606270979693013918814506995753890788389566044965015514039249406773624737238738302092191422604557104539731780502726382644498696741613055324342531003993601098978200640093449798478761359694000368414521663125233784180996550865838024957428303799627755447474942524204227999717528908778137919722364854309969940961247662581949826712209355795374686108526316513547649510034517863072820239215501610795815181614624841455548968704555147493520548817061719000465939002709496751237783178591454795315469856409235108348372574514438772330248640471731966659362344817059020395465338195188831107725602636752985574782813263878667172566992869294099806502743730004327460077227355303564391477124878853978751382326546785253786101288955737770277845403183211696670446008752993325060452254108881437501330103607176698492951625847154366200116152007041402624805548555585421304561039224483818385600897796516029920183910928014493884192962522581798991669087426548343361098397559819436291412384256963599235110176103619702691270408990598841273194048987647746248671614421614520550337954434529013471023332046624368191360345870689109628706490939078314916877622433278096208834481106194210861365407278908534073185581776053613186604615480568049231227935585104488662413552649576463624300779087299833956599871468372567689323635900720750017895285231940051538923174498579040857860192484938507016564318499827644897833937583923464471401631355201185245771401667298083954290153879521182674028729365020891194484842400423511158049530775474815589202225477734029324817112357260153435638318025306615223576693926201193467554478579449446926852037609832179024711749290635646101306985701867493764130708753179710954352383439454095233156674883438055214760390122054162621028833167866893530240812874295018656396492937410012163137926798881193591946232781991808873194806427298882307526575945167921094966762244591229664435843854874883678032083889519379201596960289025435787904833579800185604338619029473672321049945683942109598476125727340824358512691896166621110736824586260786815657272079329474654687595774732420569759563954615458500252046455664587976495095178582192153443252529719743722335293384419618105523294501044933464033937986380104309880908521455133135856129311044561241028763409123590798493923006514460057660073955831370449445100829689730755790535256393279888462976482191689119704187908611431220362465852560604923972814438959053473169936522330470401157649179009082529254334837915641885207921790857511145695393053433421337708210269620610287137481346497843513513372059408252992774735751449880230683098129289495746568336221138816173464358026217037)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [261146277720231247856032838,15254885853956009137859212679921256947897883780,309521022099644417903320569,17525824338742845138919611322621435,31878207729510750805501,675200641080410406665950547394800560299519]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 27988040888195354479534460382645340123260146210915197758115643003011159231430728218908791723885179084520925154886481510342622081050974659194948756608161039556178193527777771519856473987201369196585250396673484220801855905349416749429385068723008980960393401111179982604527498229287588706828231469744720666466307118909414466409318423833353718847040584129597513178456811616844138768754658725850989626200644855737840862039116490442852243680743671312504531720921936837250857068816192784979707181801574372118382485526814097252036440598136616737223145481929926033266060953477593213159282478986990582038168161521008832843488305733600554114742163768025279047446540385152371512880722440492409626341200654264565343367595062102991946325432741976788561463361644050044142086583653385862040862950126296322434268599632067940480231649129294912190668735405708817301558295100514326482653957305837872679829293565455261876352939796798992294815546734171783422003845173497932609536926849899959580922084713559355384627148356138321075137784410100292430068494878178792640464436358495734866037066777095132343749864425444153368230836976779162836687478109393689367035878379107057997718999250303879133774835311932353976225965955177339156893454529124805150482016492516394295175177586526749793909168340613884289947126073336245991026756512529180323606822021374394995174731845723571770649800003367155369362002661357383633777417144256683726616673188266179186094343134057048435648318562134589516309809587993018167283030253604050153180192965482124007843571884664019079590765194737235653014225836126701565834517464754190176289886557303605439425920020813116082527449193869782133115283887834659518888321344853178543846225976613580335583149593744452624451956751186975899129277767677496361583450355290632865198033916394202152613561849297839554841474858550701152346294553204891747418095974246826473242892876154902829392770460283840000981861967125503440228717265522274420235825710955055251692865750535857309406419413335220012395182650743988100837322275854922102915627468406287970664639143564958961117357352055774133350685795618150210707252986631721277118050159383052699463498345865735250969500373736961246707622497258573017908682118819257408626141293124327141418279414765322128599160209234430201394121332987374646744763779601460086749861831048317535423962257193400091399170476986067360918623758522534818625520884559720497230143383993011967120999868011325003541448777256444140031141410372712101727978419524224005929692575567528080944802835475122622101852864927247400761768064801648921835668696412006739592012858932409971152967975405699710351732112873034097627752430193914732788064881012525747687054218683036197850624198333628704609933200301453545783912908662251239355171767441821606579159720)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [309521022099644417903713795,162184964378315538614845519551117319763,6815523507744304645923025467924155,1393962747394171297345124245850389884722879,34536322565478410051264,957874756465781101858724820616612526772784206997020372,14005837207231804223877458999441037937976762072,85080896155065975563353879781588360922,93547256446837478030520227552928802510721870946024,3783299521305050712449117708009,51427436697703077058458224817725162247952361452526783033270002,25312339547380397514467805199088900045672435295974594104024842,85080896363042316620249683705732292363,37783219778019406110476,14273685695107717237237790073166099473943781139,1293136659683678087144961562232299833111827869521174301,28041825482103433355040,265995560090341356329393955,261146278008532001342775078,2297877862733449157974850953011,2139339323665582940298316537653,14005837207231804223877463574611881584445316918,261146278368855160199470903,2535569614163210270363828641594,93546720629981966760006938847089824081539987693378,170160981231625243708859417549986225991,3387157494051966750932156604233,11419342834629717435670828586998769538481217358,55832525186526099839500459054656053071,55832525315273073441511605414159114064,83083565230354425418284737695410478929,55832525255851951555813352219001151314,55831551630865124559175987801180266323,75108197136802686409465388943412485972,6815374954939590400290037573017429,117650876145660695362655024558427529046,125618861125182293703525692682631569239,55832768634863674471045399847494672216,55832768575436506037715632246631882585,125618861125189547996547330586685136733,117645764978440575141708189851103453022,125622106508811045659311381680847249250,702425888890086957094490004590528404053860,2972677039846907749,702425891892071745321499207191639628111718,31879288692395890237288,37783165745836175875945,1197933508290538046683013402962497563189098,28927161102461859159915,10884048646851862198293663882411522053701295980,27156814112127991045997,32469494366986883981166,31879504871771583700847,31878297830102413664114,8430362305610780421002550598725904826674372467,8430139063762243490902730857282773434847387508,1197884991468691897253652414004797330612085,8430362305610780351676698882413011662329274230,36012007788691680157559,1197849764330278827897411553754844126961528,37782895303323702419321,37783165730425295495034,454573966497074688226549627,2416724942208502436248903016316,138848365217838468389297042897699302301261071835005,2139414284150309039782274948990,454573966370951908428537727,454574557099107831360839552,454574852319145377717313409,138848365217848438816210005985846306291048251580290,302267466641313578116734851,261158970269229623964295044,253896560373899528607063941,54081805508631188253613440152598919759405663838086,227304325025471571130572679,67236925865620429224597882423880483384649777864584,93543955337552754025569028715170229658694524788617,67236925636913458160296374632520270865402666606474,138848231348030404300746438866675934170071978663819,222464193916022786269405068,222465965307826231103479693,3723985993964926137249604329358,3723985993964836027870440349583,957856486134071714300851074699984453919584855452213136,3486193907448782356449415978897,3169281252668854060673701568402,2535603467923406563660082732947,957856484840437918709051951239879269218027086421352340,2436527156283483226676721901461,3109852877228238113106425733014,3763488853161210035821708500887,2535598632217677814875058528152,80389726814394734124331319281409637688340360912798,3723985993964836065257055870879,20771623961282312071371008231268256,2139414281789306021509197717409,2265066329903107200918478897821775789481890,30506893262560675132521545144655779,28559781940611000341638938524409764,9817835173803248191738478056169381,28558890586300848794992708804337574,17525824365341722594201208133279658,20771604146999492466574563649806251,30831451421832417063107173733523372,3065329343732213905157967948380288297402231739721382551469,26043852017422370636793523790077870,146889511369403379688679748809947766703,148219307371725046228104183661603020720,84415795567524419673265585545186107313,236627572248052661368698637317915697074,5395030902139669239363877948481290581613794403987623174067,166828499292906827820281540474875928500,696956780544818852906865717762538978172853,696978715322154381731119643679941677178806,15879306736797751089067906475286580788673011639,10883967038906039251530185089471015302858563512,83083565269986640710285078519479459771,63809759400411868127763001973139496892,67236212236324241461939183694142210364253071925206,7137076975114742451299175508554662988023521242,686073061634390473283275659424792142077915,295005646213179889881767905,138848231348033062756738031668159888414736535183331,34536322565486464950245,114094039014,111947931623,59179064712635280154601,31878153758901245992938,32468593693245193641964,32765308862096431931374,6869435365625069285310988536707676224463495152,1110748779433007522121316318032773660205042,178935780445816476536725491,9635065360260104811919005063159585985188257783,285339111073832814094213113,261155133040171328833478651,222464193483615634893594621,1743171918268436964593495236607]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 8096706630285874676182456768042093369006973130256954431666447785533064456981365313252394000197183223158971967089660159685737226935906688357481217565805531410390308993923800651643658074526620641470232798415703353811283135599562816664083411065851152052054684228646351793715171285609223275000313403092134290865678330717850662977818172527866539062036713532236313569209516109345142047398554639754216851003102725143823864957929698806805654144210107775714263762056099301190993519332319263459579610464263704007025846675083862459381096580767318329661537920568641151756414743639434513245132990888596752076693632264998016717451717302029623591038716907097311041488049121992260538544561672123515053616564536457043834836097115550760771540545125609291289335826052702103287446805971403394583672721069799706674761195841702174757790242953968203148004375119587440611603212336136651564465182065663017510330999219304506916309139036143484937511356293609935396604462568244741572264193163878663977805888908888470713840720105464862971158243202336861108494386070618530729142790839914801040639507716123238131379166241955681375183873561445840912893888060567858827508637834642695803950136247232492409303100823578298987372162857731918585274092598189889062776895114068402278978019079119538445280003995515240626402612132344546529743392794525628296626109856144206370958600179483801897867881450552412344009121429273061074707242691582900878684086237566031170185004063683101121302360388991314871281006346371186454966065842279046096140126021084405264952591814978882148336011446131302376965161007113163355669896430770911322374346584276275886285396081312009306033188343924915634076028976374438879682956834306239318873205135142957616408949309760076612849311859706304221818856459359671873959561105247177596802844231848388500790083149470826689670699971003500490553217262947542219529482313457757612586835458002702554412015562235257484297304020390755112663925496023133739348423877964896036421952106797733114892383696289733617614500698485707773974101394663983980501647958421440741278323584544600304734374362748773073472865676786188362092864882129499543245501947705166027388620481984191462535008651329015412329942856841092596039127167220631231885848845688774830492879984229688743517808758467496713432159559063058117880257310970839352601893327638544830614472910579479130531877984629313695100296056742068673970545740599680613008564600552487773064717719650122380061819840052456731832787631673969445788892131864211805823444235117567801253029906996686362914042192517481063046466208975310113576263774329852500523237915850625571462677731594379623987859826836945402163560434395735048991529853506344292169446000870465190379753063049602043853074429873003397035526408828378833304003676698739193230903947187297191181304039886654889704729969390022513424983625533345710515232776856509858004466029871947032335881983283412438761206761532648314111287857403851833641387352843057104976363576651906531297830909784197911227449676199993004910679778695736249270357809440126539888417367025700291512942782620913949893751140518565855551489411444598850385746197315174426066627621429877140456254676758027334882813095409541741609435007266147460109636563700420034558233257027091591499159792018397686505381878055949764182714308255060208946316010962470437860004424081284748852432253800261724823608243051016926614828)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1238086335987229891461845377025,3763566225299019050816625336325,661562243279934884727559043415087047115280684704522247,1198462580962231474401328521225,649560388979547432194077308235941176059161660763594763,20771366446786321243175550312144909,3065353291533069235192103559431118086224273634614051004431,9318015921133986359585315129591669371929708405770294583313,10142353727461674522191672728608787,76334069146357599053853432437546459097380883237400176192839700,25714074064432916934615285122557541263723527685246157278339093,9679340178920307909879183181298217650351169559,1203382021391119100291639982768276772773917,34805872744225563285568462200430622,10304424831359697510227923646308383,295005056259649692946292769,1053679842546887887496870159776635170196754702405656616,28558900509164714133658722028544041,1339513579948089040129841248959328083927087,2416681417779997295628741402679,295010369642650810051092539,295005647204031172940554304,5531194659046876182011090555368020711366123588,236615970838519643366243419429390409799,309517479477894426268164168,2139407028233919880201621889097,294999743326995349807456331,31877649287570037301324,8207327649648314559136662459172818246980264015,93541725230384404553556823684970735360615095918675,84416120086069619604328332739973505110,3138931043735151666216069000973023416269466552092941279333,295010370146974807775404134,84416120086069619604310258960319701095,295009041476857592047624298,227296355059295987581739122,26612472519234178544593775494357110,1624356272192570948028753010817,9318123674726569573584283528117820381086365021345539088522,1832367668261582994059498643597,1197938168783646907933009994968733811630222,85080896402647935396644543494500573328,525619979149459,6130631732987143330545345278175324598313165420246395052191,2535569610030743232707168854176,730377045152947741052838619004461538209083682868879522,426769706041897716916347043,85080733895791564791943529023392473252,4129919104789538490809800614053,83749153011688825272824906141684392102,227305209928726561501765800,11419005193427302247268294986336214931246080171,28558900518836120690606541483466929,6815523507743714133939884648489139,10142403245063246333712832389963956,295005056475738919154770102,10304702164988674459927425531797688,227305210361142496621650105,36012007784290412421307,295010368435477202705604881,1001871714298265062971765499739609145467213,19797771156016109693227671639187851,374188633908064148793104107598320257411988521954238884,2297877871588480788506247717286,730410663794313753393846797327318275078567845434253735,261158969836807070031831465,2297877869817215028660267409834,18012919142334065363773543466426795,1208826540965893476169986700489417403687340,8207354878218545178131289810751354742113493482,80391957368080680041390338171469328434121346146814,162180745102257761447096361679521767935]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 159332781086953949193698598659224090508752749155334270037725845625308111995445238176089197922718875549052715783172658056968383541237516828686502957450669122193723521385387940551625359436476111147351879103958450708575621353185617909300678299495272280498196071848787135419368399738935330173810227288385831077991384450112836096240542574649440393396570241107183139168046562469870046112397317148312301676784494720869539901162476899666921660025767544974599076742047003619905812914879434950513190698156567683191941111395902217002891926912391271099138765061928366386378206063378710018529643937689730781234149190303683457184439410235119251108649315035944562704967897184812133777194573610273799492810490130789351105935965330832413151795046657589413731513006950483041098919555557097990393572934962227123520751227333615297547144897327539181311166599858052012145375007213910667620814844650022945509102325735045242485364455328062932927807596288095663309281579512316230583503924346071707213831170736334006253560625458968631632224386412282759335629429420816637792576191671203453897419556533292587099718589631165935971384563022149660456190759330033684307329151240081358276670908622263806495064098405288898451416118023068772282993279105611154805785055950747324202873612389468721189866608942661048938683640536567355315087869502059027244406853913045443949088150153088843894360622467869378465782492754888469494756245603537071701952548529850403028312283054335268016018159334465008219675974717352217864647403842799847509894102881364402929379674633785979716032933146355416544521236052254669033961944413536218413641729652964085895006762205864737573479693603475464559833961489801759616848256713622312717955805930788139636683639959318970034797035895221474700862198943743079031242338106904399446951607479266346044854783961354261172021237804264531399267270343382320953866497892697657040197139016034366669887774459114476245923935376046956765470844154261187709368959540119821753086256026791081164410263274944706180563686272151551149337759520557916293007519344024249226585278896311936802819104852087248795463351988685489696494311150338153076191707135190346249311585829568321203735404895277490765461752377244926943252433460562546025813058095572894411076476026881491556149444193369016282938649005751459312481814160725141178118194001752735584288232346852038165821945625788165784728814449470815301022194296944783048470050002113035153265699832571753294155480171171406425698727774977243157145544163218062525083407202081248449712138617977108791152590362789288136558505662595926332283133517777749997742166741031843772515428026718477391371521102122296889897426937992766090658744012144397421141527753530676320754715474248121130900421851894913724093795340151588372823487367835717174078265347264757847658095073951008521168893831041255932490935492950000433672195699566729058105912579071661334990617868320759449517280599706969081200081867387805866987287193981790908648059171335520478522627014179242088998557526670499549906429904623138081333814766947532710260383533599969868242131562)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2436534405707068896059181261346,3179184777706134166669339157070,295012731402225464567685715,573443013460024094386041809307265302353591070256848610237980971450792427400359112268034242758346430145246,23041728506157483707321760360882911,222464193988045187344392928,25713387416625717684327293659607847175151891028168469184176871,19797771156017879625717491373466351,1328605932011702754475901338685177912812279,2416724952244666249195367850744,25713387416625717550501036420518458723280643944235424100311802,89161457982700992042790220360533944519643057906427,1808404685000984564414430598717998711035814651463469557779001053570676765592052502,884165128976238712783485261555521078007599689204898420997775971125807234578036174590270694261,14814458590221334987713408980793337057387336699806304326882157359340561862858809467903]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 2822391484321509795425224351634177777782556391889713359410086742481228412388120925284496161792242978876960258251749206665609108189221050053810657007843676812261938901210151563595563198438569365374931463155836572581523326759607448713454334432951320302188103167153119862894181252457067716202433134933819229925764381282097071831738902024081328704253154937713501902404204406282405540788534032336122855517807715363640992701323861062758867797751338974131768762342007494643466048297081902648655185034334738692008314005649620540701887681425993870433299004740606804934695333355545914195293653971349958610029706701289888949998405396936612837750615591935720178949824963642534335651008330044105810957707499344067829103901697745706920195449853662792078874388602019638677494170597394219407665463112301154302935806118556311453137617613194819419216161616696758932231585026226729233976056364379853185589680914308939036493833055066399616497884947097815590374346669135045207920950572259576406136989709573916007168526969588848680296227080697818505835926736276827409705444281328356029812323292965695063783543019762816893470605830144813909176716343103833826986787611560435701111261559095293481883187285047683634124906806634624466347998132376795410391997866564141512192516923467878605694379088431191284804118633113289342284230288802328260238867523855319026468286918282435203333797262845267391320726127662599388069773667553664050558674754792468345754307006556406120088293087339206186492579666897405963936645291131886504303442869833103274220977076743212141496805977774043568309308896444888121128386129009849047540948015126052962938333001576064689698021896071881747362521258076720404877171040528696601098021460884928988388209679070135516932672880217080342170109854003027632752480480779058339076575801222143030408375558585325494629597653552540050374817396342978019856052570419688438755128845181730475020164975118020182786092204777013051982670528351215451400798359118985031593835786209782578074573304628958507378737045474060652703994849329909846526612787895169142624992605599616282929858527700270972440111706540820097809309212243655875753094401298490174848055850901452529218659751779066985643602338189966606547032661289887107510691170410715163669435555666297782603394211560649729530387836359216905495370870758609088679674097554984235257623169064129466703690024621397784441370007566797794421632768811992576334947806622768552593845711580392017930543998222038932026471516906409461792235055232800381879422898028263712618819113294986045619613321094669100734251187271580170134115309903760869182903793286591081613724738461208940904203994681706892454233224955059475220288709975143721129629883385019566494796153661409072320159430902651966324611774604013461571101005606822824612301644680063263615186946631789601893593708702273029834070460)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2270526135761755632660531070170253995205734,253896265442083553451730041,295010368489570968790262916,122298793130411750754167777607490397615,2198847497065253061516075754928,27156273680172707112370,25475914766627096899830317935682995,22728766788543378646453,1001847120740488784866825862606004603250106,19797771156013747356886596829603265,252682026311672743553066434,8144330675453900856076367239477997968807467540699550451312053043439631943559076807119001635448285,546556779670153610351278772792125880873482782520947581441975920935254672722289754458500227906976304883199]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 595654126291503604554248498357211819106361625360808126868254594393887292133467181686180494452501876925834327534304004568125664942179794645968277389143790202638141980195801221775850311780430848594228259475029517643149023623864895905353129242347972012176022745070918295191460172674056210033918492517629097998629222669637683262118880603170813083730183577911238350965912018077308346493397494149952719758269526048450756543983922734004202472700799189214386873059459199020953854882488799543509497110640308967096738590163688476079820493797597856291311989067250082000000545012576066968789808575687285886651952061903570499119193909122267553071916854162942781341146093764507375144261973199930127463695776893058870346247056436056814760967067142485186508806134084525828244032411100596570355459772536175652940883570383077187716177051474551298204874494108548071121557534956543564914991256160944778647817983363709679557727615750302217475456101793738137235622651074483629381750669395374156957890582607084022254456073994538039270445010021121861397674041234186487741102524344612868085557725104772442183536457478283020569365238522561896795370134807612219214937782250435391014650887682634478365061031229872646636295169861116022615613285080403695791805393121413932635839572860504714500275491330826407329731688940422871959096920601488765597006242502650903917737278876406459250108455264178989222670776843171458906407334342768289944305820897161809301792178666257976391145781692644809127256257375494561020279211184933751166281443134991131819841033692952209638096417616639945502944037012396686988919014481787781779726565813181797832093035119876268884523636741061039650421804879734094586014236798987083298652903321883215987050007311822549174354177309065763710847090294291153621775862664830254812557916450475257008466632913970458204524014884394844392630408045243550065581028234660455454863581093480114785090384566874915226656776566844226023616150107066476132560605947008748991463169224504221985256966058590096561697169130823262953045950893856161371979126020641768266373053783132498619868538208278736772700737399850459706989492976553558886101126013660020781728855832375009348667251787878370638047021640543010757047315958098219569232621521620321332138051663070709697832110227484985691112384287477181981848059456995169263834825297083564990072744939819326872155765939237487793381415945829473056346497836152263356370524923002383385341785148683897752777653375217014282976810560270450236374585514696240817586696533476675648500544818031153835917318637624954417739707905784855503074345151674581003668236885666470635777143810838720385710722647168299527219813214978870377693417552105176727693872802526576333351889980699546424021734423510132368017657577168089323437583420976746850547277904020991887033209947445)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2416724938961929592845931701882,178940502578043981342205627,2416712839667407464418580915903,2198811232538048215144958813888,2476175091301586314510512711462,2416571399479159653080617903990,383168099387924157441629832513633432740009637887272891,921128949623431952332130281406,2139353837859670687442161919935,18823541949264540235793133170354116,294996200885657632695412714,383168099923201931902942873080060225214478305236019182,17039175239502735727575826860632047,1096898475150152841139006170381180847330829985225562316669550166109156351907391481,411423951524485934304018699871172103680665505286181619536069683199]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 718337352920253152451984812993687633843169210362551425321259310604495794766272720557283477328570294340674147166104297109483891042217179337137893686398554417267976955577766955905645927679455598723334004080463727249474701387915698135805799780263763918696583541983138912829127868577813296962584582481202466335221843296833122618928530650675751813564774349094564757498234664112217438316896469829788536692086596572312643118845486613458517278435305322378643998763443883120653771288836399239665853813717571293226965918054551858697428005255401822677288473372616458017220047488048045276038024354293249911686488243051287356325584273594370900335139476419984075527098980241496346885338495249104377838205464636361692227605625933798655429728664077360497844243116085708091650535940109520291322613852530541087710153753126540348293773277723693679704212863749952509513869307038710746607027081865969048121383956851793579461440867592530715530960092736932963727069081647776209796891254041918469874825192994228245187350419575034772998973322513614077907673539450354507471513667611803315215253512775962003777568684197820268319558173152110581897419874116843261143085957094087971901702603165345841413231788985675520311807587519182035038803548638910151892247369504484585535937910122663138941827003029749107532575837830121000178141027766309532854675118655877688585198336476134246194867233013130296166279868988491950735110129629684322786731407627905789853735887082039926548215993145343218973311019050840915530673839178432000497564310114112003633156930048398901127842978090024935961155808261140119095079987604636251718231696885074414680241165624193956825636140961481096213632996593818631451201071381973989337410416740835878185346390566836226945438630753903020019892507409802594616458597559430939036430829561926175236420394093905325934259480863769331052376244277346887916596397102186799541693411418398945186591465622810026762650530831773749853119494046366186886121995771093198802961035194576419471305405808547602327213121808293504599115198452945390985046912045322316816006305335528393400835814597834067940595145102281319866002804554594270425767795608445692608503130996212210822892764676060687921101183148486405061968161608161641193444691391804280130799939175459617009055870384586156668876114871270314515332022998805782880255231166848871132884634247845233164074228757208284258633324807373324997847121567432769283644944703005243228713833303016074128661083401355841091669834710234285802965171024377655901490559419407453116329902583399726565257770023742275585770748945625612170689300394250973148697044980213795101337701433080120741896643493626258226400970756551268201650664029600015834094017478782036914307852260747169727320332965894797912087556555665468764588046140346261153672321494716170813988098177966877323335834075074)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2416571399183795575119151294510,25714123113269690702819820119105849685826246357664116697655541,9817518199490447017528061698697681,1328546111965243758337346070301479960504796,9634793104456341819385427585552377447675259360,127329563001756639717508541159413566751810874232243701565555615942412223280052335372593663]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 583361325967772595472627511985177254627483169482010939945120954741192654013057711381145379703067103341517591842287671117436906168560285962123662945552745944168959403427877339333677916045128808804070525961613837907861222817300579590575805130804811093053295736467273790272733541745938485953318322843662411518197188486132791157803100332284874036472778202704936202400802317090108459999032979249332636947274857326140631637624846909565352267118012350312163354107775948680674903134250578838470532694286989424104373403200758498604082910436198345423682771200922736618904690060061327776469038570284050568971170139398750775329762747852884396462477790340344242935228872102873916527317271052351160303085939095292721231786512093113663724041669500950651713726698371326156730812323959301436782607822772485108062613956758226490743102566721271016624516057198577570754941109586040681440857698407214752039075401112921395587767499985048571649814375091421473559056566268228593920928328205374311169497387679067128343310570137029864727418192333877170977486370036257114981292603337821963058711041989123865704373901271925021512763058325346492427961952095775382044557312462004378436896377806273755474306379079369708164743770236343931879484321561189454167939222842876128968995642367324538325084672624153543082966762025739527596769207132931112827554931266478838460030644751363076532921719838484369816481652963122475689646892507220987611598326816337762403085399918095680255568810054409427419278639997730810067243092380245436679706535138468341031715234795565439260258485445870591010824196833309391300985009141448749041007214306140031695142439855020646725116987198991587890319322924289435194628951878919810038377398053358680105237497743016955863686857757167324626454218184374568425478533057557693641424343968719107358294112217765032468033738495001895525537174614254240806065219902118048543895626724321711533370455789389188107864148742515346305565671691413819957694613611970699146571524725539094762762216891170432722438560638008894748555077435966569287414973254129853215382850177436710914638332564022414864139614022923080198476195192606185932967247062606186086657981151563074650019764635104011410794114588230767585068895866043239175825118720396571262402760903643302137031022323844218153189244369556670115711169346155195099661184533090928872539696085756169309102014442440088942002552052400340892302830128633131537616286324525296806969696577010595368501521516940649360795858405530283953725185609252230993913693666878627058304144724642993942861489351798125368083404826604095855056456732158764529729991990267226612547490685237816357337824859804871952972311081139349253180677976644309850737538003495482026652789190310534694510676771460909970640649147570949489215276947136982162021883464288536364792)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [5983416371689034675368805604384089369486390686311952608110,2545499725826064662607147330416,63810002908169355719222610128980339703,63809759142914293704010367560317070332,3451278016531107578616330888183353391488558421372154422029376924347391]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 47390387867008881557296112215520108053440729055980428773429049412922252621745869501334288961895257635873167966529469830015238471722000467188225665685056737994692704113104884842235110467841070549660009388895861134851272713391016869409339485097974396237056488124638604996103344685549790920427742564232664294315962225875792694020622943382371386335099480633032572118480998800197533380834692245691823315793513824074143295844187413164788098847143936626781795169961947888642605099432361255974374639251733843593326109432720230345999380854649677731809291404705697440089290298308766010636455879803467811159799811483775562618375670712957294201953364928853003692997020137463835154847134440331637268828969750333179755830242490104211502055331468203353095749899032948456714954868628052911216717771151064982906487508671365590427291130506436608155075547898787146922432028666047256132848951898690299767187178909241857895423381518307796579553346400901442771827478991766213084100952520199345053830707907861610274270816506846113155784125542225328287360988807374730750697463374654253519220329297182047802102214861620664318069631750096974675235656996980825433282026908038535088059770300329064336399090973427824368944379921300114516208511831506043388002917056076816989388648033164761016627004694670955808122428882600009537769320238483163083214511836067037710660122040104669313900527245543746389423082278715913113726564634698641771354628061449033433436899503353204290151539798916640847850258352066310535135989225364431888437258040140349462777835204888896259541497462306196208126430189518841770783797173841836371374811952005189716009053639481425570044695134415218469311545322268812938089410385508858834963763605204460089022819607034321929162390024986141969089451989611678560021252699940658378003153686265155580140565074194069582575725672422142265896362025242980902442161112762211428572562711396752761507030942573336930693779432732379407030085536176248874470353136774315188690747917517979398329941951340821080952836025061776485064405404219600381119391310890432193650801898183196321832964115294489637125553122125790107853770979452658217566042898916946037332073926395523754825480896301407701720039224289060592859849107593585352296629339062446573108301048838397334209477001940986189297404663488361710297312737210168814773691780871574589929797578932986668373630479148836359900600221999094744717112884108307472294976925262979376229020265777586703317288029666803012577855518707965521063141081742774079240538642287367104923816084036324011944770574877708302837454207369403375886210736540106280418752629279119215758040281276527987888947973160406395924108027258766599891367896041685429202984946656691479667921602629010749295625698465951857827564237931989843463160007540990167226961490177766911595070387556394458022200479079517396)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [7789277239125279975133336570096660,6815493797182771284813287069510731,6302352061181424540692286691647467768066354578147204328741,57828233161882172275943235789055520172,170161468306592777276221595897541127604,63809921778530941112522899941465714115,3138931032041577444616243899036070679253396721919288602067,6301998835233418794578695681927771431294850014756395478523,19797454124881875652906344182377982,506395994746931870139834351453491121286655]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 184522436844792342799647492656830086176199230215154811064536909301142183970015915984322894956276036579168859954408371426280679095439297654128537103570675753843800600948735643503784206481942420283748297686364788477806724360727347824788915576268443855757452299927634994879498417738553545539337626294245714156014376495478994027256977127517947029149959914042056784141029295714400136949687127294932279774753963503286693370817255837606015145945030765210541213036560100988182314094326186385085452152521664449196228811399610498648529915208331537784970262082971115400836858675233153354747622227235120313630956388292748950380589465050013183425646937811423590295289163920617016332657318776275184279688312782007894134208366451183382169310930156800144907821612831632707157534576486826180726123221043794586623886849152652000568975311923903744046634380495302290038470402996207210948581709557786384752351126111984093342528037046978825937998380595181723384407260586831985133649591796310169990648122866329572046456951261635436126974975211391171853178398543344142636562073836895393373419266575075253418878137934189464211211574642780118634909649244140106395531682147585590745939545276867434482765339034336086720555315487434916048612305214733145714284749607472154219100248515747640510729894397884876086782445788946538948468501199676140090162973939725378138369248731471457170026964470444141778652374689563110568633049100718278421451663796864112836001397165742199246763732193076460865238922405742793271800845374084690890420117880971406973307565599012978453715625640409599894243837187803404354438770100949222774355805206611423377093003805966516747661482685470301223200638591219551140503308605232583511497217476683635606287291884867019833024441811574384994528703836713710163922202094325440224934189638415512069184069784072360913950110065946438205906156893011586231459386325659880582392874407046341283960500764887537908712361964737741874632779487674777623412793752305347262292346252693282952060499012638508961671667558945102155057790321647054506135276111183888246803105081758673366548692282612856553189165020581088463495281359407661925003880676197691623772999315801334362853076533066625048544318114639512614298390278038494278984340089748453250299854807983318093621882653770637928243735033846153832857031476474905670308519534601276939046753131801767101712295585143661994283677156945658609776469865453738991030044795945867278959502813805157836740739080384440527366815584097860562520995736602524272959671142552432536584614698881877060415568703374750596253884118566649286790323903720663679326973039792579953220533221835531428657365090518474168962524506718736871883617043341709618539809103513996982699891561401784319099223588261372770111699871392072966632543969372700815496115676273296394336945045968)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [1328519524078507751075353940731483503390341,5419493930880002176109060134551951687838390020194028416659,10883770948522447683465105292279559780888145710,2020512801981003878644224782127,730376312617802657072532563465111009102849022256934771,1525301725203140587904637497207,363687443815223719898592369270155599235822042015385471794882473866,14929319348884749020521912286867347,302803775733798470041712909736068658019918646774100767630183034791,730408831029233269662462595452638946400036366756016060,3289470610067069751069716676013905780796170274816382200066623762788318,8144334739580724426198467013525644730811041605208524853823952161308215547493138592548902255390719]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 661445734326260597856186614533534762789749855839258011235484189458368752933049578930523143012413762463826769608577873243489187142878820265892575705163470769781746651652885429869232181776502566636927614679004144456128551036943133564910258662148770298760017662330658192281271258573778836164695187175666075337600911472050509825932970523515004476305550767856129821200636374973563214795248820658621665272197941832575463647517642700524012212750579795042475201400457235077925637827528794723605457623288641756704844958977074809081973745184177234641688294965638463976151828572739218687031863138449141903227486838487791689624907723202101999315905199762180065043924675249795338900371129201192140785178125719071118812929525569598867355442883202855110057483576421204541296042875520168606315250639264660067279356453660905166249165996203315035990377035832081727048793974170067092206276980987704684357034342624372379701921723314089962276397641871662456585469295049946149021960616063176548352722672748496812405123139320848316505819212130049746360750155250858566337083817734803639063741892949126136173922927695220361106889441199264304600348059106118124981457593742271703894164308271745163565414051742932149386981392742773460594895819427427872880288529822029682238143910127722336107691082892867143009593152611898225341631875406555963772649255376872516777192355833711377687823621006939851328430570422729947849626461612103813567865792559552986546080600194567117133236886661523000581526658993770220338703646954105158198614650831443288799304007732991295403078205574342529007564145131296052734381009488067857548029427930662624163750580330876352280737633590384744057873343200855032585555208483450826987972829386829248747819625430819443297478139924594988762162626389971086332011505182893099177175891087658355255866874947287441273024186950613642440151876796343327372547782286364906003514054752737184243483861058485515179180012037899295739757563306156795639244997296606685638087293644363756298767727315080362425103710659395298672118671886632170761680919773282388499723083804866973698431075473345047772872844299620701958543359510001090666614251055415869954665537682505826545897118984648629889745903496200633514683104050755262159045691184144890420998695869706516247716998034826341293451522644543302080429813128511607295335550299712142075020309365730661929967837254169339973459861085271189790044944146008585427076381610745496512790077556561552229200268254254644686943655461706589953898656571854528720601352132224461161010111975867937174128694734241482932262006831639737557885361472687530198667284750031585856698602589631092854712754866590246543340758977500780214705275089618832982714049920020972401415270619113269147754585463212956187801472679995773145691737556670869241344741561002884964680826803224)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [1328518193876956305184200856574955161317407,210650096543848436285966672076965618117929185073369842368576155691,2139312730249300666421401022509,89161234256493548023595670563331966662932443623491,89157264723848209572676477205479435254584379109630,1725622548199047166503537741847475687360787166988828693183278530883963,5983236771404748398576679562466544938391228183846330757581,1808399253934232931394832812399850945197379739092452844088751771300845187653366266,421298586002661749163369080305352114733903423181947931107347198463]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 654680617620289542809565503821971880823167681068049118624672273468403100454753773527538141587442417499077410836093794818637913249594051924135507620836747340653869742493308217052329197273518400032637231470872394410316046045292929374347946594563405225186163455108519155210288023137548852613815802870942645743927073412284706230265685713964616219000811502837029918500328462082540876146792031642292660411882142436302761953304006364689138963312469196590655081673713825767504169058926628663765869592546779448371479167697898077402252871362286638002244269729635164842275709071083711196017621745263244705524334231477306349272228122236767516985625868009899655108042434610297240285759320812308153456604631110251392451106331924117710692794271576785040368504296760117996708970941069299944323997238470220624881429394845334547563463628971543434292159030655962267751838540864332949503584253452531209314665507040425661728603125093184648687228506217349667683990229964204003018348721796641811697743014411948338519632190572696522048337164462318435314637035342619134140006695277130556600311695696291436735553850116941163998974782930740703389186583305921674634534567541609916384919134294320299434797984775672204869150157342230084764668277779589582620751202186980453947427146173685358489553281754760081520364270865214378691613276784251866673606704043791798691713154107882150428920012181590046591875560537880839422929382342402261839439158724902639096905336486190595452145554206053081253880196040415320543759001918087164093539919350070582402637987429404268349046919158986568371015807218938270969901454845464729691152384967849896533244744952632818206188732132650586889157347860041240274370543063821744134249990879950480911678611083525545882160042630941950314959687282526261465355289049897615300591452469519140739012637665431069618459652206491084081733350456481641260177787864359235849203457573923956550807929889540676846094941266517945927547961712989687361400248819591576458974598377791187914593305227962858135307198976861927580791817635235284128818576926023631792871141088762184521179016972029504931761255030634691993858187681533467580148314814225135173141679208725186259399850266516313111901422411279082895904897741601642479799733750752005374483551633373983768514247331295429560873664160590557097512213554171565012348176778329562031578595690492891924351266672649304003226519661267197650020899283948717241556248104227554210804222190394308169998607220126495542118705187169685061593124526409948099605298404928714594473652388502746894376005900465859097096776447935760623041405027341512766040671394317146934002585182986735428277409172456897987354831539131610098450635225148459341352009205447364037551794171502848683219828972076795487438673401690274792069258057916397094985707948497526038567785123016)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [6815345238331804609614268351050392,3065329343732213883367267420276416886640081868602466300572,279811905220483191107787495941193790113,461828406732355221535453858,3138931044099010554081273934825529003520313529119323386585,213351479155282403686107757792408138621,696982703249649478249851419846925911847859,6815345238331509389651494960296897,25714123113269690702819820118618972814089506155406539266126786,2831037960439423830205427947040682715450045523554279045245464928777168,383169562495432942629984578489134219093274294606820313,357100202890139552166244159340151506473301413514559601371097789419,4288379048182891887777912222700,1808325071424277500272565945225964163929076791218350063467484571449655727996728319]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 107650451739330968888945168612676522184411200034708239790972426372613532829804385876790652824966368837918553987831223533553044769961716891828068919679679075953492147836630618435334004477898867293711390594685472378798308553615447435424753374638586664341181873801246199320993557191113541484455202597740115783875865696927209322546368828482625131707355891766696298834606826679618826641542550253474743839670724527801720876563276978728097334323834171534477455486169533108550140757822023406686724787506403587302426082487852865332793336823794912156138638355060305022647788063627618411154621436247362124575760085269235949832264647448708704549698336568991434191497235342997947761065745689267266034867216017071880074335221873265119205793934482774776685744556754190194855673801346284588504359576131607587886023880039191172840034476781779591621213918695167719691191400520887881692141064309196517402039431120260484053846127416204569939297811255729462317711277930415182951373542668013889299169235241152802352940352667952433696444676333778700605031789643082514793010686224309163644499400377088484189685232148696160795951874461954853704621127128973954429993754889248030326484650802181275413352177409505835710401554658867567804538051367195531938433941726735661672372201633805343902207193779463740937638304412876887823751110909569577126342766019105677152692378591895813165774173444836905803828101213165499517067435095066560796382915132407884224997510376438264681311422995835392721735525270562227093689812991485385773619782721207290566334473936441712655783578383314671875762311432987242976017402460309328583260433329145064874206798243190253751228730330210491439989516432662558100367486235088215392575003574438600629111354056626039580158226341073289018879691522138401779173603140124345180889664669396758737172214802721802436246650978263981459108310054524313861482914254662327052768508596773300671041041583987037715478555919846391185056209467258924149004091928964667510520204907804128998685120302383324532660435886488055747309368037832247441146768789872979285422889533177626600587782007075913410608811127658550034665481172663515411491150863966158672097464106618091965897936007665778930913879436541656586731589886359688728515930666891590318168249143921364960391765468187496630513035386293557622755587360955298272445619722411805443545836171623921412912889932604856080466798434107907448531854860671693910117243516761674046535894819312299879958174796559418175378714537292258454571822409147858810653688456341891940675583949488829820406342752139326959882291908113676374068494862608421894054403518439637318138624512030572100740876596536545578667011955704895556812920223406237467831536984289716090124662056971588532685684393107910325218732738002939372143358993151721451839512004079567632994597438385511086163261129206244816706501861413802265989)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [10385425668392693771384186225227168,83086486125118317896805759141705610741,6244911081480466551375322025018735321973716473,24297072604303169542804559593732086098474206828001607140511208618351719935]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 213129822405961947968554593754169515548059475691424919258637896134877140547430223032772074104231692088701720896243290456337579522865754391075881430096863884400250815866924017847299232995518457311486734438816973416851061318683521476129354143650929343704240330363422762696284559331011877067340299965954015955899701542376919038072482323295405175502482613789263584986867682735354048528646038583556849398440567681607493110536606633111107256701952216299542166762670520699497625687824358927073054491302437900928433251201810918942880588740958356163866768718033948341362249602372345219450710655521911340512225179398281746348715593557688452153666707397737763898276712320111588419319107947509196561192851532883690781899766133544417961512339591601274417661929852769123587014176976523574935379754837096298665791808448551621085897732700040921065182258556104243191840644059660759240705846322130850072754447394329038085061103213980608496994913001256419249801577120376276319458989352707448327361594417160410105967638651866588844787109742036735456945579121087591074992591204261135251184811467067888968290337792013519009206770061984159373374052152785120406778293423078959480995619955922246935457587713947691512581555541954913562361276485064943351708242619316007896360519406017708602017004889911792489149410916408868704206014807390821814293785436534109285263869069854435011916534363928873018363923266499481835834562536598089026925185801099556195893565255713148600702618532062466228724949844045503334302034644713586800335882729259312294717277962416068934431475086823656506022448529222879583481855400932602287761812029914256051450625977396781135050860799639897369645898328141646038479275761538606539516419824919260791581791368027833276168888143397456203061855181672735299468275031051261337650873841234539407182268909207445827162151763486642443454428339931423895843314361117277756287351184015174206748222731444269603619929562339220470977366004819461499310606583518876462556350737044828300897551616630606414968372011528529815958790523683009093261167841447155285628382705705754555416630850310778932146287911336170505574974514232177144283391085241634916745855317525094068479122505977853723346287081957109568636379064137509781148876086332627937636446057707510240442495465571830035239345061307386266009763319498897447821453595028100514552016928388547218670924773467512365214909174685624207952665562855503410970234074948008299773494800733513269140062939164380596322971944785409246764859322263693638708235547099485078292549566481559369911425716486316411728036428830204743163485485217448618313589318029373449778147881485412791174290244464308991082287879349438934494636668023376462499013136674655925352553829698660119511911379426232210820014735692298043676450612406676017750767596276044089931887331255519831128435051105)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [101556557988084498999473990]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 327 s51 30208 (Replay.Compact.unpack 327 30208 22033929058233418014434216434052490914664145339522651150905224446633627514279335740065255530338556835042464869753665629930164984963923247932079293320040195479998565916747183857462272265948982253406581002428860165169684465247561072141197917265436464050659867311189280845065739717892259945994225517869484121993921365881970697596349223806078979126717588899458094041701963456935687542947078064793378910454476138061197356972255394741035660039263078002374603186990933854718583361887026639556804379833389338222302937150497467759410485819751539639459767187774183488336655806137606451027626966134350557511604620094967031769504648745608133563947324579574297868002896977610879922806728684051563429612193441076707331841889347078687525181528475280430717213154486956740402826853982417591699483237202233951891923917995291563126543365203396212021736374529519725283321414885649380318660871227296409618696012683713184444132513735172015038758412835226354216155648982061590418515311041858123571737954494349357331566833496856827090750520608949425346656203339226497451950936659766539976771970297427147928783901153914856602873213045064585976025862978364772474404561868245482642662976340824961904791861520805525431701045256441636089982787915088302072349312160461953241472461092728496890683202228059447728580612375324164664274547784523534066350631716088398583856985820137348728625959414320319824671408189160638529813318427565086430010409491566036674631066748162431959448188216528562984209554784336112659246337998784214766293595509234142343849716196699427958163018926276085073140826042709255271187768954457691175763751005379130091964376482831414855162623413232199307265753143997073862092636998079441534449173959635465296181113530358978788824435795453235937096294417276374291652696544710495626859693417319915880614742345338119181289)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19342813113906634565091360 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30534
  rw [show get s52 30534 = 19342813113906634565091360 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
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
  have bit3 : assign z 2 = true := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 10 = true := by
    have eq : assign z 10 = true ↔ Seen z 9 0 := cell (x:=9) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 42 = false := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (19342813113906634565091360 : Nat).testBit i → i=5 ∨ i=18 ∨ i=21 ∨ i=41 ∨ i=46 ∨ i=84 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19342813113906634565091360 : Nat) < 2^k := lt_of_lt_of_le (show (19342813113906634565091360 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19342813113906634565091360 : Nat).testBit i.val → i.val=5 ∨ i.val=18 ∨ i.val=21 ∨ i.val=41 ∨ i.val=46 ∨ i.val=84 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
