import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
def a0 : List Nat := [39464374272,234555518615963271040208897,310099059052546,327691245096963,362875617185796,433244361363461,362876690927622,433245435105287,362878838411272,433247582588937,433251877556234,50583172648971,59379265671180,332092513292301,340888606314510,393665164447759,340889143185424,393665701318673,464034445496338,46981746707,62014132244,49129426965,62014328854,62014590999,278079800105610851337310232,107763145674777,389272487235610,406864673280027,371679226531868,512417789546525,406866820894750,389272486318111,512419937161248,406864672362529,512422084644898,512417788629027,389274098044964,420060960624677,389274097127462,525614076891175,420060423622696,384874976874537,525613539889194,420060422705195,525617834987564,406868431835181,420063108370478,406868430917679,543208410681392,420062571368497,402469310664754,420062570450995,543207872761908,3268289863133344099724308058165,55572860982,63089053752,58794151993,63089119290,63089512507,282920816622902522117689404,204530908565565,459650896138302,486040249208895,521224621297728,486039175204929,521223547293762,450852653797443,521227842523204,486039173369925,521223545458758,244112790097991,459651433074760,490438295785545,525622667874378,459651431239755,490437758652492,525622130741325,455251237245006,525626425970767,490437756817488,525622128906321,490441517404242,552014168559699,486042931925076,490440978436181,244119232548950,512434434576471,525629111111768,543221297156185,512434433658970,525628573192283,244120307208284,525630184984669,521231601340510,521231599505503,525629647851616,525629646016609,516831405510754,31947657315,33021399140,31409672293,31408623718,33021464679,31947067496,31946543209,31945494634,33020809323,33020285036,33019236461,26577834094,26576785519,22281818224,3664450022650534889795930886257,66311590002,67385331827,65774129268,65773604981,65772556406,67385397367,66311000184,66310475897,66309427322,67384742011,67384217724,67383169149,60941766782,60940718207,56645750912,302267762492004626020765825,274910391472258,266113224183939,266113222611076,274909317206149,274909315633286,257312834621575,556419732115592,547622564827273,547622564302986,547622563254411,556418657849484,556418657325197,556418656276622,538822176313487,538822175264912,538817880297617,279308438048914,266113760596115,279307900129428,560817778692245,547623101763734,547623101239447,547623100190872,560817241297049,560817240772762,560817239724187,543220759761052,279309511921821,274910927491230,274910926442655,279308972953760,270508584964257,560818852565154,556420268658851,556420268134564,556420267085989,560818315169958,560818314645671,560818313597096,3723878398533908750322635641002,295011697808224143180173491,398064284766393,398065358508223,19797929666750622442888318721102019,25962752079892577304330685226324165,305892473645230301950415048,468440545136846,30506893365331175986269552153202898,2416735833167861125340178550996,25962752079897299832967334202347733,454574999821002989960433879,468433028944093,3723878398533656513549465063647,130083280804198016664320581103066182614669075943663,3763492480381300689685440237808,36011917996005155180788,28883389355891336869634975299932405,345287726633211,336490557739260,111413072125,102286266622,3773396000105323967916475683071,36750057930947762262275,113023029508,102285611269,112484978950,86176993543,696956778759917285346620280948422588240137,99063206155,468434102685969,111950074130,102285480211,295011403236843491831714068,696981374102783361978077160749058582122786,101212262746,236619865813851644096680911161841193313,32470161148251430588771,308312981921943310526550372,77831787021778379437853535858406377480562748690868,637611153198628663428716634051454413728860497712353791]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 31735790360033083221641195953579165118946736653776363955131263145851501569769443695895934729041229911656335383078012302496110998060566099434521786799462344884331712674713051172088241773348932997418984773514332138868589949057349002384332821741779595860606963495956486051552852252503993698217910249637483014243494800246745859382841797065510178777477740086458499842996057899038535924987221489529493568178234259742075593421560734135629798441297231731228532873546484957092391525849176235296787258675830109360530934614840815832009973279361340058122204747851501705481362981844922725188002428896419748936902553769915890461590125957350685311576383436177603685892066705432141162058337395492879811982274562602542460992002086515818306730902099957436971143769722017559942155960097104446522118175526100976350551511449469113594700991927245496971199076789906588077361530809039725797580498972636555938048050888043847048078725978344427438561633847835303287561568550412149189819599203956566847533648126109076268978572961844415659963416017077214171082597490631838826825630598108121680086082721549951406732895843932143425861392151110136500259947824164412839017333078652397065709744919200790509879974349606554290996003124326946675930374246398304727732918569133159484772417338541802998115894511101461425068335565696122723953581850666966522137709406243467133499853521108187435050908596955286638464609940681460229473591487669844600522203568314760036318017736697656552591025738484124805000723409556033051804995046040910612564611795953674876549988765744961557466869746235141129090232613984292552190970830786020603741442771981846941253533627197788993621098876755270688160322720694115995861203242809376197476114625335208352422638539971895615443952156140579165144885383016768354634226311426234225197445890823558603406002113455984491554512383599273761795598623324903124758714163699803526342113106075165521066861936780764819689364707154544473785859764987402556114578212622685214090940797219794538963741213976206473806303840550445358602014884684374007282157449964590270155765880437569646631597645821231336346712186083315384227321127353875129125629470770389760566793222094596571578392325244936980627588356944512685189743943124597934449143014701050237188229341862705670088913700304526935130463066179400172323099226092135370530668115258462138233983056946851966034902217449724450316176992278544242724736289435595802775079215840782280131526570591722575502471374333807211721592873239959244614086826570069652017954162635669139685465162524198244414571594647273718177537349792676055552039069792089199078688709169503901196515400185082886135815262467673465297060502723399193132089794158944400802737262872960895961341560153959902410654132389207168406247973331275055540778988948528973628045763654939236887146054028680354129702562090011766416589287133757179497684442956992230349689100221472889468804811933079500974661408816543086878268560357230793532107071610146832133849061582694310492140652021509122999042281676119212652833635361046453337534664166377916650821168059138448941071774041115426185098115076963358966060107688008503825177957944190740228822454188254259458910351760739075387774136696499293311309855451318139312138239653889286227237731701280090083450427969071339642067213273031199291793253177622602816030707842279341797081145760583212527947057561691915177670875691615463444019860255320435635006293363132040890138985781769196310601523356078396693926991490693968750944515648459718030109190193243125144397887263154370356543714258008128888633666983273483462204524509758048018940687298208276842854582451068390616941369233410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [9501146572807858210608820046422838323196826113,17282603826867026243898903331508751,295005647095979992025797136,696981373615926283982748220930853237166610,9501211932942415326742920169915236479701914200,1938453072505124126963317885607733932200538,277153449228916991009379161167478526557,250568889313218673551303019961871635038,9501211932944443765789407658273441170115039940,297431763849446150641554117,61874471430925549456012246001924873723971799647032966716199628,236971304111765484544889549,3723878398533872666546276143822,3723878398533872686337485443791,30506576413988409151515739703448274,19797820673622551787526058064614099,2416739461273719718727813075668,101210690273,42789654520779629974860058273059387779450952595883250672243476,33207976841616005436183,16771336546733791791863159814881778714424382240,1239237936830496404687966318850476083281439999691232046,137390788881926944998404127661442994149247440425780,646599390007927746828810745013173209815909835342517081,112486028122,101211738971,3733781915305948501027127825244,11151728447728343269381988608708802159084147561,28558900489821163078034899139007338,3486193907448872443835126158188,3477198968457204589,20284875877634163164006128634532723,3763492480381300689685441287028,2069153403848387370242970064074012760347509,110875087734,3496085338062165424393195033464,85080165988320244103218655056420967291,2047282957916512282808120486437171660100493,27747505070471363116819264557585295,27747901236672704834013159349851024,3763492480381300689674971222929,1548324410458263834660364421605965882166187424814213982146031688588670218329868401901249926053,409051884000166,3763562598521722343127789736871,30831174205481346995383677681537961,138852468925220766119874323716672135773411310474162,43392550541491856582025534767771480944249991125391955853972426,9318321268292367900205187328330695222862094614753277809626,376362059747690386539581869050684459644433324426445761418108661394022366516223]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2006353887403820713751678135130467441005357769201057995414566221552096002861063635468401052372054971545999337999930507204212272995999657987782181360789681765480885829622416967398528574174271524933705105097120614955092074697186270315226340074171920724437031112064016795496110957509468392447916290247774772756097735800482883077714209200216624597572709952273963695929693266030257003874512645131583317703028085880524411109271249165391727390577192082948288133760193398660730448730583150505499468479831077147025116211361519048686226860970677237846466906224961635377461389423813292056789929557056670182470636338942807319046796332822282664507982879942859253229702589486594986389197845433139190287234246132632378680086763681709410700265411816716676104932960057021876675179405391410218013547608811427842685075931766967216177934697485656949169325269769581241768324726438111481051598195588660042124425108884442774561088310167952953147293981551710814128045281158758940276067805932161608457573575314488101831853691631926672108591320002696202288026886965616938271430156960021472173775023242952699765970994892278744536276772967053672475894999612340212634068478168997987086016021962425866938351177769434756044899958513632562538695231458150635576064966825366227345321342373725548010573230760215443298437968501471972513779443533931091194491101534395293391057394786636149477454288521233804252936384957441378938178543483358152272036522813916732348602724077883333863830910845906055252050395015708365022924137735666759039972160119300272820818257727174478572356520293542659899605385809035784650285697866409451248106564608852408273533107355397027040501982779377779345189172327611089111798519501709850966274334406169928936697690444220921367659989317689316583962234822864069429432957398553331159819657072550270721920381656556579677066372906738326604726385750824505436283017312444226661896149778114995880886090244625477898531719373274378675993773817797000025638496613902044953831337675159655860576776306267255470210908307189540278976676284223384922584227835881042069382699410580150550181464892509089143336387725960068882793308232254828379623524596481983616267164492023133940525718603199381951872670522547841480877652138089970086634943044536332613861036083094804050075212240472795494439188371567625418849955669917671247880775087456083527834611601589573896851121178267777786535406500209523262965022419084202755034498571610606638049357018052146614567880767273566005024693653527061298665295121784872883388795749739565367431020362542895197203109278844753097072920925754806253154857140818832797137932374966492075825508234953041803719894584240676669262070745392563685997009024513495752372219960061469723310336085866284140155593889865059626118298751582698266316396925262675468237988843087918721712931638483419176554594810391318065017313990394544329031916076354742200567548)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [141579090549694680908481199739222267149,32470107067667943396623,3723878398533872701730917684496,30506011840789485334709264214955281,30506972598331164416485742591907094,3909597323735078167,249912470448704741061580556596462392606,3050483746679072898637832459551,22068816671940529796077379719566632,17850630138011716246702509595727153,3909592900726428979,111412286772,3773395996563080669823899800885,696981372966780231897218115868670189933880,696982703574168056091517481936670884894012,159525534553754731898718516881628861759,1911606726309908463647973578050,128623295813567179870875692030694344934688121722182,193451303023440110634833223,80392091237885423575188178439956949574918087480768,27389405488116860501916030979382885148363975704264986591411871033750885853,15118200746745767472163818070551320847625404630773656324662147396259981758135661139455]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 27730076665025806083916354389379050147943487085911965110571704141526213749630318143719322383311753525794218564381830322178184276958083187231393622685191741256119518488205762860035687622101009323754246591368467174809090768104875699768377389508418816352542076839425659107510559489270598305333202050022244023576882365040981331938475570812133585899138100250022103089126755368467372525221616385868773818694446706766709227170755612340871811198160258967557345054972408674397610643522762890505308528371396421895568193972939161452683154722481600812899583812693700106692948525409662391129316842974059716044851033833705924917702884743235348892660743735646589769071880477288375118701441764918535851446920740856938822808863328149502365624490377344582271798006699380320997016046667282645421528950488607705977285862872082589484432399206101044975213761862266255394689855444216325025041532610687145066192181339636060570479350742242112713541813722388010743098164266564104206593109122007013839597781866757811882854964107602939285882953801584505665388404279952036617483577527577442428142130760775012174306857885679648558111128872548392699353168576864655045619190191178609850254013634444041617176357236310323897143952934106791337640003019334105634896887092940243692896619525696666226124488419896840714592658411504533423652776813189337911225701772088676657653594542993270419614924394124137360654385114120233002650504760039234083288683890898089795361051001189349148601330516112720067685516928405106587509845495336163077012484132800738567750330079003471711879067115604250638115908517702019330048067826566779471870190138229798279395552880803184507753380124320444235000021096194309582355830906388383333042756714876468963794436226043660197587113682851691993136322720709399515714506025966915051978333655378270759007095165716182782467899627548147850673474983205146012303972271212177041166855932424450796523481096303512621574903774807065892498485886633741024996660657963943983252839961843537141510138836572797439706647224063525522747555476163785818201673640983155841380444258467956829871019904724375123045680082309272420530696149585130418747625242714329446633257507281533101539635268660775906520206250537041765992325357122238330865317795452400517682522791809250937137456958640357615846946364310126724522219630819920315027574587817201348895856779437451138070838072659055787148818367990388142745700119994550307531920500610023942129892755926170755506291415829260499453116635233462273208821357001535897019545360907507182270406023721772806928854829766173108207017343911736346076868766583154869146178252004626411262596031275712858562043956233439646593752806537643257821591530197104222985109484021175900563682420077636626830070744632188442657318113021665565164832614273010599408836067261370143780225996958469769922876)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [9501146588759486794038807266162043050003109523,3763492480381300689683561158292,2738401896146441942,36749247256602929567449,162183665868291610893845926274540934887,77833704945771102089319551483428374082286002509662,10705577402895226992347561985749063910454368096,2416716486811801264502432110437,4179440331810156906986159478631,1159815245169407984991210724135957211092934,2179001770811017834515887462343,2228558062140731386156382590920,10036495151924844485931752929312022621781465054,309521907741522755330185183,3763492480381354750475570649058,1660194432925289995686069459030926840055502939040336419779190068996347688464979953,231611236245816541427816610308468605147412204443391443935749220250740870617087]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7532323225609304014832015234026310140903011727510856267714467388074528133156907017776151682232766749044271939528880304469234287517664166512272963460494636716707860858551900131486949678589231140997196417927294874587560404938562807267818844445830854600671770125106772642416259074480291047768327225230664285538075668045938097637656017231529956132276333605916211334126535894220418399573494450926496279694908364279103054235773350119841179084057516047316181215689378930429468772778633448269950752349859647809873650102589233028307512843485269122824406536160130087098884928033471070298985193324902759666718383791624668598495425791748056409094541223632580470613355490683824824214504524737938529449495099040386046989774624421774931764073082541288619830608856705774876335842948677172782362383280847186955518538875534895185250914661225726553258816916342558878468103652794105948113280675323039319910389760166436927079185218785073092787931300886529216900157845098314717366283974247708516037885009385209968558831741324642284354990539950003269197485129822454767145129342228401153580862203759575837170069825605822202372545674131031467571078846096671720807446170407695559396451532679627048520711826743384874013972647660402521321424012467472759706893566756636672033226577588302337657814682696655826303641546034817721044525221160056798706732315244559727090746192593505156717233092796022128204296085322078071414642480944333033767531469546071146076801667823552565425404623073633455878499762100036604248053786446421019446447396921238636066702619338009110117809566680938464176142721069002867843087138837561312818948076909240419486959670769263066927050554528761919077800890055487080564053994497273011705636472246539421333170637985216590566842707130441544085528662456472576543701191346142506642665824163453290704863940637754066362420359146336922145589657602624350814248792268706566823623792619477340601942799371816668800633163472217845745336169034079456443039223124356440079916857190784783616091569063909016268560331722153670306833186520498264451246014840630471342033942397301503717951831593370246202130008208479186821447554394921619828047227803086755146517674828195417765235060026633628723465690698769521991053955469394526664588762725015284754920413591508427251222114919463718015467330327401115326157400836171658798756051174740029427418936666597665407262063587737311509740327262982556359166614075038195907801932961829458851252714987470510443950575373380683953936714500484931750001624558356077710247017979743792494033888331730960603111948959391820915013173332640412213998159845886168954322451342302624524858087839316142707534735441335634683636723120619729329477739669371717998137602476841046187533855682340647227417946695110320543210393482486815474633493651689502887554368880258154137912830)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10385811967347694962967165753137259,2466237714718169757560147810429,2972668251002509439,257530126738967899341625580,1159815245169407957185916872999486192523602,2468265072335001941,77833704934874753890110682827301967925271997847960,3855294611787323801,28558900489820572764194748492454299,301055737060873274921720221,4558058480440711582,3098725050708695458,114097166755,20527977483187829758926809174153638,25963990111823803076141878122158510,379621450422038109478525363,5608085269643255424153038470668782755227035284666116446289366520469962,156174857311500872071473672867994858339962804813362713227002180107109808566782103485454847]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 281867737019920931399627078611099385526413657862613669460835980946011413186521895115063510203506009027192175306743614471586065411974796291291346616563864291192903611820365067094237429513517451225311062554594796435957604212481510095169398266857801689863624867177952825032566203431630996822880034351034878292842757565635874742532711713056169359375513832639763190213357140256763187992246706337039153023940204353051415135962710160376374024016925967443867461812599465936877539374036873493473622837441658321784961460291904346973647512053436274135075206041029805943501013318750865841345528752106628381244061992375997003117352138372532987182129503478356857329389449537358816323063783893384966908470443592666275684891526028377815826028979322804377161527735707776708733697251458541217347165747700854857996240657797272521053128212138904734709353778684056590523146856569447351313736060040652957765154704948480752076560366280580976487962821986716549166275542432567643650172324419545961553361993888671575979482560743848706068063113373455387591523648831260373018261261746439613383555086456417753954882561700149588252244450318123704104774721311879293449361901067306910428733861161725622005941051870468663455230595017093885207006608464008234725691006587599031424514975427000568295759661577823296245981396379851769825013937186626687927565171466835943945140019145013226582697468059178908236197288060183576647750650434486256317781116143619392374886939326220197791573872888787277752580280494794442915085878938533820901400523555905308942502805274457815931357436891825895731400786134154286412713110962201226567208034404056392473724682879521018161274401566265214098667207698270703822974551375785133638492234378680859218510023656324021650615467784684176139340589785205035716500083138451125210599403392965821774748565595933944157733927607391042925974345459387813550176237187548297567924570755051340944577709134997695663703646428515456212101487621349551897407361055598756715892327632819703551036893944097122897944982469139281276488333203255470658457188936808237797582786647857315938050725618291861566687240542070318494132252344868122338853825916986332222779887627712650456965725189169510778131698549753826148203535158583458271119748544003950532094021750190125826982636088974101141322873679277755153266102153244907646561765679168393102619378325815251268028317817403375449616591482429318138335960277037972155862300662565258468584703555030423518967642310290182186190077014364436744914404567681998831815528086882856940687936651096557536172869934060311382702128069083094875576829802471820788613723000040666420805767897657684752736960420662356142048904850830342949328635312246303947671431188897063688557486931811900551171536178863359678754955522164346319553462704790214806244458621526489960517)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2416686261009979831326678325782,2416686261009979831332317600306,2179001770663443881926211050036,295012731510465797989472821,2179001770368223919152820296248,1159812583548944486918874152726482561145658,3603145811899358015,236611995357473429665866564333782473537,25962752096817538851023880478268226,295005647204097169408269127,2505882022072919871018219707349,33207976830610420046808,162183341597344095097311435444065573856,138853539469905245913234529062049234633521312439272,30506011840789780536686226666986473,30506893365324092436534248543591407,30992789678531565876372492133440496,30992789678531565498054730271529970,5149968574768168710165935426930886978927010299720076004114846592048127]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 78936320194477228249928103868012049434371720819719525463087071213354653395747237244593468048821362419704676946405015635570850027846841900645393348519407640951531838120190985345935705236432630948590673166947400534746255995642889192294888087274997385808985381238815077410292475845230730103957490588975968719009734928292767784779624282637536118929321488291240079009806887871492087353526100905537169306673092830764672071632546265857335152185548277862059146746837501860724010420233337511596415454314105404976359367411839758104198295739985639122757505159507602725438430055834513535478511399218281609982396826584374947624590094824533579325572150295722596893439143599837942612928569727177519926584500576265386646954494711476340016762298464547725203307573425440261090396263034349011055082178491309518027780126453529290225851790414227140437893409134606145598528913254483832959714628097299614848792328161444453861942062216887751445056242316494666123297600989907825180627667027624479598191749814946404678154649434876583515312981617863768072286751269580738330325922071415136577979712173337390838702961352670131431728342632642151661808633467651039211681895998483054851579203501416477024912446105438093715638101060457580018885669472851566055752682973376296169901612782869329985605945874834481720556474510318605658459557305007125814512797901039486245385627696000221389459173043700396784270681455123462136960485656184366600118165491297604780860147532360235286341367673886941860836570186796518411892748106756291807227833090699843278603616899107206205582143328091920811923150501193539764340211293118801457442112963432848427523658592552494362333001334529111540607250792253952433737423894151780317450501113905059180032552257178081637584515938549994919666185950612268588526723145745723433173058157469165563113759651014874534546163771597171884880627377269860288460335098748498090254567301739076057629416216089925873389677983364262114396770732076760282155339073711731170641848160611327917344498513816471743805431475813631131929228300334750654112279206734818856198862612766202392565883919310809050560234013611099155770956772459696516614314463665005186048013247230161956361186768518570043864263318604291715666241443016282810559966932354198769921984014590910012459482232562634510695232133303255474768160683533041158046176338651117772040597652765310090326168471710067261067543434527791975529922282820765511934553856776055352127016759610122074356575982982704934081723671956259281359849991752158498707759719862652397254873989478540659629410599318534082767848464001713161483292932067944482450439627384929142400517227250537900026481797179298268443737246724452131933619316854728021159596795882631352750272419717914351633408745384865345866126853658810269764958667206336263169726167406698531148634005340)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [39195909132,29517817253581004348429,29517817271173190392846,29517817271175069604879,30108185147923100736528,39846372423459494403090,3711348765417249812,26861305980577678695445,31583672463447323909142,31584104822205959609367,31584104822205691010072,32173968282603196324889,32174472690159777061914,32174472690159508331547,26566410312165588343836,33649960036470056164381,4143711926126648351,4215751927441759265,4215778316257696803,129756600835108,116561923382309,129756062915622,402469848456231,411265941478440,398071264025641,411266478349354,411265403558955,27452034198080779263020,33650536567599693700141,48110946184425621396527,48110946202019418053681,3855534333513407539,4143764709665119285,4143782303461776439,48701314078768254819385,4215848693592890427,472847183617084,481643276639293,468448598137918,472846644649023,235322603576384,508035851197505,516831944219714,516832481090627,4215875087778290757,20771713134087215073809799312284784,2047375332365407694500056957029581749099634,249914660988658786462498758542601788591,4486062474086587568,30992789678531565876379095108885681,5983584028218662029348171295480838864722483737388767288622,730417971168734048342592680250061613152857168394624330,3289510107601455358307079437114253167927136374952202784022526067908016,1897365582687541313550649469010673286095594872289881068711722388360253422115266031,45611876152375826456146898296059146809225990190507720600744275235191954943]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 187786050149076416923921325329403034195739982446105855505052305004784436107488032817039812640826303029378805727596219825926041099770890018960879016604608987078792797997190587808104371081442679362420661061680532410093695965212530448533948124487181252858032222429192191806795996273746707613303378655700925449160859387262083215330230762353821012314671596612396192773045570946416424416599795572892603682427901622549785098866860448907453913727913957476057065111539804431828290425827587180131161123290084304647651553831120519142723170877378218580536598501214812569555784941321313463036629306932501184203768109177418676603358135285914308833855685068313839234165459326528517878762177112392607883688263050926727299073902435145218694879205297284913126059082161722478477700739509379908237276406287006163590659800511117938296597984264019658840226302105817897203838485137279467584645751523634231940080429311955694950279269299322163492895961720972480616704353010542017545988292986643788711605291691213475676786959682201678184593023742522371400873591530340433714021540433736572346932629727219397457150413207918130573199626689181395353439261323553519978185730538861340772996691378958043231977489102626047180298439452268506293517896976130812076570480975424277214827915269981363216793697408278379766865837573921668463274637812476883080203532321558707970607410249687312584237580223899727715626176588390364538966493793855042152842414514702495421239486366175221105321965153924589362669476729207526845267639238189131873326124803611461449924147429761622043697070856946459534148701439372611651250957824680747743548435612429097654808348165817985638012010231073418698615474876560736262515349815766848716480363090012571284127655571842868485526751883749860752774405287046650006338182994645099478698681164594469465652272238979009064322227032780655299765105844948819019868471000716011812929864668498611486906987652350482663172012856583235908322107747905850691077283417542086950966789531760713788164662368757462655686573998823874242135677261921959269115239429337909627985499370464744559651075877310775765215614203043812610029110497856985204197698437294132575546890706291212536300658395357588603105598128793474913633993565075916621088744061691715883390474989520286833749897559695143178991658698728197080707758501582266177472762248777091753081459208633992005210377684201791060252160375234429194696996938367806652405560277766055393429238998394664742830717286679514395427450855828675516570008775236592510940728018539347352500164494005449237755433095387214130676156391219511555384498835033822939600729181030299967211147887394691232475998778900139794748165088822674651046049981484051175733074972793173692290992928292418889115939932397930311710646626051449098507149249018042767060657100073439137332443181950143239272094385846043617902675382026206333767241444171284486035712422360692428831867618035989634962782816513058048041019764929169654188039338978012633759706320805737624909178879945)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2436561010782828160068721876522,409780054101425289357420254657293197749889718538160708276448271935,93547479530522019664624067250888598668719336365696,3763488852275532137509664202369,295012731618618168333966988,2416739460830457272853517999758,2535609513438380711120368279184,2476177509891185314930331721366,2386981745581888718978416483999,89161101061869510963374379483231717828119387840421,2416732202847744546635873951655,10883961595050997543516239848597647362413993904,19797870205724148533510801257308085,220755286114128782827116622343634620316149370148503945342098439355877108064255]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5505588140880934197279105923275687250970117676981947531554755055158841985643876735035537285213233066547672463045962941021153941986190858151868855834569461033097455776517376552594217288009039847452880973492390976713745991003052672934320039808842960310312676269563014154914872850224037454568576417853073490321412991807000106685855245611413904534027277516704835459576634698413167601550499820652861569088580110810313899062003656475804782047867705979487420269529344854611073549182604052307004914043824307146189158578539845926075227816115332041347906349755280228580049807704846586499170455724254852424012485595305779392545430888123401541228585622615448184249306981252565108271214133990347934879252016589350102077098942454012880798341098393231477501579609774723781192210816601941209003767353658074303700263264940421620271398546401167795819306719473310171929862706788640147341960785801750223006702532287582512980339175813724985248760983040717600159081957603686735963741612714014109971779351880044705430203884251620369897540223578503944505193920138124062849395090568482312135700440273076595119419150908050525966677862190754954046690374233705871088077961498411656344980377914934349319616204373138273213099952738737480113925718077362848596276360628644369285224766250736351899619830627168460924252350813460629004921451449093833384690354927310166558075098603764760274100899094258814467171971207140330893435581286665334034004681515916754995822666457615724826721415915941797136755905755882477861244270211375047924186426104949838742384565751421509009842526528549330810675820755552280759993147888327221879247204347492887134137644840207454768828225004852269896894663660260484321969578992432251249474154725240491551893283271738318474002461700084274883957148182008263746690419481451071885455298643639108842985702633433217518589735074753515672624918100717427609851162352121677014554946020408361567434512610526134031392087196179330808010697153050939854651428178276989454317897995596230694156950203871751165201561174043755257509395337327461856509776938908109800551213023051218253963801992376510972045827333808235352061287447962103368365700833799220309966031295663535117257488369917388717857297135734163497450489415399139523042858291317957359024489834570381469816906036962129112763240907544749473096043062914623564383106688887823486874298281364354995541992945975900806222554047758931266126008210930911648940976298553651710354886742061832331143262293376617085241022910366054701251585026034041645098050341706458890498341356835592478024777828470758062733768722586133824518717764971559697144843344804698645055522185994937811787901592149787937490205666415609118491236712573158238831528273326490120843200229775822693566666613183782871441121400143838814054709339852829498581324340008829)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [101211414549,401547308104056527483254398257075869583623388062014794423483146282,1862132127383825342005737649078592110108720,111411241009,102284435506,362048769553844053538640732493340192177827450278452229743215386682,5709469946223156043013043959928746906203988046,22717170371062338806867943487709263,5983584022372655480006612691725780477410195581689207038186,2179000561737624267297036574956,1053715655224404656260171102906525287379524951521140977,212794558696984766614905083,70000334511803976230824143194384881934713287926010369354777216676465867259455060999032190229260607755,2149321438326321377866848051471,730410298285138048472658930664338219396918114810732865,37635699906033354154307,1897363773877926153129784774308131723180761551236193077132894044662643257835823451,20203696715578226576073568141582686,5983584024564907936002965527518656617214592911336356291039,8544966785520229514196385298216988226889006273376438010057135130505800746255280285765826463244799]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 44931910949127476035214913407611910257965521076241711461655058041003003594527820554806277441286224414728722130410486805693051433409204173326818046036413616956603519136046040936042029298065150575688185378027659288474740641519249845711986903341219731209256704193708775468932280840040142519209281332018069338839194857397163829274325210225533522632713531863346518716876316011147864591993211623264405409500680242548428328100717447348905290363612871092736771628126819153869023762606007291691554801595199841211523525199329754488056135916007268994091426878426643254253154205022994041475884867438440784003330654175876094469054472531878031091932140350267248227334482505636602283481431231564581369332376613162893733908767678967334479157090687495755069545502475001189014177001037018745343616829419008988269803132974140736006357497591000130697971188248954371195753770404995847809208956105296622749948528674638802237918330249749440636966759060760431600612475346386852667569896024105011406232344734951833166022313405291558688716581667203479982537729813567861137497521375739654023934511411615100292155076479730516162802683489836369044711272701707634407490725199949748284818188380757567880500897640225424472068063462535530000724682251073216789113256313308731079724133787911813869918480782185170285669876416192719622823782235736239366639002399239462664950338311508845755369975383876393761317847808819402772336925053597460868979817913985108481489708965912954402816235865585524498522430883718027661596317289005872241067982796068810910591678473281262223438531656645734664962813101285830386797000997336472509948534935541657499315421042841063502853264454233563789910269812386250651186635886883020811622021718520021791157026628943265742674666753313950223372170111462942547305836412602383000698872227207349260914828399448632053712991100080938763231895789261686742084685959253963261268166118167448254288708126350758102752725166449172140593085767433226007639658338380914775323835411568982520517094349126819439463857277215296145319730496676950425188068727927347763083212537720769230939885626284445189522645718193355783681710829588059968873037687245020684652846257178631810966547750927276584696025584389568700112451034784312399874177599830999462603106351329138430125159022902121687715946175427060908035622899172898853772671916261714638484814155487262432714861328421269088175447147189520529867445205247890568453347130565783192723849354362725080858888358644690815963857601273271657962266559989180912896059509909018646697178011659942163490460764886898107127189925499909270033587896154036574057197081454353856545229727157764967214176183739647458923867990975311957673593581477632340348453968225201934825845265033786560428470076255716006514097604347250124194417286701031774578040821250118145115031238191414390850806634269353971709)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [89161101061869510963463543807057394802899841851959,20203696715578226576073574854599225,20203696715578226576055978371228220,138856394134090651218749632961140965422449468809793,32027385062549857804867,2416692306082340262381890445892,2466271571725911845520245137989,89161413364885015033551502366003229229313631068882,1393966071681323238699775541481266995045082,2466271564641497293737410831068,20771713129250330392972684065055456,4139811735620833014505708593889,4169522296563682141103287575266,3773381483992414502928971342564,3050424501049752422387882795749,2466271564641623431916009693926,419653684047074223209553838654693453721373265296306092198428025587,301058098604371898172449524,2535609513438380746304740893429,15701586729957516055235879794950007807728591627,50021930211585637591084078992481023633646934970522902744114051,526611480272997516203821086911700100134271334877751807768868070291,301058541002038669656859541,526612685599139341585849915931882575755962153122597039499470709668,1938453072505124126963317885607733932499877,8631760271732880990658942885372081379583682327806309344184,2466271562427293443953771586493,3763492480381030438512956449727,459410703171527897864086465,2069121502376488532259658396730630276785091,45941380599149579360943189465270175192535037784132183716426339798647153661,2416674169685748331176806228991]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 30886458770212843861659724367713182961360956247402844856369018815204220637450111584132384671142130407949096080504014396952655091921194395239940103629179301922474240962603994345778211963627258000461410291692434469199014607513058474608964169336769324287828117121972528718556537297369571613996647106137342291082044589842538010086643909833586936864017613986483326435064400226879004493778061870439379848078105689673963726445901888706716893644991366838242662223247059818608748369335836950500905442362153592457043948094990715762963804805839484604395868033423062964634935476752448736435864449551885103310012656268890734048142172907232735931187590166780523343273918193893937471591852335699906757973280485785031571637310010013535363617637387984711917924873553692135464624838686023621034478298136559469017068438518519726658443158422607484291017022022657510352854744724109053711218376305288291540390480014319621572312737184647344895425946598809661052790882452652286662500747926048150074203230451025433371929790636133208762882740238193563744319650879991764264135616315308046034606729480779199453126640388037820819820086269074673084761709485251123526985649456442257561534278774907319065823218543337433988482327367556418404516102300422303361752901301729733622098368170170479547766321297857579174129780624102012699717046931829324971797053986137647581371680147636431639172225958369705374543586275917538725141868514695186987646121655868299548252661626100728940619731419516754475977178467869895327011070882431060855035084434919978542581765962556307104142688599431216560256849402560058747399606196576162349044908708561747084564870316269651955803332795418280714650866804217392698055989904420609781572585968092020686300785086675851684645974967174211663688000558763740237760879029986033609828096227409408359107206338422053825766455942210559949533174019017215727357567135100118255443154956869911901127108418958642004286673105158877480367925036912286243909044845790341381557492543109550381351541008075541352255065318172525565699856277094456350523878495008121608126575129962953322518626936913125941554939906871399469096588097879923977989601496140407997159251041815413857045190794785376346091368274788510365825720147834682228577615550942543395992517909598206698788947838222041751576430674433397593742359844751177124947361925749362564179599598835729682768821847502071311881558510369797513714050100950267833272924961274874455489255708036700795243036850423502253847497072600901548678737073150293240070505966270921885099151478189996587506127755226389091809671771927554278714741879386608190195308788582110454369016233722996842600288149715580580266053057266756428517755990227175394078449377097988488976481858903402645091846875525870288514645036541963471972062814366589565927914429057407358397165817751362728285876361765008229685728249924277636012)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1125515574950397651098009421534073988658370132133553293,3169357424292756897252252853390,126832604193640699767925852246679366090979007930725420402228068400756304817651587263243426,8631972789051608322764595488724853165201670619470664574117,15482495632725364711517060175764581739060092724032510578498993027376798521680795903187,11374692338253528000999674354067571808320529629,393640733713636,3224852227480265958,10883923469466493037521284787052151654033008029,2416744296976998177242364421534,2416750341606096250388237952415,341071498133640073156497521960715088869601622432002396093884493337729055860147,30506893365320402961618717065881012,6130727549039616444115040605605115297111818186767572182461,2466267944505857224865270474175,745383749050159555478813810957275983949677660618401224,128623251168472122859643859377371497537420535834069,19554352559233979247999911381575127,36011990053599193245146,547623098328539,90989227070074885880168828853215634380662957188574,218002235469401622465695805461166826975,4060598090105047969224826234336,3773395996563116707417011791331,2466271571725911779543372441062,76335687829851077838617018840757634028144262166012957665666547,1434243431314864757511265707434049579898665867710558595733311484600546487890708936635547657727]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 553689670500298906528776792918532173083972290200856819480862052734765103655889449668723115481685445941756960496818641443542531638835351436420346122795811064456543416299218636329804421543728868002344277775192500219402594332361082023425768983751424927377709339149638658029616852882804851508500525139708328732432848510147631339646736080578206387091750127017625404429825007420466946599022060908559736934901503725382762681586862389732756982920634234490491408279163733601242709929038509466124944625519676533724852396381275040891316837516804052488801499991784075492882755975770765938087241720104629286751696332720012083040318509178448729413462035236460438360788512574897892000576300247091198700331989868823860739920462690466188039922299834065090273409338257606061894030622089915513343304133046397679929664760041034966414324769368017990725518656666101232634112586936673529163285379509326190028535301799711374397285622540630283991574146446313411974120772417077045661673578632753597809278472999484962174276791980969885919236387964903644146534354526119922655293346602878607581035674534131535812675165602943315789443893383175354773016299127369854337958879744281952319173419101531582152541728746012195678343774498814122604636766338666664157701788440752084152238858960128844843057310444109978552917090790047255200958112535849777321483270599945605326482861723494127847854790399843508021587200510099847735769190822235562002794420352834224448207528412947855471063187263275934436675103750027730939751028050868731639711806375587087261107032063841205754556244410359314090088258886010136727905709222762395486273439891721642669002478061446683943217034981034341095394460314569846741684544533384290370856290267647910298746883372759321971814261241386042583935398067032164761933031794225833002815208676368457822257217168162266324188169734900485192798126568437926389257047749777827235529319706490310704130320900561721880351406126766562027832658825509737573721733727804811294036328421472005764062559888319095800241612216725321697838219768589443997475540283727507407686264493012434862145202855355432750471118103077112843760048847672374485420311591219536553518039971993410315810095840369344309339605709673244467588220732158464545840022636228427878401722891114893294221849289039938768384631645091226301871173437765679959379172033832024485973724260920794658599737069199995585710238045452422014424864865189525871853325978458764407227416819477804559730676829777587248540123238379913067275022560999773109718098953684929888679001443266272913950691632858009179837008860719925098802241169295254092760883999895422576412714230566466241138425140565734977786093394347640728298923230111908878372293420219334528475435338531887056931977267594790645893435984353053802218176022651822634276374875509088505014060880606519471652737264512975787735924772853)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2416750342048872151352795637372,3981650504696473227,275160580959274943604685319674409395853,730417971168734041029891354402401640932807591705814843,295005647258146966304597820,2416686258943944477469627557696,162185370066057619246939099944359733060,2476113429001218344078231381830,251482546378110312668211015,1916587273921850910391467805476986654009165,272039746142385536235874141,113023690590,218036108144396020681719056144184383930064440574859489677354201175021692364641,468448596141922,2416716486811801317281138255717,162181394238423254723590143444214785897,730417971168734041029891354402405921153893444625213374,2416686261453242209024809805759,70711380140048353127689116029865173288146187765929753138800594,36749967902938632202195,278080538119499985328547796,2386998669362771676685198960597,3496097431895766654292889315286,2846466286233036759,50021930211581983480086256468121822570549165257654301394315254,4758827200358686084111110658843306564214535279774222554471872135473151]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2800253517632998721869164447777935560731031585913143094713007118987918706889527182145394378702313853040984249708323973625698261039708182620574907144681192369539817561080991674080613976657910787473059826509596840881241611322677277825394710413874145309087033812148059477387505642286920243873353713253060728506599421442598248061748655165738479491960144872216958645187409214073953533198185742117423140101367599720018229716385789169631299493062367373758454295949155422675344813663388392805131653684681213666141457429579865175301758173239018751315311162432600312140046714407763582161332158725012261558355816944473825483971012188128106515474077716990913270198296393045079402297946525270534856225473268666785697362111524416551447044064245992344282553431923622920384644751180291512533121260977038378910119589727965918675989463639050995193373521925140880330018686164565121773432541724117444915069383557659192518577016220575669797585713960774880546660571024659466474999638923196032885615113721267137309957773208259314388409563763769772039207408806198995369581857060630463475712341932335564218307457936412200016677673163406824315086629196387664670906636296145339515664623205357269240869806149248374857891077343011912654467149947433015373476399481479837509293232485073681608674684373521801052479630551013128564488645264515816620270985806533387405568325971921179995641017581023465287553917490287312473180068654597026399753615680601902654205001861350143094272477105464366719943433121121247483252238283480550513391723844602580452441697114833025955890971646159955602314514862960628205253821905150982919924320779716885483119645703266478112984643958888081931112056031851729188276915169569022830447612196929766311451621880085035125112559353297690038841562142017671837774456667678587760580851610361889198766735880647765318263160044219216946456436106996373316369312965989752365773333867843856969914743833356506456038648097533265253667183244029205484578230050012336068522862339199017001203345973029706334464029027909720061021779458200680307230472140931365966623562074343693932081910855715784029497662966533479426446662285504759705187633609426095947011733598586905693130291523059095504096826233651784704908704672004352782005011965127922091072923785093098723287918993174442500338964588550917304037952782584031708484466068423928164409060499352791556336832730185234052916564212925581778796425657783718203092886948035628142092203711295956213683936565648619751026101396440908269334717370656862542022998066729409450178080068756523799445521672436773831247132709234288541885709482353764260876693938935635904559390693223045076865834317874786789583544341637630999075189680007129516691931043962751010864012665099706492594062445474313620806966106479642531025873690505634397033790547270715623159604708605483218633038496632879113051835580)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [89162349996183354617906659472949419050380493957241,401547307147656570151095251356298622459766993964950626987684964493,1050898964644139659874939377718158842177679,46773717312046046712997605638513705534516770941095,6106192642549600215520836296586632135153576528609412262137,309522645467146318597040381,112912420853872128606908587533472096403415660243203,102821308676,696982703330798930958641585321491863447815,98526669065,25476885445823421776092824539736340,23762234893601007642916,27894593875670116116783,89162349996183354617906659472949941536111284824419,562770576952741699465128384028367423519485891932105070,308312834257907733994908018,102823274868,696982703574227489305465317472948042213750,5709682307680071592390371880738396958798883191,2416681425749873643331191482744,4467905097188944250,2109658994280714175353414527359,1388496958548881500465190639003944322738563,20771653702083816029053481523882372,4587552755942307338278690121705917532587586726033438428436837314925372879439888036697990196227760618906167789,2511938263014879791361494177099616527423271310613087234016151749973909351324497948203771701740703306680122921475529026047]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 66013698673723685988415085441511745706103836281678888690595531293824096102183885907123070881406083981464101439652328698332242054518366198855485154779574746171784750307236455408200343334078011481893336866417840592704242961468629088374538730964971276086903227581546303466992601266849850002553525936606245254117118414567090987573645989897540972481227319310516486266908716167938113562504506542538087690138275274321904840361165233806078276514436735428034726425444533864636080016700428009326639407320655701255994362094146847339792805482608204189460085162577051679309616283115267307580979775523347047701372217892152836527827681755165730777734712754462975149349140840812513243253927542250051262865481635306398668405168909569731764177691299595075013759189260707626184954309416255379546147444947159265312891577381520840170350560459388640646664073957021070188213089143941939881195319531911186579476155548853368743708514662183614400766789311482485880003007620624228425172112828631363058722709610241656372290007819212058050011748179717566981605608139539878397890544624014980387883222390136331131456199507736472659894528149026997671325444393728445836732919873580791623803438625570297781712445946946873724226454857548250742446641516163042405405028517541237781663434470883344689878583336287081894941963160005408365226077008543977697636219835324393753858830521736406636429875451441758203903001861507826238243048958753199877756857403572415197125174248037643452516649967586871936924591235109089211271897621215463915621604519063427510148729844722905831465145069832892906199636335751328270825448291765482159846907003797237550487349537772466195137454817609722383968063229146141277858553948065598423351549733678845631366939198145815364121801898397059107077472596701162550477304221612489769512211205416599914821641232570445172300620405352891293876198336684427500810724807533305662789155355911327205319949773708195823305758256409965546764767921513456744233344185119980194688798483333783196307075560583376629107297244304092335390098866329431307066741190270665080772071450008763335979846472780963151468116629592125640789272592658727938874911985344589296184644809341190500740887603676476280117671076245207471478304894150481573483630284817907791896644212137386257306037550844438736240849429332810633155930986791670027952996653557170081390230002009874741008427502078523859575614061778910941117946101949648863599707999810686745585067634511385618703991687590611279105492740588723369940880427371631163099628162836173536398343492194174432648150534870269472291122604839946770639599682738110502995036391143424790620366349211960909803810097373557806083382860110819949911157170948917643727716596176233175106075467236371497777335301185154093381008959330746581066444719609078014104885527655051637956032091528866891781121681574074648016)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [10883923469466493037521284934626104243709422471,2109658994280588074563848153992,1159812583548815760503653560428946561608608,2069121502376488532262019579972065099393965,1181601951116881242091386101238852461439925,3050424501049698372590720625624,2047343430893508856516154993875841633627098,733411126521987734858670486183387646915074139278126079]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 53205999751619643614672113441409554565528232588813587212483110760892700665959461394379347795822514217530091076489485988807968460157384449355886565719549021567584265896376466223719766116383544365593286878446341129112577530390943081530618233621203768498241224258842685904020786221061900983612541548204705076865448294076238159110941013764446723880639589130666020724818270565017322071585393548612371805538150942986887013821950108011757450486239062059090562637508235538604778618342747087607065112714565526206872384334390763999521977663151605497244546131437543431230285550744307441301349064135893723144860964592910697979244355877129953353967918958009788427453700149136344914222393802018508051158699851819190030804138336691623790340820847002943843101867245084685690943953430705333812968188062819440391321570485325148181543566705682027602313638137798014360594250085411780271184147802178340447276935428348316525331407488720854448002163164394546045100862250368990355986831265423858762159093761230304775967373776647542348426006528197718386096644012510894309793629313661399822711502486336148385383881724507975945646270526423145535776932485945357792205462253623775187980447823768892634465456624344739234242488876913032887964946643532471116285452908193020043050260273571534954938851956581960983504235726875736913672370992854314511603634257401226502172780553908749895548597095556687941404577845327419220069178887933892140690623040607518726660451490511525556973707707324688163055934544906658239591477305640277600573609636710682670295301255411187482612440877674804244242156983130119191281714396013233061980759179892256216948987494510018728748465993397923924935912336034956071999533466141644714849694906149593591421149365116966076490917081413964048011163657241295265190821181857714606562818286755875172161510005091663042293668481744567724480181576910240905976721394910797890861091260613197005720427336174864537384369869859874638872468512063113991009756337140682924748633068747041308064293937751159471302362171727717527020389532373391821646910279383882556274874884502900545745319014108592413587653841248273218271607674446775059005757533572148735358900336237777630861674855222897684433001646238343993912932838191387410629355743594641031754625914739213184288082702953369436743472589727378007538266271250559733431151101157394760650160468779379869132143645621026052287270919167106359735387238406960421594557377957302104641455098607811831617456339067734830017230241520936476865328080386133405142329504945208919946526722758943074548400602647142080529306639550300382401165580372166549314554945560012668410554360283482456695560018645266618130996572556581663303684502166481023494518777489846514859447497238692412771522642985177640008354146479514359656)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [20284846161028591721209543445687308,257530126901150262483528724,102314927883056505791840081372924224602166291344410,309522645683396082896186395,4630230433353640991,1159812583548944451854417573703828790979986,297428516934245611226213779,403191405217302367955563694998986025493758452207718074233693285807,295010370129103360006696369,3733781915305984529824146795954,658572011063934575057254086265752125841642080784494031,20771713134087215127826616226360784,166173703189637101787670385428721020372,309521907705489559727779285,4422358133714496779651997895406549650270040205739736327171976225333264991943785246629093942014902323069988351]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2334739815953616364389557771145262907411525952339620628710106836524349668930321975621416239388288432060835171697610445031729383963033131860302609911330709921472555403039569597707913510447080434870659475254624265144926742511236576305859540344848039514595749364387118235401031471333268378940412036973297350840054647306303248624613171472826016885101266904041275372988897374760769427598653609805355052248131900125633433829400321792940353773474787805763424104074945632655347475215359521100699674912793988891258443346308005624437727558976017828810939384612449181895303784296717184369459637563078935097143025188122447795982215516072600778896529976040519587918774871228321567324808688647773355253441067275045157339532294993980042887633702284577632886491823865812585504029453920596524319885558229950597250616986150912190799596459882404411279309039169482097026539501216497305635938436840892009153746720330745837765341563299037862154078286342927487632800811259173824612457142106102518362929363700739931577355112686524668665764076924269982559251029121603209833165709720063271237888695298743485131339197823133313424845014278166675189050135165211837982640077782970422890071836369286144889292457662303600321482615450063138846448446497760679654393810056672307086098041329569834883521411393609942539862116315961666786027165415001881998619872827751379330431385094483015305531977250573177855880254905926616119711082187804593728126780451777925858106155587948785201514629933044717381252156393011530736723018087577003965833686956146879937410390492081499189281482458921655826768059652773573723852826829861114830012370891135503755608676603249970436013707350864553163949241204003184323038724673927269589772348443334880453041911305506460664743981674615463655889186863262704790650531356031403926069817111272057231697897064538412265293774198847412789793618134037846541536988743959370904713940773423036787369918729299833142456165608729899655267903516853192834276827037079976916968973795478680693534885330904711081375231147656243328416178850068500898160632630115718296034581275263373436424217633389691309359617251285092768616558732461873664921043428970865365898965332170095318335910360247329746671923065214533476020170140548507651184775418167042795647884085779357577381701673340924958762332261513585329184531808316133573072535093314380627982379058090425947051810122132838122506728784132319568534155700030410725857172360003498188128855076881533543558867529974821724318218920270089307822836636693856693392545613825833566716406061279310808599193438440697065833094138772600001662010427970836761160983041697513186525159812019880555067099542698174983488944537072312129861983487774924085312323201549626446656586753842450077533013189665941521098132940005358194007226618445747713622596)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [110339337851,101210500732,110874177150,20690533973234595540424794495200895,721430832225251751714952083949845666633749056857452292,2535609509748563508814213525253,696979375635865440794415236090391373360902,257528946435689700214288138,102284242699,5909961377589262360940582399959546294502526615393589669697,2505892906537799543916030504771,80392091314101360415056021782787210102763183484754,49217700832190230463309296856778031895343984322630641969672021,49820572500606946141015398403361924548514487422669877196107618,48414403605211237350028231814591095826424345008943232415051674,309522350427347328759082907,401551526389979485523162508775808114757302612847829694582528028627,37581195476221215469778546352404230925039447955878877701253997605983767707993922847856905037266035643318805508089,46384346012738229996084309931966581599727293426363086108482241401579057151]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2081813105537056975874591397932222104620892926771728287727737459667574604276545369937548944672952808699853233455465821244172957686848993006618603783773092784766746582349460266767570341474627607423576293746536744687131904198897840671243919834045284252706599227149833546262082063763641896829866441081061152594869616611841382718020694562263377351515891243734292557811181270262822250264994129435604655127517029198006787268777467726926639745070861765221615905477320771182828890799835555037964948692605171416068256302730583023688932828151056192255860959308279991838451669308087729567739057703226291463305558534210664840202032260996837553442755973931869136611991659707761746134129184735994767341569267086407291662027706573061874700304698571196466269721906815932511768072110397334146347339517607720926672105999357220290518160024920391955281144819308434556457655511216558354211516313404601833454284726103895665551778210120556659204326496939657916466797900831626055054511183498631828385272170194371377305143099014073965781878515465965563850020736587398291965999879336679934562296438959997637669824836291058794113175775960564341291711665915184039745788632289848097983976176262276476788193725517091303990313722123469086800694051277101469773920319492464987171880973606190703383902988230942719614987121458024922786964305520492141202011412473134403027356457994837247787412507184991330871809701898783361770842408387885414610109690662749834942963347102627375393014812341548203270105539829438712059137703293356567445613068526547806808173367605637669659945919676154267203643971909152837769737499400576674963913274124096004215105781664398937349670785778050538791765778791692577811823491161399986956730720903234186602318187311570561846514870289702025050694295469417809749071661089474291402564591830264582636338623863613933395974918704298324190505973446487071118732095160069368230248696059979733031468757387031223880529981815233425082943486548063714140129183175677350324909916400571564632422476723040757703210794108151876358707254318308022685591226625277841421511573715172812754386502659001575393143999982328614486082911341549237475045198113240103311165086056944734692955954345291071769127127579749008759029836632396170562287464798991868836210868568286390713288505103407178100612303934454186765224976983516777989762766252954657108670302273815788678143884141101294827530909148888748685889471063115551176506690751414087852673922916041474214850142924468160467801992355434512988549783954573011427697203762773447611567570212812100101487099675384366057377055043918583048129787534575126150790214321287602278185762045413819146695809580681550094583917667504069234365732993387224173819784997849043667009591644580443338316508144255712592219400628769797496655325737634428212873306440220334632022932789278983920551513248763440)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [101209387130,114632470711,309517775202462680950517945,2535609512109710710468713066880,37783526058004213346690,28558900489821458225909292165804419,114095862148,85080409416844732296273599627350258056,88065287136871551722947212209075197135968134115730,994193424769376732265415945301204604128365705657159551199840586850433393583186494756584272383]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4955875274379656444369825041152256311473379117309174970828007449650018407562959611654471004812547926601443885372179991577750509572827175663719410592646024872955799780293809927388149711494015544830878935244917701069944674565107342854690423365436743579700656609530447400550455062742845636473864750510815972525736534391931905661900478256349944950196421531494915439706953491531643907501961745673589244886192003273074974690290015700863818639537109661646519606549167579717684216015886460891835314872648436073123658688615760599286584305375895520242948275633417887405083176939710213531349008104565910642794500727935936318487543441925498902263995087448118981881554065492857674579552338982424305100763766664699867971256234113461237048527377501658884503182481809423272963819695303896900789212859606654626095455948756056746008335307512974405237028541451343589991023352230313113698861147423507603768623140621218264203736419095657160537254051131893087968408879601872717707150238285180918141437902923327515702615568079975630868431328059667217849367945968131161265658213634573729104450288735606581877762367772612909680471393501300401991396139996521543524399614058690231852968518439545108551320776384419856406552582138447055394476166326249886841855203566334278298305798277788118285806427032392643321571868068349118577240494431023573481873540118059773837929947635254472452570058431756843735279555608940424637468891191600182999424133460302388265675403806480396867953093625381687827597288836773321148105796593913778182320881809798160973509888996350807941715146635249977449422552114483178627970301406585712437133486294135673628414549249209003595462485955520326851118499222016446385761541705245449832857268287584302226856309744162493610514286867222560736378230979783747815097809259666490207031152071767976008307318388120890017469143236885337168607124258790407103221853275391540850886148640158577516542669800737723185036709387386279869024608318052127713011542261545656819617056417653372901969510063260013126949822832677685365129485313561644761993302747793907745613595525815390078622837620030063077534464884286976599007636078862831560824079258536100101854076255878643351476819454117461804547091651362858640078757544492061448736050170429481136246806789349611848125732001877191714791114743479295719628980941733426348967176514998752322608760180185547957979500424244847801951434193518092472659632898157681362512784870713441315738711592702390711849891622357847645475907110062168635806694665628202942503409895508770253203363135047704339632300309164889718992198889934184370739755316114350297304663371027293611140125110915185903720859962141411801271768579303055895644767159351543505165359329157254661070282329133979754137259535342630317794218921218787907830427806654803354323260)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [112486953490,3733781919438559667069225153044,2525698738978848183778019127865,3525797111177821447951516578379,75531384962498129181355072063979795619582669048610158486368850,10750118982989187347145538086596432881449579476,48414403614205319853410295096271397236063809675355112194847725,170161711675713076072135289223885763572,33588908374265346747397268000879608,124966998934326512263351300699900750309078799791100,3050507925195465184623451059197,13738653004378617802143812454139522692594938879]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 166592148002392704092905453746131914617078536912109336617528236766574519677719992972178517289114033392441455301225857296654728461742936943588371053006493202143839755243983944462293402585916159391758769121002399550792628563868859622662617755241990285717081551049459010201361719570924107093152105962583209468170032559938159366014133649543967060493944590077226762917365937759099216949093447115757592847458395637754177121511204518548431188411484033370514994925888437001779017012941498584163788207358441151977949045553921953427185894913998473570612749021268024379431251270445515844955126373912252177880147811884262543229572553070882328909207693734933204395838994326518402612306289228644196521517904557159211396389848771610450389314880698897111427313298300416090397954569871006710016519179558969729397606546260738182254159021404028893445027465755660824336573244652765154559692062238683459869952262735206394231540653563261749267014856149928727195603172865073957117555947811734861406221934990311059647724233177335548600438642775218777327649951666054112865683448673570707384799434177762090594014432036287585036157337386768144017369327274950152092927066310868281662746771662798597438545708623572611518820090495521154014589646124883356820518716945445521488265029083628507128101943573873634063217028562686580661257764714625131830106355552113282314776469508547057855209390156045839942639850362631014565713288860674284196050752636376606847131640049998366582623126701750655869604578034002351002606104663945301528455999322160757016349640978966807303625171256112843330943706094808748324183891772359361560542532385503164176493276679161061648656757393067788297607001981318891760787290660460646189800746033831374144867809215329887812965004125623988470824788063514898086331021327342426458430554122898493598217166891598986896010920390152858013576758668528113172418036266548931274285866321518216399712880327228311219792518292343818853518680150214831653729788956716449375083568634698701906068673553875120903026112206305603554958930617194639258806219337178276807878757592535145854378387090544105570961573624257982108287119639804336858607009398807821943275446014207683770936995545754144964434565175805650808007024740938949106511572227499547184155443573526446372579446615305360186382926021417732489498423039265067957649951388943953877861129684930821661370982542623404192446221464820888405844438196295575857060936951010947273202305150655991721134523032132552228296936031197712897750944053532893009419572682873832702589356508872939560099835508599885714567724525944732418559284084209048448347148926345682831289488421527232657227333105662160212906321385248831193566190102589208539480042920370236123744696011069723639949384194685629657158529294609823968962155007993730072382916280348)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [152738340438469467284614626496440655161901146321924,3387146614605051960193750610954,20771415992205140432098727211349013,3773381491076774974126438888659,766340220224993306731931029691020544893635099826992368,26612432974071876165585884099523831,44195529033331898708514649192705760357640550102715283369243904,101211878657,10750118996281467304994696815634503484253025720,20771693319789193640304440762840507,10750118972354470667641561315659098943553418698,2505891697611853758122102273484,49017520311276793335532919747149908788774289799109118557042153,2466267939487315681810770146804,25962752021863400147132920974063094,745383748247256487134671376022497479166086944240711167]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5313882932955278011669281198795304437669620535129130881996027529487347899994842314729499877378884174856232854031286280682368161243474460660303780044001432040375090506932656946407331414839667620923155758025246750239963151493303161353902047452755192942009196073634506492948634121186050561936809492699992561597312130519526390965347120594095075394715041836309554884158563059963884900308373784793449844449825704831227036712113115957379282656846912232977153735061636176083189255067783097653390957935167267350376205148823077591939409876910061077115811404625714678305827773671442632203357408564308126810276882347989327633581274313331389025735883981217218239264195306091843013236516035485106831325395600037892436813798846798007519552541883291159380500630633290390586044110169714312541037825218065230324259202186449909944136463259960506843196771151332162934172552446829326416929065326644361604932459962275650253386718505158914672600680294482660163003033907776045254095885812518570741897648339550435154409578668273185249783698841924006718579100048673946456244169566733383716219425482941742193947009636429882652773063611792065140419915262013730805014734977425394851829674875621700052548535014184786150336040503801686055090219008852973337661590497020449525185663399600259169364389704836171200327096775399400853145559167654239675247031393032833835977891148870895425437183239385359296392730853330925987625624851464807353713400899065597653195728628170589135826529917052440572491946476895390340774564498535128940154487857783175835991964558366553563318939481252824286446250986580691987969991984459174422457544039743681267837825218007017901891244712122071285441250948485796738416649160403086682606788964246539499526234000312982464426897495796594733704694982028911135009987310507896404009999893208327361042098183466864458097811146321427678630437011432738343644262428683485932092950454575906201955854186711144245362668062800629020269448464801036538260908885393426366562450682676251912801990908376945125911427855565773312775504881775271340469248040044655865911953345842867260572152530948269862008806954552253769511018195585699632512823249384883004213657467175419212019896610465101226225769022385364488288345667131065689358054016454172799591880333521637882709506887628259000990057531325994607742129225572435190591153838520016441126047692619351407866264386220556509744898122507213743416172030372744656929851374995942635894564216874981524537249126226293132781925644319371261620695376661090890475785672376281288197428122719450135715319341128119136710581398516880560535706014669777999449014624488951146902846891377070817125262898075373537661124661972857298333683827949816149718302462413404045962142034085653901532232601189522920692405198075483958743643837228318011661518176002906452)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [261155133526665655663474191,2535592583753909079911220328214,237277583079404843588110059891242186524,102284048158,309522350427347328489666341,3783299521305122741461758981926,3783298311640982981925326927655,11107083379250617813540058628859077303310890922,2416724951801295813707712214959,111949297584,11285489340838862798672344375040264195358734319,2292417848774359043211937336688733132568564,65773283351306616706419726984679508579826070370296,8144432535213107152869144733735222406861587461058916083208463742814684400347562880720479040190463]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 21325564819967109051677428184006085846695162339417337794361924188226047836715472081842093566077517211173755691831017399844733092843898451577968302671037468158759062786651385328265856894304644600989601004609719022243549316272314626466505834570737795209165831766165080012005028763189498014542727908286872257900697975795770355654645203236651668004296452449250275307644246455335732392435537138478577922508193710444378999353217369603882108280047080814699409615205002485997521402184501233792630952233025081612226881931517293924674391006139982617226022178403189254828368560902135998408009313299403986023648704592861257222278920295482573445076011631599349768830780813067775024486952402065270894067698226520646788833348979580174946719689158102397959293330546878323434683370144971355192817652574497630502891541925130649356026187208367983139241801479735241203583464368697943972621225923559660598050501494858163116896548093662417560633896413050064199438035390569241061314647104620176548209201626323562502125904702445855118911308794274446000584909892768590001348394837023851183682625187383635531176384080576610903303843528271719951466912572871175001197355387625980658282365916075103647109055031112677587468036387256469464987008448838989143065411819844283940400568908336879958823075906831966744117361244787152423677002233368563963983750945262904998424250534855825897263453030358389861719365964789518774773842997957138635257477103655964900013221794366997811667316333744050796452996735921819966837007601045176966213998314351757859365800657769509687551828069359104111197705052206083164518827852177898892739868373134366862116666178117433085665817753579704682126334115767246311972075913027960918116197895500535153534002189105696488267808903750828116573328776535438777132094526259236692000580632673814898708113871649233410527996598636166926202278962731789577387443043502918379548290060123141731477327049604799395830123016629186992730561097620305703524027807175226293158262060998514697431760269068329736460235185293977394712195878948588644390405804498719345975773753019548760831578614531246975055573172187123442402605313830513066565879656629375767980913153110111102347299883142555932650899975891040973648148284216403823130220652120552388923823613489150044197415401376992643063377998780573310809342911298653714474465646080553755873439317727068447470257393195250447950172929747548094608844878760062200418445671128259638870441497226823455388018599344671755590993096726444835558637151313608597551836751501488996255263489115716787433203759750538042922418820032578760975325384004491866212939862769760312062078429287109843250318980519980705530255470892378623038197033012700926442516725843952339451228336756530335872932384644881006266477307041489546872413212932850602233667519993537720024606806847262088)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1312270382367489055270929080193273332643910,275167477691614204853775309866681645135,168167139277537778100984269539244161304,80392091025540583713585837174522012237155327424904,90988290411522722842793920141508222347732418968004,8609116764865172951459556796577227566078409163,658572011286942022388558560509595441673978419790100968,167502200840368185860295686196086323691,167502200840368185860079440819627014641,1225162753520471738400237795981076027718140,295005646843743204093344254,194660228104317048376277503]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 266708949463595959972668941433675016706949727916410777717912312190366781617305727197672879122995802677283076039118198734418230860644519849822435812531805187474262076919541147222901007632734845860849236535188147186540760003807725929193479511371472566205674373695020808693270844970934464035405317879963818345217653424876520221822319780120668257622886352421592787912990408229763629019838149421651796238344472614140185783922156118877002833139091798275456807554395616178813952213460572185722331950277498967745926614564462405785606464865588858547687545117898594421542728361430192203291179566026023636270662247284787888502428118602297505300809177110346438959518099954129984434440435234088116378663014714679537514340500192091365445844324113911462855506059944256834430771628874514208104373981827008950434697477620678656237509944392903986495515894487519092629233034805604844393376892651627182888581185739373885763426954805393114129783275371562701118770773833196516718968015472682105341972768767255347662929295339210171660356840591136450617649118445737898585254933637952052608331231968428161089369145945785143171014926427485504813208217450192157970651534145951227483060045348535464467357962267423507190182243785718168725137500781615026092165884919547000798188538049016716757552448616915787780107417635139506085966193785393335752243012797355597382471837882309151306093459780104088083441189855538431492224469295697105633332880993192878724306878563319781951941942062844278543246280804854812793291573807659865782347900323989222534617014606015763107015741284902088149960013525658154662947368987874438916897121255339749953501648913558228833546574105986661744323578774800287330627712655058024049649009918782917870925152470755196103224079652323860259208963294810304792154941800677935401042013053652415153738729104511571855442933821176034362169131927263805993168539910302218886570574046362794741264271818902935346869602975212070969544832918756757604342192193399176059612727416382267848474554160376008683250679949847410178239583602958666533443793214603098149956205622540490660717952517324794845632408978240891069644067199089471878340456762393860535509519389734631152454599360522502312486994384816476437474117279103483436029329487716274843452266797737550169726706550214850542228889190478267465248135660203087180623610567511945232850627052596547703145426441330135281581655583931195598967971118593638403335612882486048378214940490392182760519099426328843034282794057743905410820488195749489709829420623470254774981823704057273758657103124399049312939486545157533462173731538918232218329732450454642311782474699511972015086125136154761463218117171947484488916166486206388495038340770883198064713180392893174831453873553685850618000162097003968150389828)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [37339615071783410514531,141575520350340156156593936375109270391,268413411711560619584600954,17525992690126003298043480203377534,308312096280054001072421761,49017201531244898249687916420012860591526378587900997022137223,301051014243997462827776904,2139420336602033732033748548492,36750112053307322612622,295011697808224134318668687,2179001774795568617424694131600,30506001942105612290022095569304465,3763488853161065929439659834260,301051014243997454774680469,110876408726,309522645737434884141366167,3909566521305742232,3441099793833671577,3909566521306528666,309522350517476503427234715,3333000191993854877,4558164037853526942,309521021829358088429124511,2900667845796969376,111946939297,279293744178296237845068707,2505885650621626557101383465893,116243086246,3441099793833474984,543216461888425,268413411801764561581718442,268413411711560621195213739,305890702523649436389358508,538817878440877,2139414284149948771611616132017,309522645665377284733549490,538809288506291,1822466579672259847426824649654,152736556182827011896477696010168569419336030370743,2822658050524519784743469726650,525612734593980,4053699314453068733,2139419128709628192471013145536,3733769825604958437173826894785,2828601454055209923,393664624475076,3477168178373082053,4630195248981490630,94767070151,272039746142106232361499599,115170393040,3981650504697396177,4053699299419372498,110873263059,77050330068,3733781915305984538622387305429,309521760131528172884671446,2466271568035752169513573989336,2386991418316611182935186619354,547622561397723,305894982708713084797336543,30505942512520507606339600282041312,4053730104537201639,2525703575124884535462131940328,295009779743183624014019561,309521021829358072054561772,308309292032646041167412206,20771713123204816301605542233127920,327668424653810,2525699940082239386080355630067,305885979526554850129722356,3763492480381246631094869965813,3763488851832684163550658051062,3723874771756413820453822184442,2535602259293131199588933614587,301054408372735064688081917,309522350427347330101263358,2466237715898202872536444746751]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 92196895118468356098039247099089675892972993953366466167449942017862309517548369139998740059424764734476775690230769389919137635992412583920338286087762041309023772689913221250542210552446362948672838421229421638603012854500947501752581007173966618253444019694922335093824556796257912816146293682601970555572799235165513678153273978180146258513609817789245708843519692097992803507155480283609515484868067874752634422092423240511679617142568855124727865882127912578597952937360968461458456117777740953432463392253839432916064966312784218572442050179013302979507152417995746463853164498357290989980982950751322509278313031217062437093443708321030761489241247255306351760584880707252879588007001843626636710433124856408091140663062192023981392782727331734304719448210485584389373442851492157805006123786942978912009070496955602688848326591675736064311545841401466751205538336768502003576406415828704303131986201631172730032818779095290025132170166372933608471164030269533314610522748225737060462223456593260226064126204628213510063467911882017558259073810014785751525066423931007970055768573123565787890045779083485248418737453227707971653013702244485879066240089838471683981845171701267668244480551503456565215463430706254654520961828865480010483223401983677035147606508597158409606051009035209408136134926803057695850615254493640272034252339165858221954599053765285107059516345504257480342699899853950474408942917056220144241770714363745553436910194104346287441660347352979674898276783366625256668969778619430550945445439430239811806579727426951081169611101556314545840713614818233542782207491495364144022074078238000332277656480131668764421693931354113515489408123198893101113177692539229852608218037339826254063007988944480040422720450836484917380189364230589496662993316701150996044928984939048372393505478950471539345623522016722367371423987102099635771394163099374669041230171396146357491749365686931436553554492192361665658460118263800860620910974023413492761462879959890905085727372088452842416298033476154696804888993862969154872823890217205674097299087263582831620199534125216216069501851614254230393367604432845844479031144507673940986417568918040669043472289886704056914139475494391761511879940053702952540459553995054731094222680732317191308702630520607233143445501043301994552672498060530671667201120275263605682017604876811928184507470992223543855719814756735132588603242149221508559276918103117680545782940816399793398396624312085646013688707795811905736486786966783887968458330207784369440020048416540058505462913131973687002710988144511807692981860411179781813647764470365690294354402130617256663623344829164750470051984720914172185975068794056808229670359961645556415877881423704575504489048803873477079044325105200727860183898858936347602932979464426317268669753643045167114436075534784837157082336249319012975445268594482585690817350435504266300791471047320293417440540824049375184664233313154202427310597554758422560609667499779830327780559141038313324167741939769133341809946172173467432)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [301054408678979835053259776,19797543371422103634332423969356817,3763492480381246611295070239762,301058836167914263832050707,115168164884,2535602259293131225977212681237,308313423688925805147929624,295010370147111160102140953,35569466286038946724891,28558900526089675608296515823451164,28558890615315806407566541582220317,18256347678913287934654244387077152,1125508632103991030462686182256869025419969172814445605,37783417958417406114855,25962752096817538851017276697525290,2466248598445738116050577996844,4125695326173936686,222468621638926662837910578,2846554257901993011,3723878398533872664338930383924,4017683700299807797,2139420337929586730020476238907,309521760131561166825897021,261158970269176840963734590,2060181287704392399250813893697,25962752096817538833002884093721666,111947463748,86177659973,696981374102783336584288512231770889927751,538817876081736,4630261234711542857,551988664089675,305886717450398385488673869,3405132584231779406,4630248025539624016,301054408372735060392066129,35274390528624593091666,85080409565408419409273415886410103891,3723878398533872664343494802516,3723869935315049426208776010849,28558900489821458297999871284526178,82219102181609616216117009391727182674141669801079,3763604910925408868345191480440,3773395996563116707419159280761,298640689741153570307325051,2228553220534314620686386740351,464033369701504,3405119387944762497,32470161110855148256386,2466237714718043645774659861635,2466237714718043650173511974021,3060342538067312797524101577862,253902021312825652406762632,3763492480380868238557358767242,464033369767051,227301668694507496554773644,301058098532389076026014862,459410703171492704633404559,305890112173789270858415248,25962742186043669650287302456294545,2228553227175755047148752354451,308309292032635029942910100,2505885651211994240328923135130,261159413819881673613491356,4630248007016660125,4485992089236028574,301058098586432271553445024,29517763210385475910817,36749247195020614614180,301050276302176912354688166,80427705743796209186721612236208454823,696981373615767782922593417164850370854070,45677323447882897803023700617724596927442209619157,15745023091536398202709564798879574753651932381,2525669720921750189614031715550,268414002115584923433712866,33650464503393553628387,94768250084,696962762638974782829834699979537490394342,5709649634588562268607797672161985380414733547,168167706273830821572112055185643945202,508976661703661302822223092,80757600544266084901756893431337685036722810928380,276875892503018377040215294,2900654636356615424,23762162853617411603714,105505996035,10223433859156518355135774653365509,308313424697861878548544774,309522645521213707139398920,2535607095586705494855033208074,309521317409670403855236363,472846642593036,85080734133502650473727616095751126287,1742415213866376141121909435269780821949718,83086567383553278262497110602514611483,295011108088938316237159709,309518217924320462598323487,170161711527160271948743985524848082210,3909592909584809251,37340479921228655148326,4125765703511391527,85080409446555291025315261403993488681,32470161148255189777707,3783433712218764044866279128364,37783490024808610938158,33208156686498232384818,4486128434318425396,1554954245900425709772567887158,30830500685096632955806379701878072,295011108088938300935814462,25475914766627096899847910121717058,25477232093217512236695174521994568,16771407327461332594139393022149968706108177742,16771407327461332594139391546356399613815602517,272040927093997319186136409,33798488866542830009695,16771385549389606205713556529441638531110550882,10214966459026624975600966478395274782433787258,137392037848919196018428872005521506458925913652605,2786628019540694340703210859289918042253728345480501219596116789665772504975818164,9318321265368873911149021615724841558600435135439221472703,30992789678531565876357098164436416,2387020436816935488611519839682,1306833844408533277612963004447379300138440,394966294112930732239924163091002919987150296608014667810114518500,257530865419563517665394161,1393964077190173596047091837218573157547508,291385068013400438760291829,1026787493574709557215508456266298907619152233212792799624361923247109004480648587582913789436,1269227949001104600003532070144388346701824388720901631]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4719178830899513001606450028395691047867948971997454028514505861864773906658318716518529527247406761858497112788390088751005897739184030357803092505593397289224192487668684477244411902014691861001983358976862810530209942882000956269797540058461836099773620076697026541556942932607884647591896626467042942176363051110717730798369753473086363694648463110551554490816222269456627850082434108545596479646619944989060490683236269926866932833949981038146440341329667237922958892682336178499554397339186554388392897115162214849105280557284232631271733501495381199836120115239455495164622244237600393221741985725203193032399662674673680049844383118816009800563548010009177328033391201374923143764111027980142907282326469580680949379451745218840096710329471976150695848513597128475592571047036271147030190923460561105721566190146188221128442078279096744373759314285368214031508472148247438675246218393377286600087790085267351242090041751627519519803330239574088254846072356606370403306412547892699117522507717026981411402076112277389181690349808782271391036715609892983504574053260102935141591163803543559873560841791630735326071144838272381629445555421159492405532900369345439170258404293163997724275304975529560002571085226029945532604227022221929886682421925749409664130529977943108950143817187847307642716950292679612837505936884377424245433899902226316817916919330929318787500916683451562391027151131138602632383616254676538404391754013761848805354379011157571826402671358798522667330586865616378183461136672378826237230550485670025735141689174044187052017344376556508586118139008849563344081565195711173635488451592076151991065045710569206636374439843057358161163068377494672056350585971650564092230579780333266037499547042873306576716064113390955147884426878804083546356572161742510830379618652453307021143375268518866180582714365325742756925833752229993177496494941755663524034017586637157603975240312671968410793756614642033870620287995627787917883323537316457295241442319101312910011755911739052107714961084474113577722058285049492520896317296197988877682572351356466832000725397462461798718669171107345489141474436150447258187107104083752208993878168362416567864174331610517481731858966286797793533925035264478992710288247324775008106786112371894981113248955064769120552873925405085978505808544962707549390983094504708455002477443022295406191382166384660396723909813675459308640244000585949472686755387623733694075817154716646715468113228085943184455579053903504194721002312804808446569263760785575877429532373008722008369790587950645207831731131771943189232830231420622862405499687522415339901360280106532781132696135953666215929655437613247636677334655403118414344254864120213052712667707570444771540321600304474545608699992571235462942442857892692276783748696020718238397520725487465935878758453557712053950491683785899265117638065958564335385459457854361495517127070572531484819011281426845986066152191763610475558065954577866358805568876905796669550686136957414749247368699670500922988332687012401806140311141515328801525070681639952976320164790713145668935378245335258619983032960179837132829257485839715741035154488131772512404790059172869751433730462223760580568852927153478511336199935333456637087694454601846249720156863372796042204070782226659457238827116)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [199393368086580535796344335724540640851,370282922284090497496018157130657421609550189186111753756914892472,1039985999959138827778778063984535622303541,2535609509748473419229479878455,37635573774458804387641,1393966072005891313583303992896390014189374,251480184870609704674934591,37635663831053085720384,20771713134087215055784415351226179,227318677565578017557153854616320655174,302259497341747723753045831,2900667843649486664,37340551996411657502540,3050424500902124420003460693837,301058541002001273374523214,35274444571820121538383,305890847719349529428541266,102822362963,696982703330798934589699265315005591994197,2436534410725430145578361470806,3486192702064917774345849061208,3729330174547214169,472846642593626,1916598574063458259509621684160089956564832,4558164054496526177,20771653705711036570010122649648997,170161387157184811581522937942890004326,4486062439458422631,4209277832177764939280869244777,302259497341747719458078570,305890848944396805310431083,163513948826715592325604758328233836400,2535609513438380744113234329460,35274372424054317793141,35274372443847674576758,33207039987321870991225,233954513109726622583165178580992704379,30992789678531565876357098969743228,85080409446566175637804836508893462397,4594223630059454335,27747218134252147851137,308311653612226236653715330,19797890041791246993900453969018757,17282167936557123626912830663573384,3723995678507222218809292898190,2079954478262363281442927656847,3723877190198438995841274101648,261155133526670056931213201,2139353838155034741221621415827,3733781919438559667073520123796,17281444933634261715526251930861462,4107742508908593049,2535609513438380717723344650138,5068986711073314367085943291737761195803810769292162114833698296840108,29856974738307892383735692444319661,25475964356764217491943253638823856,3477168185889275825,296222099457449857416773558,18256278286563715567167150199848889,162847711562510269136046826814946328527,5122765086998218312664908461987806044226832033458080749056473933987833,1125519228213890919535491662797967988045112220917186555,29858084070402849400071934160945151]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 199899683305041187644407507341396790194493801160005173703430295460749488175708988186082687613381061155061019505915625827425401301207898406780329599774049066839476810305205928702926438744201974160754482555641053396473647786941397088083738644378706270744486059671463674452975829549873217578251234439943770272355662605670754185668619988907350706656140227195076049268317175354027403143719217918347891725307529775835561837702543520922876743759862899609337496544078272965525701245802509243128912284380314342475053568001594137667793369316446969240795722422152766566194854405807419858926280023494488496453548894920883062044518132779748144043089075107439924003574340351533160772328665764083867695484373080130232368708344504013860252428716763973748994223661726186149157408909687079597359001534443753296507386254146889866969242703798292405560240509260093334014773563474312609199791233277005413671451593039649307074082825200502913604959797027992380804735093899544428371392462886038697558692589881185439888174479624490959020717386121665099105976743757873824601461738067918571414592705511767548527271992027186679842587505195830161712347835120483152928578692194682610336609655315797008616519421166556323883925921934947194420076874656131954964255081370655333449067520773909316413475687312976092417300227034563450696509206746658802492164522468784259273498719185152134487056390424995251903954714293136678517205568673561170991083421861623658632027125424009237330038615849727592524526718270046796118781208331243943440140050316405986304842395149969975558166352612435794819272387860648064221104907041659891675439352719359682358018184401526998384581533627031782827673776644339484629742632249265683663580676852655049054634769684239047074881313163797264279579808438696665479578621701755424020484544140723858828802931403739196694360387451115098034473915962196812601736093644673958370582220201573530716602287051296349633395630474735289213028595318479587262604617683270527115927551253286312388813739448511817114326564229156679615323269798545900071612048472609368854327286267436126178415857120725178830123071192911789132538294877233047862204192054101380755119933752594491392546997014456204343579781376765612707125415535674314497265743466746054157492329370708686712972579983061846519955825449671672371731369112444238550308333884194615771711989152472138528215504902407146684753036635325642076315221525427030508160088471172305682788399870503617147573874695569626004445316191133010759834251831779573483401587991095482743586757929364697483389224507600990984691669703586511506867767979937070513676098244555415735312305791314609062572757015998499268329114105021448974411415864408007485940004998514566837234813415148515260693123722968135115555759144441686218739330295978822552720280349128356624063897011034104901459446927044239532920928068940772054132384141080841946496612092355309649008014296533088553677949039431157106660790268427512547861691667979994750716092581407408785852)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2179007819424666690570567663836,1040026541656399182956721675187241188245876,1334056433762129043100567955858814539022754,2864621454982070693,237277583079410889398664550437978128812,696981374021653717518251031100181190558129,2535609509748563508813944897970,85080734133502651802055275002784924084,4139817788514937198574881751477,19878870962962137291541233635836344,2535609513880561791650951250364,11419370061872261640899817294064238734451950024,2535609513438380735317409579468,1043089252669612786221819268628206046322508463357273754243186084352074728512767329661966008827,33670226127576358602827645976560127]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1842458230044247111167252066205337246221563661942432010439067161162015632646827074109009217494369673763593868696188146679135910578497747948155180768926813328036505559517155552823869037233456090537759230138154515335744179561391036544362561212855126250603433689924481656708743045131670095852720043278866212819681269715264893652961825575857680189329185121807813646104403912283898170602103529420793846209015920391079922484866961527560695314434706514566225401933294338670531339817402737596389398108240923149065641620896195282565235286949332530883198970038042219879804919262688551424018610977836203297351730450899382112025246126211409292939254722527939058934970643678982318679657928921687668055556718550660822873358447190645601718113483429415660351588544232643887516437107949106111185428404761974784976521546824052872595582406329890997166163078694414964510103490042892088769458954805020679802712219237576292231315272998462424289860556981749199494673535200064398804197947337666085413743847059382571376706861935938371058579818392441798125943805296273465202864297418415652036747641448491569691898564342628984463081958486320719575244170969339023915745046758305346274474117065984250344930943657605927640192812661405754536719380796413487461110835086339888432457041393003575833730378111394202646632649371569027462787997969134570737686951106671819296950049442329848008421900312760040756122960010946085911557918253144493489746611293826760628315282271748633029255028301849516892169419319572547100902990942351269978640891186998713432164484468649720414397241369689916266498762727798995894214392935621595863837088396022292247918690487525034237031661533414112413130168987280153270943795831177701562803917210939274768366968056044271850610801841425728232333804348843035627136219297414966551511628184599874682527391498952922229235734922971563166252699650476791592268287805229055732656021640754647147627363166954337635983443166070549166852508430292645194358055865462771372300202285425715694107306243291427216767639961592099346778788486570945912410992883027560662844519519919554150851245992907566199019398167906560994351178919902487069069890551471308004172477379621739706890694126221050853063750958088071406586626964411038578954043248513936294219033580811573693889510662198289118273183521513056307736990424989845881480418870744365808890815728582256013365889645771426516219699083230679589688633982294605788232745754845500886006304986985565726947716130123978623648816370038417141891103047961002814672758181750528220886564912858896953442480983826157006853982951795975194789145610013619302079492975223638064288712397304117548320852107510486730981958400780782862131809154094479137957721184747743803838669668360888846591904008670448468615192653504410314936816804249504194832238239476319403499722291215096985160196)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3837508939080614465,265995560126508718927528515,272036794086576087901061830,295012731618618159744041691,3525801946881099906468214358750,24340010744287881665600222415864543,11374757663827588120743693061741708599483319009,309513495017317664118588130,19473341764272217500552294321603301,278086736225526344729150182,2535609513881156660471224091370,2505862679702257599573681390321,2416730996873926539914798482307,309520579431803472500278149,309522645683349901532939164,143573987109859426783292477270082634712,11374757663827588120752155542479011003706262501,3260969004756780006,295005056854177621121876974,6277865082452890716966583544187579414224233104113197302783]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 4354718726782804367577604896597459707271706015518550338275775071904636757964157463766816605406940555169726531061758732080117209749498095351424400585286688803797697844434612456494010270909666295408050796751400091071608275865243523090352917266016857019888061942564079043652076026644943449049917420605592199648655791309123655638197088619766234150225806378391900455880437559333811870906024615009569514335606659086219753732609699414513898203523360988603420212735135617536515455784099657733621087022160530737576693109401066175190534088107358058127116722899629758068094247705752467143290249470388127605886478835616760644756409277551961009124085944140119260168489685957615742137482809611409361701999180101483315902459305568832774585215184169944409296459879061606443240003288684357413646940896259207210687943464304210804505292307038779474895178332044970064251243280420118587167598843169941080121551388482632389137802149564263628173350794893175576399070098732926223095995431830547630332235792203346960808475036356923473713770919391097534660533321820748384153134622028974192426619720563253520341882369741871698258351627939055388286828624161214090880734816767297742003926839355789847103417394502251867072609042515083620512930642205898382928589997760218788982731437597638003434165964815472686366422802603555712591347160027816013358082092028934217174250313226189457810880607081089929710234651664345079156075183449908115384573599789362317876199844216740073157866472955404102215040063622204522904618327298512657669275641092601019136057068027024217146209143479181628823312753371992085677125487499338757688615003547531776993679006251933871234586865818249810537935287702613956739613807863749693362986659863889876266618778661104070295830169907490447756032878174525059718818133815667407317933743727352455054257743655176500244276963797616899419856585324638471541594176193188721033119431491059660550321126384477602908029597294933761776945872582541793537641830684233567289738877996561745798493184579771132128721952526982659657573570975944261677098563435012128906225976120129057618059801460080483172454677069185113470427872536742170127320724312754931379913620370522322070688326198550575413265516705848324572125579427149737490205863044243001697818839143394972046601180385695498805570807212482056632671571705592012157335773645085876946985063769527064027792363571211278207537811760249028199331185116767037099053734269393809640692873138325605951527234961062834640548233563231868888396173505132157140504747095607092342199416122150875082893807293000050248705548379744450364220076963719697423020368514379558611864512858293707556743390434232057704682560688873826297717479378334332138787349082456858991002270092985709502993183743389318117862963151367789633828405059048041457242428749033085360851866874931386913088368573972050308338249711412168907932038432878913809684996)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [37635663806857926165515,37635807867068273148940,1388520222635203628019437236666790878266446,20771713134083672740419935598298192,36011359356102146704473,2228553225847157128276899808346,5709671412660369677701887191893856704822559835,6423311598550435232545209456174082344277165148,31879757181105272931429,25475914770253874358691797645837415,2228553225847193157073919132777,45200429350180059319359227246992001145289327856701314941502586,31879234688781707265211,18555613971247211487010452786793927653337121991,252570844993723508733944871143557973194,1388501613280131897320932553352704697353425,25962752021863695313028309580301525,89161636388681852389971942795123759266654010361048,1128513115656149547521669260328633063972963357056582909,618761141823445106982210535533866802511200255774419347151023359253,766340952046313091216270727716952063055630557314696633,20771713103860527412232169717482942,2525686645587860659281306338753,2525686645587860679074663122370,1393966071437825365387176421834016080840141,308311358410295443220350414,170161873994446093104884662605880509907,35569538438201992594901,3333000207026243031,2535609513290770745133011092952,295011697790203145453454811,20771713126829232270789476226221536,20771713134085296324112199046677988,4594197233455875557,20771713134087657903736380098135527,309522645683371894986720745,11419370059213399892184681947863272733923821043,2812770241374834219821772391924,295011108016880720856892921,1328611916134654197164888327678683754153470,295010370147117771401086463]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 55505308476755657067371452805092114428300884830676101112973675589278033975216892517298140813405096916321751995133325622583128346617835222486599931956406879993340764830349329331251593441390937627882550812986771383980378204963995675744437392122073407424475695170268410421183174769426596006537636294309630622948094482962927177924556142045731700803587675886755848989596632731165249676391453476024231263300248826973119905800417480929305372687076309673859832427838732527868370148737613772267045615866089466279157326057271558368794235227442001129610561630769428602175721669824848638051121586691118845827973229457501225207138798253830505451568880524956933363814451867808670281326205802208612306291299986999641997036751758981325357724995308220095448905428572176167611679473872961106240105340014890642435469922757887321792672481962152588551914529568809826626830315448171189576041938011530901683650224798045915002462487524261684430337623777858102328755527555511506576642726860079800069037104228909752857846263031253538830178085911984127249359684793159942053143589008586934483457729777392361180361657936230140515979259627773113348466768150498080343038163914644619300575447853451673627006114368412591977514396363432125011956067111467566636686677280575370244482219328902785848573591170300198726972845990586306461983748741610704893930334750605498566917576919698110246321869385763636612175139600633675630109979687581164756017135782834034502576908121293000949468401975030649137807171126028622440754590311718652695470700573841946365666110016114276913040469160199713779891810220435251505897970845926589796074882981644640532211212331257696063815885843438493969545255865512531836516961784566152239130044044588630872991572925704676400939678265361973854687332973371447048085331090009630991471464284072528805410300251438110734087146080288665255932265469556030681680057427004747334061890402538413149192574803663278720238867926510527116426314947662082509285264281269472005552393957239562848900267461860773860087794128739000106344117675826671721954950971862587866451531975373462031288076387533145119219998206988694662823535667220731955206894728629725014132034676031849282877902019600035146141595908726667803667089346908784844144459796047046084225292792273851251942079581278756355964513888674185503473390964073316775097884176376115976395499346369869238470110276730608314095500604189500911397527390050401345335578827662616360566098302778531244939647462176758651291897145567291316037775919623712942634578992499250240884709361570511925521647264506561493979123390299898996486785345386200868939939586622654782949660194628614711577959619881380988919059495777051172338753358932262729223152659996101156067723655237788984966912719631629265577658489952385041607892652930824202407334905173037897540527040940199409382211488565680121416541965759335359250049573232828769414723045237809697448618515837257331318988541)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2535609512847940792173610354178,766340952046313095870515903514270692843991797963310940,3405132584229160812,766340952046313091216270757427513005904757154893678583,289508496084098653415967956741627703504456251792802576631569376699821750765567]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1079601111071464162545630994885662759967096881881167088436708960813014629506724522929383901280138056943260020361956639087681431041656549699424586667481940936227781994559080213737926592101602530069296889621489723087499651046115070690243482304165424539935768588611889007279574557670683376813360391409742909902253096539562932814964054888071717393732941079175208579811743420046941686193368819668638868963900839094891803391330057042875407866477912563229916886007265346228813119510031168266227023370240477530816863085147224930929735796928918871721299382143414044817984802795505867906907156230339506773623304735013666102892275765349785818194879412514677269211092388933943112152954324437988193122826764294585803068402386092368655300801564627326888146568558081582774151335323186060562438621796033082199947589458224896690594644307676815987638548306732011641386962524394266665835669286780206284777515295395249374866944908819593440371883505250942640066258543401651097265538449017342478593473926955859784331323805811418916813744818134458211472972964958179957318681712682127368302940921880251908719767845855782009053524420668182056865794123871646130724815014992526557687734868250051494264998903274011232117497859553603760037969069048747556595672853942906469047403289914394057506183182224932614025864478561923827564353563981033364630046748901732265708976042334739331813730668698764784613580335831431301937113298053939717213765287506077274366531561545939367750572562949841737067460948774743961920154660173294407888122164864048206594025185268334837522982684040875019710731492987088215931526517359004016897820427951577624053593780039841739148065307254322374562968711571655678267400507606471203825131159421442822241518682809011461123128415680008796463930451020003561649716487185993972551547074808460025163809783441806386871103558300967379907720887566560549864326153639826145770615283970164170181243221838290680789863449916738781188634116560473465024671798174799488886169629929610482761620407719115897231483160726004143215327679229957104026792664920034160351235318754141671761691947857386939640870672528429735342405528459499561379649078004338398994261325291929897684916974679585167550355417691376905307911317029037790418837229164315584591122411966812004242281621038602145462294014118443604927971216719638678696770122560971791144494177172194985841706549419188276683638626953746558921452962983235114928706204653393115881689684663441210056662388799702853069540572455781917894108976884001525619234817032979155678992141409218331589057896881955214345175447982177133027776301142020414041055235288984730141493140887693222013891692384217841162058244511903456780662874986863523001392168912320089480190249292808729678053650195642265988278568521896278887103303995161830)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1125515574459775812213600940895481980455807484165900326,3333061792829818919,37635699906023689308339,25962752079892577412450061363234997,309521760077484973330581687,11419370043260391906675265969251054156337268921,5517642520225549996311261365902186389116741744899548924097,5581079242821672868163193593666033600545699654908358844836570344868069,2525669720331399946787579742441,1225160094821091175939545824829706502031595,41523939371763858928325902361180374025761791937601672495764113672756152560,3235563881976024429549300977156421965685855034809733757071501107022092,19797929666752393258261807511521553,6302295202925606600869160734652249910831099892845382879514,673538883778155733933437276586771028418679950486161790,295012141214655439283833215,26713858069393739008390,3621195402294610323,33797804233620110854548,80757600544274061323891967377606375058472657897900,327668424526297,2684411477176928731,261151591571659518334749148,538787542878690,93181345797837263298053133511252622681317119773161,763341584463623411544134962407398343512364668363622909,26947653301753140593351314049610602695421785737213836225129481448278084095]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 42872036524200956522132014594255613118257153560952430825476541379328825305794668004629373196880556798273870493339456676177564200986258648648650582984238457411812529461083228616953055630959881387100633317289072934558729448365431146190399188876033541139729610431701462069776769514657745938754155506992206427611696494556646479426528130599530161632155361365765822461306503650627534580360770143515491977020951287007187508484346995317548852483404743494519858682602962394546625222881820002312043364466670051813562762916887049546069997285404499041847404479220135565236124690506765795080403299912461859464793873184284076731326684976084880196130531416084615680742833904958942355278474276969314898466957428990901146237999443962815660639179065364610977924167707856360005687426664934139541621707696221170103142407061372489579354285188054961865209663988796485600828760344468659622118607494572913095530231752293341084994273112834409988819131596096557926773031815196982261580027577891635799555167418460930080461962558040664817485932800174343427467527325724629782321358086142051076362245343856416926027618879134279270085036668544970063546558715689457678313977831658956390728195642524662289527101001369360988120952844542845866702161159694653702886365969701052001277730973440251481976549423571732935622933857129404336356087140550058770491952827869793936236918533362889831698114577089013264367938157590923136273362411347028194127314936216166958121251647451472920675914629708722801290208110467806750266970904989094237176606250540080181058336830813093935076123408713446314806334722189580089411255656395736541293309344306053135706851395249456701443362480843876432768075607599615309518018422974700618280652895249878933005221820494387363995786247215178004107151787668258936022251040517007399909531989190634204738143797840426358882179959429527476483382199705800872457276949842334366670301739589018601905983532841802425669336625384651685975895620076441502093963630212801499274702847592400677865598586311297765605982987920789354627604997842214020118642560739413806479307687447012246115852017461960055484423743773771083789292002730924162306795420060662446542281362991956780741643997198554417371626521193581363006812650525383582024750479957093290085791114677969692579835781020809335897388746051656724830302612985770655936960485902059660275380484558551466473941706073297675294536923179010564205473078825769301428327179701408388118211530971876510679744212244961576911382293886400509583662547178931119433025193292553720827671117269290727567077432455709074357842664151667259098615930585669616783368858679357088134594111464353885824499284513453938916991253982115857947079082012661629529527712191740605422051137276838821972303573052663905395020870240918711722775265430963247384408191151530133793838994277983791413331820672672119753792126191529340157109565361494605)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [36602664210315654482544,281711595204945775912864371,2069037098021378679838680594260784024799874,34831632655246777535212,3405101791461591789,25962752079892577376412467714378479,332092512815856,93180765913121905446128571988174804255641253858038,19797969280835569518417393873242908,1388501612712858208978213655093065275296704,151276303452568752868967935333794168824861563669454,3723878398533872701730648804304,308309292032646041974295506,5068889622286989234554138610756446949546320783771213773127208132561894,6253255347444909177337836887153986055050327720329073544191]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 35946953149131796553547121300327456022446657063178907119250720077637010218203430267355434243869656108649207422786034673634546411777321563427974279998307143251763301962928127069242307966260473992393404188227120121263601803632090729836291818100684949828663881625553178034246772327210469864724464831286139286711037672852518926759671532965364953427921129789867503395210465283824859364197736349901556916432621732702605438092295754190587276160075558213761466397514029476245251285013890950267497138783273982163648953774878188830841493165385162236972127286709922015624573631809324049079971511500197072953510514083133925394858367393853683343376359425470505542675654866031718558100412700934930194623122887249990502753813854529029993275913029021307209564519675811578806457465472190080445240510117530735032708035353000174637934012542663229661313827747710394398945719298202669445243344175790926942154750477978533592001879576359931049790878843711440719086269187683690574987499004514526443412826195757990874535779112201560881055064718002581780381498388176625541865241286081434943213407388653041819031826920484878496061612301547568479278862451554425051872843463879763520543038694394067425597395745053402656190698672018865430367266705806889627157991301534732689817678878888703776819454740721972621690807455340765404408289230012748944842285017877503803299472827916122063264585856872680308440112660258442528607910769794434980114625674927027634046182823388196071423014488244369349552018361316433303378417444321993182062135974297214076745549162186606065796359757919642716381101683510721396178873216031380112462581034173711601983610532785694836012507870559546939625308816605282090050243629450226020973724762281016207698532216943680546691399570550454119269330204663906116060435884417095730880747296582044755686321266668306610966717278946445996154108449516594116772705188889833852433910702027622021196308918092972187373196743476243375122465784936866803734938022300357275949573049973717417741631342170697769565658730277620538190114335105812341437944800298546342073733872051062353510655744032964897369220956577970844694541244032335739459772837479973322740570023148324059573679927111628774999128822177151055436909597807513566814973570650197188410816823826001659953565054265831046217601592216308328173933339721339266384296968588736099990585870072105153145625471084269815427333314773843170115304874373621773047299122743645310772704872773893664709671016343234947809865173189370705017623233558039313465721655373038495302332294593457463141486485830461358171602993841375896575387414634267536472410790801309380780637699134636679769051900009858555485727766260757781333280851244001248442160567779638851300979515621497492750614219908885453835689207742536545177689255691330292844208110824406872272305483316773821851366746939574813403530100)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [25477232093217512236695173716691972,11374605211345438170374367628362277062445255831,33208084960996975365286,6253303239392330488082462118965688155514040889877886815429,35569466310229545766086,93180765891341833062005167013014126253448464846233,1225160094820368181479902754695660997594523,763336834404896138477651100396598707049928073295318461,93547479497851587666353536035258180382998642970054,126831086313102788754094005322735876113988335203103629080787017222657593585778951528271359]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 739109187382222845363461925623594298228530037953351316522641487351211698308155657530086441097325590578548277775210095612429737862425347122416363313261558334926334319402740849357152299751940446557120335439364209483029292960636596307304464537947186678995568146920251065389187767464569774016157490927193039077686932861301119035873310504426219232134649760231855518745411742398817738759894563208717257368445326147865581660163442285103220470217532936868850206909571225137845194718727104956951338900221949683053317476655567799799688548794861189888311289795277928747709724011777953304560004781648549011298198494734404695660149045085132881643220274332435744708271539063868283902283683078722049309335657012925571571055907241319410144303330205968810898867956878575615330058873319542326458826396501841319366244150976370486846349344654233136753676852979149449013100190562998047588632314769480922080517727022746883299328681232810000279190816818018823601573369767393654663359046000980060768208314703386860404029904470350406377968903339418920433674851514709726694765904209496660931791099361178422085568185908804422588796265074677495676127307516580627136048769023988751056388610278348857047356306010116890302179114462615108316472677213566802695771484713207094774820241627511601853121068408876299751363910850866856141196986609881214827787767554293331655387419880382112093392082987192072543037702078725325228538742463386338727154971595691114551080684785132285323613745582554638583929353701193149816470049760697778206795117313928263824231360798553048940176633026087720630021414902809352007225393039003994390850551248262179234368267884105338851232863244318705014604236217261858934582619567769539517674013381896589823824240276200540414463489836295757946061676047950197967658455272166031497411871441577041306120713342071673597976397801236013504063646090560828682889395738956389406460578891178318698404761525036365360426999359216527870542883711676589332316509754293028284682756327834216510262117791019930939429621003831424700244076298392429693402943042772679656483847918600020115251837765984896924793381324525973401464280544052575177310786400131342104551858686291095294715022826347563704544452312820070140022443875583042411604738974224939633405143786924316062826032689784349214122250623521911778570078178066759747814071595871948893512075907027019884311173004670751539367912592777370577832122050792320282617819753297275344029745638582000368794760286033345884307446070619175041626312029212958804282614585234747159199644648093405404892363654051493238324158016269094397168901205384687623448331244685766155203258206337744983455929367270383753690194994585561264027096559066434168169192686856484001660838649260541007034161338347446747247982150306158317568095330270153515751402898942)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [11374605211345438536832424550685974903604268579,236971303337042981392010788,30506893262560675186602127021329957,35434122790,464029343239719,464016995143208,36011575443127452585515,295006827147071980487462445,3909313615108525616,3909313611885727283,295010368921859365391846966,3909388382436478521,3909388385120898620,3909335605878345279,4017421996933467714,2720464469087768133,543190959214151,3909313615106952777,3909335605876379212,3549128999011896910,3693384937729838671,3549129003306864209,3549129003307257427,3693384928871468629,327677014593111,10791073860465727179863131519340122,538792912637532,538787543928414,464029343174239,538793987559008,4197618765568036451,4197618765567118950,3332927621004283495,3909388381899214440,3909388378676416106,32469800785501563276907,295010370038993982719676012,295010370147111172987047533,261158675986180504375545454,309521317409705596817264239,3549056431244463730,4269685152475926133,538792913161847,4269929250501578361,4269685155698986620,4197601170159849087,4197618762345893506,253900693057180352771149443,3404994012746501766,551988125060744,309521021829358071515532937,2792522055609634443,2792522055609699982,3404848873453014672,3404862071351168659,3404994012746763925,26861179837989486841496,464034445020825,2720464469087964827,2720363298985627294,280499716879306876570193570,297428516934245598341320355,3188794843964264101,3404994014356590248,4629973125887446699,3404994014357376686,4629964329794424497,4629973128034930355,2900529283439546038,2900529283440004793,4630107279459372730,2900458905568956093,2900458905568562879,2900458905031954114,3332927624225509060,3332804475701972677,3404862069740031688,3333066162691526346,3333066162690608844,3332927624226426575,5983425369788169865733488952285630182392368382738457317077,3441027209422130902,4629977526081441497,3404994014357573340,3404862071351430879,2900458905568825057,2900529274313002724,2900659049165967077,4017487970315489000,2792522048093441771,3441091004450426604,4017551756753850093,2720464454055382768,2792359320372530931,1862040760768021310176846827255,3441027207811518200,3440890868369673979,4629977527156756222,4629977527157018368,4629977526083014403,4629977527155183366,4629977523933957896,4017487967631134474,543192569827083,543192570941196,551988661931790,543220756860687,3441027209423048466,222465965343991384744152851,261155133346521670568660756,295005647204031185825713941,295005647204097173703249686,27747218096864454397719,295005056800169633320161048,130083280787847178787715108692435880935307416850203,37783111678449780805404,309521317409705588227329821,309517479982482315373727518,309521907705524752689811231,309521907705524744099876640,309517775202445088764481313,309517775130387494726553378,37783219778036588039971,309521907741557939702288164,20771663611648759644268030440984358,309521907741557948292222759,309513052187373504032689960,309513052259448690256662313,309513052259448694551629610,309513052259431098070617899,309512757039468324679864108,20771366387544971171058219896590126,4269898481625091887,3981597727599251248,4630186451814731569,3404994011135889203,3405128185109565236,3405128180814597941,3404848875601022775,212794558642941571084341048,265991427100947728428846905,251482546378114711788474170,268409573888082164520537915,268409573888073368427515708,262354761052225871796817729,17525487604537522976166258582245187,34831632582670418071364,30108635455098540314438,552017923559239,552013628591944,4630252431102332745,552017923624778,285334240503034159461453643,4269929250501971788,4269929250499743566,516831403200335,4305958048057806673,4269658764196859732,4269863279804305238,4269685155697151832,4269845698623721305,4269924872050855770,4269863276582686556,4269924866682539869,286549955228785299640733536,286549955228758911361666915,4305962459794526052,2540322671741652838,3693261792425299815,3188794843963346793,2468265085219917675,3765255598414253934,3765220414042165104,3765255604856704883,24794892297952102764405,24794892297952102502263,24795396701117885108089,24795396701105000206203,223678138114762767284752254,281713661005989285024944001,280502669871779273676967810,309520136601859309996363651,251482546053851139497545604,251482546378114710714732421,20810305314711457550217,30107626648766975496075,26861179736819384504206,280502669691635288582147983,280501489100014571170844560,268413411711666180753936273,297427631382417280946884498,297428516826132819005362067,3981663682461061013,3981663689977253783,481642735619992,3945494157616566170,4017692487531319196,4017692487533481886,4017692479478255520,4017692487533154210,2535564777426914143719394922403,268409573888082166668021668,302259497161586142177218469,285332469507516692287606694,281713661005971689616756649,4143764709392568234,4215875087505739691,34386910944130993803183,214005550966207418919866290,230931693140413786476236725,3711348761387061174,4215751927169666999,269622632606906276981493690,269622632606972247679160253,309520136673969689182359486,309520136673916904034291647,302267762383909433500454848,3152834207538499522,3729294959841923011,3441082206209920964,2416686261009979831313793175494,2416695927988831702742238646215,32173914188796843184074,32173914026069122273229,267204780931709796948561872,228505427822304281140056021,228496573277049315358855130,228505427822291087000522719,228505427714204695943630820,22286062947366245027816,30506893262559937046592414670409706,538793986379755,3981454772028723181,4629973128036503536,3981454775251783667,538793985331188,538792911589366,538783247912951,4414040056906141688,249912469606897051128860797345250070521,327677015379963,327677014462461,327661982076927]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 4851782347442605474936693475060590115822370370254668053789217104637869305177613304437498734172578581144704049118923766865383873931165865040487736534844213533364484512303095812949391480985116677806681979245474034003962065935289840741920864244478716708886355649968635717101302926585345192612287507254187487144125821459210871382763797473421391683816784010314663221656890582204052290522543803356029648342510175386618265408011106154407409206239790346942438342827972337059148347191017530200268472331584910392260417520067267684251335286281681628427026317372732306481796492483705698594591105255476015086220350093020040669946903588567272253010682498688002325000834261658421517891739401764309719492182626168103168146774513249338589240535942185185758790177304944612239429015749945403236374354148461999349554429027125054854422531934086032682456350732570112242608482520662153022120572054882435005415094231249076111365566569107585249134345281838441486453381276617872927966859292556418142587046560228330314490768174186775994598569531503893396297162896920600510038087766545241082345965795840189326844309076435242225157091353710204582296615295796155160987594584747298770043875079947542551545010373572094545331945307726840625647491379674100248503318811470126001500168228445194469076231394707042431376645222682587055873535022111023237638967507504140637525531511592888099732805798764248193812902589097418259960333956543855724847720102871633125171688606720479999869207883158528579989921056601038146555999137140518926621853937523908257581046638385335442042671965315779398235382689372190174319186789318112487519962939283370410145670836579222035852743227908677536747016595631738927539406286527324672116672746103571417345043684459723417750956578588332418896918563327626666912114945647569946786438253909252651583866643087809030490506437916825950040660768222700795857097593426209523514079390323586500875506561668082563654376596719142713692808002194084510927195950899661830351588083211628424557880907676928243266577441638012716646149362068819765646822268631487919189339191451014541311687898444722904722089524547288171526623009019560351862787793339495485336448781252484283827312498457012024556719686239070249814537561079159092361607602277054078274869575014584957106380606843353243603751395014140908746697198367145293929878279206136772195479287074787877549648818079570463967521348144244143207668066295603575680612289681298672866788051996931759852603119620946481351803124361352637673700980007846215609333092844838568782902905540538056426323046072130383944768536668809744543402477033183968106498357456448537301005353323464125524183863571699400254070530422411634108772251468471892702761516834969827051093424377251423986937622869231608216256311581784396964092761626565570538535463750020583119415017428727515508052748275307252798171064713091040385229993542734173777574167909422175279268504326959306855842101954141373789238899590704613459840660683521506043772554294383435635197652504085047904620948242712966215696169631281156160529229708702238207376046368723383714092855910554916977074989642762431224584461893747254179135348456282504864456334802176614527317524101666067673589224172358696084218761566201769033290812400751871255114278859651361876168066944143971214723256240579105207104972810862769371287395834068642446341537768659577699670925537190220535984410700356371285812226091196508210302453133884823369828175731758695629864879144381118738552672328340978966166581282112081901810420534162884860306718944081315824198815757217746453070023552803240131514219122773376139124641932868504804363793500111865137049214759900201092622857905583892783479173080818197216819118100975429701597386982564384531584131326079334534134319415013008459279414719615210180)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [327677014462464,340888605839361,3981659298641629186,3981632903651676164,3981632892912422918,3981646117386997767,3981659301863247880,3981641709677203465,3981632896133648395,4017696910007619596,3981632896135483406,3981659311526531087,4630186444297621520,3909309213839216659,3909584115639275540,3909335605341081623,3909388385120833562,3909388385120440349,3909388381897642016,4629946733313413155,4629973121592479781,4629977519638990888,4629964329795473451,4629964325499457582,4629973125888495665,4629973128035979314,3909335605339508788,3909335602118283318,3909388385118867513,3765255604858540092,4017688098882211901,3765460118317060159,3765460114019471425,4197862859297280067,4197862857149403205,4197726517707558983,4197832090420269128,4197862857148485706,4197726519854125132,4630212839019925581,4269924875272474702,4197788097068683343,4197788104585793616,4450068853925105745,543207871762514,543207871959123,543220755550292,543220756664405,194651372189866627919564890,194651372802360576362205279,310712679785004512639504484,310712679784986916157444201,3909531332636332138,3909531339078783083,3332995813542219884,30506576349909879917184437866745966,3333017807532871791,3333035391397417073,3333035376365031539,3333035376365949045,3405128181887946870,4630116081994846327,4630107283754340472,4630120480041357433,285334240503047353600987258,3333017803774775419,3405110588628553852,2900529283439808637,3333052994590625918,2900529272702128257,2900384137167261828,2900458903957950599,3441156977833562248,3441104198589960329,3296967015181078667,3296967002833047693,3296966987800662159,2468265085220180112,2468130931916427411,3333066177722994837,3693384924576108695,393660597948568,3333057393710485657,402469307437210,402469307633819,309520136673969680592425116,287759176700890805498826909,309519841453954130643538078,4089701713528901791,302267467199971058545217696,37783183744840985628833,2972668238117621922,2972668251002785956,3044796222643261605,3044796213784891559,2972595670350188713,4215751927169208490,3333066159469383852,3333035373143806125,252695900208876782455673008,3044734633616625842,3188920201175388340,3044734620731461814,3765464516362784952,3765464516363571386,3765464512065982652,4305900887143370941,3765464516360949951,4017688111767113920,4017666091199189186,4017688109082431683,4017630921591050436,4017666099254087878,4017666099254415560,4017666099252252874,4522139652303311051,3585298547746296012,3188933395314921678,3441156982128529615,3188933395313348817,3188933382428446931,3188933382429364437,3441165778221551830,3441152570391810264,3441152570390696154,35274102256442300453083,3441134978205765853,3441134978204651743,3441134961561653473,3441126189897175266,3441134978205569252,3441134961562570982,3441134959951040744,4305949251964784874,4305826106662473963,3729365358919307500,4305896475406651630,215211524550189711525499122,1584734937823747352389596238070,33945288105411482243320,297427630913880183925657850,309521021829217317921050877,2139411874859382312565744095487,227302258882196275537268994,261155132968157723046760707,279293744088092273029697797,34388009956585591951623,19797097653767791632988659221418249,227299897410698060177756429,227304324917506126621856016,253896560878381844193562899,309521022027578026697707797,222468621639056406016053528,261155132806010540784636188,2139339328978659500904604520736,27303343091059478253858,280502668286327467560161574,166828499292906827820227497280958910759,24352170440183073263913,2060181287704068120257170526507,261158970233207414619787566,2139414284445511014554293719346,2139414284445529079530338079027,227305210361248067991785782,261149820359863701973782842,261156904197888751336837437,2535596211121753634608466645312,162838218760913081113530497276821262659,2426464033557333423301551345988,162842437937906643575451981415041126725,295009779653006064391704903,1176099611503523782347373273542447033635146,2188940354106518711008780505422,2139310312545325488148588417361,32470161141624292921683,295010370038774063212286294,31879756987588809478487,170159033932141251440337205470414131546,287757109908769475543454045,2535598631334360073257549320543,2535603468218824695829374128480,1023691655489199775858080688823400663241063,25513206805906291849096818748050296583140339189164612029403501,20771623995127216659456479262953843,193440528647535644902183288,295010368723722972020101499,32468071220708540961151,170161468177813165923924059079623659907,288967954964510066754933124,2367204931050850553443844575621,35273904049691459277190,295005056259511152869822855,194651225210441966688063881,25476598186909184560250470242636171,295010370146974803480039821,2139382852079269301783479734673,309517774391616823043772820,2079954477524385385892320924055,267190906818280197225894297,20771663609228546569633141534511515,34536322565486465274269,34977260795473318564255,2178967919116730649118830907811,31878351864505069883813,4522067079435604390,34684058707055683260842,2535552680641041085551484883374,1393950783449644545547652123200559959691698,227316080436573298571631918611824431540,19960030464274294592935722260124090,1916577303738237712725997696316850756932027,23761694406671751467453,265990098719082874792464834,20771663582629964478425108410552772,309521021757291681923486149,2198842661361722366229431210441,20771604179638571621174652308574668,163513948826649093879038051512514007503,295012729672812405223936470,309517479982480116350472663,3765442532842066392,831951323038514323193835180505,35273453658931121902043,309516888839801699788673502,11419157641256910823507812779812837101316231649,5068825432140194405750152369342890847805222360422046396306043888095715,355458715874124352753532983200281161488726585990185069561126212070,2069015164136825738992925721650736446198247,19797969277208054009418049148834282,1176099609231775041525024216876010254258669,25476598186909184560250469437329903,32322586938345965375986,33945288105411483816436,93547479394389132204285715181021178271225182573055]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 30923010396494147692209494311361685746396386646477177280423615425326313747273918947547505115029918643481196908950367984897463921143850859309496082418867651637335131562485876779753874535172612035908447418157773206648747262488664975328889341919096282255576173491357133810595998984092992458914723850635905645464264399020835834958799256253704348267289690953797364440456556882482911384682603954480541425631132819684108635527468260704420431829544848060430203126665707082652754577265451799416986377100464420603109004690126362699918108554787396487118601358911549268433938576064035433604885527906650418341801528718093693002051995844137230662516961583296048178788960802851818270965668933294954596390623054266940373832358511014208875868492652555066769193977519252253178215190785135343938832476185277249762582892489103564963569956593322679455110843488753257710078374544355540342847308875398663211287077241176107639622134298756631003761018174503226360703625347996591485920396394846289479796836095002747040811787024954317521256808266671892037425741386883991470247873762629412743013336379592440801426579519665634201030783042927671951776063846461120704960520576507221496480348758929716522846074678279506254994757723808140062474307708482187970782825072822581605243602304986507263240188117166322595529076746291701807026882432707964657074525163604503115495516569720502246740685946162106451970554298084664475405100085969909542047340531278824769004974204142874504214151945168850433380182795547526628898160346597564811652783019001574422063698080534822720843590309524734534553362677215810341721225030836281329275761958415238985178190855453356080650184829557877459548080541569084458414736345554775260458733883362937122768486259869194280156052294825682537392880801892144115216542460199479805806974583051717730853281485376730835605580936542277641745233465455372355087337477650566888034528526241977264390325510818527820436901357731413614537038296432541859416116702789202112196073328146950291278635607046263610443908139547547353380543465876957557818022603216331425334082237048104743681397695458638091543731277986811538794532677847066065789155639422824084424893248966696793087290210892129119821221123185319871146285552719434329812434313529319138451034329900859103808173589964766987079394178103067003932881225299907158842601908786149242195733958661757691785940221948965929758091174342802510604631394162602204467643327541657533270858261826791977970302291300261902575999673191230955524403774729351488035856798004893430453013095618507326581353000015888202854458319726300417834406015941194601460110791821959377826214737003867218407043780283536102752707808744735444301856226196011427600182692453804197160889981802565379936937653913778262438885057870185013846098067720050449815753116892338870221074477992038421778559144791847627700614976684192996375753174585294018973686966045909670395078654055438684008105563066302424564900351412546840991565588731872637911672719174341509366339704632799126494629155827981195852337428244001266227336459039785732439908138479708464655245530197442615086893175871425473717909125000692554168694776072970350646391271510220748976369551765624912790740177032977161765641707182036039915558445533046117725930433886523887469627596860995175749760028204813849618980278520267208880656454851602873368725726686413853687787538551554455792325912921583608828590866618973071015738096472590592622614201206091989887208527485268403546361655738219160097757716369381834281824849492724447233850723115831720253497559864743485732951962432847394622472188436851651676764746055867751802421172885068010171161354087433168725926255457581742518643179223772432305144917468575207978301343662015419471443948863613308670)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [143566846830050661444664967546720637444,17119185656805048352134673920578053,267202860308439961015341574,2535598631332954807236491760201,154872993189477661422858073060745597718,696981374021534866810227271243581487502111,85080734133488141592428278340436251431,697485954417884961461485133894702537219552906586510306,3723878399419406515654096606179,85142328420151972915783628949142003472218586895359]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 37913450610699502001053711195249910422579944827273175023307482750193629781027371332112565991543615372490397653201120502584863293337662042238035398848736458512873901732027492313218057929126975916903230567580727802778299819395457176256603700079238230664426706097491099578086666493999115763631496748558866264163785459116570501227563161570030357386656399512747327901773596847124115867445407961959726007352806703555969930921619900124361649840857510500397595960052639771059348399985966745825946521780694773220560318395907901772655410039010182081930666675182738218937884491929781600640740499845243876690225666516302970869304365286555986096613696781390943103789641021833540199128798612784535348798795336294970010208857251872554188679062265908158539616246509030644941211494452306940940407041230991841980756603685902982375013794660035351563276047688389363906721197777518533905936571931071893424131553605114699214410469573285015035122641922408328875752164728382354536048366050201884072834989360930701220352694381753173967449794507872793471624146502289631565549867754290748375546242469782472760016083351055875407894034772581056210317671945194283045701428216567996687273342381174282880667212380132511617888680884717716872997482464546584974748052183671106174139236500098976298387905299566565707351210567387047940157243541824815212789224253369662916211136539461186011846540761445552749338021785069018224913828792136345629021939846737945546886565955870204009843690977239484213306737373079610393247894774379865437282466623817600427199549487533779357670124450234938212224667768111763176527375415995767125741576285617313470066906199061694506748112303408088618340277460534963875563794175788758583838636204834192223908806489986002531864106010693511483363164440383443592516597145263082591185601614827383094219447270625330669662793763353996367732877342153202880353692904497828250754053349078338930153969179824914311584268805404816467963266122281156049388354477904160679377480168186214158513434350168359743425998326928624174278804575695697037856088448967019938596331897583647767585237930162372293885080520505690905656768708228061787095436854226034657458569276850808565312140722805352945218664297760084435943069187569460408157841066905875448306915962299180590455597918481809891884722980036157738698132815930762165634893647807652727687894311730613832906456878972991177686488834515506163960726580293410990150944344073542346260822614207945288862049577931566291835430184420864074865463459541239309097107514567036750500215225925733178159160258080603073542191329000290009079732623598849752591700591906169463465639324320025884995405334461688583021538586314497568375602028806833445846600838792656632056739162820094987362153101326222801678256501602947728690109664177933203565598017717475887339109870891867764327417893062568422353798508)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2297877871589615669211180848146,44396690611809160457468902331562058882378998057878739398841410,36454964027177931068484,136253658845193002252525285023026402375,3723878398829110705291095987276,3783299521305050677263134086222,295012730825764712262685776,831951323038514323193835181137,20771663611646397596335467165930578,253228318989209752806616308317693301848,215211524946524076824810586,1465880603761299216141966267484,215211524946524076824613984,3763492480381300654491941327970,227304324917462142935258212,5149711867820810685215043107603707638237610643080382449401886056535143,20771663611646398244932978344481896,3496068412215102958068530697322,85080896402660028639841881043818796141,113022588016,30505962323187913631267886192153715,1214212565989171578701367990889923564491893,85080409446566175342656931329540641910,696978713942881193163225410263440180171896,166173459780890634394043350048433984635,3733781915305984538622388884605,1049896477030808308177187361920,20365975771641299059039754670265475,2535598632218290407782499505285,1624356273226471383263620125831,2139414284444898456829077345419,5620441195983964564604076611663305079492072588,295009779274655323624330381,261155132914114527249061007,2069039090078490595482028491952406785709205,5754272905715237927949358466113474513349006489,3783299521305122719465619838106,28558900489821163078034907997394075,696981373615817339210677008224256149935262,233957190397734095791747765663678092447,28558900526089675608296515554825376,282921554708838226303341729,27747218061667197408418,2367161405736433252528250475684,309521317247553995839919270,170160980954254134046122192900398437545,170161468286759136441944545004721198250,20771663597138697861373962836726960,34536322565486463112370,30830530401702795198805484865246388,11195671072365865904995880461569725013209109685,30830520495764186554722439661016247,29074789135630457394360,4129915477421837873158001611962,1393962748367875472442148667154574142264511,34388009956583444468930,10142403245063541571758180453602500,28558900518836120690575755157492933,3486193907448872413047189722310,261155132914114519732606152,1001847120983877700110645889678973377598665,17526081796417994928203347501470924,2416724948111604731999782229198,9813351512545940940610320203720028841702479056,2535586541190810320817108833489,831951323038514323193835181266,1257898213499503969488221263060,20771524916418241695876078283936983,1393934830117289168279579051821067371828443,3783443383182509027734415430878,295012731672595384574825695,30830520495764186554687263879353568,3783299521305050683860203853025,16770982599232943103752733316568403291256149225,262355942148324517217064170,1043070350561458746264857938936659682532551019662222542016894990129462889810594375191857616290,2925466894808403121084521084083332203915258464650950031795008858904063]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 20370056437632117576020891738365382031446712636892712660568011214535098236860551141313546326005022829102223407794398078591462978049627484490525467686792418493470050978163296596737496821583086585955505652813717186962738108185858650593234439307057217331557417932683268047544495123196611024593174204106985753751494199618109383749339922089778422157085581254332228146988677171222431959031751319374171770157059646142378876766229346205193832758232446477262575180736433259781757532481686869775482274401300234919665623395018371721424956252500015165473188580153759694523771521812425086212409853185393442863632885809588296109612510474930919953403203053422447404351296595128221894746575238903119452185872929285660518744459022590759920086913406828902027277229684071917064181206846000333194767319728130330856017302946553217764741109686348558704325503257820952664883092105965974482041151318183183498993285100791156532097548040599243619989781320041656541446316055391444042790172319790025997043680084085692207849953496804048957554088728449544377000294025458355658776435030491320670474822713208150412361688031554398504754240001901163556235778644097707849616482128040497979738773187462315776648206357224411437176816213474161707144585696653287001600478499330171444550329841377410017797869970334743958869407151106512138776216324866099958867095882302628876758451450068992469846127961341905099603751478421635290717384902759783229604238641865704740930545280521488404944109785700020058559086737651038689025968435784952977479294533494122866070101372509556084200874811421974979621812216803150250046305143033186361291204127988004521967251176419461318998220918375136694277659369199717175035201691592389596624674595191500992227404261207125000969460779222097914376893206406043612191652613927625589624576219031760255170513033519583097466171316847987124485517278098348434596960512967542610131329548266894299081332499533814818396026967671385406561613888128730904168395370780171916805170209840688455196321718440773273289008805716316903555596189360509402947654242585890277886873046302339712806222723343274597296036723088298234387064697807068393772549883167091970523715577573181475920217209198427878531747482771529010272867899964097549279716778960342434612557623421903588235131191134493772522652069980527339022547240039425699985783671729403140003418732386840945915656699720408250116231798924914348172670552917440926475681926510324673132715235080364238797832056547511222178410576058275282103845158700751903517058731113771442885886918956418391225760069432557032354633202728968814253745731351697570943334135158883019371980320050224497644994730099210689049602156947628915406935940513240375685580176910871026772572670162089466751471126066865752505849374614137546743414411255368539658889569049334211444050370292439400673585751799153093047718949945871190352827675879286168963534513403867369550377784501107460175528037360366042221101011070607361836031467516243209027547482560981302588668739874973871769713328129639831628143112029732905630602349997029234617220650249913436223907049733966220474285408588507044853489936615928853859971674592510760)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [5754272906379851915938296678884390977663030909,9679220397535906300379796911529086679696299655,28558900489821163078034898870523528,122960405133619716250739716466392848010,76334069212207016870063307305897438427313888953849369403217555,1709700914666808123218949934679173360441007,76335589549566549297405889044357019713593262335067367876253364,9679204061321241588848583094870502602715584183,1328605927468720335677978780196831289595586,19797771170528532677318195191371559,19797771156016109621097509833824041,374188633863440872349841023265490628566692053995640718,2139398573428091102713608951696,45677323469658309694147334196242329448806766237616,2139382853850444941256790136755,374188633863440872349841033169010942849734253188634623]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 41315511781952857145452483916114093489584049532307887248336990129035475357657374392488601772583024686742645701824304081714096365295371398519143200443185771817567311014526730656515228128014559119831523562218162134778598417744746067058932352575563346060144920970369967579724954186739368247172974070889770082319772291527105003864133576402316187492382380369799695815708047559453603585035815537741473380266227369265731652103500306600476093096356942426150415349000045987357377304294946456259449212936455739865614744071544984057740567124620339984904363805086582818015799829790274116041320020741919896834830943517575134929444267337958269373071224001255197323476256533448809692994945969018252948534456961238166384077874593921997071698081056070868420192003090323245025179715509277174489848007856449301918188787917839217904714279735460218954788947932065127581796985337130806032837895447559653311324939918221824068963995796406872314481338008937773641253110279435148862253890820212409347765619954617702727724367107381475075037864195583301671521565571591247226610026990629725302476779572513709718485845116238681967165208310322954741977102092648961088438437253491785818985813005690318773550423335238923303953993586465392221091893373807568307170224724733027179665994081617685167407474415852138898870071168612508823577548265983845831598570681075282240492361951745839424142468686830000792130598011931359377018811706260700653495982940298172888420851289537662883004400285825012421040998010402172785098139931558241933945840219614982546443556569432299823586330570041511404979347516067622371237858046859606513452634299707046790835423826286909200055216334743205652740429841661514979983087705332936959417682395773265175635554932804149411756661852698138981027317838678341629756285012528305509402683719957725351598265690369199909218504081297888189608345270986633621266762232323394451391814771807634331680886570684619944768321110061469329172491514315090673787364253828955624749306323575608568044848007655316100941536023718867432209440517451084731949308447992467949777725073169528761012509076395959075219502080155602821104839402666551801614687816539108624642438063361704733847288773148874748266087502809990913706265241183214140867293248483307227185371762645496019208654370616988599884622343450465104377962088691397119841219624369155750604052344238366702946525991177016592212375401550502161759713862971011522465255103710971939325019798971800849744208459722210403186823367016075532360647786909673727469271491722509757421286373239940648238697443310799528259881283707747128471352416948354312414313211277454638685791992123301873102258553685311037896415345944983071462471695978298675756849572118238873970859554038503536402286320096826724158477774054005544966009173145605718536939758020537888501279613533782032073645281345481571210318665)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [19797771156017880778713777266513995,261155132445660990427256959,295005056259517751550957698,128983229165866174076626465393364325508516498069651,261158970233154638063098005,680645158951145422081364541113709120084180,680626549759204433259143887814865195260132,1328617233046934563349871148308126406170858,309521021180690184077531374,20771326816993160454655685795010863,1951196625802976387225718544716,20771009826961372542746455079442777,680628543601198110632953243525455615777118,83085918346450797260202215567088703842,2139382853850444818098602662253,8631661474948665881919332854713695024904146763861271009659,680620566610511790601810790260923514902989,1181543461514758410131197770867392488036817,680620566610452368270408688352364324870611,2139382852079053137811956062679,261145687928841642823145944,7356625184948246335426979297019739544435441886731300526557,880091057023614230106048289913991110780682848558477631573747026601313020500219974729496418815]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 27712364267156852597043242754345272893383656157391412600926082736636975374419185579394420907918075899424619786856398416581073124078210046821714105149207929317267072835115075326092939898883257403999012621938391842914974464744824020402589332058649831198062127897047327744096151448666991404028740230857794383941471812619765065509328177822523508932457927462459625410927563584343364526688355995531854712513266979336766806002146629933793949883775122936283253239434927871929662373427399065152203785231738074731009224615256419951258358511129600853902730538648967704111627788032211077390038686702997071617283438515020413008621913038390721124228861984370835730540541789061022523674343851299977016107947044822607255128213946188893015609747008230605289117782855503021008354258658914154247743988742793334099453453857706406859363689419487544131126268216336168014325260722691352668534295643617010402757021522754045790045918977340478912648343277065037791700118016330246408055816443320635476413489091231045845159485304491967864378637111315736883859456139084700509387523250610293169684924017633117390635477364657424368144781491659470723829814451441421616149280708377100870480674832264606213946442896030526039226539316975221939454216252526391613795560458127644868834238122444533565133070685297772188093733088318173192445379218346025459623096160202166905360497925605246656215515301544670655010605685990103537206879876557765858908014747160889422366623704990300020491594495089418607594168158652065812804715263523099172359467850576034646688892112887169113180306556542036050209062385434312835812164833453390532559214961986783834319510500612766739589694177592234462417184293660428191414822834976042997432037831250588153512551117330888288289450778033038502484338477768916820027215137551343394247073180060995116449311690384169650004687985987838092597361131315204641175936039253109380655939905716316091025162743455469100474039720023302842884135982079708552864266914972731821840692842773750888307655947259848703279283190652736749655387091910117833032832340489846053793008671985532508618254778449542336779082703026070396941033614107034811710272943538733094598971303850917510022869538313842531179750440791359755282256644418639754136329180316393011511092985350560538620791224123132022583735586833477906235741242157682967129644266512599443935270849841402817180986080462447871212725086463206553601626255328382457272733230908339801021473186262843202874183930130821207554605108102056556034302364656783494409534497915909126668708422121044409751985543760125519405450058661327526399267721269796005781537145017605237486905421939555097822635483670263270213387070209249910594644810443366794944313647712186111933696966329648987629881741249340523666471573952589837829099707972524665890322923933090994189668907339026325951956293395282518759457960511929180604531324736277122735673)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [83083565260064986361133864293257861682,3763491271455481050865130691123,34977260815278487689781,2178926812096224198437343255099,2535567191292615268062612576832,3549230175824271937,18596551996449538071371,2535603466890064579184571407216,4512044051175434836738620175118982277633142179610071554946,28272033562197622989457363130088304518702427552365888375101721125851388869,2480524096764347616000058696136255910944059525360625502568622290262993,9679525287875614954758092520499918191907199989,85080896363045947382709650666073938935,1393958755977685698380654569052900741798911]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 35300913326644605767157786709720100331528541345171080870606345991498319255503758174030808779517136401679646108054086818471636031592966211963450736453386646348935428740162230386418699786203042766116204706848694815182555611856256705828200089900537555577750554038726564942577534652544470056045013061620466741224700349152645540031760717761523200293252690245918369995646994844799030527978045827156461630481158713239479916429659977657831979087206207670999154513678037542463748804753490600875776834645446913867726845508810420283393085879193730961993445036804191843819706234543163769070021254732893732266883067448285782301937358446220486695041510553743877245396299490453692793701948189023791935016771854764826728248372667305195851802035000809066523014700435709001043898301443321801225543707907990217838933666717105332221885284288878201208597991546973004412109580761410293670078841010396010816872999096591552201594397420639382677893367712838718277063453357494272820577772245957757902974431811134179544782524397000565368709927341526952562746114247868309658894298954470585968342522525869811809839839222133216419023271675423913972187824901846976215536131114003734693432369715631400291442624170765411485167870993006556647748975651509838168578237582785111537970789788192526072374681135212132150258716976590598061706476000715296292024381493630629054530880258957570120824460741755689736151436493066503656316282416542621155232492577528074631506310010666949456886499270445717220517298874283504300310719477981505702753562099729170688912852443886251654624432408414622166418170378756888757522592025843166131836097589171593660477055914441962041315825831642357845372347439503813591839541401635615910955032525024864246739637553941180749184800032511217699669835940675621300105817372542168456386760833490258296840643144942643623344353934760349452149542606174151633432070483192144223039661209546158923917804327382659002491399222704638384825470729171518672649956766533779568544022139886723885003131411669919797768545311128632233087329292500352159985376264715656912693736895060262472628154230410298458459410885774783607758999597286065471741879831571557668007717844645476350740954095963341956570636479047045230542099446980708684207622263618498926583723467964904957663584063107511948019976736531505390125120637146165023130740200146724533743814374671163133356590631925368981761721764483798933077743378811399938525262681183634672525696312587115114691936079308170464954033767223823271932906995237650741293236670219755885502899594755380193438645585269161549527239328097331056482254042902341123992059657331410171190864720906485262599188859829544897478599952516584549905403569051977791201922661965813797022417242868413290224248796858742201432917032449360427007265679263855729002588953802594722127300152492369691057559352978719348)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [278081128415299336834931714,34536232504480978459652,390028374149400243427074625913587537397118785465995389066546044014,32468539656637070859428,35445607746325854450229238430531578844671835167934,691534195747578101651962115835123359931602,85080409535697858466352200908467625401,15254035992299359008612283017780690,2347417236038132338854605053395,1181540803058766840299451963253271927348693,1198462580962195445604309556695,261155132878006552507342303,51428000931448484945980947010559615356328551047492255032860159]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 872349959895103288278301562336294683123732622870342896351018139869621037024570386484622515774720341349110650322898928224695896278450383956207958485467305370805960182035231411597763892992287876449996784522382011521942952073895839356142167135726722257870700539921580063909476287367046106195078549790952237855357502295827781764296022913530308330908476924375084413854986501120308177919798178375049893976515332712902019448319243641747335889955342239565250369138476082829386031355148543023720251597210876291107677048364975222786367408283034002379546911105779198991468535483524885240483311354812376758563385122982219052455530988076106264622016229019130991110859568533681434553951929081139096218749344747596799108872979812081669849819302339512731020708981963315847685036469996153050490654601685603797302852461396600122672922606891347581940068402677217208393053259787875417744845042389320892997649404060568332459647973110590279560899928158883406229585240327656189412930600148267431410946885854998722043985410716412334316319397946979722392208850309899790386782492764227177766174843096220132741401042262099766411488936073954923179214343041161428566274195069437722778413917760729494687714620138292575180263847946346582233412886924485767174513401185709581178791823774213087211027758982025193844052886418359484289645221045949905632150500434054755867308387929521105071515695652313144171463445331603309461450980265846123626827814055775998884878452043495426008616483891764431390264291318967960770422633058703825429013702455040751831293246806891600344889023206372951971634462735204091946502280127464787746325260139814031397677685988405048489831163379735692395972250426230194459653253225145524697282179131631194689471963204698026129931330989764152519570256461701995004925192694833611907410668600311358432655511171054718800708564620500821442580092045761641733352384884082678922686812548133300069624646692170865594332583247084435309114129289059171916045578179144962125246477993203051667442806140737765061565872265616023334272837446594451676365308936770602809817089582732135526719036914834596673914230009715951602330914236167705896803535839822848800159075945201663891085724641742004647361156600498625322757514229120147138995052826123042324973143554277626417887444304686542069169009094122119860894779470492104052273157007239774446719662216720741061357423725081146552848454840619093998759078076004286526180303506574247585667762859687851896844936632596479688080580834651832099413093276652497757633384654782418698447883327077912660495915751421632465721479454791705386519901896768101286829182334272622235307412085379276067055590730023038266809460859235981433345251265027091207400132368066799480424002000472868077923086917204960132503063809750239468680716836437474780860515586856916404326391867804100018775098506452890894316)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [766339125169064921934856523704126838155473483633548902,309521021829408666232446570,2416697142818636353835506490990,20771534851374907582130056791613100,15254885853956009137859212679921256947897884452,17525824338742845138919611322621738,309521022099644417903714098,6815523507744304645923025736327117,34536322565478410051534,213351479155282400882130539420792578006,14005837207231804223877458999441037937976762330,85080896155065975563353879781588361180,280501931785632422989291488,93547256446837478030520227552928802510721870946282,85080896363042316620249683705732292587,37783219778019406110700,28041825482103433355247,261146278386880552752537584,265995560090341356329394162,261146278008532001342775285,2535562346734827658153605881854,309521021829217316310245375]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 2008885615200890072750203536561684813199718765250103097626158233024768170356916711043875366582153175611323194106675624459524238892029270258432680130664630245106321080055575368205755160441355416282338519793611786828958787122127589236981532767701771503831207619214530328427829086743445041333644552574540044638806276110084585180535423170573399089053464394697784413980970083540632120002725373531919844216500270647195358838638076943746522063978528657050600561738719998801865951740836823704568501829137339827662514861159935788211634669888861774367978049082882932967339394163593190186201905672726321785411899223277190425246176844705427282234169826477237349265954884086466283871835953725807366811849099054649302307783609275059393372201998220962127934077491106838062415888849025389255524857912254371871538365042781246654723962240604694183367579162957477097123557401243058136412706616126428626152215688725256388524968606103284650552183046145061896071181328983570831601926608994030746138594546330152041766103115041443947811616414990927284046522320823939235985315507975106109678511731890319533849194379829532975522517778680301125480263804141571670613739295006614907999843455778349463944734616677907622732380642294451325962399770056080350059200605362236469896011335147093271579016907135455207270281796355541742345364757301487265381744014927719368950191636311473369656690451992286361974941547545209403051418176785509354329425186287233874029294860952322900667974554109039204297618719184436885259296044551192433878330295076513250784352734121615658079577936040745017905667066106382688114602094880267616436074630227973819482742118264027093275787854546632099294391497677327064619581418980231624604217271584937710175064337069292506045460497238803283838791031852366358323729279588631035535879850199465911945917090640054157030407192621104439474311714648004526487166600404759974774447946216037979960376048680558630897219509261963080827769686097408415666094500493510187666294789543953522846828444652757922399704592334150359776239322962451235673953563162802258436460247293844777419347680611719656032534218834900238267468527831289790185266745880164626074046273916583335718719997738552498381129953111796956290982343541424223080612019610780929285809924657770876189102279968055827804679868489060186830941636918420001412847904918485788141275179725131892458101762599890711522924568527322565831024286926572816321658728362945526791938616922283277915254786724737092037896328579725851978894832171668813347501686233460193147504790451654808671576855475649977633332137272324405414011303601765391464803098659946521203359114099094613595752266181804593846164231075530748812177389406327245926010572547583342065078442105660600676946611033715544592000622275681945444413799674371670114428632706397727767636731661524557570175891134915549525879847130993715444649467747653663062915690726714435051927755667141074960336)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2297877862733449157974850953217,14005837207231804223877463574611881584445317122,261146278368855160199471107,93546720629981966760006938847089824081539987693579,55832525186526099839500459054924455953,55831551630865124559175990000203489299,75108197136802686409465388943680888852,6815374954939590400290037841420309,831959786257355575727063457814,702425888890086957094490004590528672456731,2972677039846907932,31879288692395890237471,1197933508290538046683013402962497831591968,28927161102461859160097,32469494366986883981346,31878297830102413664294,8430139063762243490902730857282773435115790375,1197884991468691897253652414004797599014952,36012007788691680157738,37782895303323702419499,2416724942208502436248903016492,261158970269229623964295214,253896560373899528607064111,222464193916022786269405232,222465965307826231103479857,957856486134071714300851074699984453919584855720615986,2535603467923406563660082733107,957856484840437918709051951239879269218029285444575284,2436527156283483226676721901621,3109852877228238113106425733174,3763488853161210035821708501047,2535598632217677814875058528312,80389726814394734124331319281409637688340629315646,3723985993964836065257055871039,2139414281789306021509197717568,28558890586300848794992708804337729,17525824365341722594201208133279813,3065329343732213905157967948380288297402231739721650954310,26043852017422370636793523790078023,148219307371725046228104183661603020872,15879306736797751089067906475286580788673011785,83083565269986640710285078519747862602,138848231348033062756738031668159888414736803586124,114094039117,111947931726,57998473091917868851280,31878153758901245993041,32765308862096431931475,285339111073832814094213205,261155133040171328833478743,222464193483615634893594713,661562243279934884727559043415087047115280684972925019,1198462580962231474401328521309,3065353291533069235192103559431118086224273634614319407199,9318015921133986359585315129591669371929708405770562986081,10142353727461674522191672728608867,76334069146357599053853432437546459097380883237400176461242468,25714074064432916934615285122557541263723527685246157546741861,1203382021391119100291639982768276772773995,34805872744225563285568462200430700,10304424831359697510227923646308461,295005056259649692946292847,1053679842546887887496870159776635170196754702405656694,1339513579948089040129841248959328083927164,2416681417779997295628741402756,295010369642650810051092616,295005647204031172940554379,236615970838519643366243419429390409870,2139407028233919880201621889167,294999743326995349807456401,31877649287570037301394,8207327649648314559136662459172818247248666773,84416120086069619604328332739973505176,3138931043735151666216069000973023416269466552092941279399,295010370146974807775404200,295009041476857592047624363,227296355059295987581739187,152879232176882277075528826136543387829,3549056431242731702,1624356272192570948028753010881,9318123674726569573584283528117820381086365021345807491274,1832367668261582994059498643661,85080896402647935396644543494500573391,525619979149522,2535569610030743232707168854227,83749153011688825272824906141952794842,6815523507743714133939884916891867,227305209928726561501765853,11419005193427302247268294986336214931514482912,28558900518836120690606541483466977,10142403245063246333712832389964002,295005056475738919154770148,10304702164988674459927425531797734,227305210361142496621650151,36012007784290412421353,295010368435477202705604927,1001871714298265062971765499739609413869947,49016931725203352092250976631277256201118129761164053755093416,19797771156016109693227671639187882,67236212236330223312636839880282683137562991813054,374188633908064148793104107598320257411988522222641603,2297877871588480788506247717317,730410663794313753393846797327318275078567845434253766,261158969836807070031831496,2297877869817215028660267409865,18012919142334065363773543466426826,1208826540965893476169986700489417403687371,89159807357290533654423138397620146032120190231010,1808404685001254170468745426806121102351660606778519202806712404121401231036670451,23854915900251260431000027617450552272560157391612445369744777790389117439]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1121866029327694442144283333592963988532017950423364806787509722929637630578843751764683074746426895280031860313111626454681574133776326797973514206574349965333867909759259513307833957660571873750508364394487544796645788889694632496624229404472219050277907499731665380732204260635733283483299525539819292295737246744935140064464610431181487044024247440539152784831080145268836374047909852876118606753993508543237189229599687274006983185065531567909662902842014931138818794313576500000650724343359046473402618732705268586504017849059131047261590251262743855067451214626990035563108971425025464774777634004699227846702264668271860020104389622676983167148055842714088842889519803359538156717571190510808362483493010455703345816375156572277615112088285212256346834831394682422385742277863797270364392806798393235942712810335472827114367232505037634657114055416691265375422699705662563230273562136980013612530533821964106365926897300445512995677568312221711855343643970737111483974693142943088678908470341333452251439915471155910526270022407500460274855092289435443120479889029299896723188575404873308058642891016242220846319996110149800310652237651273229558916763404954873788785769501697140420946414693134671423794615517259403515028525279891102620855965538861826272573231369937115353118996337986522613901502330067254450891532054955422707435791053679618441486040715389884543606891652686606326557686798359784655003775425758593813607695617951512718373870493555149925454481916682330865950799644345474780104114032299444771258232232474350901129446610481526866011568515010321091619336975036085489409794640600055031194849333690690438340851377721988754416756588193986400294847451017736754779905338104762838188888465536305751945888435950359616483546706973699841575855673769142355305094865071824691047976445119558642067643883448578428837515319986860517130299543847841886052745094453477438189531422026310744217290156638494475523416917793952131976362868518660241098134985180865091303701085852816319946210776982648155473887283781566603218531693745367932539507909236961120913751776347233480823829000749177403551355786492607125294448987655403707165547186070385923656536262077657847114976863388468851626860227238785792062256515663381284827562834776734131978179992301301539613816339650342029468230491434841145322776311893391498759423130992514968690130533882710660405635250262426496165513844444270687742801468143053332069348827702599247347035784832032216198252983416351125317474681969005980745215091159110939305887812268767734104307560534752389834529392846120210762771959065279205640929663449105787463777323319424312861490540915834546775464307815148465189759115933477266095945794294628598828953661728726511714762236253424762652078759738291719835067008704089009151838499670350918030191277090473696020971029048690006266608422739398432034030333277593739356867070340072006298734585877126957497251119350192703269498331083512970126937978418435188338144862938580335377167883959182597597985462226998271838574850350076376897431113455066818910656011536388969684211594436890916502575792906006160152289910203686101575260877928158181430041939291533975761718865688313592069710625717681627538442005407334370835514337510952319319948799041784078934)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [8207354878218545178131289810751354742381896267,2436534405707068896059181261443,1725622548199047166503537741847477016913301505563128323773495100203698,295012731402225464567685812,3289501876661840998760729555011176793111267017294031601805223693050560,43592706596346491494412039106214880545853061429434318374200110,573443013460024094386041809307265302353591070256848610237980971450792427400359112268034242758346698548031,222464193988045187344393024,3138841237381069053262609008049208307325798682963577299785,19797771156017879625717491373466449,1328605932011702754475901338685177913271129,2416724952244666249195367850842,25713387416625717550501044396941168264275630125377899896922972,89161457982700992042790220360533944519643057906525,220752525024534248585745922695068202030738428014259522724293224812712206427001,884165128976238712783485261555521078007599689204898420997775971125807234578036174590539097038,43592706479603201983043946403407571828727132102354893365470207]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 47485303224296389006925253339054922392264388995631019878315423636424720439432761526592522735494604544417722974548062947181835331021573914196974837537376430628326241431257743648519738784998010278946731140484104608620302547954392406639903502470883174900821295267234142703876028222802542468262817404819542988966382032905887008915831574088222308485796413080478944437360044471772402335633407925475146271716871445052804837893535175787329008504236175886602062947236025835301407250191372090889855143365588510586280172292459592720637465601579070390231081610733268517685064241245589081457705712812030449198751972734073943454860094322499362608528482677557947270023311496904457200256585576360057537679848700869540174265580911858429776481471968711198799842474451933275298941524507066110576403084458116821115388547597660741862181737060832664650940301445257820626511743173550410086503915235537229957851365479186098137363574687304396820225331373429434840515242640010357224717015857786295925265296487725384755118379863121641633558838577774843042760983695615216218874473895708298965205640203087073513642130848071837786682720575985778529623065691013318464298664681621666338128820209464902795632378420003549037140090045462481673457352491914976110393705835185662578727547209150705712555768659224607707088465952620090516758059198691975940075142386583407663287204739685200359840404072372219976356932908875751772487499965844524797719018451111756118125207351040061204893742348919353653169262682855825052651713892504216925509795085829673514730593510551901537415583850170766358918695453877127686716442049184951437405883407680963876473856907921981463850831186936537716553846031127671805117942199304612567737106657945857842591904024627531105032048847880762116869412783310616531440467644879756428975228292617084855704592747944714263574530765339098903500240434432912574351026469048946718790786922096393738312008454732965094303146234655365399718012170116477720877581042808237244154088209562430655529913274461889319267881701947072952703947189982370407887783313916359404826850102284814256235347953998831388673140770162439148448473430219266383606400790776925251925855378970089911121518214290412860445258596524793813159209992553355925690424187097524966442620709954752051132822675781799353283239261783507085120112375050014524871621473314198208547162626563898017248794100480800044421539202248670436968598148019362635335948845521163225289593589505655340468815104107311555558186233125367142135222711800094198253064633232250684708057652522999446959387378042634529310400557436363587307911088921426297734686096223523344091828422188534952468610393589749820798348185313639783413362114177738798492548578081280256030757822283036618179386496959362174935401121088519269189501254652459259171714719309543232777053552141146190280681748939068244845)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [253896265442083553451730077,122298793130411750754167777607758800127,27156273680172707112193,25475914766627096899830317935682818,22728766788543378646276,1001847120740488784866825862606004871652617,19797771156013747356886596829603088,3138913074570870296932957734637554816373779071571658433926,3138925056326668545007806897996734632641044965820628886983,2416724938961929592845931701705,362036716709246685996668145850459052820344812406513400380779554272,546548302604916561779508215986482276352004397062790514225927914866002721644216174329696469348308675094015]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 64805247828868855012492649838877481088107092482511402581981215668606607675444416601363618233349024677375737390808217995026292775855741058356959874381587965041899602043357357700510603200761740754890936149458906715139400909659049450724297864921789411866573545843479943105193066524445760679868324717429200378835173784705036123071631309966274486175921030750304429997301894659786483357765395348123120529417971255351724095321603980755166771597041222833674684664998956918278175263717530185398791611845863474051619614879470579376251471040925630602101048278936555709636784042644487786423371170374327401196014438551454233923278758089884864110615631143687783828874406032053288239852243886156038779852732648175423575268573592076127892635261768535779995409031379807175500734673785009751144353101960287311526124331341512312089104043306587376200211255700411419626653036044265123457398787405435672534130179084679289474546032416852840068263329956747143550501391861982302465518751674907458401437383460641246398225456119577395435542708516237033213442250899444267522637681436218623419533036017527011873497860887374245083809195790240863060305791018887521739635587430806402057729047149443282490313223990798023059430321442419516177567808943717182030187291721208600067465754700324431855449626920597330109546817866427131942582453591386003053694629118191727414212718474075690479147968600483416035132807725105391072415681802426067443954158888248245746973520374492573365083701858812719603555529914026906393494203209640562333072979024438390331020340322534130887168157613490685432205680924924031281171908032793829845693412934198604740241495147035449285998688403570083252045843296143178486007815920016369596776868153986812206532567906736218298678191413656481680829543754064438760484356406057733271370819454699161007650378030580260150691933421602219738602176885349791037091906508123344096628222504268582931788537533443927130517163579406362729373263072301255482900970652240246437650663128386446747707332168347055859448715728471076122552604510953707246996396988434562929119181491163029465333346689465329896883634919606991321904669366509941685153966331849522291587923143882679034381322307400255499550651370564571216305397208712782521677891372746800991031306927201041657174619758069355293776471952014244012843040696321821501688300270603589209672827193005671286138376323787097510317263827998922586664965114534630335601738498648553330914701850674120297374769680590810924165575163355221339384664569513652267117345062593069848325183623790261488753666694523962536442992687182627959525556198604563373385523441213283616073255594606231851413236162518444843455216520847137473661710455641938270456667695582533209163018183409919920263080284143993900802708237204470212102513392699571694539667492627436485730)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [178940502578043981342205450,2416571399479159653080618362565,921128949623431952332130739981,18823541949264540235793133170353939,294996200885657632695412537,17039175239502735727575826860631870,2416571399183795575119151753085,2047261683371768061220233695491838727448453,46773449632306319994129817726096437495998139492274,696982703249362258026849917403711425931214,383168099923201940543573942216498390652595336839849956,210649694711257655461300780123138898061904226529631089615765137407]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 45786036205853364995277911011446330868455768972054662283011255651987620100585225315221795134429976513985994616748750545141807720664225768133963914040896040108452301250110430285120232270503621495996716586073273362275225983534695891736759688455713186168296193995365675113168533042097906712475624758776351681665614428586673510075277637038191641335576679501515828811551529924373037892631251749539399850095736127104203466334493716055808498047100122384867507124679474240287252174510424960626201847724680310836688514151380515299430549993897298164813465962817342480782539960718086911958943821701143288178605196409083788479150865902722346902699610951069065524804137606067519805292065330332933067397056084002817851411658558629531462815045945362990965793358705491607122936396096702158564527314315291375501029714752769384057291650629916468503667767002859978172594005468642609043934407681582432131041271716182581123485981364421916912709513051925843895611563557662831576777540423105086673061894097236069275953782930849566531477561023324382046381719515470093035154162243389220268687650521716952124195640837940247287693575219895106279170700651633606743831240462352791034859835278368823769840270950216884163963834742748760605270690807329770927829863360093982895675590069329054635775758016899863865988184871530760531696398890785349367883818823510462909859620165993963060887845083177249077106047094289999708194764072165725566113585163720289166974328002557544625313364920941960865713532696825438968532971410660275605294003545116668624851966601638240113330913832588773651735626850580553301725907497648531054039694815528667814847766904373092430876905829926918349824354364837489674542616181153171519279003575010170580119585274856853060648229017010927211399007164426657512896087747646941934087845731033113134444986009608959615635236347286314751932824256843506431905135117837934949664146101895974120315169170162798093966294024000773515896920252804339563476888142977397109321789139019928564908275180134814035780743034155423692291606072567744048121595568804687929899500588842789686373098744316930377601123731623419595989460324943572870411218447023400355496359529507538339988855105062595713375940261807616525547899360137844028889129560430721976557492985232336431516235185145344289231677621853325108603764599053419482110514659250880916788051597534545229188821303937146864935399879396359520264494905816910059535649353361867409788357383235474765931031287817390295430522395569888686958088565343755007205415918243481276746880886778286374834432827092277194832362656053068233548737758698810769920177439546518442465651905102856056151591617444041159472564754034642377993696308696784171932041110790709450666023745658515605792330301658669400602218802888842856886279107311587645543635563398892113288517238385093995028103364612817773)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [25714123113269690702819820119105849685826246357664116966058033,1328546111965243758337346070301479960963239,9817518199490447017528061967100072,11418504272526888833363049976594113373690554785,49014724755014088078966580134263792363340229070171914350258600,675184025892920442452447671986975827716522,5983416371689034675368805604384089369486390686312221010363,2545499725826064662607147329981,63809759410315388442064058571110377929,93546988075566213532852260776378505909379897911800,522729547385581255410796170275146711591421,10225507699531797467940831263354619318193956516406510119423]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 265203826651409214141663701487495408053685369747681270215022523001701096151549436453883674105032183682503443993972804204985029802058929071738326094273820823712401355223465563041727274941524766160340336997765593014748351302103811732308152013284630485884280593853513434504552890987131489383823936018479642596778643699204079189738401708732702020300107419031892727079956078555045763518537961898997553710028471672834378486380169590257370767424759015482401923844500443324000014349958616132364553801370365695646362214811576582318471137060881143707880070881772474516690135179469130424621017052725278513291452363296429676636722132516093192977503363141730728522538806699976936224773578172228011499086964664355243882945640162687810546905565271095131533010369401007457785547696034946324969905418458833408819521475940736378163922381301802775186358981338784425572728505938242406767048761556748035853809068030816844797091466573837282744949552296506346971583090032249722258648958415784744526264858539008189903444713035655112410916649627870546368780484678936451003982052094477072717536895536014358745352732761054653326460344902225129179367982270544242667296958426664712443976394490260722149298731628191106303727624119721181344594466285471032417294956041987171330050547339015214843671130425808129437480835476083325663081227738975884348083334828684480400720065758389780902435793990203921429507651341915251429563408585193693601007191009650075693308345920508531206336937044580550366304721144763032481083325342775461812907723639582876635479117663150892555141348543678967933318834176044207949114909373194009248048377752290621956895216200194899402684623815003902512556265213877764142673276220287290740988713568284756174163946913134557359430889237556523668700852617072894566571096771229470837737520527099473296303806174653885918324104842732328144147977894300053667435455788369860619638232476386138345864982502348507044772465735624368462804718145835312570733190944063371989060506604149515366197981826517122513612379445374762110869684098302655780442859326062471658551866997258455163340867927458969058477576204941738208505728550525919658533124272124372734301814729958589517712929189410703281882596285703243109469254211353287150458453760457750191609081812760502566212704905175570219509560651491913532986131364277417678537391028413686939129926540521868628597747632548099945570967711060657879255851723093603000692096635793999453127581940762143842827531942488916087023429788882338236297841928960641471358034008300823865639033079973994183788874692222153634002682168552168312627885484871291348797420193484089723269510629134036292061617756147910450805759973574594106312800998467945591723247766811289065105252911718556712849251534375960930720621228866776457045475840521026120615686822327666575996646470131169319676094464541356893993704194925)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [7789277239125279975133336838498913,6815493797182771284813287337912984,6302352061181424540692286691647467768066354580346227551090,57828233161882172275943235789323922425,461828406732355221535452154,25714123113269690702819820118618972814089506155406539534527483,4288379048182891887777912220668,831951323038460279998306741245,831973084441371336647985228798,1198427514586236190601620122623]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 40081680835653225316224407384611092264270680142041801434617369443156595821524878090937056243823891772248581953849495415625533766819040699888137015571521090905657877350840337826274669039462947305466421521845399309097720338006092519607901031586425785749317592583180889026109947852458929530376432503328059787906631756860202325677713639839136516261469896889763729080658036308877165570886306212400368928969856507894178612642955170878899796014277973351327511611681387635592175342697758160813658882876802354856170763115326248607416470656887087306671280743898638343413820653181306509455410484757236534340698521073291965753989450524673580283010653993102518459770533894353155009204103902227049389592044741144072144958760262228761939004153689226840250772965281135930904863372725301113073420565668040771093971710499308926136904421040743986526495197622633702158337333965649049785839108587663357843589336972728176508250056817550225837275667946382006190249808537771466287081991132717227201906815375277537603408226800244039967628539794568404882128369200107050035831930157582855010633820306985222813777662522099969627100329404788169642995773740471358382398291580840452930712564038822318989783367313894006232799801398705504558445197220865990889348338085097640795959081122948265948281090690615006707925673654826489700270845001524534935392949395504697852681187860615770686220640318226793037173926436180868685826595976129596050687736511501265672661028386742921948192746143833726932686532990580428873224856350923449407723459262103943257371467936086512526427838326351067356645600121019184119370227967954488381775260862303463623673648214538763507925286953616935181552745683885888126513417166194720367373524481161811800824475166049473120621143160027576886773609548812792026679133847615012825825258177301504162733306925143485681265756807494551652211212752322892206669595466796374606669477464066800655353323179847924891361285062326956402018886203973951393396423839383780755408587495123995639330641791404668149358351700991314986249640618842901514610583620672935861259954053413657228402036549144222032497607202953562101105223454062646144919946767633399284029331139977546585137434922370670938548732801751112557845379634001599410836319286328175908810738382774540370127837119695560005804545741121564355296341402280868177428669724754779856527169620223783739696627676210158375659710026310314462289934270652420146865071152734584854551762923987183886542632707325746390011083044405042467570288953214699405444954492380062902259786472333171467300465114038941482417597246069608389667060953898922146708312331488602142197448354793632627680931600475473799551139188713794074808195226822246441762973574431455519711146370886571958583791946639223349919426140402480690328085647105637566115725929534881820708690314876125377)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [101556557988084499267874037]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 246 s46 27648 (Replay.Compact.unpack 246 27648 4590883344938791400395883646888823066646219447158019582746767237338817681628786472788583496327975945795651537907889500053489599019353330288947469964583414442933130561308244266142995872375005962365190386445129110424375732392936485024784553443918782861713203388609946054237724988352430477964225188474535243182838013668969107776492411504470553661910038538692832779420893180864265265475530334204864145211115623146186363074750944922883380229551358730407771005662663695023851532271445047321304204308089152040801138797412867294351783325266577033298800886444414315976693385528966024830814562377059379117467513965429471478346164164187942661492837417963171695873662230138284355699556065725332201142396043145386050480439854766312768680201710366307195368136904954399328921019264570884401505103717612854798038352962969923718313930725101885822756316265353515742855077662779909059977053894244450925118484289440536500627209781048805105485459536528362712900866874626825254354422569828498206227477707247151707807865875069683839598802302427752292731042128426792462245849972995487738193286575140315274287767291775944805326225683283466380865871129943083633584681011003053907142017848889446324221910744012541248998702567935913798398605370855074039716730844775302061355034136825285824807609739599412681752057644979221135906023987556710136485368070246728380313587418358182269254)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19342813113906634565353488 := by
  have h := step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))) 27893
  rw [show get s47 27893 = 19342813113906634565353488 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have bit2 : assign z 9 = true := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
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
  have choices : ∀ i : Nat, (19342813113906634565353488 : Nat).testBit i → i=4 ∨ i=19 ∨ i=21 ∨ i=41 ∨ i=46 ∨ i=84 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19342813113906634565353488 : Nat) < 2^k := lt_of_lt_of_le (show (19342813113906634565353488 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19342813113906634565353488 : Nat).testBit i.val → i.val=4 ∨ i.val=19 ∨ i.val=21 ∨ i.val=41 ∨ i.val=46 ∨ i.val=84 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
