import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2576589 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128657222615126) (lf 155655) (lf 155655)) (lf 16174686383) (lf 16711885015) (lf 8658067577)) (node (lf 114908697059465) (lf 1414163272303001642) (lf 14765719760) (lf 3211591)) (node (lf 972878684850651272) (lf 1646665) (lf 1071986469458690250) (lf 3187075)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 133605898215603) (lf 14362001443))) (node (node (node (lf 79187223900077411688054791) (lf 16643981413) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 102816619585683) (lf 1558296054712647706) (lf 3391763)) (node (lf 12013707411) (lf 68723570810909) (lf 57731273252903) (lf 3473751)) (node (lf 120407060603027) (lf 1663051) (lf 139104127639757) (lf 100065222246416)) (node (lf 58827026554891) (lf 1744981) (lf 139104933028083) (lf 128654538260526))) (node (node (node (lf 5033287691) (lf 138555109113976) (lf 5033287691) (lf 5033287691)) (lf 30239992635415) (lf 51133398294557) (lf 3309863)) (node (lf 3691192343) (lf 1507504) (lf 1071984270166769830) (lf 3359079)) (node (lf 121506572230805) (lf 7315497035) (lf 62129722695729) (lf 100065759117336)) (node (lf 1400973) (lf 9003002018649834406036) (lf 13872528070710125199416) (lf 138550679928886))) (node (node (lf 3154255887) (lf 66524279136309) (lf 16980353181) (lf 3522871)) (node (lf 819738705199775878) (lf 1745101) (lf 136355080093896) (lf 3457393)) (node (lf 204817) (lf 183623811153934) (lf 1085498367919587536) (lf 102265050841116)) (node (lf 97318524510375) (lf 999917878962176150) (lf 68727329366077) (lf 1597541)))) (node (node (node (node (lf 1597575) (lf 138552827412566) (lf 1597575) (lf 1597575)) (lf 16174686353) (lf 16711885013) (lf 3187075)) (node (lf 7674638247921714299016) (lf 103916399648939) (lf 106994141352965631956762658) (lf 3359055)) (node (lf 50029725442067) (lf 7047094345) (lf 1062978719843958954) (lf 3416479)) (node (lf 100067236438150) (lf 63228026216531) (lf 1099011914909499570) (lf 16107044899))) (node (node (node (lf 11208351879) (lf 133056342933606) (lf 11208351879) (lf 11208351879)) (lf 102266796662930) (lf 121510733439179) (lf 3473695)) (node (lf 14161207443) (lf 16980091067) (lf 1612345848116068390) (lf 3391835)) (node (lf 120409073868947) (lf 6107521035) (lf 16980517101) (lf 117657408552976)) (node (lf 11745452171) (lf 6241853525) (lf 1135043461982863572) (lf 138550143057966))) (node (node (lf 13624254603) (lf 1396146124410372118) (lf 12839492372788570325020) (lf 3359023)) (node (lf 3691175955) (lf 680003) (lf 62129454243913) (lf 3539303)) (node (lf 990878240020267148) (lf 14027432139) (lf 62129454063665) (lf 117657945423896)) (node (lf 1941681) (lf 48934106488855) (lf 136905641238713) (lf 119859250413626))) (node (node (lf 122891) (lf 66524279021593) (lf 1827035) (lf 3440955)) (node (lf 1253401) (lf 6912811079) (lf 59930565173291) (lf 3359091)) (node (lf 352291) (lf 7583965261) (lf 1085497268139327664) (lf 119857237147676)) (node (lf 1071953480082866318) (lf 1777753) (lf 14020102025498824769596) (lf 15705071722)))) (node (node (node (node (lf 106662426919046) (lf 131956025983066) (lf 106662426919046) (lf 106662426919046)) (lf 32439150206995) (lf 14564270233) (lf 3326211)) (node (lf 1812127763) (lf 846779546229620890) (lf 133056343859394) (lf 3490127)) (node (lf 6107127827) (lf 15638012103) (lf 62129722712141) (lf 3441023)) (node (lf 3825541159) (lf 133605092925651) (lf 66528306159701) (lf 100067235512366))) (node (node (node (lf 7305658333200028598407) (lf 133056611369066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825639475) (lf 120410684874907) (lf 3178789)) (node (lf 7748434236364146507923) (lf 1548445) (lf 128108608643239) (lf 3539291)) (node (lf 981886983818403986) (lf 129207314784459) (lf 16175194343) (lf 128652524994576)) (node (lf 15771984011) (lf 16443416787) (lf 138555110105300) (lf 117659958689846))) (node (node (lf 11476885643) (lf 100617327796375) (lf 14832853149) (lf 3506479)) (node (lf 5838659591) (lf 1728707) (lf 66528037642313) (lf 3457387)) (node (lf 990895282651824268) (lf 15906513101) (lf 13577380161131920359472) (lf 128653061865496)) (node (lf 1433647) (lf 1540279456911376406) (lf 136905574121656) (lf 131953878499386))) (node (node (lf 385039) (lf 136901614297241) (lf 14967087313) (lf 3277117)) (node (lf 101715094462601) (lf 6912794631) (lf 1630362445917274154) (lf 3178869)) (node (lf 1368103) (lf 62127843418129) (lf 63228563054643) (lf 131951865233436)) (node (lf 26941189333009) (lf 48934106505241) (lf 139104597410012) (lf 16241942642)))) (node (node (node (node (lf 4764852231) (lf 15435874405) (lf 4764852231) (lf 4764852231)) (lf 63225610002451) (lf 1794139) (lf 3514795)) (node (lf 5570256915) (lf 102816283967642) (lf 893029) (lf 3342675)) (node (lf 50031738707987) (lf 14027399305) (lf 13429788193594314358860) (lf 83572547584016)) (node (lf 7046897705) (lf 133605361344659) (lf 68727597867093) (lf 117659421818926))) (node (node (node (lf 109960827576454) (lf 136355548954736) (lf 109960827576454) (lf 109960827576454)) (lf 7852204085) (lf 999920078253801626) (lf 3309861)) (node (lf 116558434312338) (lf 12617973936) (lf 131407143526567) (lf 3162467)) (node (lf 4093878299) (lf 1053954476615417994) (lf 16040911023) (lf 138548129792016)) (node (lf 129205167022219) (lf 14564368533) (lf 66528306077753) (lf 128655075131446))) (node (node (lf 10537279629) (lf 101167352037526) (lf 16980353237) (lf 3408183)) (node (lf 118207768879239) (lf 1679555) (lf 132506789404873) (lf 3342701)) (node (lf 1812127759) (lf 5436432455) (lf 132507191877809) (lf 138548666662936)) (node (lf 1360113478899417126) (lf 119311441649815) (lf 70926889558125) (lf 14362001475))) (node (node (lf 95667176464522) (lf 33539064487979) (lf 122060556402896) (lf 3227973)) (node (lf 828746454143238280) (lf 118210990497927) (lf 130307900334283) (lf 3375481)) (node (lf 56628540203047) (lf 16174948553) (lf 1666395090623021106) (lf 11677319203)) (node (lf 1450159) (lf 14564384981) (lf 1139544861982818492) (lf 16913031292))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131955757547606) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132503030849681) (lf 14564384921) (lf 8658067569)) (node (lf 114908697043081) (lf 1414163272303001626) (lf 1859683) (lf 3162443)) (node (lf 1269787) (lf 5973286983) (lf 1071986469458690218) (lf 3219847)) (node (lf 127005875364007) (lf 50033618231379) (lf 134156727894226) (lf 14630469667))) (node (node (node (lf 9597689991) (lf 16912449637) (lf 9597689991) (lf 9597689991)) (lf 133603213631667) (lf 1558296054712582170) (lf 3244315)) (node (lf 14161191059) (lf 1423205656064065564) (lf 56631493189671) (lf 3490135)) (node (lf 102814874558603) (lf 6107537483) (lf 16980484331) (lf 102264245534736)) (node (lf 10994520702000933650442) (lf 5973385299) (lf 136905641320661) (lf 131953073193006))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 68725718605901) (lf 3326247)) (node (lf 5838675991) (lf 12617973936) (lf 1071983720075411622) (lf 3424615)) (node (lf 121506572181645) (lf 6241787981) (lf 70926084186193) (lf 102264782405656)) (node (lf 1941675) (lf 1761367) (lf 13872528070710125068344) (lf 12482797626))) (node (node (lf 139279) (lf 31339772715033) (lf 139103053717661) (lf 3211577)) (node (lf 963870386017198226) (lf 116561924391106) (lf 136355549880520) (lf 3482023)) (node (lf 1946361873) (lf 183623811121166) (lf 1085498367919587504) (lf 10469531676)) (node (lf 96218744414351) (lf 972895731106496662) (lf 68726792364093) (lf 15435874371)))) (node (node (node (node (lf 1204363) (lf 14630559834) (lf 1204363) (lf 1204363)) (lf 1466419) (lf 14564368537) (lf 3195139)) (node (lf 936845489248256140) (lf 103916399648923) (lf 106994141370980030466244642) (lf 3408207)) (node (lf 32437539397643) (lf 7047159881) (lf 1071985919098699946) (lf 3359103)) (node (lf 126455515504774) (lf 50033618214931) (lf 133605831098546) (lf 16241279011))) (node (node (node (lf 11208417415) (lf 136354877866086) (lf 11208417415) (lf 11208417415)) (lf 133053390700723) (lf 121510733439131) (lf 3490079)) (node (lf 12013756563) (lf 12685107357) (lf 1612345298024710182) (lf 3440987)) (node (lf 120409073868939) (lf 7181262859) (lf 16175177933) (lf 119856431841296)) (node (lf 15772016811) (lf 7852499029) (lf 138555110105330) (lf 102266795671606))) (node (node (lf 10403045515) (lf 101717107957927) (lf 14832853205) (lf 3408175)) (node (lf 5838659603) (lf 811075) (lf 62129454243881) (lf 3228009)) (node (lf 990895282651873428) (lf 14832738507) (lf 13577380161132188991568) (lf 119856968712216)) (node (lf 1548429) (lf 47834326425623) (lf 136905641107641) (lf 12483076154))) (node (node (lf 3154239495) (lf 11511025036863824265240) (lf 1827031) (lf 3473723)) (node (lf 5972893719) (lf 56630687899719) (lf 59930564976683) (lf 3391859)) (node (lf 417827) (lf 5436448785) (lf 1990771) (lf 10469810204)) (node (lf 1071953480082833550) (lf 66526426882133) (lf 14020102025498287898684) (lf 16107044931)))) (node (node (node (node (lf 1105927) (lf 133055537627226) (lf 1105927) (lf 1105927)) (lf 63225878454323) (lf 16711884953) (lf 3350935)) (node (lf 3422740499) (lf 103366643826858) (lf 133056612294850) (lf 3539279)) (node (lf 3959644171) (lf 13490512009) (lf 68726792478797) (lf 3473791)) (node (lf 7046766631) (lf 133605361361107) (lf 66528306159669) (lf 102266258800686))) (node (node (node (lf 13745036271623) (lf 136355146301546) (lf 13745036271623) (lf 13745036271623)) (lf 4094074931) (lf 999920078253867210) (lf 3195173)) (node (lf 86321931657363) (lf 2072765) (lf 131407277777095) (lf 3244381)) (node (lf 981886983818403978) (lf 129206375243915) (lf 16175194287) (lf 131951059927056)) (node (lf 102816082649227) (lf 14295916693) (lf 2039929) (lf 119858981978166))) (node (node (lf 13624369291) (lf 101167352135846) (lf 139103053766869) (lf 3522863)) (node (lf 5838921751) (lf 1859779) (lf 66528037642281) (lf 3506539)) (node (lf 221207) (lf 14027432077) (lf 132507192107217) (lf 131951596797976)) (node (lf 26941189349415) (lf 1540278906820018198) (lf 136905573990584) (lf 133053390143546))) (node (node (lf 96216999387275) (lf 16711622809) (lf 14967054545) (lf 3350935)) (node (lf 119307280490633) (lf 56630687883271) (lf 1630361895557480490) (lf 3277173)) (node (lf 30239724216359) (lf 62127843385361) (lf 1666395641519816786) (lf 133051376877596)) (node (lf 62125695688745) (lf 66526426882073) (lf 139104597409980) (lf 16643981379)))) (node (node (node (node (lf 2617434119) (lf 15704342629) (lf 2617434119) (lf 2617434119)) (lf 63225878437907) (lf 51133398278219) (lf 3547567)) (node (lf 82814444134824463330082835) (lf 1548349) (lf 958565) (lf 3359063)) (node (lf 50031738707979) (lf 15638143177) (lf 139104396091627) (lf 85771570872336)) (node (lf 1400875) (lf 8043744303020015894674) (lf 68727597867061) (lf 119858445107246))) (node (node (node (lf 109961364447366) (lf 138554572243056) (lf 109961364447366) (lf 109961364447366)) (lf 1499191) (lf 999919527894007962) (lf 3326245)) (node (lf 116558702747794) (lf 12617973936) (lf 1071984270166999238) (lf 3228003)) (node (lf 6241361947) (lf 1679437) (lf 1080995317913796782) (lf 85772107743256)) (node (lf 1053944579064422538) (lf 16443482325) (lf 66528305946681) (lf 131953610063926))) (node (node (lf 13758603405) (lf 100617260679318) (lf 14832803997) (lf 3424567)) (node (lf 118209782161559) (lf 1745091) (lf 136904835915977) (lf 3285391)) (node (lf 157231907782670) (lf 5436399631) (lf 132507057856721) (lf 10469269532)) (node (lf 1360113478899417102) (lf 122609976631447) (lf 70926889558077) (lf 14362894422))) (node (node (lf 95667176464518) (lf 33539064487963) (lf 14899970264) (lf 3260741)) (node (lf 972861642219094152) (lf 127008023044231) (lf 130307900334251) (lf 3424633)) (node (lf 56628540137479) (lf 14027399313) (lf 134706483716307) (lf 12214255651)) (node (lf 11879702673) (lf 136903762043093) (lf 3129472) (lf 119861129461846))))) (node (node (node (node (node (lf 1138823) (lf 133055269191766) (lf 1138823) (lf 1138823)) (lf 1450129) (lf 136903762043081) (lf 8658034801)) (node (lf 114910844559497) (lf 1414163272302936090) (lf 63229100089443) (lf 3244363)) (node (lf 3959660571) (lf 7047028807) (lf 8781713157805590528170) (lf 3375485)) (node (lf 127005338427527) (lf 63227757764691) (lf 134156727894194) (lf 15435874339))) (node (node (node (lf 11208302727) (lf 128658296356966) (lf 11208302727) (lf 11208302727)) (lf 133602945163411) (lf 1558295504352788506) (lf 3408159)) (node (lf 10403111059) (lf 1548475) (lf 1612345848116297798) (lf 3539287)) (node (lf 120407060603019) (lf 7181279307) (lf 15906726093) (lf 9664225296)) (node (lf 10994736881380117200906) (lf 6241820755) (lf 139104664576213) (lf 133052584837166))) (node (node (lf 5033385995) (lf 1396146674501828630) (lf 68725718605853) (lf 3195179)) (node (lf 47830433718279) (lf 581699) (lf 1908841) (lf 3457383)) (node (lf 121508719730837) (lf 7315529805) (lf 70926084186161) (lf 10201096216)) (node (lf 1548465) (lf 48934106587207) (lf 13872528070709319761976) (lf 13087752250))) (node (node (lf 3154255887) (lf 66524279136297) (lf 139103053652125) (lf 3359035)) (node (lf 963870386017198214) (lf 1630279) (lf 1925227) (lf 3506545)) (node (lf 158331553644560) (lf 183623408467982) (lf 1085498367919390896) (lf 13087506460)) (node (lf 792729753094504590) (lf 999917878962077846) (lf 14020102025498824900700) (lf 15436636262)))) (node (node (node (node (lf 1597579) (lf 126458467762266) (lf 1597579) (lf 1597579)) (lf 32439284441139) (lf 136903762026649) (lf 3227907)) (node (lf 936845489248239752) (lf 103916399583387) (lf 133606435250403) (lf 3440975)) (node (lf 50031738724379) (lf 14027399367) (lf 1941613) (lf 3383707)) (node (lf 126456052375686) (lf 63227757748243) (lf 2007157) (lf 16643981347))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 133053122240658) (lf 121510733373595) (lf 3522847)) (node (lf 14161240211) (lf 16980091067) (lf 131407277777123) (lf 3473755)) (node (lf 837755303000948874) (lf 58829979607051) (lf 16980484301) (lf 9664503824)) (node (lf 12550758539) (lf 14564368595) (lf 136355885498580) (lf 12214362166))) (node (node (lf 11476787339) (lf 101717107957911) (lf 14832853197) (lf 3440943)) (node (lf 47832446984211) (lf 1630403) (lf 66527500755017) (lf 3342697)) (node (lf 990895282651873420) (lf 15906480331) (lf 13577380161132188991536) (lf 10201374744)) (node (lf 1941693) (lf 1540279456911474758) (lf 136904835801273) (lf 126456320278586))) (node (node (lf 122887) (lf 12416639129) (lf 14967070935) (lf 3506491)) (node (lf 5973155865) (lf 6912925767) (lf 1630362445917470794) (lf 3424627)) (node (lf 811043) (lf 7583965257) (lf 64329148555347) (lf 126454307012636)) (node (lf 1071952929991475342) (lf 48934106603545) (lf 139104664527069) (lf 16107724912)))) (node (node (node (node (lf 1543626759) (lf 136354072559706) (lf 1543626759) (lf 1543626759)) (lf 32439284424723) (lf 136903761928345) (lf 3449251)) (node (lf 5570224147) (lf 103366643826842) (lf 827491) (lf 3277139)) (node (lf 6107127819) (lf 14564335817) (lf 68727060930637) (lf 3506559)) (node (lf 3825606697) (lf 133605361377491) (lf 68727329415253) (lf 11677491246))) (node (node (node (lf 84122371432583) (lf 138554169589866) (lf 84122371432583) (lf 84122371432583)) (lf 7852171315) (lf 8191345281055680184474) (lf 3227941)) (node (lf 117108525703317) (lf 16980091037) (lf 128108608413863) (lf 3318163)) (node (lf 981886983751221386) (lf 129207314768011) (lf 16040943847) (lf 133050571571216)) (node (lf 129205167055019) (lf 14832836821) (lf 70926621122665) (lf 12214640694))) (node (node (lf 13624500363) (lf 101167352135830) (lf 139103053766861) (lf 3162419)) (node (lf 100615582834835) (lf 11953940565911115726914) (lf 108807751488355205353373736) (lf 3178861)) (node (lf 221199) (lf 15906611405) (lf 132507192074449) (lf 133051108442136)) (node (lf 26941189316623) (lf 119311441748167) (lf 136904768684216) (lf 136351925076026))) (node (node (lf 96216999387271) (lf 136351858475160) (lf 14832836817) (lf 3547567)) (node (lf 119309428007061) (lf 98531217821732469624815622) (lf 131407546245347) (lf 3342709)) (node (lf 56628540153895) (lf 16174948557) (lf 1666395641519816754) (lf 136349911810076)) (node (lf 62125695688721) (lf 66526426865689) (lf 139104597278908) (lf 16644595832)))) (node (node (node (node (lf 4764917767) (lf 16107044965) (lf 4764917767) (lf 4764917767)) (lf 92487031301390908245950482) (lf 50033349713947) (lf 3383707)) (node (lf 10134659219) (lf 68723570860085) (lf 1892455) (lf 3408215)) (node (lf 85232590957988797898440714) (lf 14564270217) (lf 132507057873101) (lf 9663963152)) (node (lf 32438747488267) (lf 8929188018558074372242) (lf 112434676543674628493180980) (lf 11677769774))) (node (node (node (lf 1812062219) (lf 136355683172466) (lf 1812062219) (lf 1812062219)) (lf 31339772796967) (lf 1810525) (lf 3211559)) (node (lf 1237015) (lf 1540280) (lf 1071984270166999206) (lf 3309923)) (node (lf 6241624093) (lf 5436448843) (lf 1974385) (lf 10200834072)) (node (lf 1450155) (lf 14832803989) (lf 70926620893241) (lf 133053121708086))) (node (node (lf 1171471) (lf 1515577) (lf 16980353229) (lf 3473719)) (node (lf 118209782145171) (lf 1679561) (lf 136905372803273) (lf 3375473)) (node (lf 237593) (lf 5033746447) (lf 132507057856689) (lf 95667980976156)) (node (lf 1360113478899384334) (lf 999917878962176198) (lf 70926889492573) (lf 14630469699))) (node (node (lf 95667109314694) (lf 33539064422427) (lf 14899970256) (lf 3293509)) (node (lf 972878684850667668) (lf 963880284776317062) (lf 130307900137643) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 16174948497) (lf 134706483716275) (lf 12482723875)) (node (lf 16174686383) (lf 119311441764505) (lf 1958111) (lf 14362124374))))) (node (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 1974449) (lf 119311441666201) (lf 3162371)) (node (lf 792713258540826760) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 6107144219) (lf 5973352521) (lf 1071986469458493610) (lf 3391869)) (node (lf 127005875298439) (lf 63228026200147) (lf 134156727763122) (lf 15704342563))) (node (node (node (lf 10134610055) (lf 131956831289446) (lf 10134610055) (lf 10134610055)) (lf 133603213598867) (lf 122610379350227) (lf 3440927)) (node (lf 12013723795) (lf 12685107357) (lf 1612345848116297766) (lf 3359067)) (node (lf 120409073885339) (lf 7181393995) (lf 139104396091597) (lf 13087408144)) (node (lf 12550791339) (lf 7852433491) (lf 139104933028053) (lf 136351119769646))) (node (node (lf 5033517067) (lf 1396146674501730326) (lf 68725718491165) (lf 3309867)) (node (lf 47832447000599) (lf 614467) (lf 66528037642343) (lf 3506535)) (node (lf 846763051944411276) (lf 7315628109) (lf 70926084153425) (lf 13087473688)) (node (lf 1450125) (lf 48934106587159) (lf 136905641238745) (lf 117660227125306))) (node (node (lf 3154239499) (lf 66524279136281) (lf 9298154428528259072156) (lf 3391803)) (node (lf 963870385950048390) (lf 5839069255) (lf 59930565173323) (lf 3539313)) (node (lf 319523) (lf 1712209) (lf 1085498367650955440) (lf 117658213859356)) (node (lf 1071953480082866342) (lf 999917328870719638) (lf 14020102025498824900668) (lf 15704342595)))) (node (node (node (node (lf 1597587) (lf 128657491050586) (lf 1597587) (lf 1597587)) (lf 63225610018867) (lf 16711885001) (lf 3293443)) (node (lf 1204243) (lf 102816351084699) (lf 128658297348290) (lf 3457359)) (node (lf 3959644179) (lf 14564270279) (lf 68727060930667) (lf 3408255)) (node (lf 3288670247) (lf 102158438020455122562727954) (lf 68727597867123) (lf 16912449571))) (node (node (node (lf 13356032135) (lf 131957099724906) (lf 13356032135) (lf 13356032135)) (lf 133053390676114) (lf 122610245066955) (lf 3326241)) (node (lf 14161436819) (lf 139100906021021) (lf 128108608643271) (lf 3490139)) (node (lf 981870491076804746) (lf 99740291233316286277107722) (lf 16175194347) (lf 126453501706256)) (node (lf 15772115115) (lf 14832804051) (lf 138554908754132) (lf 13087719478))) (node (node (lf 13624270987) (lf 101717107859607) (lf 16980353243) (lf 3457327)) (node (lf 3691175943) (lf 1663171) (lf 66527500754985) (lf 3391851)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 13577380161132188794928) (lf 126454038577176)) (node (lf 1941645) (lf 1540279456911474710) (lf 136905574121688) (lf 128655343566906))) (node (node (lf 3154239495) (lf 16711622839) (lf 14967087321) (lf 3522875)) (node (lf 101715094462613) (lf 5839052807) (lf 1630362445917470762) (lf 3506547)) (node (lf 1315106070263562274) (lf 7583965201) (lf 64329148424243) (lf 128653330300956)) (node (lf 1450033) (lf 66526426882121) (lf 139104664395965) (lf 16241279043)))) (node (node (node (node (lf 2617368583) (lf 138553095848026) (lf 2617368583) (lf 2617368583)) (lf 63225878470707) (lf 9150562459341049888920) (lf 3482023)) (node (lf 3422773267) (lf 103366643761306) (lf 860261) (lf 3293523)) (node (lf 6107389979) (lf 15638077641) (lf 13429788191944845590604) (lf 3539327)) (node (lf 7046832169) (lf 133605092909203) (lf 68727329415221) (lf 13087653934))) (node (node (node (lf 110511187435657) (lf 133057014022256) (lf 110511187435657) (lf 110511187435657)) (lf 4094107701) (lf 999920078253867162) (lf 3260709)) (node (lf 85772108734610) (lf 12685090993) (lf 131407143526599) (lf 3514795)) (node (lf 1286173) (lf 981896882577490058) (lf 16040943791) (lf 136349106503696)) (node (lf 129204361715851) (lf 16443449557) (lf 66528306077785) (lf 126456051843126))) (node (node (lf 7453250302387237781643) (lf 828762948696850582) (lf 139103053766813) (lf 3309875)) (node (lf 118207768879251) (lf 1646787) (lf 136905372803303) (lf 3244397)) (node (lf 188431) (lf 15906480269) (lf 132507192074417) (lf 136349643374616)) (node (lf 25841409253391) (lf 119311441748119) (lf 2072701) (lf 138550948364346))) (node (node (lf 79174434898054) (lf 1531963) (lf 122060556402896) (lf 3178821)) (node (lf 119309428007049) (lf 127008023060679) (lf 131407546245323) (lf 3252619)) (node (lf 30239724199943) (lf 14027432081) (lf 1666395641519685682) (lf 138548935098396)) (node (lf 62125695639569) (lf 66526426767385) (lf 139104060407996) (lf 16912449603)))) (node (node (node (node (lf 4765048839) (lf 16241279077) (lf 4765048839) (lf 4765048839)) (lf 92487031319405306755432466) (lf 1558296054712647754) (lf 3522823)) (node (lf 10403094675) (lf 68723570860061) (lf 57731273482279) (lf 3424599)) (node (lf 102814874558611) (lf 15638012041) (lf 16175177963) (lf 95667175669776)) (node (lf 58827831894059) (lf 8929206032956583854226) (lf 112434676557187076642734132) (lf 126455514972206))) (node (node (node (lf 2885804043) (lf 138554706460786) (lf 2885804043) (lf 2885804043)) (lf 31339772796951) (lf 68725718605909) (lf 3227943)) (node (lf 47830433718291) (lf 1540272) (lf 1044962122311188646) (lf 3342691)) (node (lf 51131384569877) (lf 6241755211) (lf 62129722695761) (lf 95667712540696)) (node (lf 1548459) (lf 16443416725) (lf 13872528070710125199448) (lf 136351656640566))) (node (node (lf 25839664226311) (lf 31339772813337) (lf 14832738461) (lf 3506487)) (node (lf 118209782145159) (lf 1745097) (lf 131957033582792) (lf 3441009)) (node (lf 237585) (lf 183623811153990) (lf 132506789224625) (lf 100066027552796)) (node (lf 1360112928808026126) (lf 8191327264458147414166) (lf 68727329366109) (lf 14631329882))) (node (node (lf 1187857) (lf 32439015923739) (lf 14899937488) (lf 3342661)) (node (lf 972878684850667656) (lf 1035937878814244998) (lf 131407411962027) (lf 3473785)) (node (lf 88859811084653856798556166) (lf 1080978823225868432) (lf 134706483585203) (lf 1597475)) (node (lf 11879702673) (lf 14564384969) (lf 1949918) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a421c39507b9 0xb2c25245178932 0x5b42534845858a 0xc54171484782ce) (w 0x212e38686c09093 0xa52426c6fd0c99 0x1bf437d484f8206 0x1bec37e86de90a3)) (q (w 0x123425d46df8aa2 0x101e20382e28df7 0x1e7a324c70d0c91 0x131c2df4853898e) (w 0x215e08b87cc90ab 0x1c2c2fd4859901a 0x1c34385485b8c3a 0x217e42586f890bb))) (q (q (w 0x1b12332c70d0cc9 0x217437c48618c2e 0x2122431c5fb10bb 0x1c3436e48658692) (w 0x17ec2a8870b10cf 0x21ae30d862c90d3 0x1b72436c17903b1 0x88c14946498c92)) (q (w 0x21c638a85fa90df 0x1c5a439c62b0c32 0x140243ac5fb0c36 0xf9243bc2cf05a6) (w 0x67c0ed487981b2 0x21f6113801090f7 0x87431887010ca9 0xa742f3421d82de)))) (q (q (q (w 0x153232ac6010b36 0xea43fc1f309a6 0xc541f24025804a 0x219c3604881861a) (w 0x7a402785068d83 0x213e14d884e9107 0x22160df81c30be5 0x2192443c51b0ac1)) (q (w 0x10dc23d847d075a 0x161a444c4690872 0xa9c3eb488b8b42 0x223e2098100911b) (w 0x42446c2b51119 0x187438248918fb6 0x224e371868e8c3b 0x22562fd83630e26))) (q (q (w 0x11fa44bc27f0491 0x1adc348489986f2 0x196a44dc6510d23 0x1c3435346158c2a) (w 0x227630c866c8d4f 0x189444fc7090ccd 0x227644e86ae9143 0x1c12451c7df0021)) (q (w 0x1fe400848a58d4e 0x22a63e28010914f 0xaf4455c1c50581 0x19fa457c26d115b) (w 0x18ec16a88b18c26 0x22d638885fa9167 0xb8a43ac8750cc1 0xafa45bc45d08b2))))) (q (q (q (q (w 0x22ee2fb88b98392 0xff420348bd8566 0x22fe30b864e880f 0x2c09848c183ba) (w 0x3c09641318266 0xb442194133801a 0x82c14148c3859e 0x231e30c865e918b)) (q (w 0x189c464c6fd0d3d 0x1a6e386869a9197 0x1b9e2a8861b0dcd 0x1c4a466c7af0021) (w 0x193e2fd864f0dc6 0x186c32948cf83ba 0x234e464868c91a3 0x235615981f9057d))) (q (q (w 0x1c1a46bc45505c5 0x186431548d98e12 0x236e33b82d48c33 0x184e0b786130c75) (w 0xf9a31dc5a10ba5 0x141a46ec2cd05a2 0x227c32c48df836a 0x238e124828311c3)) (q (w 0x140a472c61d0d11 0x1c3434448e7891a 0x23ae38486a891d3 0x9cc447469d8d3a) (w 0x23b62d085ce911f 0x18a2477c37508f9 0x1ffa478c3631126 0x1a82479c80309ae)))) (q (q (q (w 0x213432d48f590c2 0x213610382be8cb7 0x180c3a948f78566 0x51405d48f98eb2) (w 0x12a247dc09d077a 0x1e5c00848fd898e 0xef40a080ba91ff 0xc5c2704901813e)) (q (w 0x1c52481c5650ac6 0xc6c2b349058d6e 0x185c3704907862a 0x6fc0e685069213) (w 0xa7c0cf82849217 0x1bb637e86ec921b 0x1bac487c7090cb1 0x187630e86e89223))) (q (q (w 0x181a32dc65b03bd 0xc31886e98e02 0x24560d0891382de 0x170a48bc4c50b81) (w 0x1c2437545918b22 0x244648882448dd7 0xa48cc19f03bd 0x179a303c6090c0e)) (q (w 0x163c2bb46098b1a 0x2476384864a9237 0x247e3ea819f0f4d 0x140230dc61b0cdd) (w 0x5e425549218906 0x199633287049247 0x142a30bc6170cb9 0x140a028c05100a6)))))) (q (q (q (q (q (w 0x179a492c19b0a1a 0x19240ee49278a1a 0x24ae28d85029253 0x17d2433c8670d11) (w 0x90a496c58d0536 0x114c46b48e191c2 0x235e1db85ac88a7 0x19ac497c6e30da1)) (q (w 0x6fc0e281e89263 0x185e30b86c49267 0xa1249ac2170505 0x1b3a498c4f11262) (w 0x14342fb49378e12 0x24ee30d82809273 0x1b3a324c64903b5 0x5e412146cf923a))) (q (q (w 0x24f61dd85f6923b 0x24fe16782d10875 0x232341c7010d05 0x7bc2a74941863a) (w 0x251628785ea9287 0x1b0a4a3c50f0a9d 0x113417149498dfa 0x25361da82e29297)) (q (w 0xb8a4a7c4e10ac1 0xffc1714951876e 0x103c171495387f2 0x243e48786a892ab) (w 0x173a4abc3af05c5 0x112c4a549598b5e 0x25761f985c292b7 0x257e33387090d15)))) (q (q (q (w 0x185e2548617048d 0x13c24b0c4df0b9d 0x127c2a64963925e 0x259e0e688b892cb) (w 0x96a329c6e70ca5 0x1d1c00846e78316 0x25ae0f782c092d3 0xb5400186e90ced)) (q (w 0x14e429b848e8dd3 0x83410a891292db 0x25c62f785b092df 0x25ce15482a708cd) (w 0xf844bac3af08f5 0x25e613a82bc92ef 0x96a4bdc37905c5 0xd3c23d497d8446))) (q (q (w 0xb8420b897f88fe 0x88c14c498185ba 0x261615282969307 0x11ea459c8b302dd) (w 0x17c24c3c47d062a 0x154c1718989876e 0xc5c23f498b86ea 0x263e18782fc931b)) (q (w 0x160a43cc40710f1 0xe4c21b89918776 0x265622785f49327 0x42473c53511cd) (w 0x10da4cbc0dd01be 0x162a4ccc43b0696 0x1c24312499b8446 0x267e1bb847c933b))))) (q (q (q (q (w 0x21762fd885d0b85 0x23ac38749a18b1e 0x17ec4d2c41f1347 0x10844878244934f) (w 0x1ba2487c389042e 0x160a4d4c3230652 0x10041f049ab891a 0x10cc0298338935b)) (q (w 0x16342df49af886e 0x143c27649b1898a 0x17f426b85669367 0x26764ce86a8936b) (w 0x32c4dbc3830dd1 0x26da4dcc3d1079a 0x132c0be49b78716 0x17ea4ddc4ab094a))) (q (q (w 0x26fe37189bd8e26 0x19044dd86c58d8a 0x344001860f0d6a 0xf4c065832905da) (w 0xd8c00b84c9136e 0x1b0c34784ab094a 0x1c4c37e86e30d3e 0xc8c19482ed0e22)) (q (w 0x104420582e29377 0x270e26285669383 0x25ea4aac40912a9 0x41c211497b86ea) (w 0x7242b049c5864e 0x1b8c35649c78ace 0x13cc20f86d18da2 0x6a400849c9864e)))) (q (q (q (w 0x14ac1714185830a 0x1cea0d4c9070ac6 0x273638c89cb82be 0x23404580230075) (w 0x15cc35b86ee939f 0x148428046ef8d5e 0x274e111858493a3 0x17544eac5230b61)) (q (w 0x160c2c581890496 0xb7c188839b097a 0x17f428182fd131e 0x147c271498f891a) (w 0x275a4ecc5a313af 0x16141d6824b0ba6 0x275e17189d90b06 0x27663cb846b0735))) (q (q (w 0x136c4ec89d50b05 0x130c0c489d705be 0x12342fe87970976 0x2754235898e93ab) (w 0x142c28183350666 0x2c24685fd0f2e 0x263e43a82448667 0x231e12288c70d45)) (q (w 0xd944eac9bf0d1d 0x17f448588b893af 0x276614a87929173 0x25824edc51b0f51) (w 0x276c3d149dd8a3e 0x27724edc6050c02 0x108a4efc5a307f6 0x26dc4d4835f0686))))))) (q (q (q (q (q (q (w 0x168c4d589de8687 0x27860dc898293bf 0x1e9c2d1895513b9 0x1c3c2fd49e393b6) (w 0x1c1c4f3c70913cb 0x1d724f5c5e713d3 0x179c222829b029e 0x1c34382814f8bca)) (q (w 0x1ea44ed85fb0e16 0x16941df83bb0f4e 0x1e6c2c1858d0b46 0xcd4024805309f2) (w 0x1a8a19ac50d1172 0xf4427cc5fb120a 0x31c4f6c2ed120b 0x1e7c1f4840d0e7e))) (q (q (w 0x160c3cc848d13ba 0xa624efc5a313be 0x13ee43e858b09f6 0x1a403683ef0685) (w 0x1a3c0ad83d107a6 0x1b8c31686a90d3e 0x1c4c33a87090dfa 0x45c38b870f0e22)) (q (w 0x11a43cd85fb01a6 0x1e5427d879305da 0x23c1d0879d0ef2 0x1e7c3d387970022) (w 0x110c4db43438f32 0x1a403683ef0bca 0x56c1e883d30e0a 0x1c2c31586a30e1a)))) (q (q (q (w 0x34c43885fb0d6e 0x1ea417684690f36 0x2ac2c3858d0b4a 0x11ac3cc83430206) (w 0x1e743bc87950f3e 0x1e5c19a80110a1a 0x142a1a1c9df0f4e 0x18ae2fe84fb8386)) (q (w 0x18b6170879713c5 0x265e4cb82ff07c5 0x1adc1f986a307a1 0x2f406a88710e7e) (w 0x1e5c00882250162 0x35405286e681ab 0x1e9c4cb879905da 0x161c1db85a3077e))) (q (q (w 0x18b41a18791044a 0x44315848d0f3e 0xcda06ac797066a 0xb8406a879708d2) (w 0xabc3ae40d5866a 0xd0e15382bc866b 0x18ae38387090e1d 0xb52316c9e90bc9)) (q (w 0x147c3d1467f8cfe 0x1c2c38686f910aa 0x2412383c58d0bf6 0x1e5c19b499781a6) (w 0x1c1c3d349df85c2 0x277a383c5830b46 0x35400288b908d2 0x22e601784bc81ab))))) (q (q (q (q (w 0x131c362c6c50949 0x156c2e749df8f46 0x27be27a85fe93c7 0x10244ee49f18b06) (w 0x152c36084a493e7 0x27d635b86a28d83 0x3444fbc06d02b5 0x17ec31585ea93f3)) (q (w 0x27ee1db847a8c57 0x27c44fec3bb08f5 0xd9c1af49ff87d2 0xa1c30d87169403) (w 0xbfc1ee4a038bf6 0x198633a8660940b 0x281e0638267131d 0x18aa504c29f0eb9))) (q (q (w 0xb41f04a0b853e 0x15f43834a0d87ba 0x27bc2c547078f3e 0x3544f880d50e0e) (w 0x1c1c06a89fe8e0f 0x27be14f82828e0f 0x1e4a4f8c25d0581 0x27fe14d829f0526)) (q (w 0x17fa507c3e908f5 0x356383853501aa 0x2582383c6610491 0x27ca508c79712aa) (w 0x1e9c2d18583091a 0x281206ac0d513b6 0x26fc37049f3941a 0x2582502c54b137f)))) (q (q (q (w 0x100423b4a138802 0x285e4318854942b 0x94c12a802b0315 0x265c1f484809433) (w 0x287629282e29437 0x258206ac79701aa 0xbb41e64a1f8762 0x288e1c98a1c9443)) (q (w 0xb8c1aa835108ed 0x17ea512c3910802 0x1a8c35b87150c06 0x1ea423b83e9079a) (w 0xe04290835506a2 0x255450f46a38f32 0xbb4351471585c6 0x28943d187150f32))) (q (q (w 0x1a8e3cf879701aa 0xec41d789e308ed 0x1a8c28e82e312aa 0x1712351c0d50f2e) (w 0x287e13389e390c6 0x152c1b7899f0e3d 0x17ec385870d0dba 0x11f2512c7a7098e)) (q (w 0x19da513c35106aa 0x19de16a86b90e02 0xb8c1d683af08ed 0x28a606a8a270f2e) (w 0xc8c24583ef0ced 0xbb41af86c1079a 0x1b8c38686a10d12 0xd9c2a586e10dba)))))) (q (q (q (q (q (w 0xe443cd87991452 0x289c17183a10726 0x1de43ca87a3098e 0x13942b587970f3a) (w 0x276c06a83810a1a 0x19de3cf86a30f4e 0x19dc351c52f0bfd 0x1b0626384a48cef)) (q (w 0x25842c287a70906 0x53c1e6858d07d2 0x1bf4382869f0d86 0x17ec38587110e1a) (w 0x1ea405680af0146 0x14841aa83570736 0xe04286879705c2 0x11a43cd87a301aa))) (q (q (w 0x19dc235879905da 0xd9c240414f8f3e 0xd7a370c54b06af 0x1b74386868906ae) (w 0x34406589a90dc2 0x13e41e683d307de 0xeb41d787a7098e 0x53c17187150742)) (q (w 0x1e5c3ce87790f2a 0x1e8c06a83810a1a 0x1e6417684690f36 0x53e3cf867708d6) (w 0x1e9c3d485210e29 0x1e8c0a789db0c06 0x1b120a7c0d50f2e 0x13e41e646778906)))) (q (q (q (w 0xd940ac84248d13 0xf4c06880cb1352 0x1b8c354869f0d1e 0x1c4438987090dfa) (w 0xfbc2fd86e18e1e 0xbb44ee87a70d12 0xe043ce87790f2a 0x1e6c1d883ad0742)) (q (w 0xb8c1c887990726 0x3543cb814f0a3a 0x27743d34a278f3e 0xeb41d88a2713b6) (w 0x1e5c0a7851d05c6 0xc84285414f81aa 0x27761d88a1c93b7 0x53c50ec5350bfd))) (q (q (w 0x19e633c82d4944f 0x1612514c0d30489 0x277624680af13ba 0x142c19b80050665) (w 0x27741cd82e10386 0x14d4246841908d6 0x289c3cb80d5029e 0x53c511879a829f)) (q (w 0xbf206ac0d50f2e 0x53e25d84bd005e 0x138c25d4333898a 0x199e4f3866693bb) (w 0x138c0a749e7850a 0x289e26b85ce9447 0x17c2515c3b10b9d 0x10044f94a2d8b42))))) (q (q (q (q (w 0xa1a518c797145f 0x9c412c4a33822e 0x28d613988ac84e3 0x28b2518c46b1461) (w 0x1e5c30187a9116e 0x28e61f4847e946f 0xd9c3cf82ed132e 0x1c7c1bb847e9477)) (q (w 0xd8c4cb83e900c6 0x1c4c371868f05da 0xb8c51d879f0bf6 0x1e443cc8a3b8f2e) (w 0x3543d18a371462 0xcc42268432947b 0x28b2520c79b147f 0x108a521c7a908ba))) (q (q (w 0x3444dc89a9022a 0xf341e8838b0706 0x1a7c38787090d52 0xdb451c87110dfa) (w 0x1e743bc879506ce 0x1e7c17687a30676 0x1e4c0cd8a329373 0x162c4cd85090416)) (q (w 0xd7c19089bb0906 0x1e743bc87951372 0x19d433782ed0476 0x1c4c371868f0e2e) (w 0x1e8c51b879f0bf6 0xd9c23e49b981aa 0x291e031871e948b 0xf341f4847706ee)))) (q (q (q (w 0x29141b1835f0836 0x1a7c34789b9087a 0x1c4438986fd0dc6 0x3543d18a370bf6) (w 0x28f4171879f05da 0x290451887990f2e 0x179220dc79705c6 0xfa429f89610b1a)) (q (w 0x1c343828997094a 0x1c4437e86c30e16 0x120c25249b98bf6 0x26a4280830b147b) (w 0xd8c1af806d0642 0x26e421e8a1a9483 0x19f435a86bd0916 0x29041b3836d05aa))) (q (q (w 0x1a3c1e9838b0706 0x1bf4371869f0d86 0x265c2fd87110e26 0x26e617684e501a6) (w 0xf4450dc0c30e7d 0x29261f484131483 0x1e4c525c1170845 0x17f4280899b0642)) (q (w 0x14fc4dd835e949b 0x17945268483094a 0xbb43ce87790f2a 0x1c2c38687050f22) (w 0x1b0c38787090d52 0x1b8c34787110dfa 0x24844dd4a4d8e26 0x10f41ab835f0642)))))))) (q (q (q (q (q (q (q (w 0x29244b0858d149a 0x1bf4371869f0d1e 0x26e42fd87110e26 0x1e743bc879505da) (w 0x1e5c171833b0ad6 0x1e8c51b8a310f32 0x106c2fe879f01aa 0x1b8e234879a8d1f)) (q (w 0x354521841b0d1e 0xb5220dc79705c6 0x120c2c1468f8cfa 0x2154252858d0e27) (w 0x1c3437e86f90d86 0x131c302870b0e22 0x26e62d885829243 0x1814490c9210bf5))) (q (q (w 0x1e8c518c7a71377 0x22c43214a438f3e 0x9a40be88b185aa 0x21542e284a70b32) (w 0x1c3437e86f90d86 0x287c2fd870b0e22 0x18143ce87790f2a 0x26e424187a7098e)) (q (w 0x290c17482f10bae 0x100c39f879f0f46 0xb8c19d89f307d2 0x1b1242ac41b0f2e) (w 0x1e9c263860505da 0x26e4241879f0f46 0x21543cc841b0bae 0x290e43185be90ab)))) (q (q (q (w 0x17c42c689f307d2 0x18143cb80d5116e 0x1e8c20d87a7098e 0x293642a87a90f3e) (w 0x22dc1768a0f1461 0x21543d48a4d0f32 0x1e8c20d87970f3e 0x1af424586c490ab)) (q (w 0xfac16a867d0d6a 0x1e5417689bb07de 0x13942b5879d0ef2 0x1e9c26386050676) (w 0x11ac3cc879f0f46 0x1e5c171841b10aa 0x12ac0c984d48837 0xdd44a74193894a))) (q (q (w 0x1b1610385648cfb 0x1e5c17180d506ea 0x1e4a20dc41b0a5e 0xcd608b8107066a) (w 0x2582357c6b70d5d 0xb843cb89550d46 0x2da35bc41b0b46 0xf0415f80a10562)) (q (w 0x81c139856508e2 0xb843cb89550ba6 0x28442fe85a30b0e 0x35435b85a305c2) (w 0x285c3d140b78836 0x1ade4ef879e8783 0x253a1e0c3c10f3d 0xeec4fd48558a5e))))) (q (q (q (q (w 0xfe420d49bb8836 0x1e8c17689209463 0x17fc1f4879f0a5e 0x2dc3d38a310f32) (w 0x1e6417689de9243 0x120c3d389df8f3e 0x1e5c4f9852f0b06 0x17fc49089bb016e)) (q (w 0x26ee1fc89f29243 0x140c2808055066d 0x293633382829463 0x293e3cf86c10f45) (w 0x17c223cc36708f1 0x294e2d28a5188b2 0x1ea252ac6010f52 0xbb435b4a578be2))) (q (q (w 0x225252dc79f14b3 0xd9c38f8a5d80c6 0x120c52d894f06fa 0x1e5c2348a3105da) (w 0x1e642fe879f0f4e 0xb843d38a551242 0x297e05b80d50836 0x297a530c29b0575)) (q (w 0x1e9c52a892108d6 0x2de06a841b016e 0x106e2fd89a30841 0xed423f4921821a) (w 0xa5252fc47d1347 0x22dc2f84a63854e 0x299e176835e94cb 0xafa534c4690bfd)))) (q (q (q (w 0x29b60df8a6b837a 0x2de05b80d511ce 0x1e62537c4d70ac1 0x120c3cf839114b2) (w 0x15ec53287a90c06 0x1e8c3cb80d5016e 0x14bc4ef4a598a5e 0x1aa4083842093bf)) (q (w 0x29c62fd870f0e12 0x10842cc81091351 0x1c1435485e9083e 0x1c2c387870d0e12) (w 0x1adc2fd82e905e2 0x180c3ce87790f2a 0x1d744ff879f0f46 0x10f4226845f0f36))) (q (q (w 0x13fc2c084830702 0x2dc2bd8a650f52 0x2964171852f01aa 0x17f423d41098f2e) (w 0xbc612a879085d3 0x1be42e2825d04ce 0x1cfc2fd870b0e1a 0xba41f483d70806)) (q (w 0x180c2c0848313be 0x2dc2bd8a650f52 0x14bc3d184c701aa 0x42608487970f3e) (w 0x1e64354c2ed0d11 0x1e9c4b08a1307d2 0x29943d486030212 0xe0406a87970af6)))))) (q (q (q (q (q (w 0x14bc3d1879f016e 0x2dc1d689748213 0x17f451d46b78bfa 0x2bc37387910d6e) (w 0x1adc1cd80070152 0x1ade3cc80b70f2e 0xf042fd85df1349 0x1e9c1f48381144a)) (q (w 0xf02387c79f0f46 0x1c3c3d48a650b1a 0x285423b87a707d2 0x1424190834b0692) (w 0x42429785fd01aa 0x1adc1c882e30f36 0x29c2387c797016e 0x117c3ae843d0702))) (q (q (w 0x1adc3cb839105c6 0x152a4d2c0b70f36 0x1e4c1b782810bc2 0x1e444cf82230e3e) (w 0x1be433785c504ce 0x1c5c38686750dba 0x1cfc2fd83c10e16 0x131c23d83e90806)) (q (w 0x299450987a90f4e 0x17f43cf820b0afe 0x1e5c1c882e30f46 0xf043d345e18336) (w 0x163417483e90802 0x1c3c4d285e10b0a 0x14bc05b80d50d6e 0xbb452e41098212)))) (q (q (q (w 0xddc38f83670f3e 0x1a222f0c44d08ee 0xb8c17685e107d2 0x4241ca83930f32) (w 0x1e7c05b83810f2e 0x18143d341098bfa 0x1e8c08485e1946e 0x28c2084c0d50a5e)) (q (w 0x14c19b466f8b02 0xd8a344c5070532 0x1ade1b3837d148e 0x19ba385c26f0ba5) (w 0x2dc3cb810901aa 0xf3418584a48cdf 0x1c4437e869f0d86 0x120c17685fb0dc2))) (q (q (w 0xe841d8866f0b0a 0x1e743bc879505c6 0x1e6405b83810f2e 0x1242337c79b0f3e) (w 0x28405d449185a6 0xe6e168839a8d3f 0xe7a17ec2cd05f9 0xb3c19b439f85a2)) (q (w 0xe76168839c866f 0xce217fc2cd05fd 0xb3c4324339859e 0x1b861dd89708d87) (w 0x167237ec46b1429 0xb1417a459d8936 0xcbe163832e85eb 0x13520d2c1690349))))) (q (q (q (q (w 0x126c2cf44d5892e 0x87e0b5821e8b3f 0x14620bec16702f9 0xb241c745198932) (w 0x68e0b481a2871f 0x5fa0c0c1670301 0x5b4244417f82ce 0x121e0b684868913)) (q (w 0x21fa245c16d0915 0x5ac10e470d8c0a 0x1c3e22d847a843b 0x26a2388c1691229) (w 0x11d44c54865858e 0x245616489b690ff 0xa307c60f0005 0x182c00146118c22))) (q (q (w 0xe30680028c17 0x26a010c61f0041 0x18c40b7409b8c42 0x187e319816e8c1b) (w 0x5ba310c63502dd 0x18e40b746318c6e 0xb5633d82d482df 0x26a2fdc7170bf5)) (q (w 0x19d4010409b8e12 0x18ce38086b88043 0x182a31ac7030c89 0x1c0c30f460b8e06) (w 0x18de37b86ba8c3f 0x1b2a31cc6f70c7d 0x1bdc001463f8dee 0x188637b86208007)))) (q (q (q (w 0x18c2322c6f70cf1 0x1b6c16a46318db6 0x19d635a869685ab 0x1a3a307c6b50c1d) (w 0x19cc31746798d6a 0x190e33986428c5f 0x1222308c6730c21 0xb2c24344898596)) (q (w 0x122e165848a890f 0x121a244c4950911 0x12542454487892a 0x19ce169848e8917) (w 0x4233dc2d30021 0x1fc4008468f8fca 0x1ad63f680108d2f 0x4235cc7650021))) (q (q (w 0x1c9c00846bb8fd2 0x1b6e1bc887e8d97 0x31c1e988f50949 0x1cfc3c882ed0906) (w 0x1314139826f1462 0x18043d385cf0ba6 0xeb41c081090cde 0x1e7c1c887990726)) (q (w 0xb8c1d88a650f52 0x19be3cb80d5016e 0x173c3d3867d149d 0xf3425283e9098a) (w 0x120c45a88c91292 0x4241c080d50b0a 0x19f63cf80b70cde 0x19e237bc1090bfd))))))) (q (q (q (q (q (q (w 0xf34380c3ef07d6 0x95e12b87908e07 0x10941e9815906c9 0x26f447588c91126) (w 0xc84384c9e5116a 0x35433e857b0a02 0x2bc3cd81090702 0x2dc33782e10736)) (q (w 0x1bdc235879905da 0x6f4281467d8f3e 0x1a8443084a50906 0x96c3c880d307a6) (w 0x15942b084c50316 0x19f42f087a306ea 0x1c05480af05da 0x1bdc23587990736))) (q (q (w 0x1e7c05b838101aa 0x29a4084866f05c2 0xbec1cd41098212 0x422337c0af0022) (w 0x6fc2fb467d943a 0x62412a85c90b62 0x2bc17e85850986 0xd2c1cd80070152)) (q (w 0x11a40a7833705c2 0x140402a867d08d6 0x42424688e70a6a 0x3563cb80d5016e) (w 0x224c084c32714cd 0x1e6c3cc867d937a 0x18043cf83670f42 0x11dc3d487a713e6)))) (q (q (q (w 0xedc2d285a30776 0x3543cb848f0b06 0x143c53287a88def 0x1e5c263854b0a1a) (w 0x1e8238bc0d50f42 0xe443cc80d50cfa 0x21fe3cf879705c6 0x295430285530f45)) (q (w 0x1c542aa85ce8aa7 0xd9c43f85530f4e 0xebc1d683b108ee 0x1e6c3cb82e30dee) (w 0x1bde475868a8aa7 0x1e4238ac3670211 0x4344f7487f84de 0x25c6126822891eb))) (q (q (w 0x3543cb848f0b05 0x154e2a985fe9317 0x154c1c9844b135d 0x154e06a879705c6) (w 0xd9c1ba87170f45 0x23d43ae845f08fa 0x26f44f28909113e 0x99c060898e8e2f)) (q (w 0x269610582230f22 0x29944d4c35108f9 0x1e4c38b87a908ba 0x25fc201873f134a) (w 0xe6c105879b0f2e 0x109238bc2e1015e 0x26de08b89a5864e 0x1e5c24787170b09))))) (q (q (q (q (w 0x262c3cf855301aa 0x1084086875c8e2f 0x1e9a4efc43d08be 0x1c5423e47178e2e) (w 0x227c47a875d08be 0x27be4de89e51126 0x269a4ffc8eb13c9 0x11dc21e89a7864e)) (q (w 0x154c4b0838106ea 0x1e4250ac0d50f42 0x27d41e780c70dce 0x1c05480af10e2) (w 0x104c3cc839b0e7e 0xe0450a83e90802 0x154c17087171316 0xd542b247178f36))) (q (q (w 0x1e8c2938a649317 0x1e5c30086050f52 0x28964bf8552942b 0x28de1cd80af0b09) (w 0x28543d38a250802 0x1e5c24787170b06 0x1c5e06a855305c2 0xb844dc845d08f5)) (q (w 0x3542a98797091e 0x28ee1ba853a942b 0x11f4527c3750781 0x1e5c24789b908ba) (w 0x163406a855305c2 0x1c5c50a83e90f4e 0x133426788b2942b 0x29662e482ba94ab)))) (q (q (q (w 0x64412f82eb1165 0x263c12483d10706 0x88c3c880c7079e 0x17ec3c989f50cc2) (w 0x1e6439f89ef10e2 0x28941f484010826 0x1e543ce858b0416 0x1e7c3cb848f0ef2)) (q (w 0x1e843cd85530676 0x28542d087a901aa 0x27a42f442eb8e2e 0x17a24f7c75d053e) (w 0x10f422f8a099412 0x289645b85b0942b 0x1b9e00380a90dcd 0xa5252ec1070eb9))) (q (q (w 0x2b4533c299037e 0xb843cb8a2494e7 0x11dc51d85fe944b 0x1c5c06a8a251477) (w 0x213c2104a758aa6 0x1c14475884f8bd2 0x1e6c53bc85b13ca 0x29e621e87a90702)) (q (w 0x285438286a713bd 0xe043cd8a790f26 0x26fc2a749df8f52 0x285613e84f0937f) (w 0x29d42d089df1475 0x15fc2c680d50aa6 0x11f24efc71705d6 0xfa43d38a4f144a)))))) (q (q (q (q (q (w 0x154c38b858d13be 0x31c3738790944b 0x1cfc43889f5079e 0x100420987990736) (w 0x15fc4ef83e9144a 0x154c17082eb0702 0x117447742eb8e2e 0x180430287a90f46)) (q (w 0x22b2477c5530f4e 0x23bc4bf89df8b96 0xbae38b82eb0aa6 0x1134219834908f9) (w 0x23be2268a3a8e2f 0x1e6447783e90d51 0x1e7c38b8381072a 0x1aa62a982eb01aa))) (q (q (w 0xd441ba85e10f45 0x1134354847d0e2f 0x253a175c55305d6 0x26422a9c7a30a4e) (w 0xec42c546a9875e 0xedc1ab43b18b0a 0xe0444985830212 0xc9c3548709137a)) (q (w 0x27143ae48ef85da 0x11a43cd843d08be 0x1e9c138873e9323 0x1e4405e80c302e2) (w 0x265c1e884a90b7e 0x1b448a83070612 0x4241b2858d00d2 0x224c43089f50b06)))) (q (q (q (w 0x26f443883810df2 0xb8c19d870910b6 0x123c3bc879d11de 0x1e6417683270f2e) (w 0x11a43cd879f08d6 0x9c606a87a105d6 0x168c3d486010f4d 0x227414148ef8b4a)) (q (w 0xaa419a8793084a 0x18043d485f50536 0xf4c069887e944b 0x174c35b868d1192) (w 0x1e9c508848111de 0x160c1c083ad144a 0x1aa41d8820b11de 0xc9c3cb848f05c6))) (q (q (w 0x1e7c235879905da 0x1e8417584690f36 0x291a35bc27101aa 0x1594508c3650412) (w 0x178435687a31126 0xc9c2fe83551322 0x3543d084690f36 0xbac235879905da)) (q (w 0x9c435b87170f3e 0x18142a989b8944b 0x28422a9c2e10b66 0x171c35085671126) (w 0x180c3d184811492 0x154c3d385a10f52 0x17f43cb848f0b06 0x1e84234879b064e))))) (q (q (q (q (w 0x11ac3cc82ed01aa 0x1adc38b879f05d6 0x1092138ca2504e2 0x34c08b83d30d3a) (w 0x1b9c53987910f26 0x9c41c0839b015e 0xc9c17686b705c2 0x11ac23487990f36)) (q (w 0x3543d0879f05d6 0x21c435789c484e3 0x154e29885fe85d7 0x24bc35bc9b30f46) (w 0x120c3d48327137a 0x116435487a10f36 0x4640d146e78896 0x294435b87a88233))) (q (q (w 0x26f449784ed0a1a 0x1e6c4fd83270906 0xb8c37387a1135e 0x68e06a82710f2e) (w 0x1e8c4d9892f1379 0x1b9c4fd46b78f42 0xb8c13881a30b06 0x181a0d1c0d50f2e)) (q (w 0x19e446d86470232 0xfc17782e7068e 0x13b4279841f084a 0x24bc357836106be) (w 0x1e744de88711126 0x46619387790f2a 0x191e52881cd0be9 0xbbc01e81110c1d)))) (q (q (q (w 0xd841af84250d7a 0x46444986af0912 0x1de43ca89bd10e2 0x12743d0856b064e) (w 0x11dc1b387990742 0xe441d6879b0dce 0xb8c0d183810726 0xf606a82710f2e)) (q (w 0x68e08689ff0845 0x4342f588a50845 0x2772373c29f088a 0x1a44241835f05ca) (w 0x289a508c8710d6e 0xb9c3744a258b46 0xac415f4a3b85de 0x291e5238360949f))) (q (q (w 0x26ca53ac36706fa 0x1d7424189c50da2 0xc9c21e845b0d52 0x173c2628a0494f3) (w 0x1e8c2878a110b46 0x1e8c53c83570f42 0x17f43cb82e304e2 0xf4234879b064e)) (q (w 0x1d72508c0d50f42 0x29e621e845b05d6 0x120253dc4451389 0x29e4438869114ea) (w 0xc9c3cb82e31422 0x1e8401e84690f36 0xe043894a1181aa 0x24dc21284ed0e27))))))))) (q (q (q (q (q (q (q (q (w 0xcd428689e511d6 0x22dc2d285f514a2 0x1e5c1718a110f52 0xf4234879b064e) (w 0x108a508c0d50f42 0x45c14187a90bc6 0x88c286879314a2 0x23ac49b879109da)) (q (w 0x82c4f28a07113e 0x161c39f87a70906 0x102c4aa83b70b06 0x1e6c1938a11075a) (w 0xf423584690f32 0x3543d0879705c6 0x26422f1c97f007b 0x1114175499193fe))) (q (q (w 0xcce24183329423 0x24dc36e89b30a96 0x2946287868b11d2 0x18c38f83770901) (w 0x26441ab8a5106c2 0x17f401e82710f2e 0x1e842f1832708d6 0x2a41cd4a5181aa)) (q (w 0x12044c887a094f3 0x178c52887a306ea 0x161a2f1c0d5007a 0x23c30749918b62) (w 0xd841cd806d00d2 0x117c52289b90d7a 0x1d7434884830912 0x1e5450888710d6e)))) (q (q (q (w 0x1064170856b0ef2 0x29463d083270bae 0x18c53ec9d506c1 0x2a0622f899e94ff) (w 0x29145408a7f0e3d 0x1cfc0ae875d08be 0x1e841938a510806 0x29fe0b0871e94a3)) (q (w 0x1cfc0ae875d1502 0x17aa528ca510826 0x97446c82bd0536 0x1e44063898f13ca) (w 0x2942541c20b0446 0x178c01e8271093a 0xb943844a5181aa 0x120c4dc89dd0702))) (q (q (w 0xc9c3cc85d70d6e 0x120c35b4a858f42 0x2a1e3cb85cd029e 0x56c524835b0a9d) (w 0x216c30c89f50dba 0x104c39f80c310e2 0x7bc1538793022e 0xc9c54382c1057a)) (q (w 0x1e8c2878a110eba 0xb842fe8a850f42 0x178c06a8271007a 0xd6e528846b0f32) (w 0x29261ad855304e1 0x82c528c3810b0d 0x16c408b8283084a 0x213414d82a70f26))))) (q (q (q (q (w 0x2a164f2889f11d6 0x82453fca7f0e7d 0xc9c54289b50826 0x175c2f18a110eba) (w 0x292401e837505c2 0x3543d0827106b6 0x1a44031836086b7 0xddc38f8871064e)) (q (w 0x35423e87a106ce 0xd6c3d4803d08ba 0x26a64d48a2c8bc7 0x291a524c26710b9) (w 0x22ca523c36706ee 0x134414183a50462 0x1e4c21184250332 0xaa419a885d0b7e))) (q (q (w 0x29942fb858d0536 0x1de43ca879d0f2e 0x1e9c193845d0676 0x1be44f288eb113e) (w 0xf41ad87a910b6 0x288a1d2c0d50f42 0xe9428684ed0906 0x17f4138879707d2)) (q (w 0x11ac4f28937064e 0x1e8c06a87a10bc6 0x29944d88560874b 0x12041f483a50a4e) (w 0x1e9c2fe845d0f2e 0x1a44523885b0df2 0xc9c1ad87a910e2 0xf42f180d50f42)))) (q (q (q (w 0xad40ae875c874b 0x178e24084130e7e 0x28b42d085f506a2 0x1ea401e845d074a) (w 0x143c315435b86b6 0x18ae3d087a3074b 0x1e8a4d8c4d7138d 0x57c3ae4a238a1e)) (q (w 0x13b2542c127148f 0xaa42fb4a87926e 0x298612e8a609513 0x1c042cc885d0bce) (w 0x1344309816f0cfe 0x153c2a581ef032e 0x279446c850f0caa 0x872545c85b0dba))) (q (q (w 0x8fc049823109a6 0x1be41e7885d0b7e 0x8c643889f510b6 0xa0a546c3e912fd) (w 0x17dc2c6829b0462 0x2a3454587a914ca 0x2a143c989e5113e 0x1de43ca879d0f2e)) (q (w 0xcec06a87a10ad6 0xd6c3cd844d08d2 0x8c638f8103007a 0x1e624dfc50f137d) (w 0x1e8c1c083950462 0xd441ba84330872 0x11a41b383770692 0xf41ad879b089a)))))) (q (q (q (q (q (w 0x11a423e42318f4e 0xf41ad879b089a 0x21fc16042318462 0x104c1e7873f018e) (w 0x153c0f7897f07d2 0x216c43886dd13ea 0x10cc3d183810a1e 0x1e841b3834906ea)) (q (w 0x11a423e8469089a 0x10ca532c7a9089a 0x1bf41ca8a858692 0x2992545c44d08d2) (w 0x8c454587991352 0xd6c3cd8469089a 0xf9a01ec03d01aa 0x28943d340d585f6))) (q (q (w 0x1ea430186010f46 0x2892118c3b508b2 0x1e8c3d3835b8812 0x191a4d4c6030c02) (w 0x26a43d488ef0462 0x9c401e879705c6 0x14c44d887a68463 0x17843d487a30c02)) (q (w 0x9c43cb8355116e 0x178601e82310e2e 0xf4118871708fa 0x149c15985f691df) (w 0x180430287a90f46 0x26a62f0803d0462 0x1ea42d085e30be9 0xf411887170c06)))) (q (q (q (w 0x178e4d487a70bc2 0x120420981610e7d 0x1e8c4da82090e3e 0x23bc4d487a70bc6) (w 0xf4118871704e2 0x214080403d8bc2 0x18742f240858582 0x163c242850f0ae6)) (q (w 0x1cfc12e80848463 0xf0437c83f30b82 0x1e8c263837f10b6 0x1e62042c58f0f3e) (w 0xef41da808513e6 0xb8c22c87a9075e 0x11c401e87a50f2e 0x9c614d82be810b))) (q (q (w 0x143451845e183de 0x187628787a10bc7 0x1c542b986ed0d19 0x17fc29787a1090a) (w 0x1e5c4f987990712 0x1a363cf803d0f4a 0x1a3238ac2e506bd 0x1e942c783af076a)) (q (w 0x11c422c87a9007a 0x112c3cd87a7010a 0xb8a042c79705c6 0x1792346c7971346) (w 0x28c438287178a1a 0x8c421087a10d4e 0x11ac3cc8389020e 0x1d7421e868d0bfa))))) (q (q (q (q (w 0x163c225879b08b6 0xb8c22c87a90f4a 0x1e8c01e84910f2e 0x229421042318f3e) (w 0xe2408385e50d1b 0x11ac4a787990a1a 0x1e943d3858f0bfa 0x116c3ae847f007a)) (q (w 0x112c3cd84590f52 0xed43d38231087a 0x216042879705c6 0xc9c2f288a5083d) (w 0x17fc29a87a10a1e 0x1794472835e8463 0x1e82472c50f064e 0xf7417288e5143a))) (q (q (w 0x10f411883890f32 0xed423883670f52 0x163c225879b075e 0x1ea401e87a50f4e) (w 0x2143cb82e308b2 0x28c43d042318f46 0x1794241861c91cb 0x1a9c37687050ae6)) (q (w 0xe2408384210d56 0x11fc2fe846b0f32 0x1d741da843d0462 0x163c225879b08b6) (w 0x1ea401e87a50f4e 0x1e8c3cb82e308b2 0x179424185e28463 0x1a9c37687050ae6)))) (q (q (q (w 0xaf230ec4210d56 0xe2453848ef84ba 0x26a623587991347 0x10f404282310aa6) (w 0x112c3cd845b0eba 0xf43d2879705c6 0xc9c543868a810b 0x1e84242850f0212)) (q (w 0x4263cd87971462 0xb8c1dd83b512c1 0x1b92118c0850f2e 0xc9c2a5841f0d5e) (w 0x17fc29a87a10a1e 0xe242388367087a 0x12cc2ff468b8f52 0x11c4345879907ba))) (q (q (w 0x26a423f44b3898a 0x10f411885cf0966 0xeec1d78459076a 0x112c3cd845b0eba) (w 0xf43d2879705c6 0x1b1a118c7a3010a 0xbb4252841f0d5e 0x11ac51744b3864e)) (q (w 0x1e944d187990d17 0x1e6c1d7843d007a 0x289c22d875d0896 0xb8c1dd83b50462) (w 0x27c2042c0850f2e 0x1a342f4423183de 0x23d42b784208d1b 0x219c1af46c78bd2))))))) (q (q (q (q (q (q (w 0x147c2b246e58a96 0x26d6042847a9353 0x29dc375820b0aed 0x45c3c989f193ca) (w 0x1e5c4da85fd0c3a 0x1e942c783890832 0x276c3724a2f807a 0xbb4518850d0386)) (q (w 0x1e5c3cf8491098e 0xb9438146e58f46 0x120c24389dd0d7a 0x21c437589f50ae6) (w 0xd9c372849d13ca 0x110c23d84810bfa 0x1e743d4858f145e 0x10643d380850f2a))) (q (q (w 0xf43d2838909ca 0x1c0e1c4841a8dcb 0x17d43ae83bf0295 0x52e0818335020e) (w 0x17dc15f850d1285 0x25ac2a749db8552 0x141c3c8850d04da 0xa14141819b042e)) (q (w 0x57439f89db0f26 0xb9c1e6496b827a 0x1124359864507de 0x1094190896b0646) (w 0x1b7444f88eb13ea 0x1c0c42d89e510e2 0x1e7424083670296 0x175c1c483a10f2a)))) (q (q (q (w 0xb8c37289b50bfa 0x1e8c3d380850f2e 0x11ea224c03d0f4a 0x1e64042864588d6) (w 0x1c541ee44498892 0x1b964ee879e8d67 0x464384848505ca 0xd9c3cc8389064e)) (q (w 0x11ec24085fd08d6 0x1e9404282e30742 0x1e5c01e84930f42 0x97415d44498892) (w 0xa4008496b83de 0x276e4fa83ce936b 0xfa4517c0c310e2 0x102c538c73f14cb))) (q (q (w 0xb8c1fc87990712 0x112401e87a50f2e 0x426084879e8893 0xbbc53bc2e710c9) (w 0x120c27388e4950f 0x179c2b98a750a1a 0x21c438286eb0d22 0x163c3cb885b13ca)) (q (w 0x239615a8a4689cf 0xa6c47284e70f51 0xdf438f85fd0832 0x120423587990712) (w 0xf43d2808508f6 0x112622487a7109a 0xcce2b983330b7d 0x1e943cc838914c9))))) (q (q (q (q (w 0xfe4205873f007a 0x11263cb82e30892 0xf34276892f0d41 0xe2419382ed090a) (w 0x283405288fe89cf 0x10dc02980a587c2 0x11a423d48e58866 0x1b92523c08511ff)) (q (w 0x1e6a372c2e505da 0x29d2523c449148e 0xf02532c8710d22 0x244a53ac58f143a) (w 0x86c109803f0032 0xa141b0835f09a6 0x186c348854b0506 0x216c2fd88710dba))) (q (q (w 0xa6c154850d0f26 0x29d43d489950be2 0x11a43bc87950f3a 0x1e5c4d78a450f46) (w 0x10dc08184330642 0x29161f4803f88d2 0x1e5c4d7852f14d1 0xedc5228a8b88d2)) (q (w 0x11243cd8a47075a 0x1e9c042879705c6 0x1b92224c03d0f4a 0x81c1604a458906) (w 0xb9c05f8864948f 0x2a3e28a88b2951b 0x16e416081ef0aa1 0x1b7437c85c504ba)))) (q (q (q (w 0xaf22dcc6f90b7e 0x2a4e2f38a918536 0x15e410581af0d11 0x28c445a84830dda) (w 0xafa344c79712ce 0x2a5e1038a95854a 0x85c2c6870b0f21 0x120c37685790ae6)) (q (w 0x1e5c4b38a31116a 0x2252344c6890f26 0x17f43444a9985da 0x1e64234879b0712) (w 0x11ec01e87a508d6 0xb8c2248409010a 0x143c2a546898f2e 0x12ec0a584c50f52))) (q (q (w 0x1e8c172879f084a 0x1c2424286dd0d5e 0x46442d887114ca 0x1a243d08493064e) (w 0xd9c3cc879b0712 0x12042fe846b08d2 0xe8401e87a508f6 0xb8c2248409010a)) (q (w 0x43436340858f2e 0x21345114119888a 0x120c14d85010f42 0x1c142b985e50bd2) (w 0x108435586a70dda 0x1d743d481070b1e 0xd541a5845f116e 0xe240428797087a)))))) (q (q (q (q (q (w 0x10820a5c03d0f4a 0x295a344c107088a 0xd8a353c58d0b1e 0x1bb43488573148a) (w 0x18c35388b510e2 0xddc1a883750e3e 0xe240a5848106ce 0x25fc2fe846b0f32)) (q (w 0xf43d287a7010a 0x1e8447589c48297 0x52c3cd46a793ca 0x40c10582948297) (w 0x1bbe377841e8d8f 0xafa511c26d0579 0x27c05c4a4583de 0x295e0a8809f829a))) (q (q (w 0x974532ca910bd1 0x163c4f289a111b2 0x2a4a54dc3e9087a 0x97453a87a10a1e) (w 0x27944d088d91527 0xfa423e83750f46 0x1e940428a9b0b1e 0x21441994a9b807a)) (q (w 0x1e5c1e088b50dda 0x15842628a428783 0x1e7a521c58f0a3a 0x1bb442882ed0666) (w 0x1e8419388b50e12 0x1e641c483c11486 0x2a6c2fe846b08e6 0x163c1f480850f2e)))) (q (q (q (w 0xcce3d3803d0f4a 0x17f446486e50799 0xd44249847d116a 0xf43cb85210a4e) (w 0x17c21e0c08508ba 0xe241e046e58b5a 0xd4423e846b0f32 0x21422e803d0f4a)) (q (w 0x117401e82e10dca 0x1e6c19987a9010a 0xd92199c14b07d2 0xad42fb43c180ba) (w 0x2a7603686e89537 0x118e231846505c5 0xe044d34a9f8bee 0xcd454f875c9543))) (q (q (w 0x107a19ac797020e 0xc8420f4a9f8702 0x14d41c08aa38a02 0x17da552c0b7091a) (w 0xed44c44aa7838a 0x40c08689d89313 0x2aa64c486e493b3 0x1702555c58f0c59)) (q (w 0x2ab62698551032a 0xf72557c50f0bc9 0x2a41cf4ab18702 0xafa054c3e507ba) (w 0xbdc25d4ab38412 0x2ade16e8a30956b 0x2ae62b283170ac5 0x1bea1acc3590949))))) (q (q (q (q (w 0x2adc55246fb8a6a 0x10643cb8535091a 0x2ade24689b8954b 0x14d455dc48d0a01) (w 0x171411c859c957b 0x9745484abf8b7e 0x10400a86109523 0x271a560c36306be)) (q (w 0x2b162988ac389b2 0xf341e88095071d 0x1bc42628abe958f 0x1e7c24486330976) (w 0x2b0434c46f18906 0xf341e88095071e 0x2dc18082d4812b 0xf3456383810d2a))) (q (q (w 0xb563d287950f3a 0x15dc105823f05e1 0x121a178c25d017a 0x11b42ff46958d7a) (w 0x2afe10482c08d33 0xd8c1af8041065d 0x221e2978886865f 0x13b206ac0df01a9)) (q (w 0x239219fc347067e 0x1b5a1a3c46d072a 0xbc41e7463f8c7e 0x1b5e11b861285e3) (w 0x1ea2472c8bd0f51 0xbdc1ee4ac791ee 0x2adc16f80b69593 0x2b2e14d884c816f)))) (q (q (q (w 0x2aba566c6a91371 0xc841b04aaf8b1e 0x123427d8aba959f 0x12f2569c53515a3) (w 0xa5a56ac4c30622 0x1a43744ad78552 0x2aec1a58a3095b3 0x8b414c4abb891a)) (q (w 0xc5418d888695b7 0x2b7e091829695bb 0x2b41ce41b98372 0xcc451f8ae18872) (w 0x2b8e23482e1089a 0xfa572c9c108f5 0x1afa01fc7a71516 0x15dc24382130c26))) (q (q (w 0x2ab417683c50ae6 0x1e741f4847906be 0x242401f858f0ef2 0x26f437688510d22) (w 0x2a2c3d188b510e2 0x1e9c3cc84330642 0x27ba01fc46909ca 0x1e9c2c7843d08a2)) (q (w 0x2b43cb888893df 0x27bc01f8ae7873a 0x2b8c22482df0b52 0x290a01fc7a90f4a) (w 0x14bc1ba814b07d2 0x11f20a5c0850f4e 0x261c19945a992f6 0x1044517873e93df)))))))) (q (q (q (q (q (q (w 0x3441e94a2f87d2 0x121c10d886505da 0x23ac2b98577084a 0x22d44f288c90dda) (w 0x110c21f86790d7a 0xb7418081170c3a 0x1e5c4f785fd0666 0x13943bc87950f3a)) (q (w 0x1e6c1c487a90b1e 0x17a210dc7a70f32 0x23642bb842104f6 0x22d44f286ed11d6) (w 0x1e6c1c4821b087a 0x1e942c78799007e 0x164201fc7a70f52 0x16a210dc38505e2))) (q (q (w 0x11a42c8c79705c2 0x26bc16f8ae68c3b 0x11a43cb861d0892 0xb841ce84328893) (w 0x222404283490242 0xa7c3ae898708fa 0x11243d1850f0bce 0x1e9c3d2858f0f2e)) (q (w 0x11a43d089e511b2 0x10f42288a088893 0x1e9c3d2858f0892 0x26da224c9e511b2) (w 0x23ac224879b0712 0x1e6401f87a113ca 0xafa01fc7a90f4a 0xfc3c944499286)))) (q (q (q (w 0x161c08188c4807f 0x15042e0461d886e 0xb7c3cb85a8918b 0x26de4c3803c9287) (w 0xc6c23f49ef88d2 0x17ac28685611413 0x11a429789e511b2 0xb7c3cb897b053e)) (q (w 0x28244e34a43807a 0x282616f879712f6 0x129410584e90501 0x123c17684cf0b0a) (w 0x184c50485310f3e 0x16342cd85990cfe 0x23642f585e90a26 0x22d44f2861b1292))) (q (q (w 0x1e5c52187a10bf6 0x1e9c3bc87950f3a 0x11a401e83010f32 0x11443ae829f087a) (w 0x1e4c3d4803f13de 0x122c50e8a5a89d3 0x14542cc86790d7a 0x279446c85eb0bd2)) (q (w 0x13a43d1862b09ca 0x10f4228875d053e 0x1e543ce846913de 0x1e4c3cc87a90f4e) (w 0xfc01e83010ad6 0x123428f8a3089d3 0x27be29782dd0f2e 0x28261f484111481))))) (q (q (q (q (w 0xc8c19489f91229 0x10f44fcc4230842 0x23244758a090902 0x17ec45a89e510d6) (w 0x45c4f7879f05da 0x1e4c3cc87790f3a 0x25ec274879b0602 0xfc01e82df0f2e)) (q (w 0x2b1424789b893df 0x250c21e89a70702 0x1e5c4bd84e90f36 0x1e8401f803d05be) (w 0xe044dc4a4193de 0x45c24784251487 0x29042fe89c709b2 0x1e8419389e511d6))) (q (q (w 0x1e4c3cb897b13de 0x1e6c01f803d05be 0xc8454f44d989d2 0x290656980b713df) (w 0xf3420f83230e01 0x122c35e89b90702 0x1e7c52d82ed0906 0x1e543ce84e51482)) (q (w 0xb7c2b587990f4e 0x13a43cd803f007a 0x279447588b51192 0x28542114a9f89b2) (w 0x1e8431583270a1e 0x1e6c3c987a9153e 0x279449b88eb09d2 0xe6a50ac4d90f46)))) (q (q (q (w 0x2b4c05b83370016 0x1e9c272848b14b6 0xb7c16e856b0f32 0x10fc33c86bd09b2) (w 0x285422187950f3a 0xc04274879b0f52 0x290a05bc03f007a 0x26cc2128a158906)) (q (w 0x2dc3d08117064e 0x1e8c4f288eb126e 0xb7c274879b09b2 0x1ea43c9803f007a) (w 0x1e94571814a807f 0x164404240b7810a 0x1e6c1c489a68297 0x1e840a5843d089a))) (q (q (w 0x1e943cc8085016e 0xb745738a8a816f 0x10f44f8414b85be 0xfa412e885c89b3) (w 0x17a414d847f057a 0x163c0a5843d09d3 0x2dc1bc87a70f4a 0x52e4f288d90f52)) (q (w 0xe244d3843d1285 0x1a8c3d0814b0f36 0x1e943cc87a9016e 0x52e2348332816f) (w 0x12022c8c0d110c9 0x52c1bc8a2f09b2 0x2dc234879b0712 0x1ea43d387a50b1e)))))) (q (q (q (q (q (w 0xf3205bc03f0f32 0x123c17689b90702 0x1e5c1f48ac50f3e 0x232423f82df0f32) (w 0xf41bc86a3116a 0x88c4c844d9816e 0x265c1e687910702 0x4442c849438f32)) (q (w 0x164621083d3083e 0x13142db87170ac1 0xe044dc8483094a 0x10f44a183eb0b22) (w 0x23ac46c8a090902 0x22d44f288c91292 0x1de43ce879f05da 0xfc3cc87a90f4e))) (q (q (w 0xf41bc830105be 0x11a43cd85fd016e 0x13642fe8ac309b2 0x2de05b803d06f2) (w 0x10cc21c81290739 0xb84226847d0692 0x136601f8333010a 0xfa45578a750f41)) (q (w 0x1e8c4c3847f087a 0x16464f288d90f52 0x86a2dbc0af14e5 0x14540b78a8f0e02) (w 0x17a42f2875d0542 0x2ab44c3843d08a2 0x1e543ce859106ce 0x23243d187990ef2)))) (q (q (q (w 0x236445a88510dda 0x163c4de890913ca 0x86e18087a90f4a 0x23241f482f11341) (w 0xbc62c788b50dda 0x82c4c3843d109d 0x86c3cd83890aee 0x1bb401f879909b2)) (q (w 0x279446c88eb116a 0x1ea43d2858f016e 0x13664db821b8f4e 0x13a64f288d909d1) (w 0xa4a2c8c2ed07a1 0xa6c541871794d6 0x1e8c3d0862b0a1e 0xb541b48094909f))) (q (q (w 0x213c29a879f05da 0x1cfc27485990bfe 0x1e5423f83e90822 0x1e643d487a70ef2) (w 0x1a4445a88c9007e 0x15ac05b87a310e2 0x106421e821b007a 0xa6c224409589b2)) (q (w 0x1e8c3d0862b0a1e 0x1c0216ac9bd1212 0x152c2dc86bd0682 0xbb4263848b06be) (w 0x139437d879f14b6 0xd9c18b830d05aa 0x1e9c3ca879d012a 0x1a4442d87990f52))))) (q (q (q (q (w 0x1e8c4de890910e2 0x86c01e856b016e 0x1e7a04ac4d9087a 0x131c42784498df6) (w 0xc3c18d85c50e7e 0x21443d183e90822 0x214a274c03d116a 0x259c16a8551154a)) (q (w 0x974274847f06ce 0xa9c15f82bd03de 0xfc3cc87a90f4e 0x26f448489e511d6) (w 0x119c21e80b70f46 0xf416e82df09b2 0x25604a879b0436 0xc9c4d38a151365))) (q (q (w 0x27c210dc9e5126e 0x42216ac58f0712 0xc5c18689670976 0xbc4241848106ce) (w 0x1ea42c783890ae6 0x1e6c45a86ed0f46 0x21944d9410985ba 0xe0c1c587a10906)) (q (w 0x1e7c1e786fb0976 0x1cfc17682ef0186 0x1044187831b1412 0xc043bc879d07d2) (w 0xbb422487a085e3 0x18c1b08363064e 0xdec18b830d0e3e 0xbc424084d986ce)))) (q (q (w 0x1ea43d381090f4a 0x24dc45a88c90f32 0x1e8c438869113ca 0x1e6c0a585fd016e) (w 0x1532084c09508d2 0x296c26384830bc6 0x86c3d08a410f3e 0xb5415f87a503de)) (q (w 0x1e5c084843d12e6 0xfc3cc87a90f4e 0x26f448489e511d6 0x1e6c2fe80b70f46) (w 0x52c16f82dd08d2 0x3f812a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(16,130868802688602808906743815),(18,109962371203209),(30,133604085973038),(31,9298276023516624060462),(40,1071985919098314891),(66,918844286824349742),(77,126033542186047456325828627),(79,66498742345054909268926604),(82,549710667370013835315414908974),(84,73148203422957272563351750),(106,8523395679382683443335),(140,63145348290971402350547984298843529245),(152,119859250954395),(153,107214867234971),(167,71939646596776410226426050),(183,1819509228529057826),(190,10846928735012546469894),(191,10847144907794660253702),(192,10847144912192706764806),(194,8523269556600267137170),(201,7302553858654636807934968194465862),(209,4722780864068108902429),(210,1342130966965346314),(212,72846562326914918312853680),(220,1058449279075721355),(270,34458075451054643992657938),(271,11289920815357093109778),(280,466993),(299,55617155526880787331203118),(312,1441853),(372,16040820952),(373,576519582350270493),(378,12027736550504451858438),(382,117661167575174),(383,126457260597382),(407,100957481266341228285886534),(409,9150566955241545138222),(410,76473265854643675301527579),(411,119860459298954),(412,128656552321162),(415,1630361895557636173),(417,12550865053),(419,73450361095388234645880878),(427,14765719633),(428,13208337187768711651403),(429,1121529914053157077),(455,12470512453668838203410),(461,981902380739747986),(462,1089988771796639890),(463,1089990970819895442),(466,4722929494952654897212),(472,133605831123122),(480,183628039012422),(515,977399330331181209),(525,576511335945879578),(548,73450914556247342731542574),(553,1139532216458084546),(561,1139532215182966941),(572,122060556402769),(579,194620672491619),(580,194621209362531),(581,194621209395299),(584,16242229475),(601,264950604278852041718247383122),(618,13282196226605859799080),(620,827017396197819954354291662894),(627,34760602292582301121052759),(636,2809984),(637,1071987019214504138),(651,1639378441399517260),(652,1639378441600868428),(681,16175128798),(712,1540287703315832854),(718,13724936101522781667380),(719,13724936103172250435636),(724,1085489570752659650),(731,14161502355),(752,499761),(765,3539072),(771,14351864145614343323654),(772,14020628948305098670140),(773,14499438098204019736582),(774,1747451634491129890),(775,14942159955973048975366),(776,15089733908562725388294),(777,1842027226665910306),(778,3449143),(779,31435871654542306642804758),(780,3514655),(781,3547451),(782,6369280803736230665563365718851643),(783,1769969632627982370),(784,1787984031137464354),(790,576529479565672540),(791,3350817),(792,1805998429646946338),(793,3187043),(794,3219755),(795,3252579),(796,3252519),(797,1139547611231617208),(799,2990441),(801,3350823),(802,14765719767),(803,139104597278933),(804,1661854653933240334),(807,2482304),(809,11179303431549678649392),(810,14020088512500382261301),(813,1400645325454360590),(816,3547447),(818,3121467),(819,2580608),(823,571994192429384540482069487754),(825,15705358563),(826,3318099),(827,1022387491137445958),(828,14942313105852063088706),(829,124804368777350),(830,4722848424660730306640),(831,15052993570294320398402),(833,3187019),(836,1558314196654506013),(837,9187514494833246404802),(838,316950433268979313835501912090),(839,1035908187906162790),(840,3514703),(842,222108463186019),(843,1089951383434608754),(844,15973703895),(845,3383639),(846,2842967),(847,116560246309013),(849,16175161566),(851,70728580490904793589858333),(852,133605831188693),(855,3514715),(857,100953497265085994234413130),(858,1080944184179867760),(859,594281947437473454887581335598),(860,702641815480746012),(861,1053922586415644778),(864,13208413754460270772294),(865,119311240405195),(866,132507124990160),(867,103366642786331),(869,657604719695413264),(871,2973999),(872,2974043),(875,15089887045796080451618),(877,9335138000213433262274),(879,13909421554458692288560),(880,136355885326525),(881,122607224176686),(882,9335169527061367455956),(883,38690238400125353480118301),(884,2028448957264014187361744988487686),(885,3416435),(886,3449203),(887,35063091961364546388115530),(888,34347942535487391628687496273904391992810331078702),(891,2842959),(893,1094503917638443206),(894,136903963369680),(896,122408203798455938494070850),(897,4722884447410435317786),(899,1950088878576943126),(900,4722776358269995270214),(901,136905573990583),(902,13577348635934796931113),(903,122060287942813),(904,2170465435547780508135207559380998),(905,134156726853715),(906,183631797157962),(907,12617998514),(1057,8966117539351138853062),(1058,196819561537603),(1059,196819561537571),(1060,977397681399365826),(1061,3383655),(1062,1974460),(1064,3449209),(1066,74962293209729256948105416),(1067,1035930175722446875),(1068,1035947773545725979),(1069,3383424),(1070,576527280542253112),(1071,3088743),(1072,3481959),(1073,3088512),(1074,247615514018863101733507317766),(1075,3023183),(1076,576522881690370096),(1077,3547423),(1078,11142297321521979711530),(1079,1094478076094898346),(1080,3506304),(1081,2351232),(1082,2547840),(1083,130857723322563),(1084,67103316007406802958491783),(1085,11142315338119512449038),(1086,8965991420966902775942),(1087,1121498023718207534),(1088,999917328803635350),(1089,71939794188715908004135051),(1090,16980541611),(1091,1139543212648366288),(1092,120960977485978),(1093,1139547611231568050),(1094,103914385932346),(1095,136899466526856),(1096,963850593868234838),(1097,3481935),(1098,70374113460238),(1099,93693927983656080322551830),(1100,132506051084489),(1101,2744623),(1102,2842939),(1103,3416379),(1104,2580767),(1105,981864992377716826),(1106,3121499),(1107,1134987379708313724),(1108,837749804301860922),(1109,1548472),(1110,184),(1111,1499289),(1112,10884029409635961733186),(1113,247613398103517356856889901090),(1114,3440768),(1115,139103053611202),(1116,8781695141208057766023),(1117,16980345020),(1118,2072796),(1119,3481903),(1120,1914056233065955342),(1121,122060556427459),(1122,930969599633468180381940777009),(1123,1544765462205054998),(1124,3449175),(1125,2810143),(1126,819735405792378934),(1127,576487143736918030),(1128,3547439),(1129,2810191),(1130,2072751),(1131,136355885498585),(1132,3416445),(1133,14315123807345938333762),(1134,122060220686486),(1135,8781713157803979792559),(1136,1418664672638681126),(1137,18136064257745605194104854),(1138,120957957013550),(1139,1094504467595583658),(1140,3383631),(1141,3416411),(1142,1139547611231748312),(1143,1540153),(1144,157785287868430),(1145,9187528005075795230806),(1146,11585118278274758623261),(1147,2072817),(1148,1135039057694302232),(1149,121508719681685),(1150,13208413754460270542886),(1151,14765744344),(1152,14832328853),(1153,9150670558927857172656),(1154,576509136654090262),(1155,1085498366644265136),(1156,3481969),(1157,130857655943357),(1158,94905289007684416478355482),(1159,2332704912893443004169322554933270),(1160,1670866251771428886),(1161,247607957051741242705001398278),(1162,2028466291749516060052333485178886),(1163,13873000952519625441336),(1164,11142315338119445266446),(1165,13651153631026661179442),(1166,11437445227251558137903),(1167,9150422825756194070571),(1168,4722780864068645773341),(1169,13208332681418425950255),(1170,1071985919097937963),(1171,14020592919508079771708),(1172,1661854653933207566),(1173,9335137999664885547178),(1174,139102985822269),(1175,3481963),(1176,32644945066126123295129626),(1177,130854568714382),(1178,11585073225236054728730),(1179,3416427),(1180,139102986403949),(1181,1950091627960090666),(1182,1139545411738575036),(1183,122060489121946),(1184,8006823787225169404044),(1186,114852675792884724251983932),(1187,111225898334040836727767088),(1188,3449191),(1189,995415928400838850),(1190,995414828352340162),(1191,74962293218737005958660296),(1192,1103501219409232066),(1193,119311441690818),(1194,136903761952962),(1195,995411529817456834),(1196,9298280542513307254996),(1197,121510733349058),(1198,113643749955257344492765209),(1199,2744635),(1200,9187577558973267247304),(1201,1914089222441615402),(1202,911162558709718156508953706535),(1203,237),(1204,684627416971264024),(1205,12616933425),(1206,131406874820783),(1207,2028404386284037923460473700827142),(1208,837771247530205330),(1209,8154442781860312883387),(1210,122060287942867),(1211,999917878962200726),(1212,136352059801752),(1213,132505379938498),(1214,1094477526070509718),(1215,14899937485),(1216,1117014767741542552),(1217,1094477526070542490),(1218,12550750362),(1219,14899970249),(1220,139104060383445),(1221,8892402621749313249456),(1222,128108004573385),(1223,576491542320398358),(1225,8966135555399117086874),(1226,139104597270716),(1227,576509136654090295),(1228,999919527894032538),(1229,1094498968359362743),(1230,2842911),(1231,122060556312721),(1232,4722929499351238246456),(1233,4722884447410435317789),(1234,1558304301049856026),(1235,576519582350270546),(1236,1085498367852282032),(1237,1099011915513651410),(1238,1121518367436062870),(1239,70730351792736862400512194),(1240,1121528814340202704),(1241,13356005721448725102666),(1242,873790146729861258),(1244,9298276039463033012434),(1245,69521425950600936554037442),(1246,3473536),(1247,4722929494952654798896),(1248,119310703411353),(1249,1085498366040080489),(1250,1558304301117038621),(1251,132507124957392),(1252,3948044635120968810538),(1253,85772107710481),(1254,85772108693528),(1255,7674746351355872551052),(1256,9335124487216131842250),(1257,1099011914909311159),(1258,2744448),(1259,70373710807054),(1260,56826081346454177840341019),(1261,1932092624492707862),(1262,74962256325246109491986630),(1263,16712114393),(1264,8966176068551893532811),(1265,576527279736946744),(1266,3408000),(1267,576493741612023834),(1268,3121280),(1269,576529479565672508),(1270,576517383058546710),(1271,1558361483170775131),(1273,69521425955105635693035714),(1274,3514711),(1275,157231907782663),(1276,7018421854792489305353682847809562),(1277,134705074372821),(1278,134705074340053),(1279,2842752),(1280,183632468197446),(1281,576493191252230170),(1282,576522881959002192),(1283,4722911466257004249113),(1284,103371164369297972834910254),(1285,4722929492202868924445),(1286,999917878962176135),(1287,14899970137),(1288,576529478961553437),(1289,9187577558973267239112),(1291,4722911482203815600216),(1292,1035929081647349934),(1293,783709903885025303),(1294,15772475614),(1295,4722911475605067718681),(1296,1540287703315832914),(1297,12617965721),(1298,9187573055923462799573),(1299,1121530463808970968),(1300,1396163716999209010),(1301,1121523865061335251),(1302,1139547611231781084),(1304,71939794188743398680789186),(1305,1414180314733232170),(1306,2039961),(1307,73753441132045579415355603),(1308,14899871833),(1309,2028456387322249135360833805762570),(1310,1612413468148555846),(1311,1058467972921311437),(1314,1540145),(1315,1974456),(1316,4722911482202137485337),(1317,1558296054712582203),(1318,576493741612089370),(1319,1441949),(1320,134156727500883),(1321,139104530301141),(1322,2454431560583631633390943951290402),(1323,8117522258917835604108),(1324,1121531013027561648),(1325,594280738511653838059383480366),(1326,783712103176716315),(1327,14899912912),(1328,11811659833),(1329,102816283861146),(1330,14020354228727829135452),(1331,12550815898),(1332,1949915),(1333,1540267),(1334,171),(1335,9187564047075276284112),(1336,65590645865648801595408430),(1339,2028466291749552949036331521163270),(1340,981902380739747991),(1341,1558314197728321565),(1342,70374113493006),(1343,95667713343534),(1344,122059549286545),(1346,8191345281055680241869),(1347,247615514129584100224161562642),(1348,139104060407995),(1350,16617195862012337758505627821839409158),(1351,20771479616325677961960456857401491490),(1352,499769),(1353,34713340278232423113274127390438114000871941939246),(1354,1532080),(1355,1974459),(1356,576517382991380494),(1357,139104060407965),(1358,2028448957264014187361744988528650),(1360,950329897300754523),(1361,856726446979671893620418109522),(1362,7018315433057865028904292325220398),(1363,139104060407985),(1364,9335169527061367455961),(1365,4722929499351238410332),(1366,931042135440921994812029796393),(1367,940873120095347694268727517276),(1368,999917878962077779),(1369,16174776465),(1370,8781695141208057897161),(1371,76171477315286115515269330),(1372,1085498367919333552),(1373,601710798886883559748635672770),(1374,1094504467595583690),(1375,16174743697),(1376,1012735900393173226457181380626),(1378,132506654998729),(1379,132502829105198),(1380,8523395679932775022793),(1381,1974333),(1382,9298276039463033086162),(1383,183632065593358),(1384,1094505567107211466),(1385,133606435250378),(1386,1071983720075436198),(1387,139100771664026),(1388,2028448957264014187361744988528646),(1389,8929066404872709161106),(1390,1139543212648243401),(1391,846779545692643467),(1392,599230082514666463382942146762),(1393,1090000317138518221),(1394,999920077247103129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576589,get4 s2576589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40204ac1af0a15 0x2de15e80ff11f6 0x42615281af052d 0x52e1b485150a95) (w 0x11ac2d483f908f5 0xde41ba80848437 0xc3405442d588ee 0xffc44c42f185be)) (q (w 0x16e6235833309d3 0x178e16f82f70151 0x15da315c2f108fd 0x86a38fc4370702) (w 0x16e2427c03f0f2e 0xfc042884f089a 0x13a601f846b09d2 0x11ec1f48a931341))) (q (q (w 0x23643d1858f08d6 0x1e943d3803f13ca 0xcca2dcc4e90f52 0xcce04285b9089a) (w 0xe8c35f84870ae5 0x26845478613098e 0x7bc12e8aad0aa2 0x11fc15f82bd06ce)) (q (w 0x22d442886ed0b1e 0x1d7415089bd1212 0x1de43ca879d08a2 0xccc1ff830108d6) (w 0xa6c55785e5007e 0x23642dc843d0bd2 0x163c27487a313ca 0x18ac3d487a50f4e)))) (q (q (q (w 0xfc235833307fe 0x1e4c4b982be8667 0x10842a881ef022e 0x27944de88eb1212) (w 0x13a63cd843d098e 0x1e7c37d89a70f41 0xe041ca879b09d2 0xd9c18b830d07ba)) (q (w 0x226423f843d0f46 0xb7423587a708f6 0xccc01e83ff05be 0xb84372403f807e) (w 0x261c23e808506a2 0x16e656e88988667 0x268c3cc83ff0c55 0x1184227875d0f36))) (q (q (w 0x1e5c199843d116e 0x1b92199c7a5007e 0xce421c484f8a4e 0x104450d83ce90a7) (w 0x297421048fb87d2 0x1abc45e843d08c2 0x1e641c4803f10e2 0xccc234879b08d6)) (q (w 0x16e435343338f4a 0x1e6c230875d087a 0xccc01e8987089e 0x1b5428b45b9807e) (w 0x122c1af86330646 0x175c3d38a5b05da 0x1e7c199856b007e 0x1e6455884e88a2f))))) (q (q (q (q (w 0x1e7c263854b0a2e 0xc3417587a10df6 0x1e9c23f8367062e 0x1d7421e82df05ba) (w 0x261c227879b08c2 0x224c01f8333007a 0x16e43d189bd1212 0x314321817c85d7)) (q (w 0xf4435f826904ce 0xbb424585c50952 0x1bec3cf8a5b098e 0xccc2b587a709ca) (w 0x22d442889491192 0x1cfc35384e98f46 0x1044187831b0f32 0x10f417583e907fe))) (q (q (w 0x113c3cd84610eba 0xfc199803d130e 0x88c12942eb8b72 0x1e7c1778a3c8a2f) (w 0x2a944328501098a 0xe2c190851b110e 0x108421187a10706 0x11843ae8107138a)) (q (w 0xc043bc879d087a 0x1e6c23587990bfa 0x16e601e837908d2 0x143419386f109d9) (w 0x15843d0838305da 0xc6c56e88fb1412 0x16e424083e9061e 0x252442888eb126e)))) (q (q (q (w 0x1e9c45a89e51192 0x1e642fe856b0bae 0xbac234879b08d6 0xfc199803d06f2) (w 0x136626c803c8b73 0x454321c06902b5 0x1e842768511122a 0xbbc27486f110ca)) (q (w 0xe0c1c583cb05da 0xc6c47d8a090e7e 0x1e741f48411061e 0xfc2eb87a70ef2) (w 0xccc01e83010ad6 0x11a43cd87990bfa 0x24dc45a88511192 0x1e8c438861913ca))) (q (q (w 0x13a6175846b0b72 0x11843ae810713f1 0x13642748481087a 0x21c447588930c32) (w 0x1de43ce89e5137a 0xccc01e8301007e 0x11a43cd846b0f32 0x27405d403f85d6)) (q (w 0xa0204ec0ff0202 0x13ec28040bb8336 0xcbc34188da81ff 0xcce17c83e485d7) (w 0x62205bc273016d 0x13a625e84bb005e 0x10ca2dcc5311361 0x137417146838702)))))) (q (q (q (q (q (w 0x10141fd82e28d4f 0x1496292850087f7 0x1e4a36ac4db1569 0x9bc3c88109042e) (w 0x12ec187814e8de3 0x105420682e2910f 0x105615882bc881b 0x2a7247dc2730581)) (q (w 0xeec4ac494380d2 0x264626b8a2712e7 0x21261da834f1091 0x268e16f84dd12b1) (w 0x15824d8c95713e5 0x136c4ac49b78a3a 0xc8421486b293e3 0x27e657084328d67))) (q (q (w 0x1752504c2730579 0x93c0c44a1584e6 0x286e1f284bf0056 0x28be0be860f0c81) (w 0x2a224e8c33113a1 0x2ac1164a3d8a46 0x1242520c293052e 0xc5c4ac4a438a6a)) (q (w 0x1e6a52ec2df14b7 0x297423f4a7391fe 0x29cc226808508d2 0x11ea539c03f0f36) (w 0x11a45398a75889e 0x1bb42b94a738f36 0x1b0c23e4a83916a 0x10242348a8b93f2)))) (q (q (q (w 0x1e6c3cb8955089a 0x29ce01f8a730802 0x2a6a549c11110c9 0x10f42404a9b8a46) (w 0x21c43578aa3153b 0xdd44ac84d70922 0x268c04282e10a3a 0x1e941c4803f0a5e)) (q (w 0xb8404249a394e6 0x24c5604a9f85be 0x1afc33c82e707a6 0xca45174aa38d7a) (w 0x24c0c7801b0482 0xbb41e984a906be 0x15cc2bb8aa3090e 0xd5c2a8854b0bbe))) (q (q (w 0x1e543ce843d087e 0x52e0a583890ef2 0xd542efc3510901 0x163437885d2945f) (w 0x140424185730af2 0x107c19084210206 0x21451785350712 0x1bb40a586af13e2)) (q (w 0x1a444fa88b51292 0x131442d86dd10e2 0x268c3d18a9f12b2 0x29cc272803f0f52) (w 0xdb443246f18f4a 0x27c62f2854b0b2a 0xd8a551c36708fd 0x14042fe8aa302b2))))) (q (q (q (q (w 0x24400d89f10a1a 0x124417683d30952 0x107c19086f10f3e 0x2524376814b0842) (w 0x1c1434889f50d5e 0x216c43888b50dba 0x268c4ac87a3098a 0xfc27287790f3a)) (q (w 0x1e941c487a9153e 0x1244280401b94e6 0xb5426b851d0696 0xc44042846b0a5e) (w 0xd241a586fc8297 0xb54517850085ab 0xc440428535095e 0x2a7c20c80a912b2))) (q (q (w 0xfc00d879908d6 0xc440a584df14e6 0x1e6423589590152 0xfc53984190036) (w 0x120c281401b953e 0x17c42c68573037e 0x21445b85210bee 0x28c20a5c5350f2e)) (q (w 0x15cc29182d58906 0xb7426d85cf0b1a 0x14d445a86ed0296 0x6c01f84190f2e) (w 0x52e53987a50712 0x15dc105824104ad 0x5c405e858d0b92 0x2214190850884af)))) (q (q (q (w 0x95c2f8843d083e 0x131425483890a46 0x434190842484af 0x6fc3ae87930a12) (w 0x148c2fb8a9b147a 0x10844ec875c8de3 0x1bc421e84610bde 0x173c2c685770416)) (q (w 0x1bb41e982570712 0x22d44fa86af1292 0x1e7c24882ed10e2 0x1e9453983890296) (w 0x21200dc01b007e 0x29cc20c862b12fe 0x6e00d879908d6 0x1b520a5c3670e29))) (q (q (w 0xd5a12bc5e30bfa 0x15b42f2462b887a 0x1c142a5862b134e 0x1e9442d86b70dba) (w 0x1e8c2878a73064e 0x131426b801b0f42 0x1ea454f803f12b2 0x1e6423580a88adb)) (q (w 0x2562315c2e505da 0x252431584a5098a 0x15b43cf8485116a 0x6c3d087a50832) (w 0x15b654f803f14e6 0x1e941c483350849 0x29cc00d87a1064e 0x52c05443358ada))))))) (q (q (q (q (q (q (w 0xcd43cc846b0dfa 0x21c434886af0bbe 0x1e841938419007e 0x21454f8a730036) (w 0x136c3cb856d116e 0xba425d4085807e 0x10f41ab835f05ca 0x21c43488389134e)) (q (w 0x29cc19380850f4a 0x1e5c00d84930f42 0xb9450086fc8297 0x11ac12b8a1b116e) (w 0x21c4348814b0f32 0xc9c3cb84930832 0x15b4539801b0f42 0x21601f80850baa))) (q (q (w 0x14fc0c9863f0a31 0x12942768309068a 0x1a444a4893706be 0x18ac43888b513ca) (w 0x175c042879f090a 0x1e841938a9f0ada 0xfc2d9879d0036 0x6e3d28a730832)) (q (w 0x2882042c52d0bed 0x25ec4db414b8712 0xe242098a708327 0x6c01f84010f32) (w 0x52a00dca730f4a 0x1bb445a414b89f2 0x88c0d7829284af 0xcd629d85fe8613)))) (q (q (q (w 0x5421a2c26f0ba9 0x88c14a4357838e 0xb0e0f782c289f3 0x112617282ed0891) (w 0x160a2b6c46b08fd 0x129424185df946e 0x25242b6879905da 0x131454f8419116a)) (q (w 0x103c26d879f062e 0x18fe01f801b007a 0x1e6c35bc46908fd 0xf420783170c7e) (w 0x11fa31fc03f0036 0x120c3d08a310bfa 0x1794252850d0a1e 0x216c45a87051292))) (q (q (w 0x10642b6879905da 0x1ea420782dd0f2e 0x136c3cf8317098a 0x163401f801b007a) (w 0x10b428446f18c7e 0x1e4c3d08109035e 0xa7c286850f0906 0x25242f485e5094a)) (q (w 0xbb442d88b50e0a 0x210c22887990eba 0x1bc43cd846908ee 0x1ea4207863f0b1a) (w 0x1e7c18b8311098a 0xfc00d803d09b6 0x18fe15282ba885b 0x1e4c13d898f10fd))))) (q (q (q (q (w 0x15fc2108103052a 0xf941ee80bd0702 0x97401f803d081e 0xa6c43886af0f36) (w 0x163442d87050bd2 0x11fa13dc46b0036 0x11ac13d86f1861a 0x103c21685cf0baa)) (q (w 0x1ea401f801b007a 0xf4c0ac842084f7 0xd8c194806d122a 0x9ec3cc844906be) (w 0x179428a850f0f42 0x1c1434889f50d5e 0x1e743cd885b10e2 0x16343d483010ef2))) (q (q (w 0xf4207842d0b9e 0x1e4a13dc03f0036 0x294095875d053e 0xd1c359843b08a2) (w 0x263a052c469072a 0x5f43088233019a 0x12ac26580170c42 0x18e43cf848b094a)) (q (w 0x1a143438ad30c6e 0xd8c19783210082 0x2943cc844906be 0x17a428a850f0f42) (w 0x1c1434889490bca 0x106442d8871116a 0x1de43ca879d04f6 0x173c2c687a90ad6)))) (q (q (q (w 0x103c21685d504ba 0x29601f801b007a 0x1e7c2fe82d50949 0x1e842248aa508fe) (w 0x1794286850f0a7e 0x22d438286af1292 0x15b43cc885b10e2 0x1ea416e87970f36)) (q (w 0x103c21685cf0b1a 0xd9c01f801b007a 0x2941b386b7014a 0xfc00d803d081e) (w 0x271c2fe8898814b 0x2943d1897b09ba 0xf42078a9f0f2e 0x1202052c03f0036))) (q (q (w 0x11ec235879909b2 0x10f43cd88710d22 0x6c01e840f014a 0x29421e88ff007e) (w 0xfc00d803d081e 0x3364c685ce814b 0x6c01e840f0b42 0x177a095c0a5007e)) (q (w 0x11a43cc82ed0cee 0x1e7c2628a9f08d6 0x2942d085cf09b6 0xfc00d803d081e) (w 0xa7c08c401b8256 0x2962d382e2807f 0x173a08cc5230be5 0x45c0ad412b862e)))))) (q (q (q (q (q (w 0xb8c29086e482fb 0xb562c785e884f7 0xcbe2678175094d 0xafa1a3c26f0579) (w 0x3741f04419840a 0x168c2c1442d872e 0x136612685888893 0x146c56e898905c5)) (q (w 0x15b60e682be8a43 0xa622c4c2070aca 0x26740ad4227844e 0x18de26d85ce8c43) (w 0x13ca31cc2e1109d 0xe241e746778912 0x1a1e1c483cc8d0b 0x1ace20f869d07a5))) (q (q (w 0x27e235bc89d0509 0x1b964aa8401089a 0x29213dc8b704f5 0xacc2fb85f50a4e) (w 0xb8a052c79709ba 0xacc1a785f30776 0x1e5c18b855b014a 0x1e6427387a0814b)) (q (w 0xfa44aa84010a3a 0x1e9c30187a30f2e 0x243a38ac50d0c02 0x22da3bcc0c7021a) (w 0x1e4e23f847d081e 0x173a369c6910da5 0x1e5c4bd85a7014a 0x17642ee86ee814b)))) (q (q (q (w 0x1e941c484e7090a 0x103c200803d0f32 0xc9c30087a707d2 0x14bc3cf87a108fe) (w 0x6c30187a30a62 0x1ea43cb879289cf 0x16d437745d989ce 0xc9c24283890966)) (q (w 0x17b410385688967 0x1e6425987a50bbe 0x116445b83ff0636 0x1e84247847d087a) (w 0x1e8c298852f0f3e 0x1e5c2ec87a70c0a 0x6c2ff84e70f52 0x173a247c47f0f36))) (q (q (w 0x25ec2aa840913fa 0x180c30087a30f4e 0x29fa259c01b0f2e 0x1e9c4aa841306ee) (w 0x1e5c36d87a30c0a 0x139e25987a90036 0x4ae01e85a10255 0x17fc24784e708f5)) (q (w 0x142419086b28b6b 0x14d43cf84910c56 0x17663cd87a50712 0x5c43588661048d) (w 0x14ec19384bf083e 0x31c2ec87a10926 0xe2415f8791037a 0x17bc12e826f0e7e))))) (q (q (q (q (w 0x175450a87990bda 0xc3418b82f10b9e 0x16d421e8459116e 0x1e5c052812b0f4a) (w 0x123c27384b30f52 0x11ea052c79b0bfe 0x18143d1897b08b2 0x1ea427380a50f4e)) (q (w 0x1e5c2ff848f0966 0xd542b040a58036 0x31c487412b85c6 0xb8c1d689ae891f) (w 0x16a2259c5270a36 0x1e9c4aa8409089a 0x1e5c30186010f46 0xf42598aa889cf))) (q (q (w 0x11f2259c44f0f2e 0x139c3d485b5889e 0x27e22ecc0a50036 0x255420084090692) (w 0x12cc30287a28bbb 0xc5401e85dd0f4e 0x139c3d4844f0bb2 0x12ce052801b0f2e)) (q (w 0x112c23d44e788fe 0x1ea430187a312f6 0x12cc052801b0f2e 0x12cc0528a7509ce) (w 0x139e30188e4814b 0x1e7a2ecc5cd148d 0x64c38a8493110e 0x255423985d90ac2)))) (q (q (q (w 0x139c3d184090f2e 0x11ac207803d0f4a 0x6c05285fd08de 0x17c42e385608bb3) (w 0x1e8c2ec87a90a4e 0x11bc3cb895509ce 0x29400d85fd08e6 0x1e9c30088e48bb3)) (q (w 0x29400d846f0bb2 0x6a2ecc0a50dc6 0x7242f944e789ce 0x17b615e85c90bbb) (w 0x1cfa315c2b3057e 0x1d743158a1502ba 0x180c3d484e708c2 0x29fa273c5d90036))) (q (q (w 0x12042af837d11f6 0x176627387a30bb2 0x18ae103856d0ac5 0xeec2d746b38bfa) (w 0x11c42c446db8ba6 0x2942fe86b30bb2 0x2b1a052c4e70f46 0x1e9c30287a30c02)) (q (w 0x138a00dc01b014a 0x166454740a58636 0x43421044e78b36 0x1ace47483628bb3) (w 0x7aa371c48d0a15 0xa7c2f546ef83fe 0x1d7619384228e2b 0x1e5e26884d3151d)))))))) (q (q (q (q (q (q (q (w 0x18423cdc0970439 0x183a3cec10f0226 0xb8a3cfc111022a 0xa5a3d0c45f08b6) (w 0xeb42c147a3824e 0x213e24687a9876e 0x7b243fc3b51295 0x25520f6c1eb037a)) (q (w 0x29e20c9c4090326 0xc9c279489d875a 0x140c1a6833691cb 0x814527490f8a16) (w 0x171442f84a89297 0x23418f89ce90bf 0x7140e485f69313 0x221c18d82e2933b))) (q (q (w 0x221e2468535109e 0xa4a389c7131365 0x76a4d1c2970156 0x28743dc49b783ea) (w 0x2434332894493b3 0x114c21b49f1853e 0x25ce4b985ce93fb 0x2562500c2170ae9)) (q (w 0x7f44814a2189be 0x194e32981dc945f 0x19264a3819f0c91 0x2b6a518c2290b15) (w 0x6242614a378366 0x23864708282947b 0x1c8a367c6cf09e1 0x85c2bb4a4783ea)))) (q (q (q (w 0x29ce46881d894e3 0x244a53ac2170485 0xf9253cc2cb092a 0xa0253fc31b0622) (w 0x14bc07f4a9f83a6 0x2abe17b83e4954b 0xa024e1c3671385 0x179a558c20d053a)) (q (w 0x12142ba4ab58a1e 0x2b0e26e85609583 0x10be27b842f0bfd 0x142a27bc2a90be5) (w 0xd8a563c503069a 0xdbc2a84adb85da 0x193e32781de95bb 0x137a570c179119d))) (q (q (w 0x34c1e744df8636 0x11a443f847c95cf 0x2ba62c182d1081e 0x12ca575c07106c1) (w 0x10042ef44b3923a 0x2ba63d48ae9123b 0x2bb63e881050ee1 0x10e4284828f0451)) (q (w 0x11d44aa86c306a2 0x16142c180af05a2 0x247457484730f52 0x147c281491d8f52) (w 0x14c19b4ae98a5e 0x7342858aef852e 0x2b1c17183930a06 0x16140578229035e))))) (q (q (q (q (w 0x177a578c58305a2 0x2bba217c583085e 0x2bc416f842f072a 0x2b1c2858503039a) (w 0x160c0578229035e 0x26344b0442f8b0a 0x8a40d78ae90a6a 0x173c2c28583015e)) (q (w 0x10be21785fd123a 0x79a48ec93b0bf5 0x14e40c6493b837e 0xd82577c1e903ca) (w 0x12c4da46f78dee 0xa5c4d181e903ce 0x2bc64338360936b 0x2bce1b78327128e))) (q (q (w 0x17dc2f983bb0b59 0x28be2998a2e95eb 0x2bde2c283b10b61 0xbf257cc53303cd) (w 0x12342614afb95aa 0x2bfe1568a4095fb 0xce2580c3af0735 0x16b24ccc43b1332)) (q (w 0x148c281493d927a 0x17fa581c5370356 0x24f42d54b058a6e 0x24f64b685848b57) (w 0x158a583c97b0acd 0x1afc2444b098a36 0xd7a586c6131617 0xc9c1b04b0f864e)))) (q (q (q (w 0x11f41a981509623 0xb941b24b1388be 0x2c5e29b890e962b 0x130258cc34d12a5) (w 0x163c4184b1b8a6a 0x1ce42c78734963b 0x2c862c78812963f 0x2c8e29785310ce5)) (q (w 0x2c9623d897f08cd 0x2452593c5a10be5 0x2c5a594c3290646 0x6d42854b17836a) (w 0x29462c68a509657 0x2cb616e82df08cd 0x2cb42404b2f930e 0x283e21e8a0e9663))) (q (q (w 0x2cce234846b0735 0x2cd61f08a0d01c1 0x2cde1bb837b05c5 0x174a59cc1ab15d1) (w 0x153226fc5d109be 0x15f42484b3b898e 0xb5c4bd8ac4967b 0x14c42b14ac585be)) (q (w 0xc9c53e4b3f89ae 0x2d0e23489ae9683 0x1382096c0530259 0x2d162b285690a62) (w 0x10da5a3c97b08ed 0x1c17f4b49824e 0x28125a5c39f0152 0x292502c6030a1e)))))) (q (q (q (q (q (w 0x67c27740a58b9a 0xc6c18786fa969b 0xbf4003839a861f 0x2d4644d81dc969f) (w 0xb8a5a9c2590451 0xfcc3a14b5589b6 0xfcc3a04b578faa 0xc5c2714b598f7e)) (q (w 0x2d7617684a896b7 0x2d7e16f82e106fd 0x79a5b0c3271069 0x29c117404d809a) (w 0xf8a129c25904a6 0x6dc44142ff85fe 0x13602681ea836f 0x220e16e89c11131))) (q (q (w 0x2d8e1ee83110ba9 0xd0a5b2c5390bfd 0x1c40ad4b6784e6 0x2dae228888896d3) (w 0x124a5b6c95308fd 0xb4c4b6449385a6 0xf5e1eb889c92db 0x237a421c46d1085)) (q (w 0x14c4537489d8a6e 0x251e301894691bf 0x251216ac60105a9 0x14bc58449458c06) (w 0x19be168866e94df 0x29e2178c31505e1 0x14dc0db4a7982da 0x10162028b62836f)))) (q (q (q (w 0x26ba43cc00910f1 0x14bc0c949af9186 0x27c630189f08327 0x268250bc605142d) (w 0x181455649a18c02 0x2a3e24c8a8e955b 0x139a3cbc4970f2d 0x125c52a44e78932)) (q (w 0x1b9620486e494ab 0x1e603c800500f5 0x1ee071800701c9 0x14042818055066d) (w 0x3962348a3e81c7 0x2aea51bc00b146d 0x11a43724a3f8a6a 0x192630186488dcb))) (q (q (w 0xbf255dc2750c7d 0x22e637d848d1172 0xcda584c6bf0915 0x1c0c54b638692) (w 0xbb4416418b845e 0x14cc0c18902845f 0x13403b81ea96df 0x137e0c184de809b)) (q (w 0x9625b8c0ad0b15 0x2b54271425989be 0x198c13544df897a 0x131c420426b8c3e) (w 0x6f44734663905a 0x174626b85d096e7 0x20f25bac29f05a9 0x20ca5bbc829098e))))) (q (q (q (q (w 0x130a5bcc825098e 0x139c2f54afb95f6 0x163c4044b7b8bd2 0x11a45b24b7d900a) (w 0x10e6234843896ff 0x2bda5c0c0db04a9 0x1b442794b838446 0x2e1623585528da3)) (q (w 0x254a5c3c3890ae5 0x131c56e4b8988be 0xdce1b98a8e9717 0x1cd25c6c1f90c7d) (w 0x163c41b4b8f86de 0x14443744b919076 0x1dd422288148a23 0xce61a483389727))) (q (q (w 0x1ef45cac58f0f7d 0xa5c029812e972f 0x30c34240539346 0x2d665ac87b09733) (w 0x1702510c3bb1441 0xb3c04a4b9b898e 0xe542c1409585a6 0x2e7e4fa83d2973b)) (q (w 0x290e2838a430a11 0xa46153811f0521 0x17525d0c3f30d09 0x142a5d1c317062a) (w 0x72457a450b8a6e 0x2e9e0e48502974b 0x2ea630089e905a9 0x1c142108a510bd1)))) (q (q (q (w 0x2946438885b0d5e 0x16fa5d5c36706c5 0x1804547879707de 0x2ebe10b8244975b) (w 0x21ea12bc2570aed 0x4143b4457780ca 0x67c367887a9763 0x2ece468887a8d9f)) (q (w 0x1dba5dac6ed0c4d 0x67c4984bb7820a 0x2ee6242880c9263 0x13a25d8c1171761) (w 0xaa41494bbb8a62 0x2efe26b8bba977b 0x2f060b8819b03cd 0x2f0e06980c10e91))) (q (q (w 0x1ee230bc1790c2d 0x1ec25e2c7ab033e 0x2f1e5e187410186 0xd825e4cb110f71) (w 0x21ea44dc1db1136 0x17ea5e5c8bf00e2 0x2ecc2fd4a7394e6 0xc3418a88429767)) (q (w 0x2f3e30189bc979b 0xbb45e8c07106c9 0x2f56069824697a7 0x2f5e04882150491) (w 0x126c0c8823902dd 0x35c06c801097b3 0x2f6e038817c81b3 0x29c25eec0670c1d))))))) (q (q (q (q (q (q (w 0x127c53a4a718712 0x17ec37c86610b82 0x20401c4bdf90b6 0xc9c4124be18632) (w 0x2f8e1b1836105da 0x8a25f2c50f1699 0x7fc15f4be78016 0xb4416d89b897d3)) (q (w 0x6b44374beb85a6 0x29c1f04bed854a 0x180c1b789be97df 0x1ade35b842297e3) (w 0x2c325f9c43d0299 0x19fa5fac58f0b36 0xc340a74bf789a2 0x5c0c04bf98976))) (q (q (w 0x184a00bc1d903b6 0x292a5fdc26504c2 0x2df45004bfd8642 0x131c3ff4a01900a) (w 0x300608b87fa97ff 0x13ba601c4e70a95 0x44c30344ef925e 0x301e20985d2980b)) (q (w 0x2f3a604c1050ecd 0x1592277c50f09de 0xfa454e4c0b86fa 0x163459b885d0bd2) (w 0x216c38285850762 0x11ec22d8b36953b 0x2704607c47f181b 0x30045264c119502)))) (q (q (q (w 0x162c1d8839a9803 0x30560b882489827 0x13ac2114c17817a 0x16343464c198bd6) (w 0x2dac3b3468d8702 0x306e3ed8103020a 0xafa60ec5330bfd 0x7e45274c1f9266)) (q (w 0x7960b881e49843 0x228614288a102b5 0x20042348a7b0ff5 0x21c44738b650d5e) (w 0x307c0f38075031a 0x293c0e681bf0ece 0x23ec4038601057e 0x308e4b68af680eb))) (q (q (w 0x1ca447d85d700ea 0x7e4527876702be 0x45c60d87fa80eb 0x57415887669837) (w 0x7e415f80750e92 0x4143008a4c80eb 0x293c47d8767100e 0x309615f829b0f8e)) (q (w 0x1d240ae8a4f0ecd 0x1d44028217184a 0x1d63e387b103f2 0x181a613cb3708fd) (w 0x30943a44c29819e 0x7e4610876702ba 0x245a03ac0750416 0x71c0a349178b1a))))) (q (q (q (q (w 0xa6014818c984b 0x167a615c3511381 0x40c38f43a7874e 0x30044f28a4d0dd6) (w 0x1c7e26e8b068b3f 0x11ea600cb370901 0x542616c5a90812 0x102c59b4c2f8772)) (q (w 0x17d2618c47b08fa 0x85c5264c338b42 0x30de0ae8766986b 0x1d603a82b31011) (w 0xafa61cc6051735 0x6a203ac1f900ea 0x174429885d5076e 0x1ffc3ed880311e6))) (q (q (w 0x174619389308353 0x23cc1ad8531160d 0x24c63ff87db1006 0x239c217850d0c11) (w 0x12ac18284d48c13 0x2f5c52644d5894e 0x2c1e2fd8661042a 0x183435e848b065d)) (q (w 0xb8a5ebc6070c1e 0x241e2b2890706aa 0x15a2304c48d0c11 0x15745dd49899312) (w 0x244a2aec48d16e6 0x123457b4bbb84ca 0x33c5eb4c3b8ffe 0x2f5e106827f02b6)))) (q (q (q (w 0x90c06782611775 0x5e45838bd70492 0x17ec33088710c32 0x2eee0ce88b51292) (w 0x2f5e13281730485 0xa6c0cf8a4503b1 0x43c10a8a02987b 0x30f60b98c3c987f)) (q (w 0x31060ef81590491 0x31040bb817314f1 0x2ac461f8a030226 0x17ec30d866111a2) (w 0x167c2fe85029887 0x2ea42f3843d0a1a 0x29e22cfc85b0e0a 0x92413280c9019e))) (q (q (w 0x17ec330817917be 0x5cc53a4a79842e 0x121c35f8bfb0c26 0x13942cf829d14f2) (w 0x17ec33087810ffa 0x310c0ce819b0906 0x65c253459f842e 0x181c35f860d0916)) (q (w 0x77c033806b0c22 0x56a53cc17903b2 0x30125efc1df0482 0x5cc3068c05821e) (w 0x280c5588c4102ee 0x17ec30d866111a2 0x1f1c60d89e69883 0x310e40488070c02)))))) (q (q (q (q (q (w 0x1f642728a791875 0x15ac3cc87810ffa 0x1ec461f8c43053a 0x22d44a485fb11a2) (w 0x201c3008a030416 0x1f1c60d80751012 0x1ac61e896e94f3 0x29e44008bdf00ce)) (q (w 0x17ec501861911a2 0x1e043fe87d910e2 0x306c03a87990f62 0x202462188070c02) (w 0x7c43944a798f8e 0x123454e896f03ba 0x1ffc067823f0482 0x1ff43ec8bbb02b6))) (q (q (w 0x6742b587db0f02 0x21c430c819f1002 0x293410585fb11a2 0x306c3d880710c02) (w 0x2eee0648c28953b 0x2eec0ad81d70491 0xa7413c8bd70c1a 0x17ec30c8661153a)) (q (w 0x1e043fe87d910e2 0x6743008c1b0f62 0x20243cc880714f2 0x24c253cc7c700ea) (w 0x76c0ef81ef02f2 0x27943018071153b 0x30a6335889f117e 0x17ec30c88d117bd)))) (q (q (q (w 0x81c15c4bdf90e2 0x18640ad8bc704e6 0x180c4018a9d0ca2 0xa6c03887b117be) (w 0x1ec46148287050a 0x122c2534a9d9836 0x183c2628bdf8d7a 0x9043ff8413142a)) (q (w 0x56c3048bc7019e 0x22d430c87051292 0x1e043ec887110b6 0x1826400856b0f62) (w 0x1afc366848b09a9 0x7bc0f889310c26 0x15ac3c087fd03ba 0x5cc4b744d58b66))) (q (q (w 0x56a366c19d02ee 0x1b24306886b1776 0x1ff43ec84d503e2 0x26a20f8c1dd0f02) (w 0x7bc0f8872906fa 0x200c29786cd03ba 0x83410a86090c06 0x1ec43c087fd0fb2)) (q (w 0x20040ce819b1836 0x81c4d441f1833e 0x9cc60385a312f6 0x1864297815b178e) (w 0xa0c301866d1006 0x135660d87db149a 0x183c2628bdf11e5 0x2f1c0678413142a))))) (q (q (q (q (w 0x180c4a4861902b6 0x7c4304864d0ca2 0x1f6426a82150d9a 0x15ac3d887810ffa) (w 0x20040ce819b1836 0x28245e341f1833e 0x1ffc2ae893089ab 0x92430181791006)) (q (w 0x189c30c861510e2 0xa6c13c84d502b6 0x200460d87b103e2 0x202453c8a9d033e) (w 0x1c403a87990f8e 0x31020f8c0750f32 0x1e043fe87d90c02 0x157640282171012))) (q (q (w 0x9741398bc7175d 0x77c0f781790352 0x19a445f861503b6 0xa1c03887b10cd6) (w 0x6a63d882171836 0x201c0d486031881 0x1e043fe87d90aba 0x1ec440282171012)) (q (w 0x167c3768a008353 0x20243008805116a 0x306c526455d96fa 0x301c1df85ae8b3f) (w 0x2f1c209827301fa 0x2eba1dfc15b017a 0x1ec426a85af91de 0x227c30a82830536)))) (q (q (q (w 0x306c1df86250c4e 0x201c0388805042e 0x67c40087b10aba 0x1f1c0f887990352) (w 0x67c48e41a980ea 0xefe38385fa83e3 0x13560ee8231048d 0xcba2aec1f309cd)) (q (w 0x8544b786111612 0x11fc22f8954865f 0x29bc401460988fa 0x15d41d385788e0f) (w 0x184c31986f5090e 0x19c4b743a78c1a 0x161448b84bc80cf 0x24e237ac535091a))) (q (q (w 0x1143fd84f108ae 0xad4604411b8236 0x564123825d0576 0xa140ec81df03de) (w 0x1c1a479c17908af 0x12a40f784c5098e 0x5600a801d03ba 0x200c0ee81ef14dd)) (q (w 0x12ac26284c70032 0x2fec35f848b094e 0x6741978015048e 0x1ff43ec880111e6) (w 0x115a00cc1790f02 0x54489432f833e 0x90c124819d04c2 0x1ff43ec828117ae))))))))) (q (q (q (q (q (q (q (q (w 0x6200ac1790f02 0xcbc4008015042e 0x227c46886611292 0x27942fd88b5160e) (w 0x148c473401582f2 0xad408d896e8033 0x1bd414288011812 0x1f64105823d0d9a)) (q (w 0x5c43ff87810ffa 0x200a197c17302ee 0x24ac28684c50a9a 0x14d424688e7097a) (w 0x121c2c9857488af 0x2da2254c6bd02de 0x2bc11444bd8c32 0x46615981188b27))) (q (q (w 0x1af4035c06b17b9 0x163446247078912 0x1042f9851910f6 0x2d34279850d0682) (w 0x184c31986d90912 0x1bd4400896f0c1a 0x82c1068279047a 0x175c3c087fd0fb2)) (q (w 0x5dc0b887ff0536 0x17d2020c56b02e6 0x274422982e30b4a 0x123456a81170ff6) (w 0x146211ec7db0a6a 0x163436c85c10a82 0xd0402285f30c22 0x175c5a684f30a1a)))) (q (q (q (w 0x42c08d87668683 0x184458583408217 0x9140ac809110f6 0xa6c08587810fb2) (w 0x280c11e88011522 0x279449b87ff0536 0x21442fd866111a2 0x2002048c56b116a)) (q (w 0x66c0cf81d308ae 0x24dc3ff80410122 0x21442fd88d113ca 0x5c442d86dd116a) (w 0x14bc2b2404182ee 0x1832085c51b0123 0x306c142411b9776 0x91a11ec64b113e))) (q (q (w 0x227c330828502b2 0x25ea0acc9e50bf6 0x42e28d810b14a6 0x200c0f9806f00cd) (w 0x77c0ec81ef0216 0x1e043fe87d9047a 0x19e10b88050fb6 0x5e43ff88630de9)) (q (w 0x1ffa0ecc80502e2 0x1ec440280150032 0x1f6c103810a802b 0x19c0cd80148033) (w 0x85c105880103b2 0x5640ef40158f62 0xcba033c19f047a 0x22d444f893710a2))))) (q (q (q (q (w 0x5e410b880513ca 0x563d8801500ce 0x8f4033c07103bd 0xed4483410b833e) (w 0x306c03888a082b3 0x67c085824103b3 0x181440180191002 0x1ec410b8805002a)) (q (w 0x17ec4688066802b 0x1060bc80408217 0x5413c88050216 0x200a085c7b1042e) (w 0x5408586051596 0x21cc0ad4015900e 0x9fc4b7806f0217 0x1ff43ec81d9033a))) (q (q (w 0x76611f82650f02 0x8f630288f71005 0x1f1c00a8a9103b2 0x6a403a87990f62) (w 0x8f44f24015900e 0x167a0ecc281113e 0x200400c88030c0a 0x90a00cc1d9033e)) (q (w 0x21d400c87b10082 0x181442688028083 0x23bc00c829b0082 0x1e643e380190536) (w 0x5440381a900ea 0x183c0bc84a88033 0x67c0ce8bd70486 0x1bac33080cf0192)))) (q (q (q (w 0x27942fd898f1406 0x1ec44028c1b047a 0x201c3ec87fd0f02 0x11ec6158aa88083) (w 0x1e62064c44f08fa 0x67408d40418082 0x1ff43ec8a030216 0x306c11e80710f02)) (q (w 0x104403826504c2 0x1ec43e380150032 0x560d480750f32 0x11ea00cc4611111) (w 0x9cc6034041916e 0x255431b8672819f 0x14b445b84590bbe 0x2c9c61989950a46))) (q (q (w 0x46e2d087db0566 0x6a20ecc2b31865 0x282208dc0150236 0x2f1c5b4423d8566) (w 0x24d43368619047a 0x197a11ecc1b0f62 0x28245e385af097a 0x1ec460d823d0536)) (q (w 0x8fe2e5847a847b 0x90658d8493097d 0x5408d823d1009 0x6a403a87990f8e) (w 0x1d619386b6802b 0x141a08dc3271495 0x1a9a0d4c1bd0392 0x8f62b285670a56)))))) (q (q (q (q (q (w 0x13ba121c19f0501 0x2dbc57c4279890a 0xcbe2c68a1684ff 0x13ca1a0c4c710d1) (w 0x11f2229c9e5126e 0x255423d445788a2 0x146623e8377097b 0x1e4c28c837b116d)) (q (w 0x116c4bd86088a5b 0x135c1008a188b3f 0xacc20c463784de 0x1dcc2c787768cdb) (w 0x6ce0d98ade8d4f 0xe00186230239 0x47616282c907a5 0x87e33c8657043d))) (q (q (w 0x10ba311c2ed1245 0x2cfa217c57f0b02 0xe232bc1cd038a 0x6f44c246d9863e) (w 0x1c400d463f8c7e 0x7ee0fd81e88deb 0x177a001c7830005 0x18439b48698b42)) (q (w 0x2316032873490eb 0x2042479c07106c5 0x2b6a483c771020e 0x2932489c17916a2) (w 0x67c4f349178416 0x126c24b85be923b 0x24ae13e81da9247 0x1eca498c4d70ba9)))) (q (q (q (w 0x1ba249cc7fb01a6 0xb3425d49a98222 0x6bc5204a0185a6 0x29be0d6829694a7) (w 0x29e60028007025d 0x4d254ec2ab14dd 0x20ca09ac005000e 0xb3451e491f923e)) (q (w 0x77a565c2d30012 0x154256fc16902ce 0x196c1244b078f2e 0x243e2fe890e8cb7) (w 0x2d72584c2ed0d81 0xef407d4b0b82f2 0xe242bc4b51876a 0x1f744594b5d842e))) (q (q (w 0x22ca5b7c80b0f06 0x2eee3c4881d0fd6 0x29d25ebc1cd0ac5 0x161254fc217153e) (w 0x2a922c9c5830b26 0x2ea552c2d3059e 0x73428140bb8536 0x2f7e5cf865e97bb)) (q (w 0x28ca374c3850dd1 0x1b445254a33833e 0x54c21046d1833e 0x1092603c3890d0a) (w 0x1792196c115065a 0x6f45204c09914a 0x30a61538c1b857e 0xa6c0388a4510f5))))) (q (q (q (q (w 0x20d447b882e9857 0x1f445cd87d49877 0x35c1144c3d8f9a 0x2436082890c987f) (w 0x310e3ea88410eea 0x31163e8819f105d 0xaf2523ca470fa1 0x29f2623c26d054a)) (q (w 0xa9420c4c4980e2 0x313613684149897 0x1dda627c2ed104d 0x314e3ac8c5182ba) (w 0xd8462ac0650e55 0x2df42f44c578846 0x2e25bec809100e 0x5360a3814d077a))) (q (q (w 0xc2262cca4f0edd 0xedc4214309854a 0x2bdc2c384b70b62 0xeec4d74c5b872a) (w 0xd8262ec5b105c2 0x7d4324495f92be 0x73c19b850898bf 0x30920e7c1c100b6)) (q (w 0x45c40b4c258562 0x12e43394c618fae 0x9544be826f1706 0x310c41942558446) (w 0x20ec4d0883692fb 0x1f5c0cf88349887 0x247c13c883898c7 0x210441e882b1066)))) (q (q (q (w 0x29605284be98cb 0x160a621cc431071 0x319e2d0863b07ae 0x292634c4c713c5) (w 0x16ac08c40a587b2 0x21ba1ecc2b30a46 0x1f22635c2a914d6 0x153a636c761020e)) (q (w 0x199c4be4b07960e 0x3f41d9869e8ccf 0x36e06d8b8107c2 0x62e50c818b04a5) (w 0x20dc4178b911581 0xece2878b1c84a7 0x20a4412858f1569 0x1d234fc827105a))) (q (q (w 0xac44264075822e 0x2ad6287862c9433 0x2bda560c5530ea5 0x145c2ff84b98972) (w 0x1944db45178446 0x2c764a28810936f 0x96a5c0c58f142d 0x31745ce425b8972)) (q (w 0x2fac00844b9872a 0xea638c26f18df 0x31ce043808b0632 0x1dd441e803f1029) (w 0x2f8263ac7d51082 0x59c5ec4be18046 0x1b8e29a86e297b3 0x22e254ec1231539))))))) (q (q (q (q (q (q (w 0xb5c44148b98a6a 0x2cee3028b3a9107 0x2fd2323c4590c8d 0xb7c38f4bf582da) (w 0x1b360b586cc8e3f 0x25ba001c7dd0005 0x11a4064496f82d6 0x2c1e3008b068193)) (q (w 0x2972323c5a50c8d 0x126c5fa4315862a 0x1c7e16b871e94bb 0x209a4dfc603137d) (w 0x214a129c83904a6 0x26641ce83af05c2 0x200c5c8895c873b 0x14ea429c7531072))) (q (q (w 0x9a41b94bf583a2 0x15342a8859b0b32 0x2b6a134c5bf0b8a 0x298a1b9c55110ce) (w 0xfcc3ac4867824e 0x11e621e847894c7 0x160a63bc89315b5 0x7d43984c7985a2)) (q (w 0x1b7a63dc19f188a 0x105a36fc5c506ce 0xdfc63ec47f14be 0x283c4d04c7f9302) (w 0xafc14d8a0f9752 0x2d5c3e34c8183de 0x1d9c2228ba89907 0x202440387fb0562)))) (q (q (q (w 0x4343bb4c858536 0x1f242228760990f 0x24243f38b069913 0x2482645cbcf137e) (w 0x20545c987d50712 0x31f2490c7751082 0x323623f85690636 0x26144d181230021)) (q (w 0x8861108290991f 0xa464f189a10cc5 0x1cdc648c1610ead 0x32560b087589927) (w 0x5843aa4c979342 0xfa442e8b1f192e 0x2c7e15e825d08fe 0x325e3a881610e61))) (q (q (w 0x32664c08b2f06fd 0x48c4b481610d95 0x116c617847a92d3 0x18f431a81a4985f) (w 0x315c0c0804709d6 0x1c421e81db03ba 0x4c61782e3130e 0x53408189690012)) (q (w 0x134c2638c990442 0x2c7c1b385510a9e 0x8ec0e381bd1926 0xafc0f7898104ee) (w 0x22fc4f288eb0dba 0x1be442989bd1126 0x81415e825d10b6 0x5843a54047857e))))) (q (q (q (q (w 0x5743b941a58e56 0x58438d44eb8eaa 0x2ea4222873b0c6b 0x314c64981a509d6) (w 0x11e152804692d3 0x1cd458fc15f0ee5 0x11e623804698af 0x1cf464cc367160d)) (q (w 0xfac14e847f0e8a 0x283c1f48b5707e6 0x325439c4c9b9342 0x1ca264fcc9b193b) (w 0x1cd2650c74902c2 0x32963aa8ca382c2 0x8146498ca1193e 0xafc12e81ef10a6))) (q (q (w 0x1be436e8047057a 0xac44b44c9f90b6 0x283a4b4cc9f0536 0x252c1608c5304ba) (w 0x2482653c29b040a 0x24866428ca70562 0x25a449082b109d5 0x11e4578047193e)) (q (w 0x31444d083f3186d 0x6f44c28127139a 0x11c15e82bf04ba 0x5743b849219926) (w 0x10f44c38c7e92d3 0xa9c4e68c511752 0x312c64989210536 0x24846258ca49243)))) (q (q (q (w 0xa9c3d14921988e 0xfd414e8c988f47 0x1e043ec87c708fe 0x268464d83e90e92) (w 0x7bc4298c9d141e 0x1b7415e82bf04ba 0xa76649885b0df2 0x97450782b118a5)) (q (w 0x324c14e829b115a 0x329c20c429d9242 0x252c3ba4921853a 0x24843ab815d141f) (w 0xd5c15f429d853a 0x261c20b83b90562 0x5743b9845108f6 0x11e023829d0eaa))) (q (q (w 0x2cdc14ec9c108fd 0xd5e618844b089a 0x22b2023c8af008d 0x57431a43b984ba) (w 0x7144264635939a 0x58439b4921808e 0x30de1be8634939b 0x248450c81cd191a)) (q (w 0x16a2023c047109a 0x321623d89218816 0xd1a023c8af008d 0x326613782c1038a) (w 0xbb44064047808e 0x17d264dc3d10d0a 0x177246bc47b11ae 0x2e9415f45ad8b5a)))))) (q (q (q (q (q (w 0x327e02382b3008e 0x11c64f82b3068d 0xd1e0de886e808f 0x5c19e82cb1161) (w 0x67c4a38be509e2 0xdc445940178a1e 0x166c2cc84d309a2 0x1f3c4ae8269137e)) (q (w 0x1df43e88b570e46 0x1f543eb87cb0f86 0x1be436e87c70e86 0x166400b426990b6) (w 0x198c26984c709a2 0x1b744f1885d1246 0x279449b885b0df2 0x26fa00bc9bd117e))) (q (q (w 0x11fc3ac833d86ce 0x5e00b83e907e6 0x20ac287896517c9 0x67c53980171082) (w 0x279449b885b0dba 0x20941f98c68802f 0x5e00b88330ea2 0x1ffc400850f1675)) (q (w 0x1b7400b8809100e 0x1254586401790b6 0x143c5f2870d0caa 0x22c403287389163) (w 0x24dc42d87050dba 0x22fc43d849d13ca 0x67c5398167137a 0x26f445f887b10ea)))) (q (q (q (w 0x2c1c1b8867892cb 0x166426984d102de 0xfcc4ae89e30b36 0x1e1c3f387511036) (w 0x20cc41a88010e62 0x1b7411d801712ca 0x20ba1b8c85b0df2 0x9a41b887330aee)) (q (w 0x2c1a134c9bd117e 0x1f8c397878506de 0x2174263859b0b32 0xdc642d86dd13c6) (w 0x259638c8b8b0e9d 0xdc64f183710cc5 0xfcc3948b8b0ffd 0x216c36e896506e2))) (q (q (w 0x2c361b78ada86e3 0x21d639b882b10ea 0x26f44498371100e 0x2b6c1b58bba86e3) (w 0x224c267859b0b32 0x1944de89e310ba 0x1d4c399882707e6 0xdc441c883b1006)) (q (w 0x9a450e8c7f0602 0xd1c0f7856b040a 0xafc15e825d04da 0xdbc3244347808e) (w 0xd1e426834686d7 0x2e2e3e881f1105d 0x2dea08ec11d0fb1 0x2dee1808987087a))))) (q (q (q (q (w 0x1d0a64fc1c5068d 0x1d841368ca782ba 0x327c16082a50562 0x5ac4584ca9868e) (w 0x2dec4e74cab83e2 0x278c64584d306ce 0x25741f9859b0b32 0x20043c387e70ea2)) (q (w 0x1c1437c86dd1956 0x12744f2893710b6 0x8ec1348667002e 0x314c0e5825d0ad6) (w 0x11c1528ca90562 0xa6c64f82c104da 0x2bb41424017868e 0xa6c1588017188a))) (q (q (w 0xa9465489e5113e 0x125410e4017868e 0xa145f28655012e 0x9a628781f1033e) (w 0x1e5c33c84470e29 0x16644f1816f09a2 0x1d444ae83f30b36 0x1e1c3f3881b18b2)) (q (w 0x1c1437c82691002 0x279449b889f10b6 0xa94158866684d3 0xa1411a879a95db) (w 0x318c3ac895d03e2 0x9a44118809106a 0x15ac11d81f315da 0x1be4136825d0536)))) (q (q (q (w 0xa944f2889f10b6 0x7c602383470582 0x25c4f181970439 0x257414283f30b36) (w 0x20746228b8b0ea6 0x7c441c883b1006 0x279437c889f002e 0x15ac11d8ca910b6)) (q (w 0xa94136825d0536 0x11c1a38c9f0582 0x26e43d4847e802f 0x15441c0848306ce) (w 0x212c48483cd0d82 0x171437c86ff0d36 0x2d5c3e684c705da 0x25720cbc7c70faa))) (q (q (w 0x1d3c3f1878509ce 0x154426984c709a2 0x25044e741f18a9e 0x7c45ff426988fe) (w 0x1be413483670aa2 0x7c65e7885b1212 0x198c13483f30dbd 0x7c60f888090eb2)) (q (w 0x2a3c47a821110c9 0x132c264806f05d6 0x154456d835f0a2a 0x224c2a783a1113e) (w 0xd9c59b89e51212 0x20ac1348bcf05da 0x1e3441088410eea 0xdc40f887f3100e)))))))) (q (q (q (q (q (q (q (w 0x97415881cb032e 0x327c16082a504da 0x28745f584e5068e 0x1aca037c047002e) (w 0x217c1b386f903aa 0x131c17682690b8a 0x2d5c3e68a470396 0x31fa0cbc7c70faa)) (q (w 0x756392871d16f6 0x1c540b784470cf1 0x1e143b686550423 0x131c26885410fc6) (w 0x1cf454742eb892e 0xfbc1f9859b0e8a 0xbac2e285c10a96 0x9a41b38b370742))) (q (q (w 0x9b412e82b10396 0x1be45e789090582 0x300a1b8c85b0e0a 0x17142e0836707ee) (w 0x1ffc5bd84c718fa 0xdc43a487810fb2 0x242437c870503aa 0x97414d8bcf10b6)) (q (w 0x7565f582c104da 0x1d6433183f313c5 0x9b412e81d51012 0xd9c47941d58582) (w 0x72c176889304d2 0x21044158737179e 0x7cc0cb81d5100e 0x9b412e806f03ea)))) (q (q (q (w 0xd1c64f82c1054a 0x1be0238017143a 0x181c1c783290345 0x2fc0628675088e) (w 0xf340b7860d1776 0x13342cd859907a2 0x278c42e88c9099e 0xfcc17688b50ee2)) (q (w 0x1f443a988270562 0x200c3f58789103a 0x287403788391076 0x97413682a5002e) (w 0x11c2b58c9f0582 0x22ac1a34017868e 0x1ea4354847a80df 0x2fac4bd40bf8ce6))) (q (q (w 0x1a8c0e68c8d017e 0xadc1368017008e 0x1d42037c34700de 0x1ba05fc80107e6) (w 0x1d0a00bc0170aa6 0x2c42037c72302c6 0x23a43e4836f00ca 0x22f437c8723089e)) (q (w 0x1f3c3a1895d040a 0x9743e387d50fa2 0x31ac15f85dd0b1a 0x5c15e826d008e) (w 0x3165e589bc808f 0x31441980bf10b9 0xaf4136825d008e 0xafc2ee858d03de))))) (q (q (q (q (w 0x11e00b82b3002e 0x20e2062c9650ea5 0x2574062419790ea 0x2e6c3ff4197832e) (w 0x224c0cb88071006 0x216c4de86dd0df2 0x8140f781190b1a 0xaf415f825d04da)) (q (w 0xacc00b8047143a 0x5e00b88f7002e 0x11e2ff85390035 0x65e0c1853909bd) (w 0x14dc0da80951369 0x278c1488b76812b 0x1ffc1f9874e8347 0x20b414f869e83ab))) (q (q (w 0xd1e53188088523 0x1cec3aa8b750eb1 0xe3e582801a86e3 0x150600b8c1d0035) (w 0x2d5c1f9829f0e75 0x1d9c14f87c68cab 0x111435346558caa 0x179c59085eb0bce)) (q (w 0x19d60fc8a948bd7 0x140a34dc0170036 0x5c00d45038a6e 0x7e400d469f83f2) (w 0x1b060d18c428d67 0x2df45ab83f306e1 0xfa423d843d13d2 0x1dd236fc29b0d82)))) (q (q (q (w 0x1b7c37fc75702ba 0x97415f869b0562 0x2d9434f82c104da 0x9fa34dc0170036) (w 0xafc00d81cd037e 0x9fe00b869b040e 0x17fc1118c230035 0x281423c89448d37)) (q (w 0x2fc1a383e90caa 0xb021a3cc69098e 0xeb420b447983f2 0x163423d89870c3a) (w 0x1c542f3843d1726 0x20cc3ba850f053e 0x308400d44178faa 0x1a7e23c801a8cab))) (q (q (w 0xbac0f846df802e 0x16640e5872f09a6 0x257415f81630b8a 0x7e43a7876d03aa) (w 0x105c1a387ff0f9a 0x216c38286f9160a 0x1a6c00d89e5113e 0x1b7c12e827f002e)) (q (w 0x21041a3882c83e3 0x216c3828b0503e2 0x9fc00b869b0036 0x1d4a0f8c6df04ba) (w 0x30840f8827f92d2 0xafa0f8c0170036 0x7e40c185391276 0x7c4136847885d7)))))) (q (q (q (q (q (w 0x7c600b801b05d6 0x7c21a3c6731705 0x28e450b41f18a82 0x2cec2a883b306ce) (w 0x105e13f8c53098e 0xbc405482cd05c5 0x11fc23d845b08a2 0x3ac360454192fe)) (q (w 0x324c42d86dd018a 0x1c4084810302b6 0x1064438861903de 0x22b412e8335056e) (w 0x2bda062c01b152a 0xc241a341098ce6 0x3166238675018a 0xa463e682910ed9))) (q (q (w 0x62e06284790315 0xfa42a084170521 0x216c36086dd0e0a 0x9b412e80c503e2) (w 0x3192184c18b03de 0xc26062830903f2 0x1b741d98aa30a95 0x1be42e086c107d2)) (q (w 0x574353434790b6 0x17041a387590a82 0x1be413681f1098e 0x97436083e910b6) (w 0x150414843478316 0xa461f4885b0e0a 0x1dc428984470c59 0xfd4109854114aa)))) (q (q (q (w 0x1d4c12987d10b82 0x1fac41d8b91105e 0xa441a388370f12 0x1b0437c86eb07d2) (w 0x3140f8885b13ca 0x94e0c5826d04ba 0xcfc1d585971165 0xa4614f87150bce)) (q (w 0x13241488a4f0ee9 0x20843f9878d0996 0x216c38284850a1e 0x2812148cbcf125e) (w 0x24bc276829106b2 0x2f3c287848510c2 0x20e441587d51066 0xc24129883d1082))) (q (q (w 0x29ec3b04253818a 0x1cbc0b0874e8523 0xcfe2c68b9c8613 0x1c5422285e7101a) (w 0x5843a94347853e 0x2a8a1d5c73306b3 0x131c634855107d2 0x20921d9c85b0dba)) (q (w 0x1e1441687cd1162 0x1b7438289370766 0x7e400d885b13ca 0x974129856b018a) (w 0xf821d9c8ad03de 0x18c39c441789b2 0x119c1c88416888f 0xafc4bf847b0562))))) (q (q (q (q (w 0xfa42e0858d173a 0x131c42d8c690df2 0x974129867303e2 0x1db220bc3b3115a) (w 0x216c3828347149e 0x20b43e688250a1e 0x31433981f1082e 0x279a1a3c3b304a6)) (q (w 0x2044222810d1832 0x20bc41d829f0972 0x2794475885b0e0a 0x7e42bb801a8767) (w 0x252c39982bf03de 0x23441d987710562 0xd1c41787d10bf6 0x94c062867303e2))) (q (q (w 0x179c19f8b92868f 0xcfe3ba829f0e2a 0x247c5f2849f14e5 0x7bc0fc854d0036) (w 0x1c1419f82b1057e 0x2f3c42d8909125e 0x20cc28787d503e2 0xd1c41588411072)) (q (w 0x94e062867304a6 0x1f4c2c788631879 0x15742a5433f84ba 0x211442385c10aa2) (w 0xa7c5d44347898e 0xd1c414876d0767 0xd9c21e837107ee 0xfa4136847f08f6)))) (q (q (q (w 0x1c1437c825d0d82 0x2f3c430890910b6 0xdc606288ad067e 0x14141f283211629) (w 0x79c0e6805d049e 0x7e40d582bf03d2 0x224c1b8801b0a6e 0x1b041f48491179e)) (q (w 0x22b412e81f104a6 0x105e21e8ba886e3 0x20dc3b8847b053e 0xcfc36083e906e2) (w 0xcfe06288ad04ba 0x314a1b8c1ab03d1 0xcfe456826d067e 0x252423f8367068d))) (q (q (w 0xfa41fb86dd0df2 0x1d0c634885b116a 0xb8a23cc25d0f9a 0xd1c18089f30722) (w 0xfa423f897f06ce 0xd1e42d86f918d2 0x16642cd84e70421 0x278c42e84d309a2)) (q (w 0x2c1a108c85b0e0a 0x1c542cd84e703e6 0x11ec1b3843d0bd2 0xfa41fb83f508fe) (w 0x1db43a7829f0422 0xd1c3c287e31032 0x216c48488610e0a 0xe444f94211979e))))))) (q (q (q (w 0x2cbc5e6847e87eb 0x254c4f943f787fe 0x11e224fc39501ca 0x22b4136825d0422) (w 0x2c1400d81f117d6 0x8460628253067e 0x434528820b11e9 0xfdc24f8811088a)) (q (w 0x1dc414f85fb0c36 0x7c45f582110fa2 0x3160628253067e 0x31a41f483f51649) (w 0x20ec41683f7093e 0x97419f8beb018a 0x31612981f1115a 0xfa42a04211882a))) (q (q (w 0x9740f880c50346 0x58439941a38422 0xcfe3a982119296 0x3140d1818b04da) (w 0x68e19080568317 0xd1a1fac1610e5d 0xd1e5e7890910c2 0xd1c3a7894b07e9)) (q (w 0x9b412e801b17d6 0x9b419f81f1160a 0x94c0c580c5115a 0x252c0b087388317) (w 0x62c456826d0eb2 0x5743ab40c5818a 0x252c4e6418b84da 0xcfe136875704a7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,539769060099315557196938428422),(10,117660227911766),(11,9150584977337239994415),(12,1139531115268382874),(13,1425454),(16,130868802688602808906743815),(18,109962371203209),(20,126456052375695),(30,133604085973038),(31,7708172398800220013494626989596701),(32,1139532766012571842),(35,15503966254),(38,8781442908838572458118),(40,1071985919098314891),(41,8043694750228364476572),(51,166029410254886),(53,14942159963120948363279),(55,837753103238774813),(58,3948017612971368210474),(60,11678122127),(61,117659959230615),(66,139102986543292),(72,1085497268340654256),(74,1058449279075877039),(77,126033542186047456325828627),(78,7969948304129068834952),(79,66498742345054909268926604),(82,594281042661970997432192123031),(84,73148203422957272563351750),(91,1121517817746890888),(93,1414234198319259698),(95,8634040080387332194393),(98,623996742056120870910943035513),(100,9335169527060226392217),(102,1121530462533779657),(103,16712106137),(106,8523395679382683443335),(108,968380582781444234),(109,67103352950426848959103129),(113,8781713157805590659276),(114,129207314825421),(127,130857656139978),(132,9298276039463570030770),(133,70370489188366),(140,16980541675),(141,1558304301117038651),(142,188030850195478),(149,596759038582105025218346549442),(150,914332989407846546),(152,119859250954395),(153,107214867234971),(154,119859250946183),(165,4722884453457749278807),(166,6936682921528885657740),(167,71939646596776410226426050),(172,72846562277375322143342768),(183,1819509228529057826),(190,1288079525166628878),(191,10847144907794660253702),(192,10847144912192706764806),(194,8523269556600267137170),(197,1116994424695357469),(201,9187564045425740292290),(203,9150666051479267631279),(209,6272586617478584557643),(210,119856969154650),(212,130857655943345),(217,846779546028187787),(219,1062978716488294539),(220,1058449279075721355),(231,8670987648016579666058),(234,8486466127797655748697),(236,139104933011676),(242,792729753094307879),(246,130853629116558),(248,9298276027917355376768),(253,1071952929991303310),(264,131951932342297),(269,132505916858562),(270,34458075451054643992657938),(271,18943527388892315203066625550404968466),(272,842273747042017427),(275,1094477525197996179),(279,1135033558256771143),(280,466993),(286,75264524673627467636293808),(287,1121531012289626297),(288,1089998668676251814),(289,11585037196439035723823),(297,136349978918937),(298,76171292829830427201429654),(299,576524531696025650),(300,75264635363083714307678358),(301,623996742166841872697649414294),(308,8191291214216758960268),(309,30225248662413102121500696),(312,1441853),(316,4612203994514123972650),(317,76473708765686171906408642),(319,131951865561200),(328,104578946288091112093212730),(334,999913480177336473),(353,12617973809),(362,14020088512500852293692),(372,16040820952),(373,15503646895),(376,8929224050653896777929),(378,12027736550504451858438),(382,117661167575174),(383,69521204589670402100478086),(388,126454038921318),(391,1094503917571219657),(394,1135044011537080521),(406,1558304301049856011),(407,1103448436743397464),(409,8191327264457543041159),(410,1080992568866226350),(411,119860459298954),(412,128656887865482),(414,941321049181347888),(415,1116994424695660664),(416,4722911480553876881456),(417,12550865053),(418,136904768684215),(427,999919526819864721),(428,131951596797969),(429,1121529914053157077),(437,309519165923618152542258733070),(440,1071985915743035534),(441,316946806048848149575692058638),(455,15772401710),(461,981902380739747986),(462,599233709365912283561411625098),(463,1089990970819895442),(466,4722929494952654897212),(467,503638508511097502809358322312611524575266),(469,131951597060208),(472,133605831123122),(473,4612231017210392829981),(476,57),(479,576490992228941846),(480,183628039012422),(491,119861331779735),(492,139104865894635),(507,9298253509919285780636),(509,1121515618656944322),(514,9187478466036227449016),(515,977399330331181209),(518,1121515617918664857),(522,1507485),(523,995364245246730300),(524,1540241),(525,576511335945879578),(534,8966117537701804040339),(535,9187573052623585460403),(540,120960977551514),(547,138548129792015),(548,1121529913046376658),(553,576519582752784426),(555,122060489228445),(561,1139532215182966941),(579,194620672491619),(580,194621209362531),(581,194621209395299),(583,2332704912893443004169322554933273),(584,16242229475),(585,16242262243),(591,601709891971099366499611640002),(596,67133518578307852735244229908847984674),(601,767589927746594993310368456754),(606,1121518367771558082),(618,93702893101278102187851790),(623,9150666055327894225062),(628,8781695141208057626798),(629,133051377188978),(631,563012083009732650),(635,139104597409979),(636,1094478076094898330),(637,1071987019214504138),(641,1062978719843737770),(645,1058470170803429546),(648,153825742750172195952898288657786420150278),(651,623996742166805838953096609975),(652,1121518367771476113),(656,9335137998014409965762),(658,1071985919098724554),(662,1139547609822150801),(681,16175128798),(694,1941680),(708,16175186128),(712,1540287703315832854),(713,1099011914909302966),(718,13724936101522781667380),(719,9187564038278176325789),(724,1085489570752659650),(725,1117027414004564156),(726,9335169527059756581041),(727,11437828065655746125846),(730,139103120875728),(731,14161502355),(732,136905372786896),(744,32644945142687316960469018),(748,12765561280206010277917),(750,139104597016753),(751,9003105606939157643476),(752,499761),(753,73148535482366097423524041),(757,63143441566232495411131400889119375420),(758,1139547610560299185),(765,3539072),(771,14351864145614343323654),(772,1121518366966169757),(773,14499438098204019736582),(774,1747451634491129890),(775,14942159955973048975366),(776,15089733908562725388294),(777,1842027226665910306),(778,3449143),(779,31435871654542306642878486),(780,3514655),(781,3547451),(782,6369280803736230665563365718851643),(783,1769969632627982370),(784,190767012429838),(785,13208332681419566800943),(789,16175186152),(790,576529479565672540),(791,3350817),(792,1805998429646946338),(793,3187043),(794,10470228112),(795,9187564044322940010673),(796,9335169527061703000269),(797,1139547611231617208),(799,12550865050),(801,157231907782667),(802,14765719767),(803,16980533461),(804,309519165923712734181814820878),(807,576486593645559822),(809,316946806048744545341571121166),(810,1286190),(811,136905372786877),(813,16624574905800796888285198),(816,3547447),(817,9298276032309361516649),(818,3121467),(819,623996741834561747355249344559),(822,2072721),(823,69823509818040105039192202),(825,15705358563),(827,109420847483397314911485994),(828,14942313105852063088706),(829,124804368777350),(830,4722848424660730306640),(831,15052993570294320398402),(833,999920078253801555),(834,12618090910408166268950),(835,12618090910408166268998),(836,1558314196654506013),(837,9187514494833246404802),(838,606654394809750489796245422106),(839,1035908187906162790),(840,3514703),(842,222108463186019),(843,1089951383434608754),(844,15973703895),(846,2842967),(847,1507374),(849,16175161566),(852,133605831188693),(855,3514715),(857,1450030),(858,1080944184179867760),(859,27808651491857247890653210),(860,702641815480746012),(861,1053922586415644778),(864,5111781311528574055189794104475704),(865,119311240405195),(866,132507124990160),(867,103366642786331),(869,657604719695413264),(870,247607957310063223079140941863),(871,32644945066125572801159182),(872,32342381650910975959195695),(873,2974031),(874,9187550532427432255689),(875,15089887045796080451618),(876,128102769434758),(877,9298280542512569057464),(880,136355885326525),(881,1094503917571096746),(882,9187568540228267884738),(883,38690238400125353480118301),(884,156546505898354161178027518096747805097990),(885,3416435),(886,3449203),(887,1071952929722867854),(888,122060287844551),(890,1425423),(891,190770636734478),(893,1094503917638443206),(894,136903963369680),(895,136349912072312),(896,122408203798455938494070850),(897,4722884447410435317786),(899,282281160218219465731658104847),(900,4722776358269995270214),(901,136905573990583),(902,13577348635934796931113),(903,122060287942813),(904,2170465435547780508135207559380998),(905,896342341883292443312474710090),(907,12617998514),(911,1121528814339956912),(942,1558304301117038618),(956,2332704912893443004169322554957849),(969,1139547609822265538),(971,2535600816102142132265419658395682),(974,15089733922307694616582),(975,14942272563556993163270),(976,121509458231453),(977,120409073991837),(980,133605831155925),(1057,1094495120471548102),(1060,121510599205058),(1062,1974460),(1063,1094503917571219669),(1064,3449209),(1065,62478827583202574600462077227852234808),(1066,74962293209729256948105416),(1067,1035930175722446875),(1068,1035947773545725979),(1069,3383424),(1070,576527280542253112),(1072,3481959),(1073,3088512),(1074,247615514018863101733507317766),(1075,120409074057373),(1076,76473745663672971553325268),(1077,3547423),(1078,11142297321521979711530),(1079,1094478076094898346),(1080,3506304),(1081,2351232),(1083,130857723322563),(1084,8191322754810400415879),(1085,11142315338119512449038),(1086,8965991420966902775942),(1087,995415928736383170),(1088,999917328803635350),(1089,132506050961561),(1090,16980541611),(1091,73450914551754191149826242),(1092,120960977485978),(1093,1139547611231568050),(1094,103914385932346),(1095,136899466526856),(1096,963850593868234838),(1097,3481935),(1098,70374113460238),(1099,93693927983656080322551830),(1100,132506051084489),(1101,2951812344557387202574),(1102,1062978718233223343),(1103,3416379),(1104,2213875024314650247182),(1105,981864992377716826),(1106,3121499),(1107,1134987379708313724),(1108,837749804301860922),(1110,184),(1111,1499289),(1113,247613398103517356856889901090),(1114,3440768),(1115,139103053611202),(1116,8966176093294126874824),(1117,16980345020),(1118,2072796),(1119,3481903),(1120,1914056233065955342),(1121,122060556427459),(1122,1089950282311655439),(1123,1544765462205054998),(1124,3449175),(1125,2810143),(1126,819735405792378934),(1127,576487143736918030),(1128,3547439),(1129,2810191),(1130,2072751),(1131,9335169527060427931836),(1132,3416445),(1133,14315123807345938333762),(1134,122060220686486),(1135,1121528814205984976),(1136,18136064262251954405949466),(1137,18136064257745605194104854),(1138,1630361895557619754),(1139,1094504467595583658),(1141,3416411),(1142,1139547611231748312),(1143,1540153),(1144,157785287868430),(1145,183623811121199),(1146,11585118278274758623261),(1147,2072817),(1148,1135039057694302232),(1149,16711549081),(1150,13208413754460270542886),(1151,14765744344),(1152,14832328853),(1153,9150670558927857172656),(1154,576509136654090262),(1155,1080983767806246939),(1156,3481969),(1157,130857655943357),(1158,11585118287070851620893),(1159,8670987650769452613770),(1160,1670866251771428886),(1161,31133049948863736691679246),(1162,2028466291749516060052333485178886),(1163,806214706070511642),(1164,11142315338119445266446),(1165,13651153631026661179442),(1166,4722848401019082498074),(1167,9150639005139001606187),(1168,8892330563606123397273),(1169,1693423836756484184),(1170,1071985919097937963),(1171,14020592919508079771708),(1172,1661854653933207566),(1173,91276150149420264703877134),(1174,139102985822269),(1175,3481963),(1176,1121528813870317752),(1177,130854568714382),(1178,11585073225236054728730),(1179,3416427),(1180,981902378725490711),(1182,9003105614084372316335),(1183,122060489121946),(1185,247613398103517356855681761295),(1186,14020088508102268911676),(1187,13577366650333239574576),(1188,3449191),(1189,1286289),(1190,995414828352340162),(1191,74962293218737005958660296),(1192,1103501219409232066),(1193,119311441690818),(1194,136903761952962),(1195,995411529817456834),(1196,9298280542513307254996),(1197,121510733349058),(1198,113643749955257344492765209),(1199,173178450690062),(1200,9187577558973267247304),(1201,1914089222441615402),(1203,237),(1205,12616933425),(1206,16040878255),(1207,247607957310063223078670909446),(1208,837771247530205330),(1209,9298280542513307295960),(1210,122060287942867),(1211,999917878962200726),(1212,136352059801752),(1213,132505379938498),(1214,777502516148493539412450148399),(1215,14899937485),(1216,1117014767741542552),(1217,1094477526070542490),(1218,12550750362),(1219,14899970249),(1220,72846488431829688402452620),(1221,8892402621749313249456),(1222,128108004573385),(1223,576491542320398358),(1224,76171514204273961841959128),(1225,8966135555399117086874),(1226,139104597270716),(1227,576509136654090295),(1228,8634076146023963771018),(1229,1094498968359362743),(1230,16980345009),(1231,122060556312721),(1232,563016481593032760),(1233,103366643761299),(1234,1558304301049856026),(1235,576519582350270546),(1236,16617195854582279560451134473835200518),(1237,1099011915513651410),(1238,1121518367436062870),(1239,8634076146574324023500),(1240,569519521608697314683119009986),(1241,13356005721448725102666),(1242,71938244450550581296488618),(1243,1360149213027319825),(1244,9298276039463033012434),(1245,69521425950600936554037442),(1246,3473536),(1247,563012083009585200),(1248,119310703411353),(1249,1085498363892015185),(1250,1558304301117038621),(1251,132507124957392),(1252,3948044635120968810538),(1253,85772107710481),(1254,136349106503705),(1255,7674746351355872551052),(1256,9335124487216131956941),(1257,1099011914909311159),(1258,2744448),(1259,70373710807054),(1260,1040453571927949366),(1261,1932092624492707862),(1262,74962256325246109491986630),(1263,16712114393),(1264,8966176068551893532811),(1265,576527279736946744),(1266,3408000),(1267,576493741612023834),(1269,576529479565672508),(1270,576517383058546710),(1271,1558361483170775131),(1272,309519165923766777377276010522),(1273,69521425955105635693035714),(1274,3514711),(1275,157231907782663),(1276,73148203431966121018425546),(1277,134705074372821),(1278,76472749431397802879500442),(1279,2842752),(1280,130857454854339),(1281,576493191252230170),(1282,563012083009781840),(1283,4722911466257004249113),(1284,16711647385),(1285,4722929492202868924445),(1286,999917878962176135),(1287,136349173612572),(1288,576529478961553437),(1289,9187577558973267239112),(1290,136904768684185),(1291,544999334170386520),(1292,1974429),(1293,4706091024657837519533771406647470),(1294,15772475614),(1295,4722911475605067718681),(1296,5111783788315420822729688700616904),(1297,12617965721),(1298,9187573055923462799573),(1299,1121530463808970968),(1300,1396163716999209010),(1301,1121523865061335251),(1302,1139547611231781084),(1303,1117025214578606255),(1304,8966135548799832473746),(1305,11585037213481465954351),(1306,2039961),(1307,8929066404873044705419),(1309,2028456387322249135360833805762570),(1310,71939609680754869359984774),(1311,73450951463264434129682626),(1312,1089974476467519658),(1313,1090000867967975594),(1314,1540145),(1315,8855274904080005603375),(1316,4722911482202137485337),(1317,1558296054712582203),(1318,576493741612089370),(1319,1441949),(1320,601692661014597148005957599258),(1321,1090000315057922230),(1322,299613227610234533880162320418),(1323,8117522258917835604108),(1324,1121531013027561648),(1325,76171514204260216671445193),(1326,4612231018310575874088),(1327,14899912912),(1328,11811659833),(1330,14020354228727829135452),(1331,12550815898),(1332,1949915),(1333,1540267),(1334,171),(1335,103366643630219),(1336,111829918476942290041921591),(1338,11437499272096421175334),(1339,2028466291749552949036331521163270),(1340,119857237680263),(1341,1558314197728321565),(1342,70374113493006),(1343,1049460773398061206),(1344,122059549286545),(1345,576524531696156754),(1346,8191345281055680241869),(1347,247615514129584100224161562642),(1348,139104060407995),(1349,73148203431966121219768532),(1350,16617195862012337758505627821839409158),(1352,499769),(1353,247615514018863101733507391494),(1354,1532080),(1355,1974459),(1356,576517382991380494),(1357,139103993299101),(1358,12550643851),(1359,6369444173129812637842476311650351),(1360,950329897300754523),(1361,14899937361),(1362,16175161539),(1363,139104060407985),(1364,9335169527061367455961),(1365,4722929499351238410332),(1366,113652604392412726822567977),(1367,8523395679932774949014),(1368,11585118260682304167978),(1369,16174776465),(1370,4722929496602325114972),(1371,76171477315286115515269330),(1372,1085498367919333552),(1373,1116995524140335256),(1374,1094504467595583690),(1375,16174743697),(1376,1040453569914732568),(1377,9187564047075276095689),(1378,16175128777),(1379,1071985919098724522),(1380,8523395679932775022793),(1381,1071983717994905774),(1382,9298276039463033086162),(1383,183632065593358),(1384,1094505567107211466),(1385,133606435250378),(1386,1071983720075436198),(1387,139100771664026),(1388,2028448957264014187361744988528646),(1389,1504258906229702670),(1390,13577380161131920097297),(1391,166029410197518),(1392,4722830383871055749134),(1393,1090000317138518221),(1394,999920077247103129),(1395,1540279456911474743),(1396,132506923581610),(1397,183623811153967),(1399,6715407572583371096198),(1400,202865264640014),(1401,316950433158366403385373106190),(1402,1139547061408858300),(1403,1135043461848514738),(1404,1085464278964977830),(1405,8781690634858845749382),(1406,8966189605742276296870),(1407,1139543759182545066),(1408,995415378779332754),(1409,139103993348271),(1410,15772401839),(1412,13208413754460270772311),(1413,13208337187767973240879),(1414,12322934004626560786446),(1415,1504261105521393734),(1416,1504261105521393678),(1417,999911829835849876),(1419,8670987648018593210506),(1420,1067472423128490178),(1421,1058473471284658342),(1422,940906973449409311594649436220),(1423,133051376877585),(1425,16175194339),(1426,9298158932128154943644),(1427,1139547611231781052),(1428,247615514129579596624601300998),(1429,8781708649256550097071),(1430,1135028616763613340),(1431,1135029166519427228),(1432,9298140916629596872860),(1433,122609775304850),(1434,67103352950441142543122578),(1435,116562259886225),(1436,132506923581615),(1438,134705611301043),(1439,1121528814205984944),(1440,576519582283071502),(1441,8634067138824709439682),(1442,9150670557826466250928),(1443,8892330563606056435906),(1444,8191345281055680061597),(1445,4908912643605202259445476209877192),(1446,13355929156955920621615),(1447,8043744303020015943879),(1448,995412625906122888),(1449,6863017556168821358738),(1450,9187528014428355788994),(1452,9150548930945954291766),(1453,136355549880529),(1454,111829881506892948957519927),(1455,131955691233424),(1456,1135035757280059467),(1457,119860794843274),(1458,15503966383),(1459,136901748301977),(1460,157233317101590),(1461,120409543647386),(1462,999917328736551106),(1463,65889777961274712714018856),(1464,1094498966211616915),(1465,1094504467595583665),(1466,114852565094406981989916701),(1468,9150639029324163661929),(1471,15503941807),(1472,4612231017211802476632),(1474,16175128791),(1475,13651113095330339184727),(1476,995414829090488477),(1478,12550865071),(1479,1089950282312196177),(1482,9150404784419448447030),(1483,9150675031733708955702),(1484,12618090910408166268953),(1485,113643749955257346237980728),(1486,1099011914909573335),(1487,1932092074401251350),(1488,103367622207080622914215958),(1489,136903225057464),(1490,1139547061408465073),(1491,1071985919098495146),(1492,563016481593065532),(1493,183632468164622),(1494,4192710258614144095408718211193115768867061794),(1495,11437499272096421175318),(1496,119857236893723),(1497,4722848400468588486670),(1498,3039519),(1499,1053928081825685531),(1500,8486484121854260568154),(1502,139100771729578),(1503,9187564043226314096814),(1504,1071953480081825831),(1505,117657945169943),(1506,8633913996085943459883),(1507,117659959230487),(1508,100953939833753197487767566),(1510,1094495120404390089),(1511,28455182449),(1512,183623408468015),(1513,1504258906229653551),(1514,1396163716999208998),(1515,1085498367650799792),(1516,222109201014823),(1517,1288079525166833686),(1518,1071985919098593450),(1519,1400667318371532822),(1520,14026924169),(1521,100953940049925980071526414),(1522,109412398870107956040917039),(1523,102266796662923),(1524,12617900177),(1525,138555110088899),(1526,133603213631627),(1527,8191327264458147258515),(1528,563012083009323025),(1529,846763051944345693),(1530,1080995317913796655),(1531,1010195646232350740450671951938),(1532,71939646596776410226499778),(1533,15089981642828732096546),(1534,1558357077675171899),(1536,990910679505977489),(1538,14351864159359312551942),(1539,104584701487576381735501911),(1540,12802616916633994494044),(1541,1085498367919128721),(1542,8191327261158538453137),(1543,999917877552455825),(1544,999905780441489553),(1545,8966135553199758000274),(1546,1396207697397170198),(1547,1396207703839662130),(1549,133053524959414),(1550,16175055023),(1551,130853696299150),(1552,1433757),(1554,97317316411540),(1555,999917878760718481),(1556,133053457809565),(1557,1360145915432099887),(1558,1121528813266370754),(1559,999916227882360972),(1560,999920076575678609),(1561,1139547611231649980),(1562,4722884429816101527578),(1563,132505178177688),(1564,13872496542763753201720),(1565,128651182866538),(1567,7932937721293369974935),(1568,21270183481367067735327128900281384994),(1570,8855491099955487432747),(1572,70374113493039),(1573,1532049),(1574,12282208409),(1575,1080990361923018823),(1576,138548935098393),(1577,138548935327868),(1578,981863889644150799),(1579,133051377123442),(1581,623996742166841872700065636530),(1582,76171477324292764410274002),(1583,309519165923712734181747466254),(1584,1135026965348057115),(1585,9298212957725321977899),(1587,76473745663672971553079447),(1588,4722911480553876947000),(1589,139104529899703),(1590,981886983817609243),(1591,9298276039457663697030),(1592,76171292586608007025082502),(1593,6493938540813246103686),(1594,517286693199944774364586859855298941681784),(1595,1914086472320417806),(1596,134156727894211),(1597,594281947880267333963476230187),(1600,8190917385208633688113),(1601,9150548933144977547322),(1602,1085489570752512153),(1603,9297861642867312123931),(1604,8043618171438351753274),(1607,7158183480144998670470),(1608,136349643374609),(1610,138548666662929),(1611,128653062176874),(1612,2039991),(1613,103371644061172647422779414),(1614,138548666826876),(1616,117657945899094),(1617,133050571571225),(1618,133051108687986),(1619,102264782405661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3143ba818b1159 0x62c19f88ac8317 0x7d41b540c5818a 0x3745f68c708317) (w 0x17fc12a851701be 0xe542194255943a 0x160c25b83e6867f 0xe5462d8c5d049a)) (q (w 0x22b41368634868f 0x25da1facc4b06d7 0xddc46e8b3712a6 0x10f45d484ea88f3) (w 0x11e412780a508f6 0xafc14d81cb04d2 0x296249826d040a 0x414102827113cd))) (q (q (w 0x2943eb877718c6 0x22b413680c50c6a 0x28741fa801b03e2 0x2fc439140a5818a) (w 0xd1c34c424f8f9e 0x329c3b04347943a 0x23c45d8815a87eb 0xe441ee82e507ea)) (q (w 0x1f40068b3712a6 0x2f406f8c7300ba 0x9a41b3837708f2 0x9b410282bf0396) (w 0x22b413683470c6a 0x3140f880a504aa 0x1ad2052c0c516ca 0x35436586bb17e2)))) (q (q (q (w 0x48c64e8c2f073e 0x6f4110814d024e 0xafc0f78a23038e 0x9544a582a7143a) (w 0x35605280c503e2 0x325c28783270d9d 0x886038824f034a 0x88464081f50e69)) (q (w 0x1cd462f88308443 0xfa41b389a10fa6 0x884228847b08fa 0x2eca110c01b00e2) (w 0x20d43eb873903ea 0x29403883ab0442 0x22b4136825d0036 0x252c0628a1d01aa))) (q (q (w 0x2bcc3e44221814a 0xb8a127c7cf0e46 0x2e45898953155e 0x160c57b8397049a) (w 0x203a12ac5b117d6 0x189432488eb0842 0x11fc0ad843d06ce 0xe041eb810302a2)) (q (w 0x3742c3814d0172 0x37661780bd049a 0x3741f3858104b5 0x30bc2d88255096e) (w 0x9b450e82b7038e 0x3762ff834700e2 0xafa126cac905c5 0x1c412782b101ba))))) (q (q (q (q (w 0x28740f888ad068e 0x174206ec01b018a 0x1cac14d850f022e 0x291c0fa82bf0e62) (w 0x22b41a380dd03de 0x6c0628a1d03e2 0xeac456826d193a 0x8844a588ad04da)) (q (w 0x3145b280a501aa 0x22b41368c90814b 0x11f206acc4b0e6e 0x228421e80bd08f2) (w 0xa6c507810513e2 0x1c40c587370832 0x1e9c41c8833123e 0x35642080d50faa))) (q (q (w 0x36e136840301b5 0x3140f88a1d01a9 0x1840c540a5814a 0x3145b280a481ab) (w 0x20c2062ca97014b 0x3763b987d3121a 0xdf414d841708f9 0x6c06e86351566)) (q (w 0x1a8c2fd861b01b6 0x314c06281f1014a 0x292062c1f101b6 0x199a062c0c51432) (w 0x1e9c54b8a190d46 0x2dd2062c0a5018a 0x7345a2418b888a 0x18d4559820906fa)))) (q (q (q (w 0x31405283f701b6 0x3160528a1903e2 0x87431e80010301 0x2d32000c16b0c3e) (w 0x63c00084950932 0x28cc14281df0466 0x1d72000c19f10f6 0x307406241818d5e)) (q (w 0x82c51940a5814a 0x7c62308a9a818b 0x7c410ec2050c69 0x22b41368335057e) (w 0x7c605282b3014a 0x7c2110c4851611 0x2920f8c0a511aa 0x2e920f8c1f111ee))) (q (q (w 0x93e15482bf18d6 0x235a12ac15f0e45 0x18d212dc461056a 0x6c00b833581b6) (w 0x118415a88ba802f 0xd1c3368016868f 0x5e0f88b65014a 0x42611189e10211)) (q (w 0x15e20f8c3bb0b0d 0x31ba1ebc16b02da 0xd2c07141098212 0x105e0558b7087ef) (w 0x1ba220cc48511c9 0x168c509438d871a 0xb4416683dc8933 0xb841a689f88973)))))) (q (q (q (q (q (w 0x132e18a837e8993 0x10044a983511551 0xffc3fa82e289b3 0x100425c44e78802) (w 0x150651089608a2f 0x152e1708393135d 0x100451283910d15 0x157618683dc8a9b)) (q (w 0x28c22bbc2750581 0x15e616982d1001e 0x165e30286011075 0x174641a875d102d) (w 0x203a30fcc87102d 0x180c41c463d963a 0x1bbc00d46498c02 0x1082333c05d00e2))) (q (q (w 0x25ec23f4675822e 0x19d2353c45b0d37 0x2bc44a346cf93fe 0x1ba61c086748dbf) (w 0x1ada377c5e11289 0x1d7a35bc10d053e 0x1c563ba873b143e 0x1eca3c0c3270d6d)) (q (w 0x1e0440a874b143e 0x1e043ba479b8e2a 0x1e6e3cd8601102a 0x20443b4850f1415) (w 0x9f44a247a78c92 0x1abc38284f10eba 0x2f3c438885b125e 0x9f6193850f0c06)))) (q (q (q (w 0x251a08dc11b1021 0x245c52846ef8dde 0xd5435484668fe7 0x1caa422ca3f091a) (w 0x1d2423c47f06fa 0x18044f24075833e 0x67c47586b70eea 0x1ade08b83270eba)) (q (w 0x20cc14f86010fe5 0x1ade08b86b70ede 0x1adc2a6c54d1649 0x307400d843d165a) (w 0x57c42346b788d6 0x1ade23586b70ed2 0x307400d8c2b00e9 0x187c3ae86b111a2))) (q (q (w 0x10f435b8835102e 0x1d623586a308d6 0x1d603a846b0d4d 0x262a327c1790c9d) (w 0xe0436746a7869e 0xd3c1aa88548d6f 0x1c05382fe908f 0xeec2c3870b0452)) (q (w 0x9f43b742ff875e 0x4343f9427d8ee2 0x1ba41ee47f3853e 0x2cdc1bf86e9861a) (w 0x9f422d845f08fe 0x10f44f288eb0fe6 0x212e23580750c92 0x2dbc52e83251365))))) (q (q (q (q (w 0x28144df81f7098e 0xc041bd83670e56 0x24dc2cd859908fe 0x1e9c4f28ab50f42) (w 0x2044324843d08d6 0x1d4425880f102a 0x2adc4f78ad283ef 0x217e1bd847e9097)) (q (w 0x2cb442286b713e5 0x7dc03a8649087a 0x11ac50e46b788d6 0x22861cb822890eb) (w 0x279447586e90f41 0x11ac21e86b708fe 0x91a35bc0750c92 0x2c92374c26502ea))) (q (q (w 0x22ae59689f3075e 0x7d41c748b188d6 0xdec1b3872b0aa2 0x11ac45887a108fe) (w 0x205443a880d098e 0x1d4408885b0dba 0x1adc03a864903ee 0x117c5aa85ce83ef)) (q (w 0x31143c0438f88b6 0x1ade13b882f0ee2 0x162c458c0a712e1 0x101623583e1080a) (w 0x45c345868d12c1 0x1d72345c43d165a 0x11fa346c50f1812 0x22ee0ad80bd1102)))) (q (q (q (w 0x22964a288a50eb9 0xeec35484ad0b9d 0x2e8c2bd8a1a895b 0x2c9246bc4db05ee) (w 0x2c9217fcb2d05fe 0x7dc23585ff095a 0x93446b847e895b 0x116c22f87a1071e)) (q (w 0x11ac5b284ad11af 0x12bc2c144ad83ee 0x3142c248e98b9e 0x1b4435884830c36) (w 0x31608b83270eba 0x1c2c2c188a10b09 0x1dc4346876e8da3 0x10f408b868b053e))) (q (q (w 0x4d46128a4e8d17 0x9cc1cb80e10172 0x2e8c202888104de 0x163434587a108fe) (w 0x9dc33986a90da2 0x11ac03a84ad03ee 0x101618b86088173 0x11ac50985cf165a)) (q (w 0x11ac13b82fe8d17 0x23c60fb84ad05ff 0x4d40e782b10299 0xe5c2bd80e1000a) (w 0x2204137827307ba 0x1e8423f8ba3061a 0x11ac05c868b11e2 0x12b40fb807504ee))))))) (q (q (q (q (q (q (w 0x11ac5b288d68173 0x4d442286b6826b 0x7dc21e8b650036 0x1d405c860308d6) (w 0x2cdc13983aa829b 0xbfc3d0847f1746 0x11ac0a6868b0776 0x7dc03a80b90c06)) (q (w 0xeec47483dc8173 0x6a0a6c46b075e 0x38c0bc81cf8a6e 0x1984407850d048e) (w 0x15ec2fd8ab50c5a 0xf7405e825d0f66 0xc344408ba3068a 0x117c3d0847f062e))) (q (q (w 0x2034345858d05fe 0x180c21e846b095a 0x7dc03a80b91022 0x23ac42588348173) (w 0x1b520fbc9e5134e 0xbfe2ea8a1b0a72 0x13cc24186a91649 0x318c19386ad125e)) (q (w 0x211430f88350ba2 0x2d9400d8817087a 0x18140fb43ab84ee 0x4d412688410702) (w 0x10f41d5845b08be 0x2e403a883b102e 0x4d62cb884080eb 0x45c03186210ce9)))) (q (q (q (w 0x1ce41ee80bd0702 0x11fc59b830d1102 0x10f4455845b0f42 0x11ac03a80b9102e) (w 0x19243f9827c80eb 0x13144e340b98aa6 0x5c3d3879b0a62 0x20544078601033e)) (q (w 0xfa421e88450172 0x6c201840108ea 0x295205cc07516ca 0x99c2e1859b0b32) (w 0x1cec3af87150df2 0x1dd43b6875b0ec6 0x7de00b87f310b6 0x247c3ba87811065))) (q (q (w 0x19243008c1d10aa 0x2dba0fbc27703ee 0x166c2cc84cf099a 0x1be413385e90b8a) (w 0x279442d87b311b2 0x2034300829f002e 0x7dc40a874b0ed2 0x254c05c833b06aa)) (q (w 0x100420183ff1712 0x1d41f4843d08ea 0x7de11485868173 0x6a13ec06515c1) (w 0x46c41743ab83fe 0x12b619389b28237 0x2e603a846f0171 0xa1c241820b15ed))))) (q (q (q (q (w 0x307400d8c6309e6 0x133e41a861f04ee 0x24bc267859713c9 0x1ac435688eb0c36) (w 0x205c41a85d1064e 0x1f02267c61f1082 0x20ec00b8c6904ce 0x2114423882d0b2e)) (q (w 0x254c4208759099e 0x100420183ff1712 0x1d41f4843d08d6 0x2a844dc40758172) (w 0x21e205cc8350ce6 0x29c2c542f985f2 0x3ea267c3e11462 0xcca06bc0b301ae))) (q (q (w 0x22c444540df81be 0x314417433387b6 0x22dc03a43db9022 0x161a310c8990b8b) (w 0x272235bc3e1187e 0x181441746d5833e 0x181440847159066 0x22842c1479b902a)) (q (w 0x2d942ff8673127a 0x1adc05380e08f4f 0x1ade1f08a0d0b0e 0x212e5d880710215) (w 0x181438a80c51029 0xbdc1f280bd1096 0xe5c11485850ce6 0x1e9c00d83db0d6e)))) (q (q (q (w 0x93433940c584ee 0xb7c16e858307b7 0x186c13882828d6f 0x10f408b86750d62) (w 0x120c36a801a84e3 0x9c236ac585127a 0x82c141829b0bba 0x19d4358861b0daa)) (q (w 0x1adc1c0879b022e 0x31400b85ff0e2a 0x1d421e86210b8a 0x9c62ee82be818b) (w 0x31603a80c5056a 0x1caa1edc3db099d 0x1da442f86b782be 0x57c36546d58d9e))) (q (q (w 0xd8446a86f49097 0x1ab4449847f06ce 0x1c543cd8675064e 0x9dc1ed83810daa) (w 0x2cdc31a46d585ba 0x171436a847f01b6 0x3142d2843d0c42 0x31603a846100ea)) (q (w 0x28f206dc6f107b9 0xbdc56a83e50056 0x1da2015c535091a 0xe0436785a58d6e) (w 0x209a06dc85f01b6 0x1eea2e2c82b0c0a 0x12ac25281790a8e 0x18a44a4889306c6)))))) (q (q (q (q (q (w 0xb94241815b0c4e 0xf841ee84cf017a 0x21ac45d44cf84ee 0x133c1c086750d62) (w 0x36c3cd81170b8a 0x10f445b802b00e2 0x3143518b050036 0x31603a846100ea)) (q (w 0x36e302836f0e6d 0x118445b885f0669 0x3162358075018a 0xebc1ee833307c5) (w 0xd5426d84af05c6 0xacc08c8b270ce6 0x168431d85cf0da2 0x31603a8277018a))) (q (q (w 0x2d12199c3ff116d 0x31219ac355040e 0x96203ac0750666 0x2d94137867318ce) (w 0x3162d088f70f4e 0x100c12cc15d0e8d 0x3435c846b0972 0x145a1f1c00f0012)) (q (w 0x1184267cbeb08d6 0x274a03ac07507c6 0x120c25643e38b62 0x151e4d3876e8a2f) (w 0x269c49b858d0e25 0x188619389e5156a 0x11ac42389531361 0x1b3e1d789ba8d6f)))) (q (q (q (w 0x1a242a346d188d6 0x18d22a3c9e511d6 0x2c942018b450412 0x1b44233834f06aa) (w 0x1b562358b2d0aa6 0xfe41ee84b71599 0x4d225bc46b075e 0x5743b741358c92)) (q (w 0x24dc13f84ad0ea2 0x271441a471393ca 0x120c389479b8eee 0x1e6c2a383811372) (w 0x100c09a89e511d6 0x17fc21e84b7164a 0x151c05c471388d6 0x19cc36889b90702))) (q (q (w 0x10f436a81350e26 0xdb450240b9965a 0x16643868b6f09a2 0x2ad419d86dd0b36) (w 0xf4233850f10b6 0x14c45b284b71022 0x18044078b2d087a 0x12de2358817102a)) (q (w 0x1c457081ef1689 0x2943d98c1d007a 0x203440b88150c02 0x1b442338355069e) (w 0x11ac2ff80b9096e 0xa6c5f44547965a 0x1c141b7863d0e56 0x14ec263885b140a))))) (q (q (q (q (w 0x12dc40685471022 0x205c40a880f0c02 0x11ac21e85ff0172 0x1d0c20189f28173) (w 0x23ac210815d0702 0x4d43b0810713ca 0x166410f44b788d6 0x91c26682350126)) (q (w 0x5e44f184b310ba 0x1d4c41387bb04ce 0xfa441c881d0fd6 0x22ca049c5fb0cc2) (w 0x1344269859b0b32 0x278c42e87e30f0a 0x216c37c892318d2 0x22742b580930772))) (q (q (w 0x100c37f8c5307d2 0xf419d8075164a 0xd2c1aa889d165a 0x11ac09a80a508ce) (w 0x1b4403a843d096e 0x2e44228b2d0d6e 0x100c0ae874a8127 0x1b440498769164a)) (q (w 0x11ac59680b9108a 0x11ac596854c8127 0x1262052c0930802 0x18b205cc401029a) (w 0x2c920a6c50f0c06 0x11ac59680a50172 0x2cd2049c0930802 0xebc0f840a597de)))) (q (q (q (w 0x7c60d382968173 0x299a10fcac50f41 0x269c3e7434b90fa 0x12ce50c80928933) (w 0x12de23584010d35 0x19ea266c46b16c9 0xbdc17f4547823e 0x9342bd87a109b6)) (q (w 0x116c22f8401071e 0x47c00842ff88d6 0xe3e0918546823f 0x1f4208fc123023d) (w 0x4d43e787d70c42 0x47c537834a8247 0x21e413a411f854e 0x47c17d845f08d6))) (q (q (w 0x5c09182a7057a 0x47e09a843d08d6 0xa5a091c4e30981 0x1d408f42fb94d6) (w 0xcf208fc4b30126 0x2e2415f847f03de 0x203c40882a708d6 0x47c19ec8170f92)) (q (w 0xbfc259809300ea 0x10f424c411f8126 0x7e429d434b826a 0x11ac15582bf0bfe) (w 0x108408181f08557 0xa9c09a89e511d6 0x209432787b88933 0xa5c0cd89a700e2)))))))) (q (q (q (q (q (q (q (w 0x279447584210206 0xa9c24c83e30036 0x24c03a843d0696 0x26e41c084b3026a) (w 0xcf408f86730d52 0xcf6259809300ea 0x180c3e7843d0c41 0x12cc15587d70fa2)) (q (w 0x47e08f80750126 0x1e8455a858d0199 0x203c21e846b0802 0x205c25988110c06) (w 0x336049833d023e 0x33408fc46b1609 0x291c13e87cc8557 0x226443a87ab0e46))) (q (q (w 0x2e243d0801710be 0x1804066809308d6 0x6c03a87d70faa 0x36444042ab8556) (w 0x6e415e847f04ea 0x3345c487a1054e 0x366049846b0556 0x10b406f838f0211)) (q (w 0x28741f18b890f42 0x24c235845b01b2 0x9f206cc2ab019a 0x180c610801b148e) (w 0x217c25b87230fa2 0x1d43eb87cd0f56 0x1e8417f845b08d6 0xa4a06fc0930802)))) (q (q (q (w 0x7240de8509167a 0x6e415f868b066e 0x33406f82a7096e 0x24c17f845f08b6) (w 0x68a066c0d90802 0x10141a240df8362 0x11ac20087a1019a 0x269a049c0d90126)) (q (w 0x11ac60e87d10c0a 0x1945518360819b 0x1f5206cc7230036 0x217c06c80c5019a) (w 0xc9c20f86ad1126 0x10f41ed87cf0702 0x116422e846b0f92 0x2b72062c333116e))) (q (q (w 0x291c30284c71252 0x1943ea86a30fa2 0x2c1400d80750e46 0x3662d08118819b) (w 0xac3e68179019a 0x314582885f0036 0x24c23588b70666 0x194a015c0750f56)) (q (w 0x2aea062c36f00ca 0x25e2066c2a90bba 0x22dc04941098552 0x15fc53c82948233) (w 0x68e15480cd01c2 0x177418b857b097d 0xbe415f847f0312 0x9341f283970346))))) (q (q (q (q (w 0x254c16f82f716ca 0x22620d1c2a905ba 0x14ea0d8c2dd12a6 0x4640d181b111aa) (w 0x466049802b0bfe 0x13d45de857d09ed 0x14c28441a389fe 0xaa415f81c9035e)) (q (w 0xac2ff81190346 0x42404941198126 0x6f464741098056 0x42415482f9057e) (w 0xac08c846508c6 0x26d2084c46b0126 0x38453f411983f2 0x268c23588b714f2))) (q (q (w 0x173c13981c315ae 0x13dc1aa83fb0c76 0x4242d0802b0552 0xabc13841a38126) (w 0xac08485a10346 0x1bdc20f402b8126 0xccc44c4109864e 0x5c30287d1116e)) (q (w 0xac049846b0faa 0x93c04941a380ea 0x2c9a0d1c02b0346 0x1c2c1fd83550566) (w 0x24c01581a30b42 0x12e420189788057 0x160c2f785a108d6 0xb443e284cf1336)))) (q (q (q (w 0xae03a802b05a6 0xac4f986cf1695 0x62c33288f480eb 0x1c7c0e48ac28127) (w 0x14a455385648317 0x68e0c587f1116e 0x13aa03ac95b00e9 0x13aa0d8c1370826)) (q (w 0x6c424086db04e6 0x1dca0d1c1a3026e 0x6a0d1c1a31432 0x57c39a41b183d2) (w 0x68c50c877306fa 0x192c44f80dc8347 0x1f4c0bc819f03be 0xafc13782a50f7a))) (q (q (w 0x14bc4188a190582 0x23dc41f85311052 0x68c29987a500e2 0x155c2098a148373) (w 0x68c50c81b909d6 0x6e61698c788347 0x2554591852b0d89 0x93e0dc858312f6)) (q (w 0xc841b282ed0611 0x224c0ed819b0a0e 0xf3c35286a111a2 0x5843a4426f80e2) (w 0x2f1c1378ca084e3 0x8241008637007a 0x104c207840107d2 0x64c28e856503de)))))) (q (q (q (q (q (w 0x25544bd8b230ce6 0x64c29588de8327 0x6e42c0897b12aa 0x16a20c9c24f0702) (w 0x231c1e7424f88d2 0x64c12785de84df 0x25ea0c9c4010372 0x11cc2ff424f85a6)) (q (w 0x15641604295938e 0x171c14a85fd08fa 0x38a0c9c1930b96 0x81c11e42958a3e) (w 0x1724160423d92f6 0x8f40dc82070c56 0x12020c9c19305d2 0x18d211ec1930812))) (q (q (w 0x8f4067837d1432 0x64e0d181930b46 0x226211ec8cb07a5 0x22da155c95b081e) (w 0x177c591824f0316 0x16840dc8459089e 0x173c26e88b68317 0x16840dc818b0802)) (q (w 0x93e23488988317 0x62c1278a191659 0x1592127c1a30326 0x33c339851f186e) (w 0x168c1ad845b0d52 0xabe0c981a3040e 0x1a9c1578a1908cd 0x68c0c9818b040e)))) (q (q (q (w 0x2a5c09942af94d2 0xba6228895b127e 0x1aa41748a191649 0x93c15785fd1646) (w 0x62e0d181930316 0x17fc59189df0bbd 0x11bc20084090346 0x6e2127c1930316)) (q (w 0x93c207887f13be 0x62e0d181930316 0xafc2e681cd0ad1 0x64e23a8207115a) (w 0x64c4b9855508fd 0x62c2b5846911ee 0x155451589ae8327 0x14bc5a3847705c2))) (q (q (w 0x2a2a0d1c4691186 0x64c0d184090802 0x29a4234818b0ad6 0x1360c6804c8327) (w 0x68e1ba855b01c5 0x93e57c802903d1 0x2cfc2b184910345 0x2f8c40041a38aca)) (q (w 0x2b6c3fd42af864e 0x10041ee42e9901a 0xc260318b0c85ff 0x14e0da80530a15) (w 0x226a19ec44f05e1 0x7721a2c327033e 0x56423f434b918a 0xf6e2d38a26871f))))) (q (q (q (q (w 0xf8e07d88490119 0x108a1f2c1030215 0x2c6c41443fb9652 0x2b741b181710942) (w 0x1cd40fa88c503ba 0x1d544a58ca2880b 0xcd44e0442d89d6 0x1fc423f847d0826)) (q (w 0x2c7a19ac42d1106 0x1cd4205847b0f42 0x220c19a837d12f6 0x3ea19ac42d0fe2) (w 0x315a231c47b1202 0x270415b82051626 0x119621680f50fe2 0x57c39a83e31861))) (q (q (w 0xafc0e582b10ee6 0x1fc407a80f708ca 0x15a07bc42d115a 0xd434b86af17fa) (w 0x3ec058887117c2 0xef41d788130262 0x1cd41bd8b3712b6 0x1f4c115877302be)) (q (w 0xa940e581bf0562 0x10121f1c43d0fe2 0x20c434888d10dba 0x26fc43885fb10b6) (w 0x96c3d0883f061a 0x1e9439a815f0ee6 0xafc0f781f9040a 0x11fc1b38b5b07c6)))) (q (q (q (w 0x20f430280f708f6 0x1fc4456826d04e6 0x3de19a8837085a 0x51a12dc61902b5) (w 0x57c030877307ca 0x8140e387a50e6a 0x3bc05e82b703f2 0x9cc41e860501ee)) (q (w 0xf8e19a8837085a 0x1cd4043805d0215 0x1f4c3b9810502be 0xafc15281cb0562) (w 0x3c441e860507c6 0xcd441b842d04e6 0x3c645680f7017a 0xea07bc41110bd))) (q (q (w 0x2704240403b863a 0xf8e0c184c2866b 0x14a1f2c58f12b9 0x14e2348b170366) (w 0x68a0d9c23d02b5 0x10920d1c4690bfa 0xfec210423d8712 0x7140e5808c87f7)) (q (w 0x10864ad847c880b 0x10b626b85311401 0x19a137c21704dd 0x14e40b8801b0342) (w 0x686230847a80cf 0x1f6a232c2170491 0x226402044998972 0x128600583368083))))))) (q (q (q (q (q (q (w 0x12ce3f4852f10ed 0xaa25bc97b11bd 0x28040a744cf889e 0x3400786ca829f) (w 0xf6e1ed84b689bb 0x38a25bc38907a5 0x1fca275c5010692 0x13c49944f5888a)) (q (w 0x1234371890f00a6 0x14e0da84690bfa 0x7b20fdc1ab03f5 0xf2c1b241ed8bfa) (w 0xd8227bc69102b6 0xcb44d442af855e 0x23ac221843f084a 0x27944d382ef05ce))) (q (q (w 0x2f72196c3270e12 0x2a0a27fc5fd0356 0x13ca283c49b092a 0xcb2284c16902da) (w 0xe243848507058a 0xc9c4f289370a12 0x56c1ae83d2865b 0xc9c36f4507884a)) (q (w 0xafc14d83a48a13 0x7bc4df43a58c06 0x12c40f343a5874a 0x22bc3a4450b8abe) (w 0x252c3b3801502ba 0x258c4de45299896 0x2b8447387fe8a57 0x202409a8bf11002)))) (q (q (q (w 0x72410383471006 0xa9c5b381bd1482 0x7bc62687b1002a 0x18c6108a4f0f32) (w 0x1d9a00ac5290e52 0x14a4394801502be 0x56294872904e2 0x9c644187a11909)) (q (w 0x462294c2a7052d 0x27aa08cc1a7054a 0x2522a3c50f0c06 0x79a04ac1cd0392) (w 0x8b2014c1e90052 0x3dc45b454d815e 0x2c9c52045559862 0xb8a2abc1bd0392))) (q (q (w 0x152e4cf854b130e 0xe6a295c3270a55 0x10ae1d7842b015a 0x1ecc3dc83891349) (w 0x2ebc2dd8a708ab3 0x1ac433080d315ce 0xe2435586ed1192 0x256c1d68b428ab7)) (q (w 0x256c23d455f85c6 0x77c63d8a468af7 0xccc554457f83ba 0x166634287b28b03) (w 0x1cca1bcc37912b5 0x209a2d3c15f0cda 0x169c3b845cd894a 0x9fa2d3c135068e))))) (q (q (q (q (w 0x84610885a7146a 0x169c1088a350ea5 0x169e246890e8423 0x4b6219812d086d) (w 0xf422f7c32d1021 0x1f42310c6871272 0x188a31bc811022e 0xf2447e463d90c2)) (q (w 0x194e10b8a028793 0xb1c16584ed0fcd 0x20dc0c5883c8ccb 0x2662345c6030c02) (w 0x4a600581290b6e 0x25322dbc46108f9 0x3e607c80fd063a 0x9ea07ec04f16c5))) (q (q (w 0x56218ec40b0822 0x146c25941599092 0x12ce29b8b2a8823 0x12f63d08a810979) (w 0x21225bc2ed096d 0x1ca2042c45d055a 0x326a156c72f13da 0x6d4281451b93ea)) (q (w 0x1a5e15287168a07 0x1a662fe86990055 0x1aa42c184270bbd 0x15864bd8560884f) (w 0x1c8234dc36f06c5 0x7fc16046a780c6 0x17762d085dc8d6f 0x20fa362c66d0269)))) (q (q (q (w 0x6fc4c1468b8d16 0x19ec168899a8d97 0x1b2c27c46d18022 0x1b2e101856689f3) (w 0x16d41db84d91515 0xfe427346d588f6 0xcfe236833e89cf 0x109a2d0c5a10b05)) (q (w 0x11a42da44278d32 0xd561aa84c88b6b 0xbe2264c4450f01 0x18041f242f985ba) (w 0xf6e21683da87cb 0x27ca04ac0950a05 0xb7c367442d8972 0x1a6616e88468a07))) (q (q (w 0x2fe2127c533049d 0x11ac5b646cf9402 0x155e0e285568dbf 0xc72285c5310a15) (w 0x4d4429431d8826 0x11e623584788e17 0x18821a0c6050681 0xb241c646218786)) (q (w 0x17ae30085ea871b 0x127a03ac4b900e9 0x165c360449f88d6 0x6d429b81e88b2f) (w 0x1c4e3028c688d83 0x2aaa16dc2db0a05 0x180c34645038c02 0x136623a84d88d1b)))))) (q (q (q (q (q (w 0x152a03ac46b00e9 0x16cc2cb454b88d2 0x608b80008b2f 0x113c2c08b190871) (w 0x22b415b85688873 0x4d40e6847f0636 0x213409a42b7802e 0xade1718379056e)) (q (w 0x18043fc844d0896 0x11a400b844f026a 0xc6c3fa82b68637 0x113c09a844d0896) (w 0x157a15bc469002e 0xb844c3847b0d46 0xadc00b81350b52 0x325218dc4690fea))) (q (q (w 0xde63fc85a90816 0x11f41bc837d0e71 0x4d418d88ff0c02 0xc6e2348017056e) (w 0x1cca06dc0db0421 0x2d0a1bcc7370c0a 0x16a41ba83ad0a42 0x14862da84691186)) (q (w 0xade15b88bd0635 0x205a18dc4a311c9 0x6a251c8150c02 0xdc602e807106e2) (w 0x157e39c86010e6d 0xde2157c2af05d1 0x16062af82e991ee 0x2fa436285331265)))) (q (q (q (w 0x1c4031801b0b02 0x7e460f458180ba 0x1c438fc01b0e2f 0x5c2fe805d0e53) (w 0x17438b45818b02 0x72c0e689888eab 0x2acc160826d0f03 0x2cba3ccc37d0412)) (q (w 0x28642b28b450bfa 0x81c15f81cd11ee 0x1f5430087d68f37 0x1bde37b84228f4f) (w 0x43430f86010ee9 0x28641b5461f8946 0x290c41947998f32 0x109448d8321064e))) (q (q (w 0xf943a547b18712 0x329464e87b1102a 0x23ac3758851002a 0x40c10589e5116a) (w 0x5c23582970526 0x9741368af5026a 0xafc15e886f0392 0xadc62582a514d6)) (q (w 0x40c5f943e58f32 0x325a3d8c425083e 0x71c3d883211486 0xac415f8a6b0392) (w 0x23ac1c4832d06d6 0x11ac324801513ca 0x694456826d0f32 0x3294456826d056e))))) (q (q (q (q (w 0x96a3d8c8ad04da 0x5843918871022e 0x96e32480c3034a 0x153c4db848d1249) (w 0x242445f87510e9e 0x7d45e780d50682 0x1d5c3a9874306de 0x96e324825b0e32)) (q (w 0x96a3f8cb0d1019 0x17f42c08015115e 0xadc1f2879908d6 0x1fc4408425b8f62) (w 0x9523d8c7fb0e56 0x26f444987b109ea 0x1c6c586876c84ab 0x224c3b387f18ee2))) (q (q (w 0x160417589bd04aa 0xf943cc864908d6 0x96c00d8c21056e 0x1c8c01f873484ab) (w 0x1ec400a87f102be 0x227c47588d91126 0x95417589e5137a 0xadc12d801b1842)) (q (w 0x192423583e50b02 0x143c05f403f8f32 0x31d427f85eb0b2e 0x23ac44f829b0922) (w 0x175c32489e511b2 0xcdc16e89ce84ab 0x2bdc339890b01fa 0x60c125827f04aa)))) (q (q (q (w 0x6fc38b81e700e6 0x30840e5825d04da 0x17f40ff8be90d6e 0xf942eb879908d6) (w 0x1f2039c03f056e 0x10140458023009e 0x242c190836106ce 0x13e10282bf0396)) (q (w 0x273c011803b1661 0x72c1b384050116 0x81402782bf055e 0x160415b88ad04da) (w 0xfc2eb846b0bfa 0x252c01f402380e6 0x1f3c27a876e8077 0x29745f24255901e))) (q (q (w 0x25142a3870d1912 0x25f414d82550a1e 0x814027827f057e 0x8c24e88ad04da) (w 0x24dc46c89091126 0x16044f289bd113e 0x175c3cc86490bfa 0x1cc00d803f056e)) (q (w 0x2fa011c03b07ca 0xa6c2c789a10a8e 0x13c38582bf01ba 0x22b412e826d040a) (w 0x2364449885118ea 0x26f445a889f11d6 0x6c01d802313ca 0x175c324803f00e6))))))))) (q (q (q (q (q (q (q (q (w 0xf943cc8581056e 0xafa011c46b0bfa 0x22f415984590b5a 0x22b41368c528077) (w 0xee01d803f8046 0x22fc4498bd30001 0x26f4193889f126e 0x205c404883513ca)) (q (w 0x77a039c1350fae 0x60cf80010636 0x41c0ad83cb0849 0xc9c00087c70ec2) (w 0x288a000c32706ca 0x67c3a589e70536 0x1f243b4815d1762 0x160415b823b0002))) (q (q (w 0xec2b5846b07ca 0x279449b88eb113e 0x18644de8893117e 0x19b4398400190e2) (w 0x1cc000876f02be 0x1e641f280230ad6 0x11ac11d82b70b02 0x18143b840018076)) (q (w 0x1ce0af803b8eea 0x436280dd86f2 0x1a4402740018f32 0x17f40e8858110e2) (w 0x41b587990d8a 0x6c46a803e8003 0x31343ac40018002 0x8c1a3873902c2)))) (q (q (q (w 0x6000894b0002 0x400b83470269 0x18143ea40238f32 0x8c06e403f8fa2) (w 0x400b87990d8a 0x180c3b840019932 0x275458640178eee 0x13e4ea82ae8047)) (q (w 0x2c0c2d38be715ed 0x2ce40cb81ab012a 0x14414b40dd891a 0x17420cbc5fd121e) (w 0x6ac2d3425598c2 0x6ae0d5802884b7 0x7b602e81ed0de9 0x1de003800b00ed))) (q (q (w 0x9b64c282a514d5 0x2ef215bcb61102d 0x1b4c1b042eb837a 0xdc41d5872a8637) (w 0x5ba1b5c07100c6 0xfdc28043ab846e 0xf9623f85fd0902 0xfde4a783ff08ed)) (q (w 0x1eda27fcbdf0491 0x103450a450181a6 0xed4424812a881b 0xed64aa85d48257) (w 0xb8a2c0c36f1225 0x27d42c845978b46 0xf3417685008b23 0x49c5b543cd879e))))) (q (q (q (q (w 0x16b60cd852a8b4f 0x17ae304837b0979 0x108623480f70841 0x3032304c58d0299) (w 0x192654086df12a6 0x11840d0898712a1 0x14c409589908343 0x85c049412b89ae)) (q (w 0x1b1620080748127 0x244a1b9c4c706e5 0x3fa369c1f500e2 0xd7c25283210906) (w 0x1ae2385c89310c2 0x24006800f1096 0xbb406986168d73 0xac17886de8c2f))) (q (q (w 0x22dc227845d08d6 0x1c84489872e8f33 0xec1b987748f63 0x1ec40af87710eda) (w 0x1dc21b9c0710002 0x185a3d8c36f02be 0x1cbc3998737098e 0x185e00087b10e42)) (q (w 0x5430b8a4506e5 0x22b412e82730f32 0x18d435c801b0566 0x17e21b9c8d508c2) (w 0x57c390423f847e 0x11ac24c45f98ebe 0x7142f646178fb6 0xc9c52188308bdb)))) (q (q (q (w 0x8141a5472f8642 0x234435981ef02f2 0x72439784230d62 0x1ef21a5c10d037a) (w 0x10f41a586b18002 0x11843b9844f1026 0x7245938829133a 0x457f434b838a)) (q (w 0x6f41a587d30f63 0xd2e0e281c9164e 0x72459381bd0f61 0x19437b47b1838a) (w 0x7e439a8b8f0f4a 0x1ec43e9810d040a 0xd2c1ed88370e5e 0x10f40de88130ee6))) (q (q (w 0x2c9c4ce844f08c2 0x2f221a5c1c50392 0xdbc03284e90a6a 0x29c42b987210906) (w 0x1ab435588930dda 0xf6e00d83890bb2 0x15ce39581630e95 0xf6c3dd848f0ea5)) (q (w 0x29c21edc573021a 0x1d7c06382171222 0x2c32247c73b0ed2 0x1edc3dd872100ca) (w 0x1aac44986ed14e2 0x15ce1c485d90d5a 0x1ecc62a85810e55 0x15ce2b98811101a)))))) (q (q (q (q (q (w 0x1f7c3d787790e8d 0x123c1ed85728b03 0x9cc00d85cf0b1a 0x118421e81ef04ba) (w 0x42f6899d089e 0x17540fc820511ee 0x1d821a5c34b0bda 0x282403743db95fe)) (q (w 0x2c9c1ed8557040a 0x6f44ce84610392 0x541a58001038a 0x2a437888b680df) (w 0x1bc1e1846b0c2e 0x11640e281c9164e 0x2bd2037c99d089e 0x7140e4844f0056))) (q (q (w 0x1d821a5c06f133a 0x22da1edc107022e 0x22da247c4610eca 0x19b417445738f8a) (w 0x17b65d88c6c85d3 0x1dba355c10304da 0x1bda378c73102be 0xc9c069810b01b6)) (q (w 0x239c37885a50bf2 0x1c40e485f30b56 0xdcc13982bf14d6 0x23dc45682b30036) (w 0x11a435588d50cda 0x400a8461087a 0x1bc4bc45a588d6 0x16ae00082b3057e)))) (q (q (q (w 0x24c22d2c5a508de 0x186427b45f38826 0x2034584881489ef 0x17403881b08bf3) (w 0x169445e41b18bfa 0x19b60ae87608b4b 0x1d04355c15d0ebd 0x24d44968a708e5f)) (q (w 0x18d23bcc6eb113e 0x199e2f6815b0cce 0x203a3d8c4871505 0x1fec40985f91772) (w 0x1dd450b876c8f8f 0x15f40cb47f18ee2 0x34c08541978526 0x1fec110880c8afb))) (q (q (w 0x178a110c815101e 0x1b1c12b45e392a6 0x1d7a363c3890e06 0x12aa3f9c2670002) (w 0x17620bdc2f302f6 0x1a761c486850d3a 0x1cca3f9c7f30e75 0x1fee5088603152e)) (q (w 0x93c37384d70abd 0xd9c2b285670a1a 0x224c0f4805d1622 0x1ccc35685330402) (w 0x67c452875d0036 0x132414f810d0336 0x175c00087fb0e46 0x129a127c445064e))))) (q (q (q (q (w 0x105a253c1990322 0xff41f04567891a 0x1f321fec46b0722 0x2bf2356c7cf090a) (w 0x1b344f347fb8a6a 0xdbc36947ff949a 0x200e05980fa9003 0x156e1c4855b0ce9)) (q (w 0xc3e427830f05c5 0x202c40f8b870ff9 0x1d5a24ac49b092a 0x201c41e88151732) (w 0x304c05684f88ffb 0x15ea111c2231336 0x155227cc46901ee 0x1b5c2f345558b4a))) (q (q (w 0x45fd875e8af7 0x12a236bc75b0ed6 0x2e6c26987970466 0x1b5c2c786050b82) (w 0x1bb428a867f0cf2 0x1dac45a8ba90a06 0x53430287630eb6 0x101c12644a98b1e)) (q (w 0x1da43b3846901ca 0x2a0c1c08387070a 0x184c1d086bf090e 0x2ea428182370f2e) (w 0x1d8c3ad876b0eca 0x163c0a6876f0c0a 0x170c2df81990fe6 0x218c2c78a170c0a)))) (q (q (q (w 0x163c302853d0fe2 0x25ac2a840e58eea 0x134418385c1049b 0x2e6a183c29b0c0a) (w 0x18cc24384c7049a 0x11fc1b38aad0c1a 0x8cc302875b0ed6 0x1d9c12b8a8308d6)) (q (w 0xc1c25483eb0746 0x2ea436e86f90536 0x53407283e910b6 0x3963ba858f0c0a) (w 0x1dbc21f8ae30ed1 0x1d8c3ad850f0f2e 0x153c14d82c28467 0x97413082330bce))) (q (q (w 0x100c1b389a10b7e 0x11ec23e83e91382 0x1b7421e856b0eca 0x181442d87050df2) (w 0x8ce000875f0b1e 0x2a0c38082ed0d29 0xcb41c4868507a6 0x1da43b380d30886)) (q (w 0x1d7c119846908d6 0x163c3b1876b0002 0x181443889f501ca 0x19143b342338eea) (w 0x1cec4d083f307d2 0x10f43ba82330fe6 0xf244f140e581ca 0x131c13286e902ea))))))) (q (q (q (q (q (q (w 0x5d630285fb0cc2 0x67c43d886d0e0d 0x1ac32784888467 0x7cc306816f0c66) (w 0x1ae0cf8be50466 0x1da41dc838904dd 0x28b43b0877313f2 0x1e4c1a886c31512)) (q (w 0x1cec063840907d2 0x1d9c000875f0826 0x255422e85a50802 0x7ce3b288f70076) (w 0x1c6a119c55d0859 0x1ec2126c72b049e 0x183c43286bd0b2a 0xf8a127c329064e))) (q (q (w 0x23943c342578a72 0x6c2130c16902da 0x9964df8b1103de 0x19e43cf843f0eb9) (w 0xbbc17684890d7a 0x9be40f87ef0f16 0xd941c1838b1285 0xda41b6826f0e12)) (q (w 0x14ac256819b04ca 0x1e2c2358805064e 0x1a44287881f0fde 0x26f449788710d5e) (w 0x9be41f88370d16 0xb0e21f8383134d 0xc1e1538a6b0a51 0xe1e0af8c4b0e69)))) (q (q (q (w 0x41c38c290ee5 0x1a2c2d280f0870f 0x34c23588048747 0x2a444c743c981e2) (w 0x76c0ee86cd0ffe 0x91a1f1c5fb11a2 0xb0414d825d0ffe 0x19841f181ef057e)) (q (w 0xf243de43e38bf6 0x1c41f143c98002 0x43de881f0fde 0x204c3e981170792) (w 0xe1e1d183870f4a 0x11a4441895b1909 0x11a41558c2c8747 0xe1c23480f08557))) (q (q (w 0xe3e1c7847c870f 0x17f41c3805d03f5 0x56c06986b083f7 0x1864235880503f6) (w 0x7ee2d2868b10e2 0x1cd40af8c210ee5 0x32c28343c9870e 0x14342d643e38716)) (q (w 0x80c60584f70362 0x20c4193826f084a 0x17f41c383c903f6 0x23ac23588051026) (w 0x1a2c234887113ca 0xc1c3e941b18b4a 0x40c08381170ee6 0x6c623488130362))))) (q (q (q (q (w 0x3c20fdc2670e25 0xfa452440f18362 0xb520d8c0010d56 0x312101c13b0272) (w 0x1c640bc80c583ea 0x2c144cf8741007a 0x11ac24f802b0002 0x18143a3895307fe)) (q (w 0x1d3c2008757098e 0x9ec5c08758807b 0xf43ab874701e2 0x1d3c1fc83ff07d2) (w 0x14741fb403d8802 0x1d4c297897b0d32 0x254c200846b007a 0xf643a83f90e8e))) (q (q (w 0x16fc21f8bfb17ed 0x12b452e814d10ba 0x1b74287870d0df2 0x18144de892f10b6) (w 0x1c640fa8bf084df 0x9bc3a5895b133e 0x1d1c3a687450e7a 0x9be00087410676)) (q (w 0x1d4413780850eb1 0x14c43ab87530e7e 0xfa423585ff16ca 0x1d1c4a9840107fe) (w 0x1872137c49d007a 0x14c42b0427b872a 0x179c26287530a1a 0xe1e3a385bf0a8e)))) (q (q (q (w 0x16342c7827b01e1 0xfe41f4846b070e 0x256c3a184010eae 0x17ec30d83ff0e8e) (w 0x9bc42d87050df2 0x27a13dc03d0ea2 0x1cec589847d06a6 0x11ac13d829b053e)) (q (w 0x9bc3a183f912a6 0x27e1ff874712b6 0x11ac21c839513f9 0xcfa13dc3ff0802) (w 0xa6c07885f7069a 0x1cfc0cf891d0ca6 0x40c0008b650e82 0x11ac04f875904f6))) (q (q (w 0x9bc3a1875112a6 0xffc3a3895b007a 0x27c3028ac0813f 0x27e200875708d6) (w 0x1d4c1b781f50689 0x2d9439f80650aa6 0x9bc3a1803d0ea2 0x267c38c809f0e96)) (q (w 0x1d1c45b895308d6 0x224c587427b87fe 0xdbc4ee89bd05ca 0x86a19fc53d0c0a) (w 0xecc07843458e8e 0x10f43d0802b0e76 0x1d5c1ff8747068a 0x27c13787430802)))))) (q (q (q (q (q (w 0x145a1a2c27b0eb2 0x18044de833f125e 0x1c6406a801b0a72 0x143c373873b0c92) (w 0x1d6430083450ea6 0x27c3a5832704f6 0x11ac3a3826f0e86 0x1d44200875707fe)) (q (w 0x163c2a3409f807a 0x2e74015899e81ab 0x285c1b7858d0e32 0x254c1f4846b140a) (w 0xf433987510e8e 0x1d3c2008757098e 0x334450426f813e 0xcbc00085830b0a))) (q (q (w 0x1d3c200875707d2 0x1d6401e809f0ce6 0x11f2066c75304de 0x163c3ac88b709b2) (w 0xffc1f4846b142e 0x10043ab87530e8e 0x27c3a780cd01e2 0x9be45b8638819b)) (q (w 0x85c109c21304d5 0x252437684a70aea 0x18044d0858f116a 0x3c4242826f0eb2) (w 0x1d3c3a3874d0e7a 0x10f410d426f8eae 0x1804532427b8e8e 0x217412e827b0eae)))) (q (q (q (w 0x216c38283e9019a 0x9ee20087570c02 0xcbe5ce802b0435 0x19cc3ac827b0b1a) (w 0x27c066874304de 0x1d1c4a9803d0ea2 0x9be1f4840107fe 0xffc13788b70435)) (q (w 0x2a22137c747019a 0x254c1ff88b70a4e 0x9be1378747019a 0x7bc100827d0e7d) (w 0x249a13dc0010e82 0x9ec15d85690536 0x16fc55f84c50e32 0x217437c870504ba))) (q (q (w 0x27c3a783e910b6 0x1d1c1fc80cd12f6 0x1d5c13787590c02 0xcbc078427b8802) (w 0x1d6413d858d0b1e 0x27c33980cd04de 0x1d1c2008757007a 0x11ac44c8074807b)) (q (w 0xf4235847b007a 0x33601e8644813f 0x2c3a04fcb85013d 0x2f344ad426f93aa) (w 0x28743a7427b8056 0x26fc2a88751098e 0x131c062427d8c0a 0x2c143a7873f02f2))))) (q (q (q (q (w 0x43a0846b143a 0x31604f87530c0a 0xaee3ac83471395 0x1d4c0fa8751137e) (w 0x27c3a9836f013e 0xaea197c757018a 0x1d3c263836f140a 0x11ac197801b16ca)) (q (w 0x3143a8809f0ea6 0x178413e40c58eae 0x216c07886dd1752 0x22dc1b3802b0eb2) (w 0x11ec23f895b087a 0xf4235874710be 0x9f604f87530c0a 0x1d5c13e80c50e31))) (q (q (w 0x9f601e85aa818b 0x25fc13d8c4b0995 0xf4235874708fe 0x11ec13e80c5013e) (w 0x11ea062c46b007a 0x11ac3a3827d84f6 0xcf41bf42bb807a 0xcbe1a7846b0996)) (q (w 0x180c14f810d1869 0x22dc39d874b0eb2 0xcbc42f864912b6 0x1d1c15d80f1019a) (w 0x43a0803d08d6 0x27c3a980c50e86 0x33601e846b08fe 0x22dc3a580930eb1)))) (q (q (q (w 0x1c3c39d847b12b6 0xf4235874705be 0x3143a180010e82 0x902049c0cd0eae) (w 0xc3418b8881182e 0xcf44bf837e867b 0x17ec3308093166e 0x11ac3a380f1042e)) (q (w 0x18140628743007a 0x43a080cd0eae 0x1d1c13e809f0ea6 0x1d62049c03d08d6) (w 0xbc41c0844f1236 0x3c410b80750466 0xaec45a86ed0e86 0x18140008741018a))) (q (q (w 0x1d4c04980cd0eae 0x11ac01e847b013e 0xf6235803d08fe 0x3102049c7fb01e1) (w 0x854035409f833e 0x23444978217041a 0x1ae2fd89bd013e 0x17fa04fc2370c19)) (q (w 0xb3c25940c58b4a 0x155c4bc40cd85a6 0x8361548001057e 0x22dc4e0831908c5) (w 0x29e400680e7053a 0x118422789a3025e 0x417d88bd14d6 0x83404285a50552)))))))) (q (q (q (q (q (q (w 0x1d4c06387ba810b 0x91c2c8865e81cf 0x1d2c1f98814825f 0x8ce1e883d30712) (w 0x3c461985530e29 0x45c14187790536 0x9f62d2889f002a 0x30cc57385bd123d)) (q (w 0x15d409680f10702 0x23c1518487026e 0x163430786710d7e 0x26540b786310c26) (w 0x1bac2eb829b046e 0x5a431388c90c4a 0x2222047c5a51036 0x203c04782830206))) (q (q (w 0x189444f801504fa 0x67c40d896f0fd2 0x6c0ce8001178a 0x64407408f810a) (w 0x40c08281170ede 0x77200cc7e902b6 0x18540b98bd5032a 0x4b631488bf0c4e)) (q (w 0x20943f3844f011d 0x1762047c01b033e 0xe2c04d82a3027e 0x5bc318860f0ce2) (w 0x203c08b8283046e 0x9245148179011e 0x6740b485d712de 0x6c0cf87e71036)))) (q (q (q (w 0x1894475889f0786 0x4b2047c6270c2a 0x23e00d808f00e2 0x5431d83331865) (w 0x318c1d3808f01e2 0x1bac0bc85b30fd2 0x189444f82830536 0x183460281d702b6)) (q (w 0x1b340bb816902e6 0x2f140cf87e71036 0x23e000801b04ee 0x176c62285750315) (w 0x1bac141808f0c06 0x121c0ad8625113e 0x184c30686bf180a 0x5dc0b981d702d2))) (q (q (w 0x1f9c40d86cd02f2 0x6c13b8bc5033e 0x1c40d9408f8002 0x2f1c1c482ed022e) (w 0x26e000846b002a 0x1b1447180c70029 0x1dbc597810d053e 0x5e404d8c2d0b3e)) (q (w 0x203c5df8751104a 0x85c1558493146a 0x23dc0c58c3b0ad6 0x1fa400087b903a2) (w 0xccc10d409b905e 0x102096c5a50082 0x4fe22785a50a42 0x154c4128179025d))))) (q (q (q (q (w 0x4b41f48015018e 0x43dc82670082 0x2482097c5a50fd2 0x1d444418041116e) (w 0x180463185a5025e 0x7443e7809b123e 0x20bc54b882f0fd2 0x290426781d8825f)) (q (w 0x5be00082a9010a 0x23e12e825f011d 0x3c42bf8647166d 0x43dc82170d9a) (w 0x5bc3e787e71036 0x14f438a87930336 0x180c41a85a50fd2 0x23c1224195825e))) (q (q (w 0x185445f81950492 0x30400c86270c52 0x43dc81d100e2 0x180c41a816f0f9e) (w 0x66c097853d0e2a 0x14f438a8a350ea2 0x11843364019825e 0x5e42a987cc811f)) (q (w 0x2c443498661048e 0x1d0c0328267018e 0xd9c1be840b0e46 0x1694020847d0b52) (w 0x4fc3e4812d002a 0x23c3a1412d8f8a 0x104096845d1382 0x16940e8891f007e)))) (q (q (q (w 0x67c3e28001178a 0xe24084403f8032 0x2a403280f1002a 0xc5c186872311da) (w 0x22dc23a87c9166e 0x169421e844f08b2 0x1a12047c3670f8a 0x27e43e48b1111a6)) (q (w 0x1d0c51680c701e2 0x1b0c0328351002a 0xdfc1f484010826 0x261c23d872316be) (w 0x1e4c1b3808f0a32 0x2f143e2803f11ee 0x169400c819f0002 0x23e201834a807f))) (q (q (w 0xaa404282bf041a 0x18043fa403f807e 0x58c00b40a98ff2 0x4b631e865c8213) (w 0x185c03a827b0255 0x1ce430187328257 0x1f0430187ba825f 0x282464a413f8002)) (q (w 0x4d4625812f054a 0x5bc301835882df 0xa946258a09025e 0x5be01f8a97026a) (w 0x5ec17980210d91 0x1c44391805f0066 0x97c1318219157e 0x4b4123824904ba)))))) (q (q (q (q (w 0x67c3e187cb018e 0xd9c489402182f2 0x1b6c391848100ca 0x9cc2098abf03de) (w 0x15ac010874311f6 0x67c3e687a70316 0x11fc44c812a8043 0x5423584010436)) (q (w 0x124c5df86ad0042 0x180c3e8818b0ad6 0x2f143e28c630f4e 0x744000803f02de) (w 0x1fb200cc019033e 0x208a010c7f90c06 0x1efa019c81d0c06 0xfe00087bb0c0a))) (q (q (w 0x17e16282c717a1 0x4b63e086010f7d 0x9fc0b7c6030eb1 0xf20bdc01702ba) (w 0x91400a81958182 0x76c32686151452 0x974102812f00c2 0x4fc0f7820b057a)) (q (w 0x81c09a80191412 0x42ee822a80c3 0x309403982e883b3 0x76411480ab0142) (w 0x1ce03082070002 0x214000808f12f1 0x10042a680a4811f 0x21404785dd1412)))) (q (q (q (w 0x1842d2800100e6 0x57c0974061857e 0x2cdc209826880e7 0x180c413408f984e) (w 0xac400b40a5905a 0x1f4639407380e6 0x1cc003800b11f6 0x415281cb0452)) (q (w 0x8aa039c13503a2 0x1cc03041d9854a 0x1840e280610566 0x62c2b581d880e7) (w 0x76603980610002 0x160c4dc86e113f5 0x86633989030bfa 0xdd431a89c101f5))) (q (q (w 0x2f5c60585650db2 0x2bc05082190a62 0x8a41158007014e 0x415281cd0562) (w 0x764054807300c2 0x29e000812c80e7 0xacc03081c500e5 0x8c453a406180c2)) (w 0x19a445f861510da 0x5e410b82810cd6 0xe7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,539769060099315557196938428422),(10,1753174),(11,1135039057962737692),(12,128651517878315),(13,1425454),(16,138554572824705),(17,4722875446258225520654),(18,109962371203209),(20,8781686107067412504746),(21,133605495619799),(25,138554572284005),(29,1117024659453255708),(30,14429650968),(31,136355549028406),(32,1139543211775819970),(35,15503966254),(38,71939572589096243238666374),(39,70730646931632088215584782),(40,1071985919098314891),(41,8966176092743833968815),(47,22414909487),(48,128654873993263),(51,11142909907836311789579),(53,21270183513565901759080624585122897954),(55,139104932790449),(57,34760417613448189867057194),(58,1035949424827359432),(59,9866182799),(60,11678122127),(61,117659959230615),(66,16980295867),(71,75263823580249178609164428),(72,1085497268340654256),(73,1058472919313989746),(74,129207784399023),(77,9187532452599926579247),(78,7969948304129068834952),(79,14315123794700279283746),(82,1135039062928793702),(83,138555109154870),(84,138555109695617),(91,1121517817746890888),(92,133605495578802),(93,1414234198319259698),(95,8634040080387332194393),(98,2072814),(100,9335169527060226392217),(102,129205704024239),(103,16712106137),(106,4612231017211802509372),(107,7969961800084342595720),(108,139104933011691),(109,1117024658647949393),(110,74962366992199752666005679),(111,8670663347060826267723),(113,8781713157805590659276),(114,9150287690829002579996),(115,8855256894083166822423),(120,1982578),(123,122059280818321),(124,66800678679089828448092308),(126,119860794843279),(127,130857656139978),(132,9298239962830747148305),(133,70370489188366),(140,130854904357039),(141,104580938887782971285930043),(142,188030850195478),(143,15772344495),(145,74962256325246107747139750),(148,1053964373293752467),(149,5111783787105720131769325525205078),(151,1135039057157431312),(152,119859250954395),(153,107214867234971),(154,138555110064257),(159,138554572283958),(165,4722884453457749278807),(166,563013732679901276),(167,8781695141208057888968),(172,8892402621749917139120),(183,1134990677639045144),(186,108203325476538537428312105),(189,1135039057962926209),(190,1288079525166628878),(191,10847144907794660253702),(192,1932103070188789786),(194,8523269556600267137170),(197,16712081522),(201,16712081627),(202,118207700983831),(203,606664070164352060642712576170),(208,9335156005265221370013),(209,75264561580639609889218736),(210,119856969154650),(212,130857655943345),(213,8781708651454231085231),(216,8006589559908680499225),(217,3210102802479558344718),(219,1062978716488294539),(220,16376553667),(231,16040943662),(234,8486466127797655748697),(242,792729753094307879),(246,14966636559),(248,103366643802266),(249,1139530013206388764),(251,9003105598140916875410),(253,4464621029226359218201),(257,14020088512500851777563),(262,16980074648),(264,16107184240),(265,2332724710261558186171517047685144),(269,132505916858562),(270,11879547032),(271,1085494518621946013),(272,7261716727097430492021553269448794),(273,8966135553199758074039),(275,1094477525197996179),(279,1135033558256771143),(281,846825948315481241548315213846),(286,12765664862997775466522),(287,76473745632145575272480953),(288,1089998668676251814),(289,11585037196439035723823),(294,8043483056852460986384),(295,11693407051768969978620065752717767249644155453446),(297,136349978918937),(298,104581381609640745281486940),(299,1040455772025577647),(300,13087473693),(301,73450914551757489952907402),(304,199027308847139),(306,827011350129533536353362075728),(308,8191291214216758960268),(309,30225248662413102121500696),(310,1532058),(311,576519582283071558),(312,1085489569007378585),(316,4612203994514123972650),(317,1094496219916017858),(319,131951865561200),(328,104578946288091112093212730),(330,8892402629447102709964),(334,999913480177336473),(341,136905372688578),(342,69521130482893446224986128),(343,100953940049995807582715918),(347,1135035763588563019),(353,4722929491653046231125),(362,14020088512500852293692),(365,1035949974918717653),(372,139104864968720),(373,139100771729585),(376,8929224050653896777929),(378,12027736550504451858438),(380,999917328266371207),(381,12617998490),(382,117661167575174),(383,1121518367436062918),(387,12550643866),(388,1504264404861640721),(391,8966176092743431454914),(394,1135044011537080521),(397,199566729756686),(398,9335142501614037254297),(406,4722929496052166516823),(407,75264561576127762582347920),(409,1139532216323989698),(410,990906280922595481),(411,119860459298954),(412,128656887865482),(416,544997684231667760),(417,12550865053),(419,2072733),(426,8929291606847599067341),(427,999919526819864721),(429,1121529914053157077),(437,1071985918560911375),(440,130857655730191),(441,1139542662556917904),(444,1117024658647949328),(454,2332724718724998253256490438705158),(455,8892402622299068973232),(461,981902380739747986),(462,599233709365912283561411625098),(463,1089990970819895442),(465,132505849577625),(466,563012083009683536),(469,14905419605058984935458),(472,133605831123122),(473,4612231017210392829981),(474,1121523864255873208),(476,57),(479,576490992228941846),(480,183628039012422),(486,12618608874393092939858),(491,203417369329699),(492,139104865894635),(493,102265051111451),(497,104584702257691367991099411),(498,8707921672962785870032),(506,102265051611194),(509,7017961338679986593151367208189958),(510,1094492921246458006),(514,114361894051976),(515,977399330331181209),(518,1121523864255873177),(520,1139543212648063082),(522,1507485),(523,133605830647955),(524,13355960682153648021546),(525,576511335945879578),(528,986402680623800465),(531,1099011914909606109),(533,121510397894811),(535,9187573052623585460403),(547,138548129792015),(548,1121529913046376658),(553,576519582752784426),(555,122060489228445),(562,11437499272096353927190),(572,118211526967441),(579,194620672491619),(581,194621209395299),(583,139103053611036),(584,16242229475),(585,16242262243),(586,1666464917665529957),(588,122060287795286),(592,119860459298963),(593,1135043460169998426),(598,13356005721448725102683),(603,12618090917005437362198),(604,122060287959235),(606,9187478457788816138385),(612,4612167953619255377949),(614,15503909039),(618,93702893101278102187851790),(622,107212048482320),(623,9150666055327894225062),(627,119311441690744),(628,8781695141208057626798),(629,8781713157805590659281),(631,563012083009732650),(634,8965694149300729634845),(636,986407078670311569),(637,1071987019214504138),(639,26297162157928486757777430),(640,1035927976699158551),(644,37783101309053013345042446),(645,72846377854976078946623658),(648,153825742750172195952898288657786420150278),(652,1121518367771476113),(653,129665780637790831972638742),(658,1071985919098724554),(661,576520133112717354),(662,1139547609822150801),(672,623997044361407791259945992392),(675,563013732679901244),(677,8966171583096624267409),(678,133055068422323),(681,16175128798),(682,139101241286801),(684,856725237389530740534217719834),(685,36574249208860685067837495),(687,1135043455203942416),(691,1094503917570711699),(694,1941680),(697,1139532215182901306),(699,136351657099416),(700,133603750527158),(701,67964488917103644906019612287985582114),(702,576508584750432270),(704,36225418405667787336550704030190862365),(708,16175186128),(713,1099011914909302966),(715,9187582064220417097922),(716,846816880043501910492797386774),(718,13724936101522781667380),(719,9187564038278176325789),(720,1139547611231699154),(722,2072799),(723,120409543893149),(724,1085489570752659650),(727,11437828065655746125846),(730,16980336848),(731,139103120785565),(732,136905372786896),(738,1117024664419311718),(742,108207716328554185647472710),(744,104581381609640741120475162),(750,1139547611231387825),(751,9003105606939157643476),(753,599232802671543069543014932674),(757,1121518366026342545),(758,119859250954267),(759,594277110037081025294103306327),(761,1121528813870055577),(764,886440030015632504590749614167),(765,3539072),(771,14351864145614343323654),(772,1103450635766685788),(773,14499438098204019736582),(774,1747451634491129890),(775,14942159955973048975366),(776,15089733908562725388294),(778,3449143),(779,14497112150),(780,3514655),(781,3547451),(783,76171477202652687275352091),(784,103371201177185291808202822),(785,13208332681419566800943),(789,16175186152),(790,576529479565672540),(791,3350817),(792,1805998429646946338),(793,3187043),(794,10470228112),(795,1080983769819512859),(799,12550865050),(801,157231907782667),(803,16980533461),(804,999917327796641937),(807,4722830383870988599310),(809,4722884429266077171738),(810,1286190),(811,136905372786877),(813,16624574905800796888285198),(816,3547447),(817,9298276032309361516649),(818,199027308986435),(819,708173641601122764616184823830),(823,69823509818040105039192202),(825,15705358563),(826,1558296054712647739),(827,109420847483397314911485994),(828,14942313105852063088706),(829,124804368777350),(830,4722848424660730306640),(831,15052993570294320398402),(833,999920078253801555),(834,12618090910408166268950),(835,12618090910408166268998),(836,1558314196654506013),(838,37783212016547850265255962),(839,1035908187906162790),(840,3514703),(842,222108463186019),(843,1532082),(845,1504264402646474766),(846,284754017687192385712879280150),(847,1507374),(849,16175161566),(851,100065222246415),(852,133605831188693),(853,100066027552793),(855,3514715),(857,1450030),(858,1080944184179867760),(859,12349464721),(860,13087506576),(861,1053922586415644778),(864,1058448728581857422),(865,119311240405195),(867,465521976776258930930501771351),(869,8892402627796626956433),(871,8781695141208057888977),(872,8965959893568273334406),(873,34155954825249610090799121),(874,76473598085214583360544962),(877,9298280542512569057464),(879,118211460300994),(880,136355885326525),(881,1094503917571096746),(882,9187568540228267884738),(885,3416435),(886,3449203),(887,114861530230040104836759632),(888,128653330612330),(890,1425423),(891,3394610781114079592462),(893,1094503917638443206),(894,136903963369680),(895,136349912072312),(896,122408203798455938494070850),(897,4722884447410435317786),(900,4722776358269995270214),(901,128457150042636529508679750),(903,122060287942813),(905,544997684231733304),(907,15973343374),(911,15973072942),(916,15973072911),(919,100066028355638),(938,15973343247),(942,1558304301117038618),(960,8892267496166158172305),(969,1139547609822265538),(972,139103053734082),(973,136355616866512),(974,15089733922307694616582),(976,121509458231453),(977,120409073991837),(979,1135043458022514746),(980,133605831155925),(995,7261716729515429759248802490753114),(1022,846825949201222249091968204888),(1024,4169428079252425007121),(1025,7969700589106730524808),(1057,1094495120471548102),(1060,121510599205058),(1067,1035930175722446875),(1068,1035947773545725979),(1069,3383424),(1070,576527280542253112),(1071,122060287844497),(1072,3481959),(1074,247615514018863101733507317766),(1075,120409074057373),(1076,76473745663672971553325268),(1077,3547423),(1080,3506304),(1081,2351232),(1085,11142315338119512449038),(1086,8965991420966902775942),(1088,999917328803635350),(1089,132506050961561),(1090,16980541611),(1091,73450914551754191149826242),(1092,120960977485978),(1094,103914385932346),(1095,136899466526856),(1096,963850593868234838),(1097,3481935),(1098,70374113460238),(1099,93693927983656080322551830),(1100,132506051084489),(1101,2951812344557387202574),(1103,3416379),(1105,981864992377716826),(1107,1134987379708313724),(1108,837749804301860922),(1110,184),(1114,3440768),(1115,139103053611202),(1116,8966176093294126874824),(1120,1914056233065955342),(1121,122060556427459),(1124,3449175),(1126,819735405792378934),(1127,576487143736918030),(1128,3547439),(1130,2072751),(1132,3416445),(1133,14315123807345938333762),(1134,122060220686486),(1136,18136064262251954405949466),(1137,18136064257745605194104854),(1139,1094504467595583658),(1141,3416411),(1143,1540153),(1145,183623811121199),(1147,2072817),(1148,1135039057694302232),(1149,16711549081),(1154,576509136654090262),(1155,1080983767806246939),(1157,130857655943357),(1161,31133049948863736691679246),(1162,2028466291749516060052333485178886),(1164,11142315338119445266446),(1165,13651153631026661179442),(1169,1693423836756484184),(1173,91276150149420264703877134),(1175,3481963),(1177,130854568714382),(1178,11585073225236054728730),(1179,3416427),(1180,981902378725490711),(1183,122060489121946),(1186,14020088508102268911676),(1188,3449191),(1189,1286289),(1193,119311441690818),(1194,136903761952962),(1195,995411529817456834),(1196,9298280542513307254996),(1197,121510733349058),(1198,113643749955257344492765209),(1199,173178450690062),(1200,9187577558973267247304),(1203,237),(1206,16040878255),(1207,247607957310063223078670909446),(1210,122060287942867),(1213,132505379938498),(1215,14899937485),(1216,1117014767741542552),(1218,12550750362),(1219,14899970249),(1222,128108004573385),(1223,576491542320398358),(1224,76171514204273961841959128),(1225,8966135555399117086874),(1226,139104597270716),(1227,576509136654090295),(1228,8634076146023963771018),(1231,122060556312721),(1232,563016481593032760),(1235,576519582350270546),(1237,1099011915513651410),(1238,1121518367436062870),(1244,9298276039463033012434),(1246,3473536),(1248,119310703411353),(1249,1085498363892015185),(1254,136349106503705),(1256,9335124487216131956941),(1259,70373710807054),(1260,1040453571927949366),(1261,1932092624492707862),(1265,576527279736946744),(1266,3408000),(1267,576493741612023834),(1270,576517383058546710),(1274,3514711),(1275,157231907782663),(1276,73148203431966121018425546),(1280,130857454854339),(1282,563012083009781840),(1283,4722911466257004249113),(1284,16711647385),(1292,1974429),(1294,15772475614),(1300,1396163716999209010),(1303,1117025214578606255),(1304,8966135548799832473746),(1306,2039961),(1307,8929066404873044705419),(1309,2028456387322249135360833805762570),(1310,71939609680754869359984774),(1311,73450951463264434129682626),(1312,1089974476467519658),(1313,1090000867967975594),(1315,8855274904080005603375),(1316,4722911482202137485337),(1317,1558296054712582203),(1319,1441949),(1321,1090000315057922230),(1323,8117522258917835604108),(1324,1121531013027561648),(1325,76171514204260216671445193),(1327,14899912912),(1328,11811659833),(1331,12550815898),(1333,1540267),(1334,171),(1338,11437499272096421175334),(1339,2028466291749552949036331521163270),(1340,119857237680263),(1341,1558314197728321565),(1342,70374113493006),(1344,122059549286545),(1345,576524531696156754),(1346,8191345281055680241869),(1347,247615514129584100224161562642),(1350,16617195862012337758505627821839409158),(1352,499769),(1353,247615514018863101733507391494),(1354,1532080),(1355,1974459),(1356,576517382991380494),(1358,12550643851),(1359,6369444173129812637842476311650351),(1362,16175161539),(1364,9335169527061367455961),(1366,113652604392412726822567977),(1368,11585118260682304167978),(1371,76171477315286115515269330),(1372,1085498367919333552),(1374,1094504467595583690),(1378,16175128777),(1379,1071985919098724522),(1381,1071983717994905774),(1382,9298276039463033086162),(1383,183632065593358),(1384,1094505567107211466),(1385,133606435250378),(1386,1071983720075436198),(1387,139100771664026),(1388,2028448957264014187361744988528646),(1389,1504258906229702670),(1390,13577380161131920097297),(1391,166029410197518),(1392,4722830383871055749134),(1393,1090000317138518221),(1394,999920077247103129),(1395,1540279456911474743),(1396,132506923581610),(1397,183623811153967),(1399,6715407572583371096198),(1403,1135043461848514738),(1404,1085464278964977830),(1405,8781690634858845749382),(1408,995415378779332754),(1410,15772401839),(1413,13208337187767973240879),(1416,1504261105521393678),(1417,999911829835849876),(1419,8670987648018593210506),(1428,247615514129579596624601300998),(1430,1135028616763613340),(1433,122609775304850),(1435,116562259886225),(1440,576519582283071502),(1444,8191345281055680061597),(1447,8043744303020015943879),(1448,995412625906122888),(1449,6863017556168821358738),(1452,9150548930945954291766),(1453,136355549880529),(1454,111829881506892948957519927),(1455,131955691233424),(1457,119860794843274),(1458,15503966383),(1460,157233317101590),(1461,120409543647386),(1463,65889777961274712714018856),(1465,1094504467595583665),(1468,9150639029324163661929),(1471,15503941807),(1478,12550865071),(1482,9150404784419448447030),(1483,9150675031733708955702),(1487,1932092074401251350),(1488,103367622207080622914215958),(1489,136903225057464),(1491,1071985919098495146),(1492,563016481593065532),(1493,183632468164622),(1494,4192710258614144095408718211193115768867061794),(1495,11437499272096421175318),(1498,3039519),(1499,1053928081825685531),(1503,9187564043226314096814),(1504,1071953480081825831),(1505,117657945169943),(1507,117659959230487),(1508,100953939833753197487767566),(1512,183623408468015),(1514,1396163716999208998),(1516,222109201014823),(1517,1288079525166833686),(1524,12617900177),(1525,138555110088899),(1528,563012083009323025),(1530,1080995317913796655),(1536,990910679505977489),(1538,14351864159359312551942),(1539,104584701487576381735501911),(1541,1085498367919128721),(1543,999917877552455825),(1544,999905780441489553),(1545,8966135553199758000274),(1546,1396207697397170198),(1549,133053524959414),(1550,16175055023),(1552,1433757),(1558,1121528813266370754),(1560,999920076575678609),(1562,4722884429816101527578),(1564,13872496542763753201720),(1572,70374113493039),(1573,1532049),(1575,1080990361923018823),(1576,138548935098393),(1584,1135026965348057115),(1593,6493938540813246103686),(1595,1914086472320417806),(1601,9150548933144977547322),(1602,1085489570752512153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576589 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc057caf701e1 0x23ec05387a7025b 0x19cc14d80610032 0x4b405341d9893a) (w 0x127433980610032 0x1d7c26487b2825b 0x1ebc3e082b10556 0x4b40c5809b00e6)) (q (w 0xa6c29e80190002 0xac40b1876080e7 0x76403987230e86 0x18044154073854a) (w 0xac43b6409b905a 0x2094155880d0992 0x2efc41687cd0fca 0x40c5856b0926))) (q (q (w 0x74403982a50032 0x128c1d1857680e7 0x415887750992 0xa943d380a90032) (w 0x4b603986011066 0xc9c142806512bd 0x1e6c251861f06ce 0x2a400085770746)) (q (w 0x4b441a82b10f4e 0x6415280730abe 0x23ec27040738536 0x302c2b4831f0a62) (w 0xdf40e68781080a 0x1ce10382bf00e6 0x13c2096c58b01e1 0x23dc03941d18636)))) (q (q (q (w 0x76614e863480e7 0x8662d2844f1185 0x1cec07880c10b5d 0x1d843af8a090bba) (w 0xba201dc0010076 0x57c15e821d04e6 0x193430a80730076 0xbac00c81ef03b6)) (q (w 0xee1a38061057e 0x87641a8603105d 0x91c122817312dd 0x210c197422b85de) (w 0x4d4200847f08f6 0x54063822a8463 0x1f5c15b82e50462 0x844301869b0eb2))) (q (q (w 0x4bc019813f058e 0x150c108422b80e6 0x8aa118c36109e2 0x87400c82310656) (w 0xa4c15e825d00e6 0x185434881bd040a 0x192c3268651126e 0x18400c81ef03b6)) (q (w 0xec09a8a090bfa 0x42201dc2bf00e6 0x1cc3a9812f054e 0x18cc02286768457) (w 0xa04306896f042e 0x8ac3e88ab1050a 0xa6c00c87eb1076 0x59c10e80330076))))) (q (q (q (q (w 0x4fc0bc817702e6 0x8ae49b889f00e6 0x422118c96f0501 0x226c1958231111a) (w 0x7d41b787f70eb2 0x6444f822b0c06 0x874019803b0536 0x4bc09f817702e6)) (q (w 0x7d4108403380e6 0x4bc019864b03b6 0xea019c0730032 0x180c4084109838a) (w 0x87419382b70457 0x186c54f87d0846f 0x74434985450cc2 0x3c411b83611136))) (q (q (w 0x112c1dd83af0b0e 0x1464134808f06ce 0x424160825d0396 0x18400c8033054a) (w 0x4d401d829b0bfa 0x1cc10e8021027e 0x120c2b8812c8067 0x8dc27941098702)) (q (w 0x18432d83cf0212 0x192c49b821d027e 0x100400a83e91192 0x256c00c81df0c9a) (w 0x11fc207802108fa 0x1cc09a85fd0066 0x39c063816e80c3 0x184073c13f0002)))) (q (q (q (w 0x17f423f8401002a 0x8da030c073026a 0xf3c1c083610866 0xfa420488490d86) (w 0xd9c01081350bfa 0x25fc2cb86da82df 0x7462fe85d308f6 0x744200816f0029)) (q (w 0x4d4123825d1746 0x255a0b7c021027e 0x26b4440847b12fe 0x2f407380150802) (w 0x2324348806102de 0x77c32686510c2a 0x4d42fe80190066 0x74200cc0730042))) (q (q (w 0x9cc20985d5131a 0x1cc09a80210032 0x1c401d82b30bfa 0xce2e482bc8033) (w 0x255400a85810ae5 0x1184200840f03e6 0x1bc21e845d089e 0x412e81c9047e)) (q (w 0x64062403b8b4a 0x5420084988033 0x1be50087e480c3 0x1d7a062c5a50a59) (w 0xac40bd416f82be 0x5ee09a88fb057e 0x8420e8c0730032 0x28d43ac41df80e6)))))) (q (q (q (q (q (w 0x180c102812f02c2 0x6409a81d103be 0x180c3eb401980e6 0x12345d340738fa2) (w 0xbb41c484fe83a3 0x5e43ef8061018e 0x3c43f28219042e 0x162c2fe85350042)) (q (w 0x1f1411480ff154a 0x3c16882d30032 0x18600087af059e 0x842d282ff0109) (w 0xb341688061152e 0x8ac40b40218e8e 0xafc0e48a4280c3 0xa1c14d83210336))) (q (q (w 0x85c2b58935047a 0x1964357889f022e 0x22b412e82450cbe 0x39c09f8019042e) (w 0x244c1b7821083bf 0x7bc0e48b73014a 0xac409782bf00ca 0x7ce09f80191296)) (q (w 0x5c108c163025d 0x188c08483d2843b 0x197c105886113ea 0xbb412388e30cba) (w 0x73447380a502f2 0x81415f829b037e 0x97408b81f3043a 0x77c07880e7027e)))) (q (q (q (w 0x186456801900c2 0xb6c03a827b14b5 0x100450e847b08fe 0x460d41df88d6) (w 0x5e446041f3854a 0x239c12280a50cba 0x4bc0e4820b00ca 0x7bc102825d0526)) (q (w 0xa9415f82bd14d6 0x39c030807303e6 0x6409f81df002a 0xec15f40618042) (w 0x3c415988ad041a 0xee030801901b2 0x11ec5af86c30dc9 0x36422785b5018a))) (q (q (w 0x31dc350406188d2 0xbb409783d100ca 0x11f428c83e906ce 0x217c108407388f6) (w 0x11444ad8017081e 0x77c00a80e700e6 0x11a450e8061014a 0x5e01080190076)) (q (w 0x2644248851f07c9 0x23dc351846f08e2 0xee0c5856b0326 0x64103851f0345) (w 0x30b2030c18b0ad6 0x5c01dc0610076 0x6200bc0210032 0x1c6201dc0210076))))) (q (q (q (q (w 0x3143a783670da6 0x23e42d28a1d0f26 0xf400a803b0ea6 0x401080170e82) (w 0x123414a40178032 0x270a010c5fd0032 0x77456d8b0b03de 0x1a84468889310c2)) (q (w 0x135201dc1790d4a 0x22b2030c8d10cc2 0x276a039c00104ea 0x10443f640a58702) (w 0x13943fa80a90c0a 0x36651f80f0818b 0xe3a073c2091815 0x1ca097c20906fa))) (q (q (w 0x1e6400a4017802e 0x7bc0e489130bee 0xfc2e282b3057e 0x155406d837900ca) (w 0x640628017026a 0x6409a85a5143a 0x36e2d28a1c807f 0x11cc3cd413f8032)) (q (w 0x2ed40ad418b807e 0x64e069811716ba 0x3c40c98a970f4d 0xdd427580210906) (w 0x194642818b0902 0x157c053821b002a 0xe8c251852f01ce 0x64062803f002e)))) (q (q (q (w 0x2d7400a4021827e 0x120c25786ed07ba 0x6fc49a85050cd2 0x3c419082bf0536) (w 0xebc30f80650dee 0x11c44bd87a1147e 0x158c55c815906ce 0x8421e82070122)) (q (w 0x29c06283a30946 0x6429780e70abe 0x5c01f8a970f4e 0xfc00c851f027e) (w 0x220c270862a8043 0xfc01080190a5e 0x2b342404091802e 0xfa41b3848301e2))) (q (q (w 0x2b6c31183810712 0x1a4c36481b307a2 0x1c403081170076 0xbb406981790f4e) (w 0x29c04d8a970946 0x11ac2d28469002a 0xfc29780210122 0x5e00b8a350032)) (q (w 0x130a00cc1951785 0x235400d4021982a 0x5743a0403b802e 0x4d4100856c807f) (w 0x18600b801b0076 0x85c048c3b101e1 0x5c403b88e10452 0x45c57c850b12f6))))))) (q (q (q (q (q (q (w 0x28bc38b879b1816 0x18425181bf0c56 0xe8c12e87a70536 0x1cc1608a95057e) (w 0x80405380a90002 0x6c01d81350a66 0x195c0144061802e 0x41008533057e)) (q (w 0x5ec03080170036 0x5c00d81f90076 0xee4f6801794da 0x5c4198b411029) (w 0x26e43d4870e80c3 0x26e11380f080e7 0x100c27c802b1861 0x182421340a788d6))) (q (q (w 0x9941b38481087a 0x12b429584830336 0x26f449788930a1e 0x17b40ad40a9802e) (w 0x2cdc16980fe818b 0x17f456889610b46 0x1a9a073c37b06fa 0x3fc157413597aa)) (q (w 0x11a42fe805d01fa 0x199a09fc36708d6 0x312c2c984b110e6 0x28d42fe8bc71296) (w 0xdf41bd89610b9e 0x5c239846908d6 0x1ba0acc5a30002 0x6e43f485c90cfa)))) (q (q (q (w 0x56459b86170fbe 0x11cc1b384690bfa 0x744639406f802e 0x1402a85a312c2) (w 0x2d8c07e804905c6 0xddc03780e7059e 0x11a42fe837d06f6 0x6a024ca3508e6)) (q (w 0x7e4348832115d6 0x17f415f88710352 0x6a037c01706ce 0xc845b181b71892) (w 0x1bc0e2890b039a 0x5c1b384690bfa 0x6bc152819680df 0x295c31a40e788d2))) (q (q (w 0x2a5c15f8b5f038e 0x12451a8471054a 0x459981f681fb 0xafc0e38a5682b3) (w 0x11c40bdc6350562 0x19cc2c9418b946a 0x62c5af85a306b6 0x3f403780490002)) (q (w 0x81c5af817a8093 0xac431a40fd88e2 0x3f651a80fd057e 0x17f404380250ccd) (w 0x11ac0008bc708d2 0x9402e80c4804b 0xafc0e588710c32 0x2f1c0f982051296))))) (q (q (q (q (w 0x11a451a846b0002 0x3f42d28049062a 0x5c4384025802e 0x20bc2f7883a8093) (w 0x944564087802e 0x18c08b857c804b 0x1f7c39387c50f5e 0x4234801512f6)) (q (w 0x17e2062c01708d6 0x13040ad882710ae 0x1c5c00d818900e2 0xf4c17282ed16b6) (w 0x120c06280150bfa 0x56403b80070bbe 0x22d44a488c90b62 0x423488710c32))) (q (q (w 0x5c2d2802508d6 0xc24246850080ef 0x1eec39086a71792 0x5f207ec0d31272) (w 0x263c3d987ab0d4e 0x1dc1c085870416 0x21c430c869101fa 0x314000801506ce)) (q (w 0x169401285b10bbe 0x5c12e846b08d2 0x5f43d54077915a 0x3f612381350f66) (w 0xf4c1b1838906d5 0x3f40b884c105ca 0x185423580150bfa 0x1a4430c88b51192)))) (q (q (q (w 0x4d600b846910e2 0x1f041c48b971505 0x2d6c09a80d31272 0x124c24888ad04ba) (w 0x31400a83670906 0x4234807701e2 0x5c2d2802508d6 0x24e43538bc8826b)) (q (w 0x7b4027415981a6 0x97407e817109be 0x56430c88b50c2a 0x3144b3813509d6) (w 0x9443886910bfa 0x11ac1b380150002 0x2de207ec01708d2 0x1b3c3e38663065a))) (q (q (w 0xb040f78551098a 0x4d4275808701fa 0x216c45a86dd1292 0x11a400a83670bfa) (w 0x3144b3802508d6 0x5c03b80f10b4a 0x1dec3da886480ef 0x45c0ad83e301a6)) (q (w 0x11a450c8768818b 0x34c549810a81fb 0x3143d587cb0efa 0xb9c177815f01fa) (w 0x54031836306c2 0x186445a88c908d6 0x5c43886af0d22 0x1dc5af83a106ce)))))) (q (q (q (q (q (w 0x17438f40778002 0x34c0858bdb018b 0x1cac3918721022e 0x4438861900ee) (w 0x11ac23485fd002a 0x2a40784077802e 0x54239832d0153 0x1b0207ec01708d6)) (q (w 0x1ccc07e873103f2 0x174038801b152e 0x1cac2d2873900ee 0xfac1e7413588d2) (w 0x10740bdc11110ca 0xd8408582e705de 0x2324348813506c6 0x1cdc1b388b510e2))) (q (q (w 0x1cac38e872d004a 0x5439080d308d2 0x2a6209ac01708d6 0x59c32d417d802e) (w 0x22520c5c16902d6 0x242c5294193802e 0x21920cac0770bfa 0x2064415878507d6)) (q (w 0x4441e7819515a6 0x232430c815b083a 0x5f419088b510e2 0x18c0c982ef05ce) (w 0x541b38025026a 0x18c53e801708d6 0x64e00b8367026a 0x93c0cacad301e1)))) (q (q (q (w 0xd8417383cb0642 0x1f04438869106c6 0x14043bd87b50f5a 0x64c06580d301a2) (w 0x5409a806302fa 0x5c2d2836708d6 0x206c48a817a82fb 0xbbc194832302b6)) (q (w 0x564588826105ce 0x1a44497836306c2 0x21c44de88c90c32 0x11a40be8061116a) (w 0x94235801506ce 0x18600b813500c6 0x57c08183070ed1 0x24e400b84690216))) (q (q (w 0x1dc234806300c2 0x1dc2030c13508d6 0x4030407781ca 0xc8427d84ea81cb) (w 0x11a42fe8361009e 0x13e00b836708d6 0x1b3c027813f0e51 0x9423585fd16b6)) (q (w 0x3941be88710d22 0x11ac00a404f802e 0xe242c78a82826b 0x1454316413f802e) (w 0x10920acc0170886 0xf8a0bdc1150652 0x2a1c1b0417d8222 0x65e03888f30327))))) (q (q (q (q (w 0x21920d1c25d0d6d 0xd7c4cb801307de 0x48c00b82e505fa 0x6c0d18bd502e2) (w 0x1a44357817d032e 0x206c30a88c90c32 0x22d443888330f0e 0xe841bd80fd0f72)) (q (w 0x3941be82d3166e 0x17f42358367004a 0x4d4027806f0ce6 0x592009c001002e) (w 0x151c0a6895d027a 0x19fc2cd862f0af6 0x1344276832516de 0x1be4382892f09a6))) (q (q (w 0x216c4de8a050a1e 0x202c3ee8783101e 0x120c03f8013102a 0x13c1698b370742) (w 0x11a41b3802501ca 0x4e00b813500de 0xd840be851315b1 0x24bc17382ef09da)) (q (w 0x232430c86910d5e 0x21c44de826f064e 0x1e2440e882f116a 0x4d400988110fd6) (w 0xb4c59b83a10906 0xd9c072837d009e 0x4e00b806f08d2 0x5f427680690a21)))) (q (q (q (w 0x24bc17382ef1622 0x232430c86910d5e 0x22d443889bd04de 0x205c41d8835056e) (w 0x2024411878f0fee 0xe84241806f0026 0xdf402782d3166e 0x1694235836701ca)) (q (w 0x2192009c01708d2 0xefa012c7851032 0x5c329821703ae 0x1be47380f0809f) (w 0x3c203fc58301e1 0x123407840e58b0e 0x48e43e80f081fb 0x8b209ec56b0925))) (q (q (w 0x15ac1cf414d8ad6 0x68e00b85be82cb 0x3c20d9c39101e1 0xe6407841b78726) (w 0x7161cb80f08373 0x17a20e3c0170bc9 0x168c07841c9802e 0x74611280f0839b)) (q (w 0x25620ebc56b0921 0x264c07841df8ad6 0x7ce4dc80f083db 0x281a0fbc017131d) (w 0x5c4cb4207802e 0x84632380f0841b 0x3c210ecab701e1 0x5c38442258df6)))))))) (q (q (q (q (q (q (q (w 0x8ae00b885a844f 0x17ea116c01710b9 0x5c45a4237802e 0x97e00b89e4847f) (w 0x269a130c0171379 0x1aa40784263802e 0x9a655e80f084cb 0xc52137c56b13f1)) (q (w 0x15ac17842778ad6 0xa1e2ef80f084fb 0x52a14ac56b15c5 0x15ac554414b802e) (w 0xa8e2b58a36853f 0x2b72154c88701e1 0x22e407842b3802e 0xb4e5f580f08577))) (q (q (w 0x275a16dca3101e1 0x15ac06442e9802e 0xbae60980f08193 0x248a178c6e301e1) (w 0x5c57042f3802e 0xc5600b89e685ff 0xf6218dc0171869 0x26ac078431f8ad6)) (q (w 0xc9600b89e28647 0x3c2194c56b06a9 0xac078432b882e 0xcf600b864e8057) (w 0x3c219fc0170835 0x5c27a43458af2 0x15ac2a0434b81e2 0xd4621780f0869b)))) (q (q (q (w 0x9021a9c0170e05 0x15ac1ce42418ad6 0xd662b58a4086ab 0x3c21adc86901e1) (w 0x14c078436b8b42 0xdd62a580f080a7 0xcb21bcc0170ca5 0x5c229432d802e)) (q (w 0xe4600b852a870f 0x42a1c9c0170cf9 0x5c482410b802e 0xab600b82ac872b) (w 0x3c21cbc42701e1 0x15ac36a43998da2 0xc762b5831c873b 0x3c2011c0170045))) (q (q (w 0x96c078439f8892 0xe9e2b585e284b7 0x1b1a1d8c0171491 0x159c07843bf802e) (w 0xc3e18780f08793 0x1ff21ecc56b0929 0xff407843e38ad6 0x93e00b824e87cb)) (q (w 0x3c21f7c56b0a99 0x5c16142238446 0x6c600b81b08587 0x233a05cc0b901e1) (w 0x9ec07843f7802e 0xcbe2b5832e84f7 0x3c200bc01700d5 0x29c078406b80e6))))) (q (q (q (q (w 0x29e06e80f080e7 0x120206ec0e701e1 0x1c12030c47b00c2 0x60402440e78456) (w 0x85c0fb40f1888a 0xfe64fa80488303 0xcca1fec10d06a5 0x2a445d443338f5e)) (q (w 0x1efc19987c11342 0xcce1f4843d0802 0x58e0b1899f0e41 0x11ac4a98403007a) (w 0xcce199875f0f5e 0xb84198845504dd 0x10162aa87208663 0x1dec3da8a8d0e81))) (q (q (w 0x156200ec015003a 0x110411e801d063a 0x2143d583fd021a 0x27d435786850d0e) (w 0xfa43d787b30092 0x7619980150ebe 0x43621983ad04dd 0xccc137c413178d)) (q (w 0xca44e08bc687fb 0x113c3d783fd053e 0xff619985a5003a 0xa7c19489c1007d) (w 0x74227875f0f5e 0xe3201fc3330b4a 0x12ec1e7824100ce 0x234417282ef05ce)))) (q (q (q (w 0x8dc1ca87b713ea 0x4f401d85c70092 0xca419885f10f72 0xff401f89550676) (w 0x1ed42d2801d089e 0x541f487af0ef6 0x58c3a0401d8666 0x1ebc4aa844d0826)) (q (w 0x27d434287b308d2 0xccc00a83e90092 0xfe199826f0ebe 0xe8c3dc80d50f75) (w 0xb5422287b3052a 0xa8413540678f5e 0x2f1c06189c100ce 0x1d7c3d7877b0f6a))) (q (q (w 0x1be40d181990e0a 0xccc00a8b950456 0x1f0401f87bf1342 0x1d0206ac3e9003a) (w 0xfc3df8b950362 0x19a0b1c01d0f82 0x270419d86790756 0xf3c182838502c6)) (q (w 0x68c0cc80d5072a 0xfc3df8b951342 0x12437c870513ea 0x5400e87c10456) (w 0x1dec3da875f0666 0x761f487af0f5a 0x236c1c68c050c85 0xf3c18282ef070a)))))) (q (q (q (q (q (w 0x1244fa8619072a 0x1c84353869a807f 0x11a41d18a810f76 0x27d434887af0c42) (w 0xf2c109891a80cf 0xd0c3d5803f00ce 0x1243d6877b0f6a 0x66411f86ed04ba)) (q (w 0x163c11586f90346 0x5407483e91342 0x270419d801d0806 0x584390403f8f5e) (w 0x1d04160820500cf 0xfa44d0825d007e 0x11a425e8066807f 0x1244fa86850f66))) (q (q (w 0x104c00a8bc70e82 0xfc3df8401081e 0xfe00e83e90f5e 0x1ecc1ce82b51329) (w 0x2f1c02489f50d0a 0x169423083e9002a 0x1ebc00e803f0f82 0x354324806681ab)) (q (w 0xfc3e085a50f5e 0x1eca06ac741003a 0x1a9c1b386911622 0x16dc02480c90f72) (w 0x354209831d0aaa 0x1ebc01f87c10b4a 0xfe4342401d803a 0x1d0423086aa807f)))) (q (q (q (w 0x1ebc0af84048193 0x1d7a064c0c901ab 0x1d7a064c0c908c2 0x356397894b01aa) (w 0x2a0415a81a10be9 0x3243d780d50b4a 0x270407a8b1281ab 0x1d0403082bd0b4a)) (q (w 0x3243d78161056a 0x1c840b780d50e42 0x312c3d540c981aa 0x108400e87b30696) (w 0x1d0439083770902 0x1f043d7815d02be 0x30c206ac75f0192 0x1d0439083350026))) (q (q (w 0x1ebc06a815d02be 0xecc3d540d58ebe 0xb0413987bf1896 0x1f043d78073040a) (w 0x1c2a039c43d0192 0xbb43df8537098e 0x65c3db89610036 0xe2c3dc86910646)) (q (w 0x3c4024826106a6 0x1eec3d98107067e 0x13e41d083af0776 0x21241bd8b3706fa) (w 0x1ebc3bd87b506ce 0x5421e80c90f82 0x1d040af872100e6 0xd4c1a540e982ba))))) (q (q (q (q (w 0x1f0462587ab002a 0x41c039843d0192 0x35407484210f66 0x5743a0815f0e42) (w 0x3e2039c75f0f5e 0x39206ac2e1077a 0x252c03940ab8156 0x2d40798c0081d3)) (q (w 0x42a05ac0370f42 0x16c57240f180e2 0x1cc3d782b102a2 0x564380869480b7) (w 0x2e544d08015027e 0x1edc3dc8225074e 0x1940fa83410a12 0x9743df8c210f22))) (q (q (w 0xc643d98101111e 0xdfc2288317061a 0x1f043d687b50f76 0x3a439080730192) (w 0xd3c3d7884906ce 0x3ce0398a1900b6 0x16c079845f0539 0x1bda02dc0730f5e)) (q (w 0x1eac02b81170642 0x1ecc610829700f2 0x50c0a0845114d6 0x16c030843d028a) (w 0x9c43dd836f0d4e 0x3a439087af00e6 0x2fc44ec87b680af 0x5416081ef0046)))) (q (q (q (w 0x1f0402b840301ea 0x1eec353805b0192 0x1cc074872104e2 0x5c41fb40238f5e) (w 0x1e4403c81f50062 0xc3418c80ef1842 0x11fc0a287a1057a 0x9c43dd86a700c2)) (q (w 0x233407487210f5e 0x1cc02d80b30046 0x8c07a84148047 0x6a2011c07300b6) (w 0xdbc3dc8691159e 0x7bc3dd8bf10092 0x1a9c15882bf1432 0x8c2fe80730e42))) (q (q (w 0x2cca018c0c90f82 0x8140184057815a 0x233402b80aa80b7 0x7420584130b62) (w 0x1e840a484810096 0x22c01b8035016a 0xc402d8059011a 0x3243d780230026)) (q (w 0x82c072401d80e6 0x1d0407480668047 0x1144015401d803a 0xde04a84e88063) (w 0x982025c5a516c9 0x19417f405990c2 0x14cc0d3802880b7 0xe601c8b508053))))))) (q (q (q (q (q (q (w 0x622032ca6b06b1 0x13c08540678002 0x1d842ad8774809f 0x1a743a540738ed2) (w 0xfa4039815d0e86 0xb5c1bd885f0f26 0x32400c85a50c6a 0x1ce04280150002)) (q (w 0x1cc2478259116d 0x1b7a039c44f087a 0xf40ae8765166e 0x18d422c845d00e6) (w 0x85c3e4407388c2 0x12fa03cc1f7007e 0x2f5418f8171027a 0x8dc12e82730cc2))) (q (q (w 0xc641d3809d002a 0xa741b98317061a 0x1cc47b88b71382 0x113c22e84590b4a) (w 0x23600080c90d72 0x185a04ac55500e5 0x41c21e847506a6 0x3dc247844f0fbe)) (q (w 0x156c2b9409d8b4a 0x100c3fa8015010a 0x1f7c04e847f0826 0x3dc00080c9012a) (w 0x1cc21e85a5089e 0x2f642ba4073811a 0x1634011408d890e 0x205413389a08047)))) (q (q (q (w 0x256063803f102e 0xa0204eca77083d 0x2ae10b8a751782 0x77a056c3e9007d) (w 0x64a059c2df09b6 0x251205ac69b06de 0x11445a440c981ce 0x7d402d40e788d2)) (q (w 0x97414d80aa80b7 0x3a61f4820c8157 0x3be09984511185 0xf3a079c46908ad) (w 0x2e7c02440f587f2 0x4062148b0081f3 0xaa099c5b101c9 0x3c400d413d82ca))) (q (q (w 0xb743d085a88287 0xd8a0a2c2d905c2 0x34c08e41498326 0x1a4402f41518fb2) (w 0x67c1c3405f8092 0x1f0c16582c70036 0x66c1e081e882c7 0x80402483870d22)) (q (w 0xb1c1628a9702c6 0x5be29881638596 0x11a43ec82270fb9 0xb2416382c508d6) (w 0x5bc35187e68327 0x17c3ca416f8326 0x1314365872480bf 0xd7c252806306ce))))) (q (q (q (q (w 0x1a84449886106ca 0xb1c16280d3023a 0x5bc3f187d90596 0x11ac60e411d8a5e) (w 0x164255411d823a 0x47402cc79502f2 0x5bc3f182cb058a 0x4740b187e6823b)) (q (w 0x5bc3f180590a66 0x54202cc2cb058a 0xd7c29f8665023e 0x2524449892f094a) (w 0xb1411f82611192 0x1f8c02f82cb058e 0x54202cc0590fd6 0x27d402f8059099a))) (q (q (w 0x43d640598092 0x14d451e405980b2 0x47606e822880bf 0xa1c170833701fd) (w 0x17fc23582eb023a 0x24c0c380fd0a6a 0x28f2049c005000e 0x24c29a80fd16ca)) (q (w 0x29a08fc46b023b 0x3f416d82eb06a2 0x29c005825a814f 0x28f408f811d00a6) (w 0x404980fd0a6a 0xed4291821c80a7 0xb8c56a806f0496 0x1be07e8535158e)))) (q (q (q (w 0x1bc01bc03705b5 0xcdc00582eb0736 0xbc4171831105ee 0xb3407e8535158e) (w 0x41a8406f80a6 0x3f40378091073e 0x29e27182ba8127 0x6cc19b800505f9)) (q (w 0x14c29a8ac705e2 0x47607e806f05be 0xda08fc0fd15d1 0xf8426f84e304a2) (w 0xc3c08f80a708d6 0x14c1668535158e 0x3f4037809105be 0xbc4250811d0126))) (q (q (w 0xde07e8535158e 0xaea037c3d5169d 0x1fc10e86fd0b8e 0x36c02980fd00de) (w 0xb42e48b5280df 0x3740968007005e 0xa1c5a782fd0576 0x14c07e86fd08ee)) (q (w 0x19bc057402d80de 0x36416e802d043a 0x3f429a84eb01c6 0x15406d8053059a) (w 0x38a016c03704d2 0x3f429a802d05c2 0x14e29a80fe805b 0xdc01684fd0329)))))) (q (q (q (q (q (w 0x6ec1118188805b 0x2c0c28066806f 0x6ea005c005001a 0x18fa02ac2230306) (w 0x15414384e90b92 0xa3c14481f1005a 0xbac1cd81f305b6 0x19e016800b00aa)) (q (w 0x119a037ca59029d 0x28c030c061028e 0x4b4050806080ff 0x12ec189808900fe) (w 0x1bc16e840f09b6 0x78c0e089330b62 0x1c195803703c2 0x17fc009805500ce))) (q (q (w 0x2e143802d0016 0x8dc33088ef17a9 0x17240a74037803a 0x17f459688ad0b62) (w 0x1561cb846908d6 0x236414d81c904a9 0x12412f80370d5e 0x2c04d8001087a)) (q (w 0x15c0038afb02e2 0x542fe82650736 0xb41cb858d08d6 0x308402a403788d2) (w 0x1c0e88afb0312 0x99401b812d08d6 0x2b5403740078bfa 0x17f414b800b037a)))) (q (q (q (w 0x2e152846908d6 0x2b5457d87a114f1 0x17f4019814e80ab 0x48a019c39708d6) (w 0x136c54e84bb005e 0x11ac02a8033165a 0xbe2fe82a508d2 0x1fa43f6868d0ff1)) (q (w 0x2c081802f0fbe 0x4b42c6843d05b6 0xdc0f985b9072e 0x11a4016801304ca) (w 0x254a003c001000e 0x192439c400b933e 0xbe3fc8c5102c2 0x3fa019c0591475))) (q (q (w 0xd5a01bc5fd03ae 0x57c399805588d2 0xa0202bc77104fe 0x2ec15c40618536) (w 0x1a440a4406783ce 0x11ea037c3670092 0xcc074407f84f6 0x10f421f84430902)) (q (w 0x83418585cc8113 0xd74594848b005a 0x19d4211875d0236 0x1a430886bf0112) (w 0x1f4431b810b13ee 0x34c408881d0f12 0x124357823710d6 0x22602c826110c2))))) (q (q (q (q (w 0x1202048c43d06a5 0xfea049c47b0026 0x111435782e705de 0x20ec3dd8049041a) (w 0x20743c485a50002 0x26e48387711022 0x2e8c0e68b3706fd 0x9cc067847f12fe)) (q (w 0x16438040a18826 0x29e02c860e8147 0x182a057c0590c0d 0x1643ce40bb80b2) (w 0x36602c8bac819f 0x301206dc05912dd 0x16412740dd80b2 0x5e02c801681c7))) (q (q (w 0x11fa02cc0590461 0x1fe235840300fe 0x7da074c20b03ed 0x102011c22d0046) (w 0x4f458040418b4a 0x4762cf8c2c8237 0x15da08fc5370355 0x100c1f041238002)) (q (w 0x51e201897e827b 0x1fe445382f905c6 0x11ac017875907ca 0x5240e2813c8293) (w 0x4f6235802f0eb2 0x11ac01781470eb1 0x11ac23c829c828f 0xbc3ac81470ff2)))) (q (q (q (w 0x5941ef414988d6 0x116c18c830d01ae 0x11ec14e84510f42 0x52439c815f0eee) (w 0x11ac0178759080e 0x35e3fc813d028e 0x114418c88030235 0x57c3bb847b053a)) (q (w 0x46e3fc82e31382 0xb8c08d885f0e71 0x27044ba87f91382 0x82c058413d8ff2) (w 0xd409888a703ee 0x2d44069825d1896 0x15460883bd01aa 0x2024000847b0f82))) (q (q (w 0x4f43fc89c101ae 0x57c3878776806b 0x1fe44e080350e72 0x34c630810a806b) (w 0x111c0a08809060e 0xc6418680fb07be 0x414e84510f82 0x57c08d877708f6)) (q (w 0x1fe44e082e30e72 0x2c63fc82e301ee 0x23ac12a80df0845 0x2041ed813104be) (w 0x2d4440b8c4b0106 0xa7402a8c11087a 0xd43fc89c108f6 0xe423d40818162))))))))) (q (q (q (q (q (q (q (q (w 0xb7c01a80050102 0x163fc89c10162 0x2324573856f01c9 0xec4103823f0416) (w 0x20241f983ad076e 0x1fe42f58841181e 0x17440818306806b 0x25447582a904aa)) (q (w 0x43e087f904be 0xfcc061803b105a 0x3cc21e88091082 0xd41718b37130e) (w 0x17ac00087c1181e 0xbc0b08c510e72 0x163fc80050eb2 0x8d42ce86310de5))) (q (q (w 0x1be44308c3902ea 0x8ac13081f707d6 0x20b43c788230e26 0x15bc4ed402f8f82) (w 0x31c1d881f70092 0x10c141403584ce 0x3f416d40398502 0x20e0da805e8103)) (q (w 0x4204ac50f0721 0x45c45140b1868a 0x34c00a88dd08da 0x8fc30a8249017a) (w 0x22a410b819b06f2 0x4416684c302e2 0x6ea061c67b0a72 0x19ec11d80c300be)))) (q (q (q (w 0x6ea02fc011059a 0x17c3d7825700a6 0x4416782cd0cf6 0x95c0ca81ba80a7) (w 0xb3433d80530162 0x12fa029c011059e 0x14e4298818909c6 0xb340d38a3c80bf)) (q (w 0x400880530cf6 0xb5c33d805f0163 0x17e0008011059a 0x40c2fb843d0845) (w 0x299c3578327037e 0x20c35d81c30092 0x228c02f836b029a 0x4416682d10cf6))) (q (q (w 0x4410c80530002 0x17e20180e080a7 0x1c9a041c8dd0972 0xd9c1b7807d0116) (w 0x131445386bb140a 0x1ad40e08189097e 0x14d429c8531037a 0x19ec00080530162)) (q (w 0x2242029c011059a 0x92405e88dd01a6 0x8fc30a85fd02f2 0x1aec04a86b480fb) (w 0x1f400d80cd0a66 0x2562fe893f1146 0x70c2fb802b0109 0x1fe42fe893f0512))))) (q (q (q (q (w 0x4b4105828f012a 0x14c3478399119a 0x4433d82d10336 0x66c038833c8057) (w 0x25600d80530d1e 0x254058c0010f5d 0x49c03940958022 0xc9c3ef893f1186)) (q (w 0x121413c83870ff2 0x33429986bb0d6a 0x440cd802b012a 0xae2fe80530d1e) (w 0x16342ba82170161 0x8fc3fc86ed110a 0x1a3c0cd848504f2 0x1ad435d88a900a6))) (q (q (w 0xac29b80110a66 0x35600083448187 0x30e01580110186 0x4466821700f9) (w 0x22a4061801b01aa 0x14c34780110056 0x224423580828057 0x20e11d80d300fb)) (q (w 0x40ff818d03d5 0x1c9c04a80530056 0xae02e801100c6 0x30e23480ef127d) (w 0x35604a81a70022 0x1f206bc2ed05d1 0xc9c20c80d70732 0xac0cd80cd0d76)))) (q (q (q (w 0x354130892f1146 0x14c3478011012a 0x45c041815a80a7 0x14c4548001119a) (w 0x35445180490c32 0x48a008c0110056 0x2a440fb402b8412 0x1832029c2170636)) (q (w 0x6742ba80af0936 0x1e8203ec169042e 0x12e2041c45104fa 0x139c30b409588d6) (w 0xc2057c2d90786 0xcba041c47f0106 0x3561e182770256 0x173c1ee84b503cd))) (q (q (w 0x1d41dd83af0a72 0x1004047851910be 0x11ac09181bf0396 0x9d2047cbe903fe) (w 0x1adc04780af0b66 0x584393408f8002 0x25b40c0806a815f 0x23c610863480d7)) (q (w 0x11ac1ff885e811f 0x11ac005847a81bf 0x42c62585ec8017 0x37c005895b00e2) (w 0x304047801b0eca 0x252c0ae8001003a 0x9f436f400b807a 0xc43d0845f08a2)))))) (q (q (q (q (q (w 0x18d401e80af08d6 0x2ec34040318016 0x13440bb82f5008a 0x25c1b183610e26) (w 0x1c743998245048e 0xc940b080c10216 0x1984024869104ce 0x273403883c3046e)) (q (w 0x86c1f4840106ce 0x2bc018847b08fa 0xf4047801b0016 0x2e000801d08d6) (w 0x11ac201808308f5 0xc623584030972 0x1bc201ec0770eed 0xa6c0324077874a))) (q (q (w 0x1ce41d98ba90e46 0x196000815f0e6e 0x10f423f80d5007a 0x11ac201847b00e6) (w 0x1d2039c00b0062 0x1cc441846b0aa6 0x11ac005840308f6 0x2c01886b900fe)) (q (w 0x17b407880468063 0x2f403a80551896 0x100c23f847b08f2 0x11ac25c846b01ee) (w 0x252c00584030062 0x11ac1f3400b8062 0x10c02283868063 0x1160d3801a8087)))) (q (q (q (w 0x5f4023c2ef0139 0x20543c682330712 0x1ce1f983ed01d6 0x163c14d83bf1905) (w 0x1d645d483890cea 0x169403987570e96 0xfa40098481087a 0x12435789f50c32)) (q (w 0x11a412f86eb07b2 0x1c8a039c46b002a 0x2ebc03ac7611296 0x8dc3308001003a) (w 0x7dc10586968107 0x20c000801d011f 0x3b4075815d02c2 0x1e8405980368107))) (q (q (w 0x107c39d87510642 0x1d641c48689065a 0x1cc04187470e96 0x11a42d280490d5e) (w 0x120421e846b002a 0x1f3a01bc3e90026 0x1f5c3e880738152 0x82c08440838b4a)) (q (w 0x5e43118249012f 0xe0402380f8813b 0x27d435780e502fa 0x1242d8820b0c32) (w 0x1dd45ac845b03ee 0x20843c6815d0002 0xdc2d28469102a 0xfa40098481087a))))) (q (q (q (q (w 0xfb41f980ed01d6 0x2ca2023c46b002a 0x292c33a881b13ee 0x20c04484ad022e) (w 0x1c2dc82550906 0x120421e85a5005a 0x97c49b84690026 0x1abc30c89f502fa)) (q (w 0x125c25240838092 0xf1404b8865004a 0x45c525867513ee 0x4c240843d0106) (w 0x1abc30c816b07d2 0x85411f89490092 0x20e4a58768804b 0x1d40128469034a))) (q (q (w 0x584000801d03ee 0xfc407680eb02ba 0xdc235801507da 0x3ac0474025808e) (w 0x94000801d01da 0x2ca41e389f6804b 0x11e08b8a4b0cea 0x29ec3a9821f0e75)) (q (w 0x1c05f8483095a 0x4c2408037005a 0x1d643a5874707d2 0x97c49b80490d5e) (w 0x1694234802508d6 0xaf414d81c880eb 0x4ca044c25d0b76 0x2240fb820b0172)))) (q (q (q (w 0x75417680f90702 0x45ac8bc700ea 0xdc3ab822b0e0a 0x120421e846b002a) (w 0x16943ac83e90026 0xc043d04075804a 0xdc1a580470e76 0x120421e846b002a)) (q (w 0x1cf43a683e90026 0x18643ac874b0e8e 0x11a401280490d5e 0x12b43a940478b4a) (w 0x1c2dc87510906 0xfa40098481005a 0xdc03a87590e96 0x11a4012825f126e))) (q (q (w 0x46400d40078b4a 0x1d3c17680f9013a 0x45e3801d000e 0x19844a480470e86) (w 0x943a38237047e 0x1e23585fd002a 0xf8c5e380350b31 0x8a012c04913ea)) (q (w 0x99c011c049014a 0x1c0008024806f 0x96235801508d2 0xde5e380370039) (w 0xda023c2530dfd 0x4d401280470002 0x1d2a012c00708d6 0x1c5e3803f08d2))))))) (q (q (q (q (q (q (w 0x4012846b0e92 0x1c1dc8022806f 0xdc3a087490eae 0x11ac0008bc7004a) (w 0x120c04b80208047 0x7e408f40218bfa 0x6940ae8082804b 0x1c01f803788d2)) (q (w 0x400a801d018e 0x135c315404788d6 0x401240758bfa 0x26c256876e804b) (w 0x16940ae846918a2 0x1ce425687328107 0x584041894b0e62 0xf441e782e50042))) (q (q (w 0x8fc49b86611192 0xdc03a825f046e 0x740638007005a 0x16942358001002a) (w 0xde0118469008e 0x1db2023c5fd0b11 0x584156894b0076 0x74063803702ba)) (q (w 0x1c2358001002a 0x1a1c21f8a76806f 0x27d43578c07084a 0x12406580d102a6) (w 0x1d340038389007e 0x1d2c23587490e7a 0xdc23485a50eb2 0x12b403a87528107)))) (q (q (q (w 0x24dc3308ae70042 0x8dc3a882e513ea 0xb4106804904be 0x2f1c01d874f0106) (w 0x1d2c3ac80010e82 0xdc3a484690b4a 0x1e23580070046 0x860bf80a70c81)) (q (w 0xa2011c0d308c9 0x244240402983fa 0x1a1c07c83e902a6 0xde1c4804913ea) (w 0x1d6c2f680e30479 0x1a244fa861902fa 0x1d602486af0712 0x10f40a980ad0901))) (q (q (w 0xadc1c4841f047a 0x20e02486af102e 0x27d425b82ef01c5 0xf5c01f83030092) (w 0x44412f86eb0712 0x120421e8353083e 0xe2401b803f07d2 0x1bac1ec80490d5e)) (q (w 0x11ac00a808304be 0x20e23480130b4a 0x462009c013008d 0x42a023c5fd019a) (w 0x7406981f906e2 0x11a461080470bda 0x11ac00080150bfa 0xa940d38358808f))))) (q (q (q (q (w 0x20c3e440898002 0x17b42ac80d300a6 0x308402486af0112 0x400a804708d2) (w 0x4fc3ea404788d6 0x2e9c5d784830f92 0x282453582bf04ba 0x19842fe82b1115a)) (q (w 0x1c2358015046e 0x3c42f685a518c2 0x11a400d801d01a6 0x11ac0008015008e) (w 0x203c00b87c88113 0xf640448083011f 0x62c31b8c610dd6 0x4c078807104be))) (q (q (w 0x11c2d284690036 0x400a801d01a6 0x40c136408388d6 0x20c03880898216) (w 0x11c00d801d01a6 0x11e2358001002a 0x222041c5ed16d1 0x9cc169408981a6)) (q (w 0x1c2fe8b8d0232 0x2462358085008e 0x2da45ed80730c6d 0x1f32039c469008e) (w 0x208204bc80d17b6 0x45448a409b85e6 0x203c0218002813b 0x7cc241809b013a)))) (q (q (q (w 0xb9c17783810132 0x102c1068ae70676 0xb4c00383e91382 0x1be402489f5005a) (w 0x11c23485a50456 0x312001c46b002a 0x17f42f6810b16d2 0x34c23480490c32)) (q (w 0x400e846b002a 0x26600b880e8087 0x1c456f880b011d 0x18dc630823711a2) (w 0x10c610801b16d2 0x12430c8047005a 0x11ac00a80d30b4a 0x11a40098001003a))) (q (q (w 0x1cc5ed8002811f 0x2da456f8c61011e 0x4dc610801b00e2 0x1864023802d0086) (w 0x11a411b88d10092 0x11ac00a80d30b4a 0xe0098001003a 0x77456d85490c6d)) (q (w 0x5e4585807116d2 0x10c610801b012e 0x186406980130006 0x8dc46880490d22) (w 0x74234823f1292 0xe23580150002 0x7423580890029 0x24400d80710002)))))) (q (q (q (q (q (w 0xe0038a350006 0xc58240078aa6 0x29c17786868027 0x5ec24386bd0146) (w 0xcb409f815902fa 0x21ac4fa86af0b1e 0x155411b80490fae 0x1df43ea87230e86)) (q (w 0x10e1c487c50f96 0x6a023c0031439 0xc2ff40738026 0x3fc080821c8113) (w 0x23e07e85350896 0x7b40db83c90101 0x1b3a040c00301fa 0xc3c1718477062e))) (q (q (w 0x3f429a844f13a2 0xc5b240918006 0x49419c40a38036 0x11f423d8b6b021a) (w 0x1ba052c00308a2 0x52c01b83a902ae 0xbb41a984b702fa 0x543c6882b102a)) (q (w 0x12435789f50c32 0x2c11f86ed07b2 0x35c20e83d2806f 0xda448a406f85da) (w 0x13bc3c740a986da 0x2b60b4816d0f0e 0xc16d83c9086d 0x6440b38020815f)))) (q (q (q (w 0x11ec42f895a8043 0x8412440b38006 0x8610b8baf021e 0xc13985f30141) (w 0x21ec243807c8173 0x234411f86ed03b6 0x18415c407d846e 0x15d2030c1ef03a6)) (q (w 0x21ec03e84870472 0x5cc06786bf00c2 0x9740c5802302ee 0x185437688d10c36) (w 0x8dc0fb8155021e 0x127410b80f1047e 0x54000801d01a6 0xd43a1407d8016))) (q (q (w 0x54059805507d2 0x1f14000801d0016 0x13141728240806b 0x774159869b02e2) (w 0xd405dca470e46 0x1b7403e80710fa2 0x234402486910456 0x2d402140bd846e)) (q (w 0xfc5d0811107d6 0x1a444fa80bd0f92 0x34c24e80f10092 0x2c00a8001003a) (w 0x1c43e8877d0f96 0x256a021c07d0faa 0xc0598519081e 0x2ee05d87d0816b))))) (q (q (q (q (w 0x2ec2f580b50bd9 0x8dc36e869111a2 0x10c078822b0092 0x34c03e87c500e2) (w 0x2c00a8001003a 0x2eac23f40438006 0x8400f839507d2 0x18540aa81130046)) (q (w 0x12411f80530d22 0x74005801501a6 0xdfa00fc0030002 0x86001847d130e) (w 0x7e021849d003d 0x1f60af8c210ec1 0x1f1401a80b50fa9 0x10f42f68352806b))) (q (q (w 0x1f241f4847b181e 0x1adc12e803500f2 0x7c3e2807d0e46 0x7406980430036) (w 0xc00580150002 0x29c35f808c803f 0x90c01c810f019e 0x8fc37682170636)) (q (w 0x5dc0b382370c36 0x13c0aa892a806b 0x186c4688061006a 0x34c0fb825d046e) (w 0x8fc30a8023042e 0x400e800b002a 0x6c1008066806b 0x9740118171006a)))) (q (q (q (w 0x8dc0fb86150c36 0x2c00a80d3047e 0x1274000801d042e 0x3ca011c01f0a62) (w 0x574391876106fa 0x1f141d1874302c2 0x1f5c1778074806b 0x226423d80410f42)) (q (w 0xfc07c83e90606 0x400e80d3093a 0x1f241c487cb0f8a 0x54011801f006a) (w 0x1c8a00fc0030016 0x80403e838f06fa 0x27c51440238036 0x5dc06d805901ba))) (q (q (w 0x76c48c876b031e 0x55408281130316 0x234411f861501a6 0x2c00a82370c36) (w 0x202c04c4039833e 0x45c31b8c610316 0x2c00a80d302aa 0x12430c80d316d2)) (q (w 0xa1201fc00b002a 0x5c40cd824714c2 0x42c02e81eb03d2 0x186c11f861501a6) (w 0x740058015046e 0xe437840418002 0x34c0a1810316d6 0xe600d800b002a)))))))) (q (q (q (q (q (w 0x2b45b48017176d 0x1ec02b809b000a 0x1134227845107d2 0xdd405a80b300aa) (w 0x7c06983450072 0x186411586f90036 0x7400580150092 0x20a00bc0030002)) (q (w 0x186400b803f068e 0x74069801b0092 0x5e000800b002a 0x30842f687550215) (w 0x545bf853901a6 0x5c000801d0016 0x841a48524802f 0x8740dc808f08fa))) (q (q (w 0x24407e80550172 0x2c1429a8acb0102 0xe6001802d0002 0x2dac057843101fd) (w 0x2b2c01680fd08a2 0x2604154403f8a6a 0xfc31a80b50166 0x2c140168acb0072)) (q (w 0x2c00080170a6a 0xc2a98003003e 0x4e44a287d6802f 0x22243b0843d089e) (w 0x10e08187c516d6 0xcc1f4838315cd 0xd9c1b48bd108fe 0x5f45888327022a)))) (q (q (q (w 0x1c45b480430f92 0x1df43e580d30036 0x8ac38280170f9e 0x1abc4fa86910c32) (w 0x7400580150092 0xa42021c0030002 0x12c3e487d71842 0x124357804316fe)) (q (w 0x10e00b87d10f9e 0x2c1401c803f07e9 0x7c00580010086 0xb8a01cc003002e) (w 0xd9c0a28a5f158a 0x1c45b48b110bda 0xc3e787c90f8a 0x12430c86910046))) (q (q (w 0xe42988035005a 0x34c00f80170f8a 0x40058015003a 0x225c19e40178006) (w 0x34c078401f82f2 0x34c0aa801e8047 0x91a016c00b002a 0x66c0b8831514c2)) (q (w 0x8fc30a81e903d6 0x2c0118014806b 0x2cc3914023803a 0x1f4401d830907d2) (w 0x7400a80d30f9a 0x400580490d22 0x5c0124039802e 0xb45b5876c804b))))) (q (q (q (w 0x1c40858103020a 0xe400e801501a6 0x400582370cc2 0x9400d403f802e) (w 0xc0974043807e 0x42c0818b6a8097 0x6c02580710c6a 0x10c29783a3004a)) (q (w 0x74005801501a6 0x1f439140258002 0xfa401d80968087 0x12430c80d3181e) (w 0xb43e4404b8006 0x27d4330885900de 0x1c402482370216 0x5c01280130036))) (q (q (w 0x74005801501a6 0x14c1a240138002 0x34c06187df022e 0x400e800b002a) (w 0x1c8a009c0130f8a 0xdd2012c7cd1002 0x1adc5f481ff0156 0x82016c61b0cc2)) (w 0x2b9c1c0802d150a 0x8dc23d847d07d2 0xb6001804913ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,223),(2,1135029165579485308),(3,1974503),(5,215),(8,94018043199622),(9,1925306),(10,1753174),(11,1892538),(12,10200997911),(13,1425454),(14,1490998),(15,767553956373754371656273543182),(16,131956160954512),(17,12214198298),(18,569508638435058254529113284655),(20,1085493966584332463),(21,136355616325777),(22,39881667666455582670859583337215254583),(23,41875347272081345345579442157801373718),(24,118211594469526),(25,247614305093047990154204168202),(26,589312657892904023920384098326),(27,9150621008329054248986),(28,1080984320112803898),(29,56630755123222),(30,9298276037809067155484),(31,1080984320112803887),(32,1071953480081956890),(33,102266326614074),(34,12550758446),(35,1925351),(36,428),(37,4665494009336777770557520669499439),(38,71939572589096243238666374),(40,1071985919098314891),(42,120409543614609),(43,1080984320112558192),(45,508963386433069073),(47,8006855301975522820230),(50,9298275985029757370397),(53,343045836772220907688396159766950180216854),(55,103366958016205375263653902),(57,1925166),(59,70727916480193877502558288),(63,118210520359026),(66,16980295867),(67,76171182126839185881825367),(68,238),(73,1802456),(74,14497276099),(78,2028466291749516060052333485318150),(80,9187559534676736680050),(81,1892398),(82,8634062632475228872819),(84,2292159900726768337505959981170694),(88,1597494),(90,136903896088721),(91,1121517817746890888),(100,563012083009683516),(102,129205704024239),(108,511805451490984386646572047264783700131874),(114,134154512908402),(115,120410617634973),(116,98410049232918),(122,48384350765078),(124,47834259308566),(133,1745010702),(142,1121528813266157725),(145,16644440216),(148,1053964373293752467),(161,11677155350),(166,100067571810419),(190,12766687287315840819219),(210,119856969154650),(227,1711436585663037532),(231,16040943662),(235,15436898419),(236,8191291229612740411536),(242,792729753094307879),(249,9298276030116244635762),(253,4464621029226359218201),(257,14020088512500851777563),(264,16980287602),(268,16980336835),(272,7261716727097430492021553269448794),(277,413),(279,1135033558256771143),(283,432),(287,420),(294,8043483056852460986384),(304,424),(305,58830046847058),(306,124259646742642),(312,1085489569007378585),(315,1135044009322422387),(323,9003029041347177382002),(337,6899902034917157068915),(341,136905372688578),(343,100953940049995807582715918),(353,563008783401017429),(365,8338874179505261527154),(381,12617998490),(406,563013182521303127),(422,623997044287575774020696080499),(425,517964540790104090),(426,579423041849184339849221587059),(428,846779546498056307),(429,76473745587107379573063794),(442,8634067138823635214450),(457,481941791085092944),(465,132505849577625),(486,12618608874393092939858),(491,203417369329699),(503,116010692010099),(518,1121523864255873177),(533,121510397894811),(547,138548129792015),(622,107212048482320),(653,129665780637790831972638742),(723,120409543893149),(757,1121518366026342545),(758,119859250954267),(779,14497112150),(780,3514655),(794,10470228112),(810,1286190),(816,3547447),(825,15705358563),(833,999920078253801555),(840,3514703),(847,1507374),(855,3514715),(857,1450030),(858,1080944184179867760),(859,12349464721),(880,136355885326525),(886,3449203),(887,114861530230040104836759632),(888,128653330612330),(890,1425423),(907,15973343374),(977,120409073991837),(1068,1035947773545725979),(1072,3481959),(1075,120409074057373),(1110,184),(1121,122060556427459),(1130,2072751),(1134,122060220686486),(1165,13651153631026661179442),(1186,14020088508102268911676),(1194,136903761952962),(1197,121510733349058),(1206,16040878255),(1215,14899937485),(1218,12550750362),(1228,8634076146023963771018),(1231,122060556312721),(1274,3514711),(1319,1441949),(1333,1540267),(1334,171),(1340,119857237680263),(1355,1974459),(1366,113652604392412726822567977),(1387,139100771664026),(1399,6715407572583371096198),(1416,1504261105521393678),(1419,8670987648018593210506),(1460,157233317101590),(1461,120409543647386),(1495,11437499272096421175318),(1507,117659959230487),(1512,183623408468015),(1524,12617900177),(1530,1080995317913796655),(1543,999917877552455825),(1544,999905780441489553),(1552,1433757),(1573,1532049),(1575,1080990361923018823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576589 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x15405a81ff0245 0x14013804c809f 0xd9c03b81f90e2e 0x113c02b804f03b2) (w 0xb421e844d08a2 0x2c00a801d0072 0xc00980170002 0x1401f801a800b)) (q (w 0xb6c1c083cc800b 0x29423d812107d2 0x1244fa845116d6 0x400980170ce6) (w 0x9e001800b002a 0x4c002804f0a75 0x1a0c1e64005802e 0x11f401083e90692))) (q (q (w 0x86001800108f6 0x9744208baf005d 0xc5c45686ef081a 0x256c22781d906ce) (w 0x18d4010843d089a 0x9c02b80050de2 0x5400e803901a6 0x198436e87050016)) (q (w 0x12411b822b13ea 0xc00b80010026 0x18d4155802a800b 0x1600283a3004e) (w 0x1f443a181fb0fa9 0x1ac02040278f9a 0xe0442c825d056a 0x9c35b8be903fe)))) (q (q (q (w 0xfa400d83cd0076 0x30442f58c0f0096 0x5c02489f5000a 0x74005801501a6) (w 0x6a013c0030002 0x5c3e88043004a 0x2162012c00b002a 0x6c0a18071003e)) (q (w 0x9461082370cc2 0x2c00a80d3004e 0x5c0028001003a 0x91c0df81e4803f) (w 0x1adc5f481ff04ba 0x17411b86610dea 0x17b400a80d30216 0x7c000801d0016))) (q (q (w 0x9342234025800a 0x1bc40a188d500c6 0x74069810b004a 0x7c2f6800b002a) (w 0x4e00280010026 0xc08e82710055 0x5540378858803f 0x10a012c00b002a)) (q (w 0x6c2998201006a 0x42c02e802780e2 0x1244fa81a5004a 0x741388019003e) (w 0x4c0028001002e 0x72c15f40178006 0x9c1be82090116 0x74069810b00ba))))) (q (q (q (q (w 0x4c000800b002a 0x1600280170bda 0x1f7c3b284510869 0xb440818117020a) (w 0x2bba009c003059e 0x18c00d872703fe 0x3c008800116d2 0x42c02e800d0012)) (q (w 0x4c005801501a6 0x1f143d780490c32 0x11fa002c001000a 0xc21d40118006) (w 0x5e00188c28027 0x267a00cc00311b9 0xc4bf401f8006 0x9e0018998804b))) (q (q (w 0x4a2015c00306a9 0xc050402d8006 0xbe4b6801a8007 0x6a01ac2a30035) (w 0x2c5c00d403995de 0xfe5f4801a8077 0x6a020c6b70035 0xa400d4043819a)) (q (w 0xa600580148037 0xd6a025c2770699 0x146c024404d8422 0x1160228004809f) (w 0x9a029c7a30009 0x1414c803507de 0xd60d78004804f 0x1202bc1270009)))) (q (q (q (w 0xa9c00240598516 0x18e149800480c3 0x12033c2a50009 0xa34002406b835a) (w 0x1d64c2800480df 0x1203bca970009 0xec002407995ae 0x1ee62580048077)) (q (w 0x1203ec3590009 0xbec002402d805a 0x20e2d380048103 0x12045c8670009) (w 0x10c0024085810a 0x6e00d80048087 0xea002c0e70009 0x204201dc1cf00a2))) (q (q (w 0x75c1c4803b0442 0x9e02280268077 0xabc110815506a5 0x4421e8367010e) (w 0x9c02783e90126 0xa403b808501a6 0x124348800b003a 0x9e039826110c2)) (q (w 0x106020805504e9 0x104032843d0041 0x1244fa8057007a 0x2c04280770052) (w 0x83c06c4041804e 0x10f41b381c7155a 0x24c008858f1236 0xfa41f58c4f045e)))))) (q (q (q (q (q (w 0xec02783d701f2 0x2140698041006e 0x74014800b00ee 0x8ac38286f90dba) (w 0x8fc376826110c2 0x202013c0270206 0x164072403780ce 0xdd401f842b0dc2)) (q (w 0x112c21581f28077 0xa402489f50042 0xec04280770ce6 0xdc0058073004e) (w 0x9e0378a6a8043 0x195453c86b30071 0x34c0ad805d004e 0xa401080490c32))) (q (q (w 0x8601b8103003a 0xc641bd80b70c69 0x20c008809312b6 0x256c00f8634804f) (w 0x9c207841312aa 0x12a013c083003f 0x24c008800b010a 0x13a008c0210036)) (q (w 0x9c1f48413178e 0x2c01480210022 0x2d400186348023 0x195423340038106) (w 0x134049802504ca 0x22401780030016 0xa1c2e5869e804b 0xbc00180250812)))) (q (q (q (w 0x2c00d80110112 0xe05180010042 0xc044803517e9 0x6e12e80e88023) (w 0x4603b801100e9 0x2da2010c0550e6d 0x15439c40258406 0x843ab40278eb2)) (q (w 0x5740af8027004a 0x961b480328043 0xb40a6808b003d 0x1ac015401f808e) (w 0x9e016805700a6 0x21401380210079 0x74069800b003e 0x8ac38280490c32))) (q (q (w 0x7e0018029008e 0x8640b81070eed 0x9e3b7832d0ed1 0x4e409d8945101d) (w 0x2da40108027020e 0x1c140248619010e 0x1f2010c0290456 0x840308a4f037a)) (q (w 0x34c005801f010a 0x11c0018029003a 0x8c0014007800e 0x400380110206) (w 0xaf400d8062800f 0x1ec31a806114d6 0x40058bc7003a 0x42c08180368017))))) (q (q (q (q (w 0x74069800300e2 0x2c003807f002a 0xe00480018002 0x2003c2d10001) (w 0x340004009859a 0x3600780008017 0x2007c2cf0001 0x1f8400040118efe)) (q (w 0xa4069810a802b 0x3c00380130206 0x28c00080710162 0xc402f8094801f) (w 0x1c0008003001a 0x29b403c40098012 0xb0c0128bd08027 0x11c3f483271622))) (q (q (w 0x44408a80130ff2 0x12408586910206 0x8ec00487db01a6 0x5400887df0d6a) (w 0xc006800b0002 0x400780710162 0x98c1d480f48013 0xda41778033013a)) (q (w 0x2c441b2811506da 0x1a4406983270216 0x1abc4fa861902fa 0x3e00a80110092) (w 0x1372004c0090145 0xc000805b00f6 0x243f286b50162 0x34001800b0002)))) (q (q (q (w 0x137414d803e8027 0x1fe421e815f0192 0x1410c80170eca 0xc00080430fd2) (w 0x3c0144005800e 0x6402f8616800f 0x4001800d0fb6 0xe4c05480f8801f)) (q (w 0x1b400780d305da 0x1fa411d800700d2 0x5400287df0086 0x4c05880010022) (w 0x400487e50d6a 0x1dc001800b001a 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h59 h61 h79 h86 h95 h96 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576589 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4119,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u96 Z1217 96),(R u112 Z2255 112),(R u63 Z3265 63)⟩,⟨Z386,(R (R Z1469 u31 31) u61 61),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3644⟩,⟨(R Z617 u80 80),Z1799,(R Z2747 u125 125),Z3866⟩,⟨Z941,Z2064,Z2958,Z3995⟩⟩,⟨⟨⟨Z113,Z4149,Z113,Z113⟩,Z1273,(R (R Z2299 u47 47) u61 61),Z3403⟩,⟨(R u65 Z440 65),Z1519,Z2604,Z3721⟩,⟨Z651,Z1852,Z2787,Z3901⟩,⟨Z1039,Z2117,Z2992,Z4029⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4167,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1355,Z2336,Z3505⟩,⟨(R u15 Z518 15),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R Z2645 u123 123),Z3784⟩,⟨Z704,(R u34 Z1911 34),Z2872,Z3923⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2166,(R Z3093 u59 59),Z4049⟩⟩,⟨⟨(R u15 Z308 15),Z1398,(R u112 Z2371 112),Z3579⟩,⟨(R Z559 u79 79),(R u98 Z1739 98),(R (R Z2697 u84 84) u114 114),Z3829⟩,⟨(R u16 (R u15 Z782 15) 16),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2906 u128 128),Z3945⟩,⟨Z1156,(R Z2219 u123 123),Z3195,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4123,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u96 Z1228 96),(R u112 Z2261 112),Z3318⟩,⟨Z402,Z1478,Z2512,Z3680⟩,⟨Z625,(R u34 Z1811 34),(R Z2751 u125 125),Z3875⟩,⟨(R (R Z964 u81 81) u84 84),Z2076,(R Z2962 u123 123),Z4009⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4155,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1282 u81 81) u90 90),Z2307,Z3464⟩,⟨(R u65 Z447 65),(R u96 Z1530 96),(R (R Z2619 u55 55) u59 59),Z3735⟩,⟨Z663,(R u39 Z1867 39),(R u86 Z2794 86),Z3907⟩,⟨(R u86 Z1052 86),(R u34 Z2128 34),(R Z3012 u114 114),Z4033⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1367 u31 31) u59 59),(R Z2355 u48 48),Z3536⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1668 1) 34),Z2653,Z3792⟩,⟨(R Z719 u80 80),(R u98 Z1932 98),Z2878,Z3929⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2179,Z3112,Z4055⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1414,(R u127 (R u112 Z2411 112) 127),Z3593⟩,⟨Z565,(R u39 Z1752 39),Z2707,Z3833⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z2014 39),(R Z2911 u128 128),Z3951⟩,⟨(R Z1179 u95 95),Z2223,(R Z3200 u61 61),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4129,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z1241,(R u112 Z2267 112),Z3327⟩,⟨(R u1 Z417 1),(R Z1494 u95 95),(R (R Z2538 u81 81) u114 114),Z3686⟩,⟨(R u15 Z631 15),(R u98 Z1828 98),Z2756,Z3883⟩,⟨(R u18 Z972 18),Z2093,Z2968,Z4017⟩⟩,⟨⟨⟨Z139,Z4159,Z139,Z139⟩,(R u18 Z1290 18),Z2320,Z3488⟩,⟨Z455,(R u96 (R u86 Z1540 86) 96),Z2624,Z3741⟩,⟨(R Z667 u79 79),Z1886,(R u127 Z2837 127),Z3913⟩,⟨(R u86 Z1059 86),(R u98 Z2151 98),(R (R Z3017 u90 90) u114 114),Z4039⟩⟩,⟨⟨(R u65 Z237 65),Z1381,(R u112 Z2359 112),Z3542⟩,⟨(R u15 Z530 15),(R u98 (R u65 Z1694 65) 98),Z2664,Z3806⟩,⟨(R Z723 u80 80),(R u98 Z1943 98),(R Z2884 u55 55),Z3935⟩,⟨Z1129,(R (R Z2195 u47 47) u59 59),(R (R Z3119 u123 123) u128 128),Z4061⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1430,(R u112 Z2463 112),Z3602⟩,⟨Z599,(R u39 Z1765 39),(R (R Z2724 u55 55) u61 61),Z3842⟩,⟨Z917,Z2027,Z2932,Z3957⟩,⟨Z1188,Z2232,(R (R Z3224 u125 125) u128 128),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4141,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1251,Z2276,Z3337⟩,⟨(R u1 Z424 1),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3706⟩,⟨Z637,(R u98 Z1838 98),(R Z2779 u22 22),Z3895⟩,⟨(R u18 Z985 18),Z2109,Z2977,Z4023⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4163,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u18 Z1303 18),(R Z2326 u125 125),Z3495⟩,⟨(R (R Z509 u66 66) u90 90),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2633,Z3765⟩,⟨(R u16 Z674 16),(R Z1901 u103 103),(R u127 Z2850 127),Z3917⟩,⟨Z1069,(R u98 Z2158 98),Z3086,Z4045⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1392 u95 95) u123 123),(R u112 Z2367 112),Z3574⟩,⟨Z547,(R u98 Z1731 98),Z2679,Z3817⟩,⟨(R u15 Z735 15),(R u39 Z1959 39),Z2895,Z3939⟩,⟨(R (R Z1151 u31 31) u55 55),Z2205,Z3188,Z4081⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1452,(R u112 (R Z2483 u80 80) 112),Z3635⟩,⟨(R Z612 u80 80),Z1781,Z2732,Z3858⟩,⟨Z935,(R u112 Z2054 112),(R (R Z2938 u59 59) u61 61),Z3981⟩,⟨(R u96 (R u86 Z1210 86) 96),(R u112 Z2250 112),(R Z3229 u128 128),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4120,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1218,(R u112 Z2256 112),(R u63 Z3266 63)⟩,⟨Z392,(R (R Z1470 u31 31) u61 61),Z2488,Z3661⟩,⟨Z618,(R u34 Z1801 34),(R Z2748 u125 125),Z3868⟩,⟨Z961,Z2065,(R (R Z2959 u123 123) u125 125),Z3997⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1274,(R (R Z2300 u47 47) u61 61),Z3445⟩,⟨(R u65 Z441 65),(R (R Z1526 u22 22) u32 32),Z2610,Z3722⟩,⟨Z652,(R u39 Z1854 39),(R u86 Z2788 86),Z3902⟩,⟨(R Z1044 u22 22),(R u34 Z2119 34),Z2994,Z4030⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),Z2337,Z3506⟩,⟨(R u15 Z519 15),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z2646 u123 123),Z3787⟩,⟨Z715,(R u34 Z1916 34),Z2873,Z3924⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2170,(R Z3094 u59 59),Z4051⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1402,Z2374,Z3582⟩,⟨(R Z561 u79 79),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2699 u84 84) u114 114),Z3830⟩,⟨(R u16 Z788 16),(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z2907 u128 128),Z3947⟩,⟨Z1167,(R Z2220 u123 123),Z3197,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4125,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1235,(R u112 Z2262 112),Z3319⟩,⟨(R Z403 u80 80),Z1479,Z2513,Z3682⟩,⟨Z626,(R u34 Z1813 34),(R Z2752 u125 125),Z3880⟩,⟨(R (R Z966 u81 81) u84 84),Z2077,(R (R Z2964 u123 123) u125 125),Z4011⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1283 u81 81) u90 90),Z2309,Z3465⟩,⟨(R u65 Z449 65),(R u86 Z1534 86),(R (R Z2620 u55 55) u59 59),Z3737⟩,⟨Z664,(R u39 Z1868 39),(R u86 Z2795 86),Z3908⟩,⟨(R u86 Z1053 86),(R u34 Z2134 34),(R (R Z3013 u90 90) u114 114),Z4034⟩⟩,⟨⟨(R u65 Z231 65),Z1369,(R u112 Z2356 112),Z3538⟩,⟨(R u15 Z525 15),(R u34 (R u1 Z1669 1) 34),Z2654,Z3795⟩,⟨(R Z720 u80 80),(R u98 Z1936 98),(R Z2880 u55 55),Z3930⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2185,Z3113,Z4057⟩⟩,⟨⟨(R u15 Z317 15),(R Z1415 u32 32),(R u127 (R u112 Z2414 112) 127),Z3594⟩,⟨(R u16 Z572 16),Z1754,Z2710,Z3835⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2015 39),Z2912,Z3953⟩,⟨(R Z1180 u95 95),Z2226,(R Z3201 u61 61),Z4095⟩⟩⟩,⟨⟨⟨⟨Z88,Z4130,Z88,Z88⟩,Z1242,(R u112 Z2268 112),Z3328⟩,⟨(R u1 Z420 1),(R (R Z1495 u95 95) u125 125),(R (R Z2539 u81 81) u114 114),Z3688⟩,⟨(R u15 Z632 15),(R u98 Z1829 98),Z2761,Z3884⟩,⟨(R u18 Z974 18),Z2096,Z2969,Z4018⟩⟩,⟨⟨⟨Z146,Z4160,Z146,Z146⟩,(R u18 Z1293 18),(R Z2323 u125 125),Z3489⟩,⟨Z486,(R u96 (R u86 Z1541 86) 96),Z2626,Z3745⟩,⟨(R Z668 u79 79),Z1888,(R u127 Z2841 127),Z3914⟩,⟨Z1063,(R u98 Z2152 98),Z3071,Z4040⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1389 u95 95) u123 123),Z2361,Z3543⟩,⟨(R u15 Z531 15),(R u98 (R u65 Z1695 65) 98),Z2665,Z3808⟩,⟨(R u16 (R u15 Z725 15) 16),(R u98 Z1944 98),Z2888,Z3936⟩,⟨Z1130,(R (R Z2196 u47 47) u59 59),(R (R Z3120 u123 123) u128 128),Z4062⟩⟩,⟨⟨Z329,(R u96 Z1439 96),(R u112 Z2466 112),Z3613⟩,⟨Z606,Z1766,(R (R Z2726 u55 55) u61 61),Z3847⟩,⟨Z922,Z2030,(R (R Z2933 u59 59) u61 61),Z3958⟩,⟨Z1189,Z2233,(R (R Z3225 u125 125) u128 128),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1254,Z2281,Z3339⟩,⟨Z429,Z1500,(R u34 (R u18 Z2561 18) 34),Z3716⟩,⟨Z638,(R u98 Z1839 98),Z2781,Z3896⟩,⟨Z1023,Z2112,Z2978,Z4024⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4164,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1341,(R Z2328 u125 125),Z3496⟩,⟨(R (R Z510 u66 66) u90 90),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z2641 u123 123),Z3769⟩,⟨(R u16 Z675 16),Z1905,(R Z2855 u103 103),Z3918⟩,⟨(R Z1075 u81 81),(R u98 Z2160 98),Z3087,Z4046⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1393 u95 95) u123 123),(R u112 Z2368 112),Z3575⟩,⟨Z548,(R u98 Z1732 98),Z2681,Z3823⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u39 Z1965 39),Z2897,Z3941⟩,⟨(R (R Z1153 u31 31) u55 55),Z2209,Z3190,Z4082⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1453,(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3637⟩,⟨(R Z613 u80 80),Z1792,Z2733,Z3860⟩,⟨Z937,(R u112 Z2055 112),Z2946,Z3983⟩,⟨(R u86 Z1211 86),Z2252,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4121,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 (R u86 Z1222 86) 96),Z2257,(R u63 Z3269 63)⟩,⟨Z398,(R (R Z1471 u31 31) u61 61),Z2499,Z3665⟩,⟨(R u15 Z621 15),(R u34 Z1802 34),Z2749,Z3873⟩,⟨Z962,Z2067,(R (R Z2960 u123 123) u125 125),Z4005⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4153,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1277,(R (R Z2302 u47 47) u61 61),Z3462⟩,⟨(R u65 Z443 65),(R u96 (R u86 Z1528 86) 96),(R (R Z2615 u55 55) u59 59),Z3724⟩,⟨Z653,(R u39 Z1855 39),(R u86 Z2789 86),Z3904⟩,⟨(R Z1048 u22 22),(R u34 Z2122 34),Z2997,Z4031⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1364 u31 31) u59 59),Z2339,Z3519⟩,⟨Z521,(R u34 (R u1 Z1663 1) 34),Z2647,Z3789⟩,⟨Z716,(R u34 Z1917 34),Z2874,Z3926⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2172,(R Z3096 u59 59),Z4052⟩⟩,⟨⟨(R u39 Z310 39),Z1403,Z2375,Z3589⟩,⟨(R Z563 u79 79),Z1746,Z2700,Z3831⟩,⟨(R (R (R u16 Z803 16) u32 32) u48 48),(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z2909 u128 128),Z3948⟩,⟨(R Z1176 u95 95),(R Z2221 u123 123),(R Z3198 u61 61),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4127,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1236,Z2265,Z3321⟩,⟨(R Z405 u80 80),Z1481,Z2525,Z3683⟩,⟨Z628,(R u98 Z1826 98),Z2753,Z3881⟩,⟨(R (R Z967 u81 81) u84 84),Z2080,Z2965,Z4013⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4157,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1285 u81 81) u90 90),Z2311,Z3467⟩,⟨(R u65 Z450 65),(R u86 Z1535 86),Z2621,Z3738⟩,⟨(R Z665 u79 79),Z1872,(R u86 Z2799 86),Z3910⟩,⟨(R u86 Z1057 86),(R u98 Z2145 98),(R (R Z3015 u90 90) u114 114),Z4036⟩⟩,⟨⟨(R u65 Z232 65),Z1370,(R u112 Z2357 112),Z3539⟩,⟨Z528,(R u98 (R u65 Z1689 65) 98),Z2655,Z3800⟩,⟨(R Z721 u80 80),(R u98 Z1937 98),(R Z2881 u55 55),Z3932⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2191 u47 47) u59 59),Z3117,Z4059⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u96 Z1426 96),(R u127 Z2420 127),Z3595⟩,⟨(R u16 Z584 16),(R u39 Z1763 39),(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2017 39),Z2920,Z3955⟩,⟨(R Z1181 u95 95),Z2227,Z3220,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4131,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1247,Z2269,Z3333⟩,⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3703⟩,⟨(R u15 Z633 15),(R u98 Z1836 98),Z2767,Z3885⟩,⟨(R u18 Z981 18),Z2102,Z2971,Z4020⟩⟩,⟨⟨⟨Z172,Z4161,Z172,Z172⟩,(R u18 Z1297 18),Z2324,Z3491⟩,⟨Z498,(R u96 Z1542 96),Z2630,Z3756⟩,⟨(R Z670 u79 79),Z1898,(R u127 Z2843 127),Z3915⟩,⟨Z1064,(R u98 Z2154 98),Z3082,Z4042⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1390 u95 95) u123 123),Z2363,Z3553⟩,⟨Z541,(R u34 (R Z1729 u2 2) 34),Z2673,Z3810⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z1948 98),Z2891,Z3937⟩,⟨Z1135,Z2198,(R (R Z3122 u123 123) u128 128),Z4063⟩⟩,⟨⟨Z332,(R (R Z1444 u84 84) u90 90),(R u112 Z2472 112),Z3620⟩,⟨Z607,Z1770,Z2727,Z3849⟩,⟨Z926,(R u112 Z2051 112),(R (R Z2934 u59 59) u61 61),Z3959⟩,⟨Z1192,Z2239,(R (R Z3226 u125 125) u128 128),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4145,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1259,Z2294,Z3341⟩,⟨(R u65 Z434 65),Z1507,Z2594,Z3718⟩,⟨Z643,(R u98 Z1840 98),Z2782,Z3898⟩,⟨Z1037,Z2114,Z2990,Z4026⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4165,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1343,Z2329,Z3500⟩,⟨Z512,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R Z2642 u123 123),Z3773⟩,⟨(R u16 Z687 16),(R u34 Z1906 34),Z2859,Z3920⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u98 Z2161 98),Z3090,Z4047⟩⟩,⟨⟨Z300,Z1394,(R u112 Z2369 112),Z3577⟩,⟨Z554,(R u98 Z1735 98),Z2690,Z3826⟩,⟨(R u16 (R u15 Z778 15) 16),(R u39 Z1971 39),Z2898,Z3943⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2217 u123 123),Z3191,Z4083⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1455,(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3639⟩,⟨(R Z614 u80 80),(R Z1794 u103 103),Z2736,Z3861⟩,⟨Z938,(R u112 Z2057 112),Z2947,Z3985⟩,⟨(R u86 Z1212 86),Z2253,(R u127 Z3260 127),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 (R u86 Z1223 86) 96),Z2258,Z3317⟩,⟨(R Z400 u80 80),(R (R Z1473 u31 31) u61 61),Z2511,Z3670⟩,⟨(R u15 Z622 15),(R u34 Z1810 34),(R Z2750 u125 125),Z3874⟩,⟨Z963,Z2070,(R (R Z2961 u123 123) u125 125),Z4007⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1280,Z2303,Z3463⟩,⟨(R u65 Z446 65),(R u96 Z1529 96),(R (R Z2616 u55 55) u59 59),Z3733⟩,⟨Z654,(R u39 Z1866 39),Z2793,Z3905⟩,⟨(R u86 Z1051 86),(R u34 Z2125 34),Z3003,Z4032⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1366 u31 31) u59 59),Z2349,Z3524⟩,⟨Z522,(R u34 (R u1 Z1666 1) 34),Z2652,Z3791⟩,⟨(R Z718 u80 80),(R u34 Z1922 34),Z2876,Z3927⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2174,Z3111,Z4054⟩⟩,⟨⟨(R u15 Z314 15),Z1404,Z2380,Z3591⟩,⟨(R Z564 u79 79),(R u39 Z1751 39),Z2706,Z3832⟩,⟨(R u18 (R u1 Z833 1) 18),Z2011,(R Z2910 u128 128),Z3950⟩,⟨(R Z1177 u95 95),(R Z2222 u123 123),(R Z3199 u61 61),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4128,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1239,(R u112 Z2266 112),Z3325⟩,⟨Z406,Z1490,(R (R Z2537 u81 81) u114 114),Z3684⟩,⟨(R u15 Z630 15),(R u98 Z1827 98),Z2755,Z3882⟩,⟨(R u18 Z971 18),Z2089,Z2966,Z4015⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4158,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1286 u81 81) u90 90),Z2313,Z3475⟩,⟨(R u65 Z452 65),Z1536,Z2623,Z3739⟩,⟨(R Z666 u79 79),Z1877,(R u127 Z2834 127),Z3912⟩,⟨(R u86 Z1058 86),(R u98 Z2148 98),(R (R Z3016 u90 90) u114 114),Z4037⟩⟩,⟨⟨(R u65 Z233 65),Z1375,(R u112 Z2358 112),Z3540⟩,⟨(R u15 Z529 15),(R u98 (R u65 Z1692 65) 98),Z2656,Z3803⟩,⟨Z722,(R u98 Z1942 98),(R Z2883 u55 55),Z3934⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2193 u47 47) u59 59),(R (R Z3118 u123 123) u128 128),Z4060⟩⟩,⟨⟨(R u39 Z319 39),(R u96 Z1427 96),(R u112 Z2462 112),Z3596⟩,⟨Z594,(R u39 Z1764 39),(R (R Z2722 u55 55) u61 61),Z3840⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u39 Z2021 39),Z2922,Z3956⟩,⟨Z1182,Z2231,Z3222,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4132,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1248,Z2273,Z3335⟩,⟨(R u1 Z423 1),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3704⟩,⟨(R u15 Z634 15),(R u98 Z1837 98),(R Z2778 u22 22),Z3886⟩,⟨(R u18 Z983 18),Z2106,Z2972,Z4021⟩⟩,⟨⟨⟨Z185,Z4162,Z185,Z185⟩,(R u18 Z1299 18),(R Z2325 u125 125),Z3493⟩,⟨(R (R Z506 u66 66) u90 90),(R u96 Z1643 96),Z2632,Z3763⟩,⟨Z671,(R Z1900 u103 103),(R u127 Z2847 127),Z3916⟩,⟨Z1065,(R u98 Z2157 98),Z3085,Z4044⟩⟩,⟨⟨Z244,(R Z1391 u123 123),Z2365,Z3560⟩,⟨Z542,(R u98 Z1730 98),Z2678,Z3813⟩,⟨(R u16 (R u15 Z729 15) 16),(R u98 Z1950 98),Z2892,Z3938⟩,⟨Z1141,Z2200,Z3177,Z4064⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1447,(R (R u112 Z2482 112) u128 128),Z3632⟩,⟨Z611,Z1780,Z2729,Z3854⟩,⟨Z934,(R u112 Z2052 112),(R (R Z2935 u59 59) u61 61),Z3960⟩,⟨Z1201,Z2243,(R (R Z3227 u125 125) u128 128),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1260,(R (R Z2297 u47 47) u61 61),Z3349⟩,⟨(R u65 Z437 65),Z1510,Z2598,Z3719⟩,⟨Z650,(R u98 Z1841 98),(R u86 Z2783 86),Z3900⟩,⟨Z1038,Z2115,Z2991,Z4028⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4166,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1344,Z2335,Z3501⟩,⟨Z516,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R Z2644 u123 123),Z3774⟩,⟨Z690,(R u34 Z1910 34),Z2871,Z3922⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u98 Z2163 98),(R Z3092 u59 59),Z4048⟩⟩,⟨⟨Z306,Z1397,(R u112 Z2370 112),Z3578⟩,⟨Z558,(R u98 Z1736 98),(R (R Z2696 u84 84) u114 114),Z3828⟩,⟨(R u16 (R u15 Z779 15) 16),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2904,Z3944⟩,⟨(R (R Z1155 u31 31) u55 55),Z2218,Z3194,Z4084⟩⟩,⟨⟨Z353,Z1464,(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3641⟩,⟨(R Z616 u80 80),(R Z1795 u103 103),Z2739,Z3862⟩,⟨Z940,(R Z2060 u103 103),Z2948,Z3990⟩,⟨(R u96 Z1216 96),(R u112 Z2254 112),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
