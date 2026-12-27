import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138548129792016) (lf 90119) (lf 90119)) (lf 8486322024707362447522) (lf 129207314784459) (lf 139104396091627)) (node (node (lf 43433863553039) (lf 16912449571) (lf 43433863553039) (lf 43433863553039)) (lf 1360113478899384334) (lf 133605361344659) (lf 2039929)) (node (node (lf 118207768879251) (lf 15436791910) (lf 118207768879251) (lf 118207768879251)) (lf 16443220149) (lf 12765570287955625001034) (lf 3162411)) (node (lf 1288081172622163990) (lf 1135011022429913260) (lf 106993846205060452603936802) (lf 3424615))) (node (node (node (lf 2617434119) (lf 133051108442136) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 761933) (lf 1657386792527921200)) (node (node (lf 783705509597364358) (lf 128655075131446) (lf 783705509597364358) (lf 783705509597364358)) (lf 7583703087) (lf 16443416787) (lf 1711436585662906428)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 8120623145) (lf 53332555817037) (lf 3359035)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 1612345848116297766) (lf 3457393))) (node (node (node (lf 92919001391241) (lf 126454307012636) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 12322848423038629232654) (lf 16443662547)) (node (node (lf 5570224147) (lf 13826023502) (lf 5570224147) (lf 5570224147)) (lf 1080961229026328720) (lf 53332287332377) (lf 3260675)) (node (node (lf 120409073885339) (lf 16912449637) (lf 120409073885339) (lf 120409073885339)) (lf 1414162721943142426) (lf 123709890977949) (lf 3227973)) (node (lf 1368227) (lf 127007486189767) (lf 136905372803303) (lf 3375485))) (node (node (node (lf 13624270987) (lf 1753251) (lf 13624270987) (lf 13624270987)) (lf 12684992683) (lf 6510190609) (lf 9298276040563618513108)) (node (node (lf 86321931657363) (lf 16913031292) (lf 86321931657363) (lf 86321931657363)) (lf 133603213615283) (lf 123709622493337) (lf 3375389)) (node (node (lf 103914386186381) (lf 138555109113976) (lf 103914386186381) (lf 103914386186381)) (lf 33539064504349) (lf 6376087631) (lf 3211609)) (node (lf 30239724216359) (lf 14564270279) (lf 130307900137643) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (lf 335911) (lf 120410416439435) (lf 139104127639725)) (node (node (lf 3154239495) (lf 131953073193006) (lf 3154239495) (lf 3154239495)) (lf 97318524477583) (lf 8929206034056095482002) (lf 1693419988130267224)) (node (node (lf 963853893275631750) (lf 16644751480) (lf 963853893275631750) (lf 963853893275631750)) (lf 3691405351) (lf 121510733439179) (lf 3359023)) (node (lf 1318945) (lf 401441) (lf 8929278099347788546210) (lf 3309929))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (lf 58827831894059) (lf 7315496973) (lf 132506990739632)) (node (node (lf 97316511015053) (lf 138550679928886) (lf 97316511015053) (lf 97316511015053)) (lf 7583703081) (lf 14564368533) (lf 139104664395965)) (node (node (lf 6107144219) (lf 136354475212896) (lf 6107144219) (lf 6107144219)) (lf 991273) (lf 68725718605901) (lf 3522875)) (node (lf 88521223381137) (lf 1679561) (lf 128108608413863) (lf 3391859))) (node (node (node (lf 900812294652502150) (lf 136349911810076) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913990596238000266) (lf 113813011087502) (lf 2007157)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 32439284441139) (lf 66526963769369) (lf 3449251)) (node (node (lf 981870491076804746) (lf 133056342933606) (lf 981870491076804746) (lf 981870491076804746)) (lf 102816351084699) (lf 121510733389981) (lf 3211591)) (node (lf 10773348927599370633250) (lf 127008023109831) (lf 136905372803241) (lf 3473789))) (node (node (node (lf 7453250302387237781643) (lf 15033720928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686285) (lf 12396644405983100600336) (lf 9298276040562678857908)) (node (node (lf 99516339658901) (lf 13825253454) (lf 99516339658901) (lf 99516339658901)) (lf 8929043885775664726162) (lf 136904298930329) (lf 3408159)) (node (lf 121508719730837) (lf 8389107765) (lf 6510321753) (lf 3490139)) (node (lf 56628540203047) (lf 15638012041) (lf 129207784521898) (lf 13087408144)))) (node (node (node (node (lf 1597579) (lf 14362542104) (lf 1597579) (lf 1597579)) (lf 860201) (lf 8043708269824413548682) (lf 9298240007368016167116)) (node (node (lf 81605370723237347941498886) (lf 13087719478) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 792729753094504590) (lf 7852433491) (lf 136905641238745)) (node (node (lf 119307817394327) (lf 15369715802) (lf 119307817394327) (lf 119307817394327)) (lf 1396146124410372118) (lf 120960977617098) (lf 3162419)) (node (lf 6509830173) (lf 614467) (lf 958565) (lf 3457387))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (lf 90068884478223274941366282) (lf 15906611405) (lf 1990771)) (node (node (lf 792713258540826760) (lf 119859250413626) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030849709) (lf 14564384979) (lf 139104597278908)) (node (node (lf 3959644171) (lf 15704342629) (lf 3959644171) (lf 3959644171)) (lf 33539064487979) (lf 68725987057741) (lf 3408193)) (node (lf 88521156264080) (lf 1876181) (lf 62129454243913) (lf 3309941))) (node (node (node (lf 5033287691) (lf 12482723875) (lf 5033287691) (lf 5033287691)) (lf 3020251149) (lf 6510207053) (lf 68727329415253)) (node (node (lf 10403111059) (lf 15704342595) (lf 10403111059) (lf 10403111059)) (lf 32439284424723) (lf 119311441764505) (lf 3383707)) (node (node (lf 1286173) (lf 133056611369066) (lf 1286173) (lf 1286173)) (lf 103366643761306) (lf 139103322218701) (lf 3342667)) (node (lf 1417385) (lf 8486430125394151096454) (lf 9150634525732254580904) (lf 3408255))) (node (node (node (lf 112710479126669) (lf 15704342563) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 63227623530515) (lf 2039991)) (node (node (lf 1237015) (lf 131955220676686) (lf 1237015) (lf 1237015)) (lf 499765) (lf 9150593986187843240088) (lf 3178789)) (node (lf 8117414157133615939732) (lf 95509714816837451367415836) (lf 15101296856) (lf 3408225)) (node (lf 88859811120682653817520134) (lf 58829979639883) (lf 62129722712109) (lf 123154966773776)))) (node (node (node (node (lf 1105927) (lf 15369175064) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 1679437) (lf 1974385)) (node (node (lf 113809185431687) (lf 123157516910646) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 6241820693) (lf 68727329366077)) (node (node (lf 972865490711134356) (lf 136354072559706) (lf 972865490711134356) (lf 972865490711134356)) (lf 450613) (lf 990912328639266970) (lf 3424567)) (node (lf 270353) (lf 1663171) (lf 2007269) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 119857237147676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102815948431499) (lf 1695823) (lf 1666395641519816786)) (node (node (lf 1204243) (lf 128655343566906) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 14430134423) (lf 3162371)) (node (node (lf 102814874558611) (lf 16241279077) (lf 102814874558611) (lf 102814874558611)) (lf 11584825526706189451290) (lf 105181121517887267174711324) (lf 3522881)) (node (lf 319523) (lf 56630151012359) (lf 66528037642313) (lf 3424633))) (node (node (node (lf 10403029131) (lf 1597603) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 7584096335) (lf 139104664576181)) (node (node (lf 14161240211) (lf 16241279043) (lf 14161240211) (lf 14161240211)) (lf 92484965266054652776169490) (lf 136903762043081) (lf 3162391)) (node (node (lf 121506840682651) (lf 136355548954736) (lf 121506840682651) (lf 121506840682651)) (lf 4094124085) (lf 139103053652125) (lf 3342673)) (node (lf 1876141) (lf 5973286983) (lf 1630362445917470794) (lf 3539327))) (node (node (node (lf 1140973579) (lf 16241279011) (lf 1140973579) (lf 1140973579)) (lf 26941189316623) (lf 118211795902611) (lf 1892567)) (node (node (lf 3691175955) (lf 14631485530) (lf 3691175955) (lf 3691175955)) (lf 12685058227) (lf 1794139) (lf 3309861)) (node (lf 2214813711) (lf 139100906021037) (lf 15101264032) (lf 3162467)) (node (lf 100617059360903) (lf 99740291179273090748661770) (lf 68727060930605) (lf 128652524994576))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 85772107743256) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486285992611741450374) (lf 120410282221707) (lf 132507057873101)) (node (node (lf 3154239499) (lf 16912769148) (lf 3154239499) (lf 3154239499)) (lf 1360112928808026126) (lf 8043744303020015894674) (lf 8121131113)) (node (node (lf 100615582834823) (lf 15705227370) (lf 100615582834823) (lf 100615582834823)) (lf 16443154581) (lf 12765570287955625000986) (lf 3244331)) (node (lf 1288081172622163982) (lf 1135011022027194524) (lf 133606435250403) (lf 3457383))) (node (node (node (lf 4764917767) (lf 136349643374616) (lf 4764917767) (lf 4764917767)) (lf 58827026571307) (lf 893005) (lf 132507057856689)) (node (node (lf 927820697673220230) (lf 131953610063926) (lf 927820697673220230) (lf 927820697673220230)) (lf 62125695688721) (lf 14295916693) (lf 1711436585126035516)) (node (node (lf 1946378259) (lf 128657893703776) (lf 1946378259) (lf 1946378259)) (lf 8120623129) (lf 68725987057755) (lf 3391803)) (node (lf 2214830097) (lf 1646787) (lf 1612345848116068390) (lf 3482023))) (node (node (node (lf 110511187435657) (lf 128653330300956) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 113813078204559) (lf 16443662515)) (node (node (lf 3422773267) (lf 1753155) (lf 3422773267) (lf 3422773267)) (lf 1080961229026295952) (lf 66526426865689) (lf 3293443)) (node (node (lf 120409073868947) (lf 16913309820) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648939) (lf 139103053766869) (lf 3260741)) (node (lf 1400995) (lf 113812943986823) (lf 132506789404873) (lf 3391869))) (node (node (node (lf 11476885643) (lf 14630469667) (lf 11476885643) (lf 11476885643)) (lf 11611234445) (lf 7584096329) (lf 9298276040563618513076)) (node (node (lf 99516071190675) (lf 14362984526) (lf 99516071190675) (lf 99516071190675)) (lf 102816619585683) (lf 136903762026649) (lf 3391773)) (node (lf 121506572230797) (lf 68723570860077) (lf 778331) (lf 3293529)) (node (lf 56628003282983) (lf 15638012103) (lf 129758144512202) (lf 95667175669776)))) (node (node (node (node (lf 1597575) (lf 102264782405656) (lf 1597575) (lf 1597575)) (lf 7046766631) (lf 129206509461643) (lf 139104396091597)) (node (node (lf 5301723143) (lf 136351119769646) (lf 5301723143) (lf 5301723143)) (lf 96218744414351) (lf 1744981) (lf 16712114409)) (node (node (lf 963870385950048390) (lf 16913186940) (lf 963870385950048390) (lf 963870385950048390)) (lf 3691405335) (lf 121510733439131) (lf 3457327)) (node (lf 2214830105) (lf 175925887369248) (lf 827491) (lf 3342697))) (node (node (node (lf 13355786375) (lf 95667980976156) (lf 13355786375) (lf 13355786375)) (lf 58827026554891) (lf 14832738507) (lf 16175169712)) (node (node (lf 97317584773263) (lf 13087752250) (lf 97317584773263) (lf 97317584773263)) (lf 7583703057) (lf 16443482325) (lf 139104127525053)) (node (node (lf 50031738724379) (lf 138553498501216) (lf 50031738724379) (lf 50031738724379)) (lf 991257) (lf 68725718605853) (lf 3277117)) (node (lf 123705863938201) (lf 1745097) (lf 1044962122311188646) (lf 3424627))) (node (node (node (lf 1138699) (lf 138548935098396) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 13893189774) (lf 68727597867123)) (node (node (lf 10403094675) (lf 1597541) (lf 10403094675) (lf 10403094675)) (lf 63225610018867) (lf 12691900403601361141784) (lf 3482023)) (node (node (lf 981886983818403986) (lf 136354877866086) (lf 981886983818403986) (lf 981886983818403986)) (lf 846779546229620890) (lf 139103053766813) (lf 3342663)) (node (lf 1384611) (lf 118211393151111) (lf 132506789159081) (lf 3539325))) (node (node (node (lf 86321394720907) (lf 1335397) (lf 86321394720907) (lf 86321394720907)) (lf 15906250925) (lf 12396716463577138528272) (lf 2040051)) (node (node (lf 117108525703317) (lf 15369617486) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 136903761928345) (lf 3473695)) (node (lf 121508719730829) (lf 4094009373) (lf 6510321697) (lf 3277149)) (node (lf 56628003266567) (lf 1044953874296258696) (lf 1941613) (lf 113259361976336)))) (node (node (node (node (lf 1335443) (lf 119856968712216) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 8634004080183119200394) (lf 8855504637150434525356)) (node (node (lf 96216999387275) (lf 113261912113206) (lf 96216999387275) (lf 96216999387275)) (lf 96768768688270) (lf 7852466261) (lf 136905574121688)) (node (node (lf 119307280490633) (lf 126458467762266) (lf 119307280490633) (lf 119307280490633)) (lf 12282388647) (lf 990912328639266970) (lf 3277107)) (node (lf 2214797329) (lf 680003) (lf 1876195) (lf 3178861))) (node (node (node (lf 11208417415) (lf 13087506460) (lf 11208417415) (lf 11208417415)) (lf 90068884532266470469812234) (lf 14832738445) (lf 64329148555315)) (node (node (lf 792721505079378060) (lf 123157785346106) (lf 792721505079378060) (lf 792721505079378060)) (lf 97318524493969) (lf 14564384967) (lf 139104060407996)) (node (node (lf 6107127819) (lf 15705350250) (lf 6107127819) (lf 6107127819)) (lf 33539064487963) (lf 53332555702301) (lf 3440961)) (node (lf 123156108116120) (lf 1026937276964864194) (lf 62129454243881) (lf 3342709))) (node (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 5302231057) (lf 68727329415221)) (node (node (lf 12013723795) (lf 15705071722) (lf 12013723795) (lf 12013723795)) (lf 63225878470707) (lf 123709622509769) (lf 3211535)) (node (node (lf 85835946946058649289785356) (lf 136355146301546) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 846779546229620890) (lf 123709890863261) (lf 3457359)) (node (lf 1482921) (lf 8486466154191170060422) (lf 1925227) (lf 3441023))) (node (node (node (lf 918828891648401546) (lf 15704809578) (lf 918828891648401546) (lf 918828891648401546)) (lf 1433647) (lf 63228026183699) (lf 1990887)) (node (node (lf 1677910035) (lf 133054732320846) (lf 1677910035) (lf 1677910035)) (lf 434197) (lf 9150562459341049888920) (lf 3195173)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 123709823844512) (lf 3490145)) (node (lf 100617059377319) (lf 50033081278475) (lf 68726792478797) (lf 9664503824)))) (node (node (node (node (lf 1543626759) (lf 126454038577176) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 630859) (lf 7584194665)) (node (node (lf 113811198713999) (lf 12214640694) (lf 113811198713999) (lf 113811198713999)) (lf 3288719405) (lf 7852433429) (lf 68726792364093)) (node (node (lf 972861642219094152) (lf 138553095848026) (lf 972861642219094152) (lf 972861642219094152)) (lf 450601) (lf 120410617757850) (lf 3506487)) (node (lf 6509830161) (lf 1728707) (lf 1892455) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 123155772080156) (lf 84122371432583) (lf 84122371432583)) (lf 129205167038635) (lf 5302214727) (lf 1666395641519816754)) (node (node (lf 1543675923) (lf 131953878499386) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 972895731106496662) (lf 3187075)) (node (node (lf 120407060603027) (lf 16242221170) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272303001642) (lf 123709890978005) (lf 3547567)) (node (lf 352291) (lf 12027628456416746422278) (lf 108807456308923179341512744) (lf 3449251))) (node (node (node (lf 13624254603) (lf 13825064995) (lf 13624254603) (lf 13624254603)) (lf 7315365933) (lf 6510206993) (lf 139104933028053)) (node (node (lf 14161436819) (lf 16241942642) (lf 14161436819) (lf 14161436819)) (lf 92487031301390908245950482) (lf 119311441666201) (lf 3211543)) (node (node (lf 86322065875085) (lf 138554572243056) (lf 86322065875085) (lf 86322065875085)) (lf 4094124077) (lf 9298154428528259072156) (lf 3162451)) (node (lf 1876149) (lf 7047028807) (lf 1630362445917470762) (lf 83572547584016))) (node (node (node (lf 1140973575) (lf 16241680498) (lf 1140973575) (lf 1140973575)) (lf 25841409253391) (lf 120410819158163) (lf 1892535)) (node (node (lf 3691175943) (lf 15034138720) (lf 3691175943) (lf 3691175943)) (lf 12148170901) (lf 52233044189267) (lf 3326245)) (node (lf 1812127759) (lf 139100906021021) (lf 123709823844512) (lf 3309923)) (node (lf 127005875364007) (lf 120410416455883) (lf 110016382146554406048989228) (lf 131951059927056))))) (node (node (node (node (node (lf 1138823) (lf 10200834072) (lf 1138823) (lf 1138823)) (lf 8486322021408760414342) (lf 129206375243915) (lf 132507057873069)) (node (node (lf 5301723147) (lf 100067235512366) (lf 5301723147) (lf 5301723147)) (lf 97318524510375) (lf 8929188018558074372242) (lf 8121131097)) (node (node (lf 118207768879239) (lf 16107880560) (lf 118207768879239) (lf 118207768879239)) (lf 1098981675319574676) (lf 12765570287955624935450) (lf 3309867)) (node (lf 1288081172622131214) (lf 499761) (lf 8634112179769926238370) (lf 3178857))) (node (node (node (lf 4765048839) (lf 138548666662936) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 630797) (lf 16175169768)) (node (node (lf 1187857) (lf 133053121708086) (lf 1187857) (lf 1187857)) (lf 3288702993) (lf 14832836821) (lf 139104664527069)) (node (node (lf 1946378251) (lf 131956428636256) (lf 1946378251) (lf 1946378251)) (lf 434201) (lf 53332555816989) (lf 3473723)) (node (lf 6509830173) (lf 1679555) (lf 1612345298024710182) (lf 3539313))) (node (node (node (lf 110512261177481) (lf 131951865233436) (lf 110512261177481) (lf 110512261177481)) (lf 6862972516324592599178) (lf 13893189830) (lf 134706483585203)) (node (node (lf 5570256915) (lf 1753283) (lf 5570256915) (lf 5570256915)) (lf 1080961228892078224) (lf 66526963769417) (lf 3326211)) (node (node (lf 120409073868939) (lf 128658296356966) (lf 120409073868939) (lf 120409073868939)) (lf 103916399648923) (lf 121510733455517) (lf 3293509)) (node (lf 1466531) (lf 127008023060679) (lf 132506789404841) (lf 3416479))) (node (node (node (lf 13624369291) (lf 14631067738) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 6510157841) (lf 9150688575524852891828)) (node (node (lf 117108257235091) (lf 119860592590926) (lf 117108257235091) (lf 117108257235091)) (lf 133603213631667) (lf 136904298930377) (lf 3490077)) (node (lf 121508719763613) (lf 68723570860061) (lf 778319) (lf 3359067)) (node (lf 56628540153895) (lf 13490512009) (lf 129758144512170) (lf 100065222246416)))) (node (node (node (node (lf 1204363) (lf 13087473688) (lf 1204363) (lf 1204363)) (lf 401449) (lf 129207314768011) (lf 139104396091565)) (node (node (lf 43433863536647) (lf 102266795671606) (lf 43433863536647) (lf 43433863536647)) (lf 792729753094504590) (lf 5973385299) (lf 16712114393)) (node (node (lf 1253401) (lf 123159932829786) (lf 1253401) (lf 1253401)) (lf 3691307031) (lf 121510733373595) (lf 3522863)) (node (lf 2214830097) (lf 1597507) (lf 860261) (lf 3359083))) (node (node (node (lf 10134610055) (lf 100066027552796) (lf 10134610055) (lf 10134610055)) (lf 58827831861259) (lf 15906480331) (lf 16175136944)) (node (node (lf 6493974569610265067656) (lf 113262180548666) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91882494582086001678942224) (lf 14832803989) (lf 139104597410012)) (node (node (lf 3959644179) (lf 15435874405) (lf 3959644179) (lf 3959644179)) (lf 11511308763640348606488) (lf 68725987057749) (lf 3350935)) (node (lf 123705863938193) (lf 1745101) (lf 1908841) (lf 3473779))) (node (node (node (lf 1006739467) (lf 12214255651) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 13893157006) (lf 66528306159701)) (node (node (lf 12013707411) (lf 1876163) (lf 12013707411) (lf 12013707411)) (lf 63225878454323) (lf 123709622509781) (lf 3514795)) (node (node (lf 981886983818403978) (lf 138553901154406) (lf 981886983818403978) (lf 981886983818403978)) (lf 103366643826858) (lf 139103322218709) (lf 3195211)) (node (lf 1417379) (lf 127007486173319) (lf 9150666052579048063176) (lf 3359103))) (node (node (node (lf 112709673787531) (lf 15435874339) (lf 112709673787531) (lf 112709673787531)) (lf 12684992653) (lf 1728595) (lf 2040039)) (node (node (lf 954862087250813074) (lf 126457662455886) (lf 954862087250813074) (lf 954862087250813074)) (lf 434227) (lf 9150593986187843240136) (lf 3490079)) (node (lf 6936696433977169445004) (lf 8389107757) (lf 12986944728738600517664) (lf 3318163)) (node (lf 56628540137479) (lf 1663051) (lf 68727060930667) (lf 14362476560)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 11342766217) (lf 8634058123378647646346) (lf 9298226494919463764140)) (node (node (lf 113809185431691) (lf 14362787894) (lf 113809185431691) (lf 113809185431691)) (lf 96768768655502) (lf 5973385237) (lf 2072701)) (node (node (lf 720660063086346376) (lf 128657491050586) (lf 720660063086346376) (lf 720660063086346376)) (lf 12282290327) (lf 120960977617050) (lf 3309875)) (node (lf 270361) (lf 811075) (lf 1908965) (lf 3244397))) (node (node (node (lf 13355901063) (lf 113260167282716) (lf 13355901063) (lf 13355901063)) (lf 102816082665643) (lf 15906480269) (lf 64329148424243)) (node (node (lf 792721505079378056) (lf 12483076154) (lf 792721505079378056) (lf 792721505079378056)) (lf 132503030849705) (lf 14430134471) (lf 1139544861982818492)) (node (node (lf 6107389979) (lf 16107044965) (lf 6107389979) (lf 6107389979)) (lf 33539064422427) (lf 68725987057693) (lf 3473729)) (node (lf 123156108116112) (lf 1630279) (lf 66527500755017) (lf 3252619))) (node (node (node (lf 5033385995) (lf 1597475) (lf 5033385995) (lf 5033385995)) (lf 4094042157) (lf 6510207049) (lf 112434676557187076642734132)) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (lf 63225610002451) (lf 136904298930391) (lf 3244303)) (node (node (lf 85837127663781805736280084) (lf 138554169589866) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 102816283967642) (lf 139103322218653) (lf 3490127)) (node (lf 1876137) (lf 1646665) (lf 59930565173323) (lf 3473791))) (node (node (node (lf 918828892453707914) (lf 16107044899) (lf 918828892453707914) (lf 918828892453707914)) (lf 26941189349415) (lf 12470404363979179180050) (lf 1990871)) (node (node (lf 1677910023) (lf 136353267253326) (lf 1677910023) (lf 1677910023)) (lf 958517) (lf 9150593986187843141784) (lf 3227941)) (node (lf 8117414155484147122316) (lf 139100906021045) (lf 123709823844512) (lf 3514795)) (node (lf 96218610196615) (lf 58829174300683) (lf 68726792478765) (lf 15369109520)))) (node (node (node (node (lf 2617368583) (lf 128653061865496) (lf 2617368583) (lf 2617368583)) (lf 1044931881915957384) (lf 6241755211) (lf 62129722695729)) (node (node (lf 113811198697611) (lf 15369420854) (lf 113811198697611) (lf 113811198697611)) (lf 3288719401) (lf 14564368595) (lf 1711436585663037532)) (node (node (lf 972865490711134344) (lf 15033213024) (lf 972865490711134344) (lf 972865490711134344)) (lf 450585) (lf 1810525) (lf 3522871)) (node (lf 794657) (lf 1859779) (lf 56631493189671) (lf 3375473))) (node (node (node (lf 92919001325703) (lf 10469810204) (lf 92919001325703) (lf 92919001325703)) (lf 102816082649227) (lf 5302214671) (lf 1666395641519685682)) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (lf 797232803100295312) (lf 1777753) (lf 3195139)) (node (node (lf 102814874558603) (lf 16643981413) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272303001626) (lf 123709890977997) (lf 3178821)) (node (lf 417827) (lf 12027736542807803314182) (lf 108807751456828358694338600) (lf 3187075))) (node (node (node (lf 10403045515) (lf 13825761358) (lf 10403045515) (lf 10403045515)) (lf 7315234829) (lf 7583948817) (lf 139104933028021)) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102816619602099) (lf 136903762043033) (lf 3293463)) (node (node (lf 103914386186389) (lf 136355683172466) (lf 103914386186389) (lf 103914386186389)) (lf 4094124061) (lf 6510338139) (lf 3277139)) (node (lf 1026919682631073954) (lf 729161) (lf 1630362445917274154) (lf 85771570872336))) (node (node (node (lf 3154255887) (lf 16643981347) (lf 3154255887) (lf 3154255887)) (lf 1360113478899417126) (lf 133605361377491) (lf 1761463)) (node (node (lf 10256632912558071889926) (lf 1753189) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 16443154611) (lf 51133398278171) (lf 3162407)) (node (lf 6375563279) (lf 139100905971869) (lf 1859683) (lf 3342691)) (node (lf 127005338427527) (lf 129206509478091) (lf 110016824868412175078228012) (lf 133050571571216))))) (node (node (node (node (node (lf 1204359) (lf 10939990040) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 129207314800843) (lf 139104127639757)) (node (node (lf 43433863536651) (lf 14362722350) (lf 43433863536651) (lf 43433863536651)) (lf 97318524510351) (lf 8929206032956583854226) (lf 8121032793)) (node (node (lf 118209782161559) (lf 16242098290) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 12765570287405265141786) (lf 3326251)) (node (lf 1288081172219478030) (lf 499745) (lf 8929260084949279064226) (lf 3211625))) (node (node (node (lf 9597689991) (lf 10469269532) (lf 9597689991) (lf 9597689991)) (lf 32438747488267) (lf 7315628109) (lf 132506990739632)) (node (node (lf 79724190736521) (lf 136351656640566) (lf 79724190736521) (lf 79724190736521)) (lf 7583703085) (lf 16443449557) (lf 139104664527037)) (node (node (lf 3959660571) (lf 133055940280416) (lf 3959660571) (lf 3959660571)) (lf 991285) (lf 68725718605909) (lf 3506491)) (node (lf 6509830161) (lf 1745091) (lf 15638257863) (lf 3359091))) (node (node (node (lf 900812294115631238) (lf 133051376877596) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633859947400709554314) (lf 113813011087502) (lf 1099011914909499570)) (node (node (lf 5570453523) (lf 14631329882) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 53332287234073) (lf 3350935)) (node (node (lf 837755303000948874) (lf 131956831289446) (lf 837755303000948874) (lf 837755303000948874)) (lf 103916399583387) (lf 139103053766861) (lf 3342661)) (node (lf 1859747) (lf 118210990497927) (lf 136905372803273) (lf 3441021))) (node (node (node (lf 13624500363) (lf 15033172003) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 7584096273) (lf 9298262528114529304756)) (node (node (lf 99516339626131) (lf 123159127523406) (lf 99516339626131) (lf 99516339626131)) (lf 133603213598867) (lf 123709622395033) (lf 3359007)) (node (lf 121506572181645) (lf 4094074909) (lf 1843297) (lf 3391835)) (node (lf 30239724199943) (lf 15638143177) (lf 129758144315562) (lf 102264245534736)))) (node (node (node (node (lf 1335435) (lf 113259898847256) (lf 1335435) (lf 1335435)) (lf 7046832169) (lf 8634058124478226456770) (lf 132507057627309)) (node (node (lf 5301985295) (lf 12214362166) (lf 5301985295) (lf 5301985295)) (lf 96768768688294) (lf 6241820755) (lf 16712016089)) (node (node (lf 84122774184073) (lf 14630559834) (lf 84122774184073) (lf 84122774184073)) (lf 30239992635415) (lf 120410684874907) (lf 3211569)) (node (lf 270365) (lf 581699) (lf 893029) (lf 3391851))) (node (node (node (lf 11208351879) (lf 102265050841116) (lf 11208351879) (lf 11208351879)) (lf 90067113590792198824411146) (lf 13758980237) (lf 132506990739632)) (node (node (lf 720655664502898824) (lf 14362820666) (lf 720655664502898824) (lf 720655664502898824)) (lf 97318524526737) (lf 119311441748167) (lf 139104597409980)) (node (node (lf 6107127827) (lf 15436914790) (lf 6107127827) (lf 6107127827)) (lf 1531963) (lf 53332555767837) (lf 3375425)) (node (lf 123705863905425) (lf 1876173) (lf 66528037642343) (lf 3277173))) (node (node (node (lf 2885804043) (lf 12215148598) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 113813011087502) (lf 66528306159669)) (node (node (lf 14161191059) (lf 15436636262) (lf 14161191059) (lf 14161191059)) (lf 63225475784723) (lf 136903762043093) (lf 3547567)) (node (node (lf 981886983751221386) (lf 131957099724906) (lf 981886983751221386) (lf 981886983751221386)) (lf 103366643826842) (lf 123709890928797) (lf 3244363)) (node (lf 1482915) (lf 8486466157489772093634) (lf 9150666052579048063144) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 15436374118) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 63228026200147) (lf 2040023)) (node (node (lf 954862087519248530) (lf 128656685744206) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094074931) (lf 8265118743802991411352) (lf 3522847)) (node (lf 8117288054694580748428) (lf 8389107741) (lf 123709890961569) (lf 3375457)) (node (lf 88858040197222780681601030) (lf 50033081294923) (lf 62129722712141) (lf 119856431841296)))) (node (node (node (node (lf 873787397950750854) (lf 10201374744) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637749927) (lf 8634058124478159274122) (lf 9298240007367613317292)) (node (node (lf 96216999387271) (lf 119858981978166) (lf 96216999387271) (lf 96216999387271)) (lf 96218677297294) (lf 7852499029) (lf 68727329366109)) (node (node (lf 7969714099905612644488) (lf 131956025983066) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 100617260679318) (lf 120960977551514) (lf 3326259)) (node (lf 6509830169) (lf 1630403) (lf 1941733) (lf 3309933))) (node (node (node (lf 13356032135) (lf 14362574876) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 1062970472097464460) (lf 63228563054643)) (node (node (lf 792721505079361672) (lf 126456320278586) (lf 792721505079361672) (lf 792721505079361672)) (lf 132503030849681) (lf 118211661586583) (lf 3129438)) (node (node (lf 85232590957988797898440714) (lf 16108003440) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 32439015923739) (lf 68725718491165) (lf 3506497)) (node (lf 1335331) (lf 56630151028807) (lf 66527500754985) (lf 3375481))) (node (node (node (lf 5033517067) (lf 1335363) (lf 5033517067) (lf 5033517067)) (lf 3288702989) (lf 5302198289) (lf 139104933028083)) (node (node (lf 12013756563) (lf 16107724912) (lf 12013756563) (lf 12013756563)) (lf 63225878437907) (lf 123709622509721) (lf 3178773)) (node (node (lf 85837127663781805736280076) (lf 133057014022256) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1548349) (lf 139103053717661) (lf 3260753)) (node (lf 1482925) (lf 598087) (lf 58830516477995) (lf 3506559))) (node (node (node (lf 1171471) (lf 16107462768) (lf 1171471) (lf 1171471)) (lf 26941189349391) (lf 120410953392339) (lf 1990839)) (node (node (lf 3691192343) (lf 138552290541646) (lf 3691192343) (lf 3691192343)) (lf 7852236853) (lf 9150593986187708924056) (lf 3260709)) (node (lf 8117414157133615890572) (lf 103916399599773) (lf 15101296800) (lf 3539297)) (node (lf 127005338443943) (lf 99739700883462732043010058) (lf 68727060930637) (lf 126453501706256)))) (node (node (node (node (lf 4764852231) (lf 131951596797976) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 7315497035) (lf 7584194609)) (node (node (lf 113811198697607) (lf 126456051843126) (lf 113811198697607) (lf 113811198697607)) (lf 3288719377) (lf 14832804051) (lf 1711436585663037500)) (node (node (lf 972865490711117960) (lf 15369764960) (lf 972865490711117960) (lf 972865490711117960)) (lf 991287) (lf 53332555817045) (lf 3211577)) (node (lf 2214830105) (lf 696397) (lf 1612345848116297798) (lf 3408241))) (node (node (node (lf 110511187370119) (lf 15369207836) (lf 110511187370119) (lf 110511187370119)) (lf 129205167055019) (lf 5302181903) (lf 1666395090623021106)) (node (node (lf 3422740499) (lf 138550948364346) (lf 3422740499) (lf 3422740499)) (lf 1080961229026328744) (lf 66526963769429) (lf 3227907)) (node (node (lf 120407060603019) (lf 16644874360) (lf 120407060603019) (lf 120407060603019)) (lf 1414163272302936090) (lf 139103322218715) (lf 3195205)) (node (lf 811043) (lf 118211393167559) (lf 108807751488355205353373736) (lf 3219847))) (node (node (node (lf 11476787339) (lf 1753123) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 7584096333) (lf 139104664330421)) (node (node (lf 10182981059645284720658) (lf 16644595832) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 102816485367955) (lf 136904298930389) (lf 3244315)) (node (node (lf 121506572230805) (lf 138554706460786) (lf 121506572230805) (lf 121506572230805)) (lf 8389107771) (lf 794719) (lf 3293523)) (node (lf 1368103) (lf 860233) (lf 1630361895557480490) (lf 9663963152))) (node (node (node (lf 5301739535) (lf 16644333688) (lf 5301739535) (lf 5301739535)) (lf 1360113478899417102) (lf 120410953375891) (lf 1117025763931635894)) (node (node (lf 100615582834835) (lf 1876182) (lf 100615582834835) (lf 100615582834835)) (lf 12685058197) (lf 50033349713947) (lf 3211559)) (node (lf 1288047087359016974) (lf 139100905906333) (lf 63229100089443) (lf 3359079)) (node (lf 6715398561535624495238) (lf 113813212455051) (lf 110016824881924623227781164) (lf 136349106503696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f8a4b1c58f0bf9 0x23d23f1c2ab0542 0x259e494896588b2 0x25a61c783950b3d) (w 0x25ae0dc81bf0b41 0x1dfa4b6c07d04fd 0x1f3c373477f8f9e 0x112a4b7c72f0dcf)) (q (w 0x16bc494497180be 0x1f3c39749739242 0x25de4b7838a92eb 0x6744bcc1350301) (w 0x25ee48c88bd0aba 0x1ce24bec09b0895 0x1eec3dc47398d9e 0x22ca4bfc7330f73))) (q (q (w 0x136c1d94981826a 0x26163e787089307 0x1ada4c3c5af0d11 0x1f324c4c6d10f9a) (w 0x1adc3b7898b8f9e 0x167c3bf87b6931b 0x1c824c7c5af130e 0x119c3fb47218f9e)) (q (w 0x1db437c4991928e 0xe844c9c1c90e8a 0x1e0e3658782932b 0x262c3db49978b4a) (w 0x1c224c5c9870d6e 0x101c288470992ea 0xe641ce85e29333 0x26761da84449337)))) (q (q (q (w 0x1e724cfc3c90889 0x17422549a18f9e 0x269620485171347 0x1bba4d3c3fd0895) (w 0x26422646ef8d9e 0x1bd43da87949353 0x8fc14b45fd8bfa 0x26b60f4827c9357)) (q (w 0x1b343ebc7d70d6d 0x1e8c37549af8dda 0xed422746eb8e16 0x26ce1ae88449363) (w 0x26d603b83b50899 0x6744dbc1350305 0x26ee114827e9373 0x26f60ce81990fe1))) (q (q (w 0x26fe0e282e7002d 0x270647c83c91225 0x1bc4388c7bd0e21 0x12216dc1c905b6) (w 0x1c8439740498052 0x271630086249387 0x6124e3c6010bc5 0x1dc24b7c38b12de)) (q (w 0x15e24e4c7c30f8a 0xdec1a749cb89d2 0x23144308016939b 0x1b4636887c0939f) (w 0x1cdc3b9c7750ee5 0x1d4e3d187528e6f 0x1c623aac7750ea9 0x1f1439846c98d92))))) (q (q (q (q (w 0x1f3c3b247198f86 0x1c9a4e8c76f0ecb 0x1f1439149d38d9a 0x274e4e987688e47) (w 0x21964638865002d 0x275644188e1002d 0x21a643488c9002d 0x214e4558853002d)) (q (w 0x15da3e9c7d30d6d 0x139c27083b30aa2 0x15341d949d78af2 0xfec28b49d98aa2) (w 0x13444c149db8a8e 0x277629f85769307 0x52a4efc6cb0e15 0x51a0a5c14d001a))) (q (q (w 0x238a0a6c011002a 0xe6c28849e18aca 0x166435649e38732 0x213c00b49e58b2e) (w 0x1e8c3ea484f9122 0xa04385c6b70e16 0x1c36367870c93cf 0x22544f4c31f1211)) (q (w 0x27b62a383b293d7 0x1bb24f7c7c50f85 0xc7c49446cd8d9a 0x1bca4f8c8990ddb) (w 0x27ce0e4871f0f7e 0x218647f886103b9 0x1aba4fac73d0741 0x7724fbc5970b32)))) (q (q (q (w 0x1bea441c9431106 0x264a363c1c90d8e 0xe2a179c3a105e6 0x17f40e446fb8e6e) (w 0x1cde2c185e48bfb 0x11324c9c7c50ecd 0xefc22649f98792 0x24142e0890093f7)) (q (w 0x12b40b480ee93fb 0x184050416985fe 0xf4a256c44d088a 0x10ac1d949ff872e) (w 0x28062bb84450732 0x1442501c56311f1 0x7ec14b4a058812 0x113422583d300ce))) (q (q (w 0xd744254a07813a 0x25d43e64a0986be 0xdbc3e6c6b70716 0x22dc1ae884092eb) (w 0x28362b189189417 0x23d2507c5af0b45 0x27cc1964a118aca 0x217400b49f3927a)) (q (w 0x157c47d485d9182 0x28562bf89229427 0x243250bc2fb01dd 0xa4a50cc83b0252) (w 0x61250dc09d047a 0x80a375c2810dd6 0x49c42042038382 0x26bc0c24a1d916e)))))) (q (q (q (q (q (w 0x28861f3862c943f 0x2432511c6cb0f41 0x289641d892b0a56 0x1edc513c7cf0f19) (w 0x28ae1e6844c9453 0x1eaa516c5ad0c59 0x26843c647ab8f76 0x1e9a3c6c5db0c42)) (q (w 0x17ac31547cf8f9e 0x28be2f586269343 0x12ea518c3cb0899 0x1112519c3970736) (w 0x244a51ac3970732 0x1f0251bc89703d2 0x28ee2ec8a39944e 0x18ec35086d10f4d))) (q (q (w 0x2412368c2d306ca 0x18ac48247a788ce 0x185251ec5eb0bda 0x19d44a44a3f8b2e) (w 0x19cc4834a418cf2 0x1132339ca411202 0x270c19e4a41806a 0x290e3de86b89387)) (q (w 0x29160e480030de2 0x1ea2523c2230456 0xa6431547a98f8a 0x292e11482829493) (w 0x284c33e866f13e1 0x293633c89089427 0x19bc4804a4f9296 0x294e5278a518cda)))) (q (q (q (w 0x18b252ac31f12a5 0xfb42ec4a578b92 0x19ac337890694b3 0x297633a890894b7) (w 0x241a52fca5b12ba 0x298e44a8a618cee 0x298c33e86751149 0x9fc384838a94c7)) (q (w 0x284e2af8a128e13 0x1ae635d86b90005 0x113235dc4090895 0x192c31e4a65806e) (w 0x29a612f824894cf 0xa52535ca65052d 0xa5a534c29714d2 0x29a653481c10386))) (q (q (w 0x29b618e831f1045 0x222a100c1c10401 0x2212537c8bd0452 0x28e42ef4a71863e) (w 0x29ce1fd844e9473 0x1a82367c6cf0e51 0x19bc47a47298c96 0x169253bc8e314eb)) (q (w 0x164c2c34a7983d2 0x1942f44a7b838e 0x1842f44a7d80c6 0x119c4784a7f80be) (w 0x2a0e30085e49503 0x1ab2365c6cb0e69 0x1b2c3d047358c92 0x1e8630086ac8d97))))) (q (q (q (q (w 0x237a542c7a70fd9 0x19ac2c34a87863e 0x19ec2c34a898cda 0x150c4f64a8b8cee) (w 0x146a546c51113db 0x1112547c14308fe 0x129c3324a91877e 0x260c08084ba9527)) (q (w 0x17ac39a4a95802a 0x50c28a47358c72 0x1e463d18790952f 0x1e8e35983010d59) (w 0x2a66132826b0525 0x2a6e13082670525 0xcf254ec2130525 0x1f143c74a9f85a6))) (q (q (w 0x2a8625084848f1f 0x2a8e529857f14bd 0x1892552c6cf0675 0x17ac2ec4aa78b86) (w 0x2aae14c862c9553 0x146a556c4ab0d65 0x1d6a557c3990736 0x2ac639e875b8f7a)) (q (w 0x23da559c3a108ea 0x14fc2b84ab58c96 0x2ae6203851a956f 0x2226444829f0ff5) (w 0x222255dc2730542 0x17b435147e38fc6 0x2af610f83549113 0x15c255fc49d0ae1)))) (q (q (q (w 0x1e02560c49d093e 0x14f41d947818f76 0x2b0e29e85108f77 0xb12562c4a50765) (w 0x86c2e84ac783ae 0xeca564c6250c56 0xeca565c4cd09a6 0x2b2c25d4acd89ca)) (q (w 0x15c2567c42b0a12 0x14ec3dd4ad19596 0xb0c0e882c095a7 0xb0e39a85d88583) (w 0x177239aca3b0d45 0x201c00b4a3b8f22 0x290c39e4807901a 0x291239ec3a10006))) (q (q (w 0x19a2164c2c905a2 0x5a168c6a90602 0x13cc2bc41cb8396 0xd52334c3a9075a) (w 0x129c35646a985ca 0x23e409588369487 0x16162c9858495ab 0x1160ea80450765)) (q (w 0x111237dc6fb0ad9 0x14fc3584ad7880e 0x10a412e899495b3 0x1a8c19383290936) (w 0x1f040aa81570d42 0x10ac28a44298dc2 0x1f14374449b8a36 0x26364c6856c95b7))))))) (q (q (q (q (q (q (w 0x140456ec9930fa1 0x19e42c34adf8d6e 0xfcc39e45878cea 0x4a421443ef87de) (w 0x104a1f9c18f06de 0x10a628a851100ca 0x2b8617e86450cc9 0x18fa30ac4310c29)) (q (w 0x1a22571c5df066e 0x1762572c5ad0c92 0x17043164ae78bda 0x1d9e56d876695d3) (w 0x2b6e09a850512f2 0x2bae27384e10765 0x2b32576c2991459 0x4a428244df89be))) (q (q (w 0x9ac30a4acd87e2 0xd32577c62d0c4a 0x602578c2fd0602 0x148c2824af3824e) (w 0x2a7654e829695eb 0x2bde226802f0959 0x15b24d1c0651345 0x6024e8c50313a2)) (q (w 0xd5c1a84af9935e 0x2bf603f8a1e95f7 0x1a2224c0770891 0x11541d04aff80d6) (w 0x14744c64b018e8e 0x2c1610982029607 0x25e2583c4bd0af5 0x1f4435b4b09935e)))) (q (q (q (w 0x2c2e29a898c8fa3 0x1f0e3e187c50fa1 0x148c4c64b0d8d3a 0x1d1e3a383a0961f) (w 0x1f62588c1af0af1 0x1adc1a08b138d9e 0x1c7639d871c962b 0x1cee22580310889)) (q (w 0xf4a58bc1890aed 0x15c21e9c4450e76 0x10c42b84b1989aa 0x2c762d7859e9637) (w 0x179a3a0c7410741 0x2b0a58fc21f07da 0x4d42824ac38802 0x2c8e30d859e9643))) (q (q (w 0x1ada3a2c7450741 0x82c2df47d58faa 0xe82105c59f0b4a 0x1dd43b44ab19562) (w 0x2c960a2851a8ed3 0xcf4589cb130d6d 0x1adc56e8502964f 0x15dc252857895bb)) (q (w 0x2cae2d686269653 0x60a596c5c10c49 0xe7453d4b2f80fe 0x12610a804894f7) (w 0x161250bc0cd142d 0x7040ff4585838e 0x19862cc866083ff 0x1992241c39b0905))))) (q (q (q (q (w 0x166433346658b32 0x16260e385888ccf 0xba21e7c397079d 0xe6c24342e9838a) (w 0x9160e18244890f 0x91a124c1c30491 0xe6420842478386 0x12161cd84848823)) (q (w 0x812244c39b0911 0xe5c1e842058382 0x198e2cc866287a3 0x184a20ac3990829) (w 0xe6420946138b2e 0x103e1cc840e8827 0x173a20bc399082d 0x16542e645cf8b2a))) (q (q (w 0x185e2cb86168b9b 0x1742308c5970c21 0xe6c55045d18b2a 0x2a4e2cc8a929543) (w 0x2a2a544c1c71511 0x16645704a8b838e 0xb4625582d095c3 0x8c22c3c1c70b0d)) (q (w 0x16342dd42318376 0xef61c783bc8b77 0xfda1fcc39107f1 0x6ec11943f78722) (w 0x16f62c685bc8467 0x19522dfc58d0b7d 0x6f416c46558b22 0x7be0dc81ee85b3)))) (q (q (q (w 0x17ea2ffc58f0bfd 0xe4c23a45fb8b1e 0x8be0dd822e88eb 0xeea0f8c1b903e1) (w 0x6fc2c043bb871e 0x25e62b189788b03 0x26e257ac55d15e9 0x6f416d49b98abe)) (q (w 0x27ce43e89f285b7 0x291a503c011140d 0xe441f74a478376 0xfbe1cc8ace8723) (w 0x2742567c55d161d 0x1b0c00149d18aba 0x1b1636280028d87 0xa35ec6bd0005))) (q (q (w 0x1b0400146bf8d7e 0x1b0637881c88007 0x722378c6f30391 0x1bdc0e446f38dea) (w 0x72637c81c88deb 0xe8237bc73f0741 0x1f6435b43a18e86 0x1b8e3e286e28d6f)) (q (w 0x1de2372c7750dc9 0x1ef436c46f98f7a 0x1bf63de86fc8db3 0x1d32380c7bd0e01) (w 0x1efc35e473f8f7e 0x1bc63df86f08d7b 0x1afa37bc7bf0ded 0x1ed437946bf8f6a)))))) (q (q (q (q (q (w 0x1d063da87408de7 0xa3a1c79b0ead 0x1e6c37a40038f36 0xe863cd83a08deb) (w 0x1d7a36ec76d0db9 0x1db43b1474d8eda 0x1b0e3b686c28eaf 0x1c1a3a2c76d0e89)) (q (w 0x1cb438b47078e5a 0x1b1639686c48e2f 0x5a0e0c1c1002d 0x71c00b41cf839e) (w 0x6de0db8016838f 0x5a0e1c1c3002d 0x73400b41c5838a 0x1cb642b8016839b))) (q (q (w 0x5a3afc86b002d 0x21ec00b476390de 0x1dd643b80168edb 0x5a3bcc829002d) (w 0x21cc00b479b90fe 0x5e3f080168f6b 0x772004c00903b9 0x4c0ee400f801e)) (q (w 0x77642c81dc8027 0x16062c583950b01 0x16222c2c39d0b09 0xe7454445898b26) (w 0x1efe1ce8a8a8f7b 0xb423e2c4a115c1 0xe742c342d18b32 0x71e1ce81c68b0f)))) (q (q (q (w 0x1cb20dbc855036d 0x232c3af472d871a 0x77646681dc8ebf 0x1db23b1c8cf0ec5) (w 0x235c3ba476d91b6 0x1de641987788eeb 0x1ed23cdc8df0f35 0x1fa400b47b591a6)) (q (w 0x1f662b18ada802f 0x18b23f0c005140d 0x28fc13581d10ba2 0x1a7a42bcac91053) (w 0x27bc3108859870a 0x21ae3ea87d11446 0x21be00780090389 0x1f42439c51d0aed))) (q (q (w 0xfc456f48779326 0x21fe218862a90f7 0x2652466c3dd1329 0x1c5246dc5b50b6e) (w 0x18c1234a078e9a 0xd3c13082469513 0x3406c8a8b86aa 0x2b7e4c4872e95b7)) (q (w 0x2b22570c3fb07a5 0x18420a4b0f8c16 0x28fa598c44d088a 0x2cce312862d04d6) (w 0x2cd6358826f0c25 0x112a59bc36d0d8d 0x14ac5664b3987da 0x2cf60d685769677))))) (q (q (q (q (w 0x17c1234b3f8aa6 0x2d0e23685149683 0x1a821c8c4730721 0x19bc4434b458f86) (w 0x18e42ea869c968f 0x11322eac9ef0a02 0x2d26030800513fe 0x2d361e98b4b882a)) (q (w 0x1ac25a7c6350d41 0x99430b4b518942 0x2d562f185e916a7 0x2b9a5abc02f0381) (w 0x192c2bf89871452 0x2d66023811a9453 0x17e62fc85f71329 0x196c59acb350d59))) (q (q (w 0x2d7632d86ac96b7 0x140a5afc40716a9 0x1aca5b0c1290a56 0xc043324b638602) (w 0x5cc06580ec8603 0xc043594b6582ee 0x10ac2f143018d5a 0x176412985fe96cf)) (q (w 0x1a2410885ba96d3 0xfc42bf85d88b77 0x155c2ac83b296d7 0x18ac13386b296db) (w 0x2dc6363879896df 0xc04521c4a51485 0x2dd62f6869c96e7 0x1a74350825b0bf5)))) (q (q (q (w 0x2de63ca85fa96ef 0x29c25bdc6791591 0x222e443888b0cfa 0x178a538c3e30c49) (w 0x10b420945838b06 0x2dfe18582d896fb 0x18ec31c80c708e9 0x180c20085e29703)) (q (w 0x2e1621780ae9707 0x1076213841d0bb1 0x15b25c3c6c70f15 0x2dda5c4c6a11392) (w 0x2e025bbc7450f2e 0x192c5ba4ab19562 0x2e2e17e866496eb 0x2e361aa8379048d))) (q (q (w 0x19163588645069d 0xba25c7c141069d 0xd541a88b9185f2 0x2e561f389c49727) (w 0x2e5e121813d06a1 0x2e6628b80d90909 0xeb429e84011586 0x2e761f38b329737)) (q (w 0x1a825cfc35f0f99 0x14ac1f94ba18d0a 0x2b6e06d8ada87e7 0x17a42f1823b0c2d) (w 0x15ce26b85729747 0x18f2517c5ad145d 0xc025d2c51508da 0x104c28b4ba78c16)))))))) (q (q (q (q (q (q (q (w 0x121400680d91753 0x3240774bab8852 0xeca064c11d023e 0x2d4a077c5490a8a) (w 0x2d4e2f185e90862 0x2eb637987030461 0x144a5d7c6970bb1 0x182c3564bb1895e)) (q (w 0x11b41f682c29767 0x1892161c5150a2e 0x180c2f14bb58c06 0x2ee62e383b2976f) (w 0x136626c84cf0765 0x138e27584e30765 0xe2a5cccb990a21 0x2ebc5c04bbb86be))) (q (q (w 0x1aca21dc20b0876 0x1ac25d7c60906f2 0xba25dec65d06ea 0x2efe1a6835101ae) (w 0x2f063608701045d 0x2f0e3e987ab0c71 0x4725e2c5ad0b45 0x2d1c4454bc78082)) (q (w 0xe4623783909117 0x1ac25a3c2b90c5d 0x17ac3574bc984de 0x2f3607b81809797) (w 0x2f3e218842d0a21 0x11125e8c60d0d5d 0xfb44ce4bd387fa 0x2d4c1d68b98933b)))) (q (q (q (w 0x12745cc4bd596be 0xf841e94bd79332 0x12744cc4bd9888a 0x267e1fd899e97b7) (w 0x9125eec3fb1731 0x1bc43874bdf84ca 0x102422242ad855a 0x2d6e5ad83b28e1f)) (q (w 0xeca5f0c3ad17b9 0x2f525aec9ed16ba 0x3bc28b4bd5880e 0xecc303830097c7) (w 0x1a742118b7697cb 0x25c64b885e896ef 0x12945ed4be78816 0x1f163e286b497b7))) (q (q (w 0x3725dbc3fd176d 0x1bdc3a44be981ca 0xa9c15486c697d7 0x16dc0f285a097db) (w 0xb6e17682da83cb 0x11325f7c3b50b3d 0x10ac5624bf180ee 0x2fce205844a958b)) (q (w 0x2fd624081430a35 0x2cca5fbc42d0c49 0xeca5fcc3b30b8e 0x290e3008b951486) (w 0x2fee1d483ad09d9 0x20a25fec3bf1661 0x2fdc5994829885a 0x20a64148ac897ef))))) (q (q (q (q (w 0x14525ffc6010c55 0x1c4c16c4c01868a 0x30162d68b329807 0x177a603c3df0b3d) (w 0x1edc3444c09845a 0x2e9e1d68ba69817 0x184a0ffc21303fd 0xf0c2264c0d875a)) (q (w 0x30464e9833e981f 0x2cc25f2c9d917c9 0x1c5c3a34c1387c2 0x13944ec4c1585b2) (w 0x1ac2272c5790aee 0x1b3c19f46598cb2 0xecc2188624982f 0x189434886ac9833))) (q (q (w 0x36c2424c1b8c16 0x307e13586ae983b 0x20b2610c45f0e8d 0x148c29288a906f6) (w 0x309611e83509847 0xbca613c4591125 0x83412b8425092a 0x2262179c15702aa)) (q (w 0x229a212c8a308b2 0x8fc1aa44958656 0x1e362f6878c9853 0x228a615c21f0525) (w 0xbd43504c2d984e 0xa743604c2f86d2 0x4cc3614c318536 0x153c1d94c33825e)))) (q (q (q (w 0x108c2ff454f8aa6 0xa6c14e81c8986b 0x30e61fe897c986f 0x30ee1a882f906a9) (w 0x2274009800f109d 0x30fe19486c6987b 0x7fa620c14106a1 0x30f20ffc02f0512)) (q (w 0x25c14a4c3d8012 0x311611f83509887 0x113a623c2b10525 0x12742414c49813a) (w 0x2a7410282969897 0x313e17c86b0989b 0x2f5a628c037052d 0x12943dd4c53880e))) (q (q (w 0x145c06c85108f77 0x129424e851498ab 0x1794216841098af 0xeac27a4c598bd2) (w 0x191428a44f189e2 0x13d62a5814106f6 0x2baa322c89d1879 0x4e40b84c3d967e)) (q (w 0x317604d829498b7 0x1742073c0e718b5 0x169c1f183d30cde 0x5cc06581768b4f) (w 0x317e10b820498b7 0x318604c8095109d 0xd32631c1f7051d 0x1ca632c35101ae)))))) (q (q (q (q (q (w 0x319e0b7817104da 0x31a609485630305 0x19921e0c3c10765 0x2052635c6410942) (w 0x31b618e89f109ba 0x14524d4c3cb1351 0x2e744144c6f93da 0x31ce2f585da98e3)) (q (w 0x1d3a63ac2fd05d1 0xac4315474f8de6 0x168413a85da98ef 0x288c3c187910c42) (w 0x31ee573892a98f3 0x71263ecc790f91 0x17d434f4c7f81a6 0x320e22e87f09903))) (q (q (w 0x2e4a642c24f1489 0x70414b4c87847a 0x19c6264c898386 0xf26226844b0792) (w 0x68e1ae81a30715 0x2262645c0e10231 0x10c430b4c6d98da 0x17a45ef85e2991b)) (q (w 0xd742a5883697bf 0x32461da85a4991f 0x324e0f581e31489 0x1b0264ac57f0c71) (w 0x2fac1dd4c978e02 0x16b42d0438f871e 0x32663d4863c97d7 0x1aba64dc70d04f9)))) (q (q (q (w 0x162c5224c9d85fa 0xfb42ef4c9f872a 0x328e13786169943 0xd3a652c29f1775) (w 0x127c28b4b8d971a 0x1212592cb25090a 0xcac4084ca7893e 0x2ccc1f1844c9953)) (q (w 0x150c5a88c6e9957 0x9f22a1caaf0756 0x15dc5094b5183be 0x32be2bf8914995b) (w 0x27fa658c3e313fd 0x15fc31d4cb387c2 0x32de2e38624996b 0x32e62f2842d0bd1))) (q (q (w 0x32ee047807d0fd5 0x287a385c70b0505 0x7a44f34cbd811e 0x256c585884493cf) (w 0x330603880b6997f 0x224a661c45911f5 0x49c41a4425884a 0x49c4224cc5915a)) (q (w 0x14d42b64cc79176 0x332e30285e49993 0x33360c480b71379 0xd42667c45911c5) (w 0x328e65c85e51946 0xd7c552caa50d6d 0x8bc361870499a3 0x3c004876c99a7))))) (q (q (q (q (w 0x18ac4514cd59276 0x70c0e0828e99af 0x33660ee800f0012 0xa4c147805d16ad) (w 0x336e22d87e696af 0x336266ecc6516ad 0x33741a84cd98026 0x142c24f848699bb)) (q (w 0x1abc25586648a17 0x146a670c6b319bf 0x337c5d74ce381b6 0x2efa5d7c3790c12) (w 0x127c2414cdf86f2 0x2ab6556866499cb 0x31da5e4cbc90d59 0x18242f24ce78c1a))) (q (q (w 0x2a6c1a84609846e 0x2ab43314ce9846a 0x2a0622d8a808cc7 0x2ab642284670fb9) (w 0x33ae29185251095 0x33b642484c91005 0x1fea677cacb0af1 0x126c2094cf188b2)) (q (w 0x116c3fc4cf38a36 0x239422d87ee99eb 0x20e429a891a91cb 0x2ad44794ceb99d6) (w 0x200432587fc91e7 0x195e32b86ae99ef 0x184a67cc57f113d 0xdd41a64cfb8862)))) (q (q (q (w 0x316611f8c5899fb 0x249267fc23f0bd1 0x19fa641c8e71906 0x33c43f54d018b56) (w 0x156a3f5cc831502 0x2892540c3a90756 0x33ec3584a2599d6 0x14745834c838d5e)) (q (w 0x310e0fa8c42960f 0xacc0fa80970519 0xb4019829499e3 0xbc421088cc99f7) (w 0x1a7c34e8255041a 0x4fc28b42558c42 0x15e2681c40d119b 0x16bc3104d058312))) (q (q (w 0x45a684c2a11a0f 0xdec6204d0b8086 0xbb405f8b7e9883 0x18045b187a096ff) (w 0x34362e3862e96c7 0x343e32e83750d5d 0x1412688c2b50c59 0x50428a4d1387e2)) (q (w 0x345e11485da9a2b 0x1f5268cc065029d 0x20424cbc57f132e 0x18aa68dc8090cfa) (w 0x13244084d1d84de 0x255268fc90911f6 0x19f44e74d2187e2 0x349602f828e9a47))))))) (q (q (q (q (q (q (w 0xa521e4c09d0791 0x2bac2bc4d259a4a 0x32ae1d48caa9a4f 0xea4694c4150895) (w 0x2f360c58bcc9a57 0x1d2696c28b06a9 0x15042bb4d2f80b6 0x34ce2a98d269a63)) (q (w 0x224a69ac0e9023d 0x20c3624d37811e 0x197c1d94d398e8e 0x34f62718d349a77) (w 0x1ef22c4c39d0b11 0x164c3df47bd8b26 0x161e2c985868f7f 0x1852285c0d90a15))) (q (q (w 0xe6456246158b2e 0x2c862b18b20958b 0x21ba073c37301cd 0x8dc623486f8026) (w 0x2b362b08acc9a7f 0x2cba5b0c56316c1 0x158459d4b2f8aca 0x35062b189b69677)) (q (w 0x327a2afc55f0fad 0xe5c2d34c9f837e 0x2ebe0eb8bae8b4f 0x2dea214c9e30851) (w 0x141e44b7b8cde 0x334e0dd8cd28793 0x34f22a1c3b10a85 0xea45704d3d83b6)))) (q (q (q (w 0x17e62c785f895c3 0x236a649c1b91925 0x278c5d548db8b1a 0x179403384109757) (w 0x7744374d438bc6 0x321e0068c8690df 0x1f3243dc56110f5 0x9943094d4586ba)) (q (w 0x1afc36a80909a8f 0x2e2e3218b8a8dab 0x3526032850d0829 0x352e0028007028d) (w 0x26526a6c40712f9 0x16bc4514d4f84b6 0x354e2bf85a09aa3 0x317a6aac4070895))) (q (q (w 0x7ba2d4c0370b52 0x116c4004d57804a 0x20d26adc8f71ab3 0x9226aec7dd08b6) (w 0x17840338d5f84ca 0xa3c6928d5e9ac3 0x358e1d48a3e9abf 0x35962ca85970c4d)) (q (w 0x17426b3cd5f0c55 0x34ac4ff4d639ac6 0x35ae033844a9ad3 0x15da6b6c45d0ffd) (w 0x26c2264d6f958a 0x178c03382449ae3 0x7ba6bac5e51ae7 0x97c1224d778dfe))))) (q (q (q (q (w 0x160e39b858300ce 0x185a2decb870b79 0x322230bc5e51972 0x4c3cd4b878026) (w 0x35e649f8009001e 0x241c6bdc64b1215 0x35fe1f885de9afb 0x1cea6c0c3ab07a1)) (q (w 0x12cc2224d83880e 0x37424e811a9b0b 0x183431540e581ca 0x169e2d384449b0f) (w 0x1d26c4c0d10291 0x7cc18b4d8b886a 0x363e068834e9b1b 0xc5a544ca89069d))) (q (q (w 0x364600380d10406 0x1aca6c9ca210ae1 0x172c3164d958c1a 0x18343318bd09b2f) (w 0x366629f86b28cc7 0x24fc49d864b1285 0x27543258cd49b37 0x2400780130f36)) (q (w 0x31943cd4cd59b36 0x367e11f85e49b3b 0x240078013038d 0xb7443745938b26) (w 0x368e00981c09b43 0x36964ad864b12ad 0x15c6d3c24f1781 0x1bd439540578376)))) (q (q (q (w 0x36a632588a68e57 0x1940a44dab914a 0x2c726d6cc6506a2 0xe5c2224daf8afe) (w 0xa1c2254bd997b2 0x50c671834e9b63 0x36ce11f8cdc99c7 0xe741cc83a51745)) (q (w 0x29ae04f8a6a9747 0x49609281230d89 0xa4a6dac1410a2d 0xddc6d04db7856e) (w 0xa5a6dcc35506a2 0x4e41a54dbb812e 0x36fe27985709b7b 0x320c6708c0d0cc9))) (q (q (w 0x30362868dac8ccb 0xd326e0c1f9052d 0x29fc4d54dc385c6 0x19941358ce09b8b) (w 0x185c13585e49b8f 0x372e3788d769b93 0x358e3158d630c59 0x35aa6e6c3ed0a35)) (q (w 0x1f0c3944dcf80be 0x37460a18b568f87 0x101c56b839707a5 0x16bc63e869e9ba7) (w 0xd3a63ec5ed0c96 0x1d542204dd586ea 0x19e44084dd78fae 0x87c51c87289bb3)))))) (q (q (q (q (q (w 0x202c1a7835506ae 0x19bc411864b0da2 0x10240168c7f1a36 0x11341f683ef0a1a) (w 0x1504401851d088a 0x20842bf853f104a 0x20746ec881b0cea 0xecc40883bf15ae)) (q (w 0x14f440688190a76 0x158c40943ef9426 0x203a1f7c3ef0da3 0xfbe1f788138aca) (w 0x4c00780090f69 0x8d463248199266 0x4c00481c29473 0x3c004885c9bb3))) (q (q (w 0x224a475c8eb0026 0x20e26edc8ed03d2 0x60c6a08ddd824e 0x16542cb86249bbf) (w 0x37862bf89128b2f 0x378e47383f11219 0x20426eec1351bb9 0x8a44504de581ee)) (q (w 0x244344de7911a 0x1ca6f4c00f0026 0x37ae0bb817100b2 0x22526f6c129105d) (w 0x247c6f44def9bca 0x4c00487629bd3 0x1baa6f8c92f001e 0x22dc07b807d03d2)))) (q (q (q (w 0x1ada6f9c80b0fce 0x7a44a54c9b9936 0x15542b84df5914e 0x4400a814e9bef) (w 0x9f40278c849bf3 0x87c13e4dfb8502 0x37fe150838a9bfb 0xcec19e80530461)) (q (w 0x40408281c29c03 0x20dc2a586b09c07 0x2512702c90b11f2 0xa044dd88a103d2) (w 0x382625384f29c0f 0xa52608cc110a09 0x6245dd4e0b83ea 0xf8431685790532))) (q (q (w 0x26da706c44507c6 0x23e43978a030dce 0x112c03b85411c1a 0x11141f085790312) (w 0x1f2c39c8bba936f 0x26dc41b83650d46 0x147414c8a710bd6 0xf842bc81890ae2)) (q (w 0x11141d983e30c5a 0x17ea1b2c8ff118a 0x14b43a245fb8f2e 0x26de1b48b368f2f) (w 0x2cde310845f1a9d 0x27826a7c23f1881 0x8ca706ca0317aa 0xacc4304e0f809e))))) (q (q (q (q (w 0x14b43a34e11855e 0x10342f44e138a62 0x9f470782809c2b 0x1e5e29887969c1f) (w 0x385e26283df0d11 0x9f413f801d03e1 0x386e16f834e9c33 0x2cdc25f864d0d11)) (q (w 0xd6c1ac8c3e9c3b 0x273a70fc2a10716 0x1bf470c4e218272 0x125c4c34e238d82) (w 0x12fc37e898d1c32 0x1adc3a386c10e1a 0xe2c1148e1f06b6 0x18e270cc329064e))) (q (q (w 0x35343f64e1f88da 0x23e422c846711c6 0x13ec2478ab29c4b 0x2ace19485f889f7) (w 0x2ce2713c0991455 0x87c6504e2980ee 0x2c746ab85a09943 0x1dfc37e8d578b5e)) (q (w 0x26c4f04e2b8d82 0x30865f68c209c5b 0xa4a717c7910bb5 0x101c62a4e31813a) (w 0x38d610f8b509c67 0x38de04f81f90529 0x26243e08ba11319 0x11543638e131743)))) (q (q (q (w 0x328428b4e39864e 0x19ac4f54ca186aa 0x38f609886b89c77 0x2de271fca1319a1) (w 0x150441b4b798de6 0x15c429d83649c83 0x280c7068b9b080e 0x19fc27486b713c2)) (q (w 0xc74408869514f6 0x19b44f54e43912a 0x1b3c71f8e431c8b 0x38ec48382d30676) (w 0x87c1af88951206 0x1e444d085da9c7f 0x305e60b86b69c87 0x20dc723c1ab0aed))) (q (q (w 0xac44304e498a3a 0x18c0a34e4b856a 0x32b428b8c550356 0x14745098a0307da) (w 0x17b44448cd10bba 0x1c843e087250f22 0x22bc10f835f0676 0x17ac65b83d280c7)) (q (w 0x177c2ed89e107da 0x24143368aa319a2 0x20444f5868100c6 0xcec3928791063a) (w 0x38fc71d890705a6 0xd7c44a88c5043e 0xeac1b24063915e 0x1a7a0a3c8c507a6))))))))) (q (q (q (q (q (q (q (q (w 0x181463b4365945e 0x27842038a028e4b 0x1bcc3818e00945f 0x6743678b9f049a) (w 0x284c47d86b719a2 0x1bce1af885f11fa 0x1f040938e490d45 0x20445178989164e)) (q (w 0xc6c18c831d0de6 0x29ec2f285e90bd6 0xb4c481835f04e6 0x38ec7228895120e) (w 0x30f661e85788de7 0x272a656c7ed106e 0x1d7423a49cb8312 0x18ec31f86f50ca2))) (q (q (w 0x1ea4112812d026a 0xd7c3e88cd1164e 0x2b8429d8bf89c03 0x38fe46288ff0ae2) (w 0x222415587190345 0x6ac28e87ed106e 0x24142bc8571035e 0x278450184e91c7e)) (q (w 0xc744088e011426 0x15fc4f5831b0632 0x1a5442f88fd1202 0x241c16985d306be) (w 0x1bcc71d8e45112a 0x23ea031c8af00c6 0x6740cc818f195a 0x68e46288ff0312)))) (q (q (q (w 0x1bce593830b15f1 0x68e0ca81a31021 0x23e45018135164d 0x32b62748cc28e33) (w 0xcfc661c0771855 0x26be4d78b130306 0x2f72589c46711f5 0x20425eec3ad0a7a)) (q (w 0x392644a8e01863a 0x2182726c0fb0d71 0x18aa727c37d06fe 0x3840854e518d56) (w 0x297a729c11d023e 0xbc62f4e55863e 0x365e6cb83b298bf 0x15d272bc5551c8d))) (q (q (w 0x19644304e598356 0x284c3e646599c9e 0x6ac4eb4e5b8532 0x231447f8e5b1cbb) (w 0x397e24886549cb7 0x2a1615a82b31509 0x3e407d804f0d71 0x4d44bc8d41162a)) (q (w 0x9ac54288609cc3 0x3984702865d0d66 0x1b34484831b0d82 0x284c47d855f063e) (w 0x242c42f88fd1186 0x54444a890705a6 0x39741ac835b06ae 0x2a1648588c511fe))))) (q (q (q (q (w 0x231447f8e5d1425 0x242c5428e5a9cc3 0x7b407d8310950b 0x318c36089010d72) (w 0x4c419d821f049a 0x1c8c38e8319025a 0x1f4435b87cd164e 0xb4c42f88fd1186)) (q (w 0x1ac20f6c207120e 0x2e920f6c1ed1c9e 0x1f4459387a90242 0x225448382d30e32) (w 0x2a1473081ed0c92 0x22bc44a80631216 0x1c6603b829283db 0x2c54366821f1a82))) (q (q (w 0x2d5a5d2c1350fae 0x144428a85e10276 0x2a8c4818ba511f2 0x11b44f58681118a) (w 0x1f443d4863b0c7a 0xb4c35886490d66 0x242c1ab8895120e 0x2a140f688af00c6)) (q (w 0x18c48588af1cc2 0x13a42b841ed9c76 0x1c8c3e88a1313d6 0x241c1698127067a) (w 0x20dc542c35d112a 0x7b64578e3b03da 0x241a06fc49901bd 0x225445782d31c76)))) (q (q (q (w 0x22540f68e008933 0x123420d873c83db 0x15b407c80fb00a2 0x25e46a08b210a06) (w 0x1c9c36687690ee6 0xf5447d8135067a 0x152c5b6855511f2 0x23fc47e88c31cc2)) (q (w 0x2e9628e88c510be 0x1ae24e1c1271385 0x60c07c80fb009a 0x280a026c12715e6) (w 0x1b02727ca130a7e 0x1b340ab8257009a 0xc6419e87270dca 0x23f4461838b0636))) (q (q (w 0x49c28e889510be 0x95e2e3862c809b 0x2e9441b89c30099 0x2c82026ce4f112a) (w 0x13c028834113a6 0x60c07c80fb0d72 0x132a4e1c1350302 0x1dbc281856d08de)) (q (w 0x270c37486e71326 0x7243ab866b120e 0x27ac18f831b0d82 0x225442f88fd1186) (w 0x23ec09a83d5021a 0x152c5b6855511f2 0xd6c1ae8359106e 0x147446288ff009a)))))) (q (q (q (q (q (w 0x12640f68e011c9e 0x18c4858895115e 0xabc1598658809b 0x1360d1804c80c7) (w 0x296a0f6c2d3164d 0x3ec0c24499953e 0x4b409886b90112 0x157c3798c310d9a)) (q (w 0x196618c819d0f9a 0x23ea379c2a1173d 0x23f44618a130cb2 0x221c32cc89510be) (w 0x1fb23abc90b06be 0x392414f84e91622 0x242c4f581a3173e 0x1344578757110e))) (q (q (w 0xa040be84989387 0x5f40f48a5282fb 0x2eec39789850e42 0x5f60d1868106be) (w 0x374c57084df1c7d 0x241431685c70b82 0x280c0be82990542 0x1d5c4f589c313c2)) (q (w 0x225445788c511fe 0x5f6485804d110e 0x1266203897117bd 0x16842d283db0b7d) (w 0x288421883b28eaf 0x4b471e49718c56 0x39324e9c6c11387 0x137c2bc4ba581f2)))) (q (q (q (w 0x2a961148aa497bf 0x15dc5efc55317bd 0xa845ff89049ba7 0x19644574e3d8532) (w 0x18fa32cc04d110e 0x160471fc63b1cbe 0x125c4e84e498f66 0x192432a8e050926)) (q (w 0x6c36180c10c7a 0xa043d98227066a 0xe140e486c704fa 0xb4c188831b070e) (w 0x1c3438e866b120e 0x7a43e886b70f52 0x1a5442f88fd1186 0xd6c1ab88fb1426))) (q (q (w 0x2944340835d06b2 0x2254457865913d6 0x1360be804d110e 0x124e04480830d85) (w 0x25c232cc77d1c91 0x395c41b477d894a 0x15542bb49d1824e 0x3962724c1ad1c0b)) (q (w 0x393c5934e4d8aaa 0x6ac41b835d150a 0xb4c46288ff13ae 0x20444e88895120e) (w 0x2254457866b063a 0x1364f5804d02fa 0x1e5c61b417d8cee 0x1b1c70b8e12950b))))) (q (q (q (q (w 0x1edc3e0869f04b2 0xd7c3e18989173e 0x217c47e88c3033a 0x242445788fb1426) (w 0xc9c0be8d7d120e 0x19c448589090652 0x17244304e17809a 0x1bdc3b084ca9cb3)) (q (w 0x97c13585e68997 0x18b43078bb88def 0x8a419d460f8c56 0xaec15c88608ec3) (w 0xcec06182da9773 0x327418b42db867e 0x1f6460880f106ae 0xa144308b630a3a))) (q (q (w 0x87c300804d056a 0x24223ecc8af026a 0x1ec07e4c9d9952 0x18fc57c81830182) (w 0x396e2ed8331066a 0x6140c180231385 0xa4c2db80770d82 0x87c11289970b42)) (q (w 0x17ac6af85db03be 0x1adc37782eb0c56 0x1f4c3c087d10f1e 0x323c47c45b78afe) (w 0x392c3ec87cd16c6 0xfb45ff88af0532 0x339c3008a830bc6 0xcc461a85da8fb3)))) (q (q (q (w 0x1abc324863b191f 0x396a6afc3570d2a 0x1e6436e8d5f0bd6 0xd6c19486c70392) (w 0x392c3e687ed05d6 0x217c47e8299056e 0x1bbc482804d060e 0x1f443d4878f0d6e)) (q (w 0x92414746dd915e 0x21840f98d5f9a4a 0x240c2bf86dd0b6e 0x339c64e810d0fb2) (w 0x19ec3df8a631202 0x22bc42f88fd1186 0x24140268a13060e 0x1322dbce171212))) (q (q (w 0x16de2db86dd8ce2 0x17f23ecc0ff139d 0x341c22f8e5b8652 0x1f343ce835b06b2) (w 0x217c47e8e5f9312 0x3892730c5d3115e 0xa641c289af026a 0x221c45789011cc2)) (q (w 0x23ec509867b1212 0x18a712c695009a 0x1fb448384bf1606 0x118c2338e1d166e) (w 0xa646a287cd106e 0x1e7442f88fd1186 0x262a031c9890f6e 0x2cdc35784bf0c92))))))) (q (q (q (q (q (q (w 0x341c1ab84630bd6 0x26243ce85af0f9a 0x26c61582da966f 0x11646ab88e30afe) (w 0xe1437887ed0dfe 0x217c47e82a70556 0xca40268887060e 0x1e0435b86cf064e)) (q (w 0x23ec4578a130fa6 0xca41938063166e 0x23f446189010b5e 0x221c47d8a1310be) (w 0x240c33d88af1212 0x16dc70b804d1c4a 0x18e0268671110e 0xb6e43082670cc5))) (q (q (w 0x217c47e8e5f1201 0x29ec6b98a828b6f 0x180413981d702fa 0x271259bc0631c2e) (w 0x9843314c2b8436 0x2a0c2f18067048a 0x9cc59b817d14f6 0x91670b860100c6)) (q (w 0x1d9419f8b1f0a09 0xd741c5872f0e42 0x2db447c8ad5106e 0x147446288ff13da) (w 0x2ffc3008299154e 0x385c50988af16c6 0x18042c18bfe8e43 0xb6c2e289c48b07)))) (q (q (q (w 0x1c845ff82730b06 0x91670b8063048a 0x23ec50985b7115d 0x385c2e989090d2a) (w 0x18c12289050542 0xb6e33d804c848b 0x1f43f64245848a 0x16de5b885fe8b07)) (q (w 0x1f341ad83590652 0x177c2f5841f1492 0x5f4483857f1a2e 0x1a5442f88fd0c32) (w 0x1e3c48082291212 0x1c864578a130fa2 0xa8422f84631c31 0x1cbc3db8721120a))) (q (q (w 0x217c47e88c31312 0x23ec509804d060e 0xb6c48188af1212 0x29261f684468e43) (w 0x18c70b82450e41 0x91614c8bfe80c7 0x1b1c20f87990bfd 0x2cb2390cd170bbe)) (q (w 0x19746414aa78c1a 0x134338806295ab 0x2c7e0ce88fa80c7 0x15fc3e8878f0bbd) (w 0x18e58f8062966f 0x1b1c58fc78b0ead 0x109c12c8b7896e3 0x241c6be87c30d3e))))) (q (q (q (q (w 0x1f0419383290cee 0x23f430c8b9f1312 0x22bc485835f10be 0x262a6abc5d3009a) (w 0x35f40d787c3160e 0xcac33b8811120e 0x24145cf82ab0fda 0x242c1af80631aae)) (q (w 0x2c1e480804d115e 0x5f46be8a3d0d3d 0x2e7c4c482990f82 0x242c1af8b071206) (w 0x13433d8909115e 0x28bc0a389e0960f 0x22bc0318a031736 0x29ec706804d0cee))) (q (q (w 0x2c1c026890b0cee 0x167c1ec86889737 0x17d446d84fb07b3 0x123c06382cd083a) (w 0x325465a87290d3e 0x289c3e789ef0f72 0x1cbc39887330efe 0x147439a44fb8afe)) (q (w 0x2bac0a3857107da 0x231447f8ae1147a 0xcac4088a0313c2 0x15fc27d8bbb0532) (w 0x230c33b89071afa 0xd7c031885f11fa 0x13448488af1216 0x2e6c4818901160e)))) (q (q (q (w 0x1f041538e2a828f 0x1a7c1938bbb0652 0x241c6be857f09f6 0x51c48285ed0cee) (w 0x230c4808b9b1206 0xd7c183885f11fa 0x13448488af1216 0x2e6a0a3c2db160e)) (q (w 0x15e216dc04d0cf6 0x6bc2bb8b2912e2 0xa643f6832b1022 0x31f45dd8ca5120a) (w 0x23f4461857f09f6 0xd7c462885f11fe 0x13ec33d890089f7 0x241c6be82db1206))) (q (q (w 0x24240a38b0702fa 0x13445780631216 0x20420a3c04d0ce2 0xd7419588371cae) (w 0x3974408417d8716 0x23fc6a2832b106e 0x274465442db918a 0x18c0a38385135e)) (q (w 0x5f414c8909115e 0x242403189890e5e 0xb6a27dc8af028e 0x24240a380631c7a) (w 0x1ca645784fb110e 0xb6c399c493186d 0x1b3416682d71a82 0x23f446187d7162a)))))) (q (q (q (q (q (w 0x298409a822910be 0x240c4578063009a 0x242427d88870e52 0x38f40be42db828e) (w 0x144455086ac8e53 0x345c1f685eb18aa 0x24043c7857f166e 0x19dc483867b0fa2)) (q (w 0x236e4578229009a 0xcac41b8e471021 0x240a4b8c38b06ba 0x14fc56f872911b6) (w 0x13ec44382db11f2 0x51c03188af1212 0x13ee1ae883685b7 0x341a16dc6dd05b5))) (q (q (w 0x280c16d4729870a 0x14fc5b9857091b7 0x18c026867711b6 0x2bac65449af828e) (w 0x231447f89d18ae2 0x14fc4d789090c16 0x28f60a388db00c6 0xaac68386cb02f9)) (q (w 0x15c20becd4d0fda 0x298656c86cb9526 0x5f430981d704de 0x14fc2f5890917ba) (w 0x240451e89e1120a 0x13445786770cf6 0x236c4d782db00c6 0x38a42ee417d828e)))) (q (q (q (w 0x1cbc4c28a271376 0x13ea4b8c22912e2 0x20441c589d70356 0x34243d2832b0e72) (w 0x13ee15088c511fe 0x181c56b8bdb0781 0x24042b889711206 0x22bc46288ff09f6)) (q (w 0x14fc4d785eb1212 0xa840a3806311b6 0x5f44438a3d120a 0x13433882db13c2) (w 0x51e0d7887280c7 0x15da0bec5550d65 0x68c03142db835e 0xf0618f882c80c7))) (q (q (w 0x13ee4b085231231 0xe0a457c0791489 0x236e1a7835504c2 0x4de35f86df026d) (w 0xa5236fc065088d 0xa544454971813e 0x1dc0ef8279135f 0x1cac1b849bb8532)) (q (w 0x1cae04e8a9c86e3 0x253a4b7c07d12dd 0x295a51ec8ef08b2 0xc643604aa18576) (w 0x2c1e11f8dba95bf 0x25ba5cdc09f052d 0x14d46ad496f853e 0xa643e64c7d9aba))))) (q (q (q (q (w 0x2d162918b44992b 0x329611a82af0525 0x2022654c0710765 0x332a6abca6d092a) (w 0x7cc14a4d5d8476 0xa843e64d738566 0x7740078dd89b77 0x4c00781489bb3)) (q (w 0x106c0448d389c1b 0x14146348473091a 0x264c1ee86ef0a06 0x14943e886b7131a) (w 0xaec4374d398252 0x2a241a64e178572 0x1ffc18f87e49513 0x38761c5829f1c33))) (q (q (w 0x2df603385e116f9 0x389640085230fdd 0x38a6422836f12b5 0x8ca715c6b90f25) (w 0x38341aa4e3d80a6 0x31940a44e479bb2 0x1c7c1964e5d86a2 0x1c7e1bf8d94865b)) (q (w 0x305c36682771a81 0x4d41af87d7173e 0x23c45ff88ee9b2b 0x16442c686889cbf) (w 0x398e3668c689cc3 0x1f444c9841b0a09 0x1bc0574e658a42 0x39a611c83509ccf)))) (q (q (q (w 0x217c47c8d39106d 0x34e648388c311fa 0x5ca710c13d1c41 0x2540574e6b80de) (w 0x1c0a44e6d80d6 0x36846ea4e6f800a 0x21bc7234e71801e 0x39ce02f80ae9c8f)) (q (w 0x21ba73ac9b71c25 0x2b3c4544e7785fa 0x39ee09a888c9cf3 0x3462735c37f1cd5) (w 0x5ba68cc43718b6 0x5c22a2c54501d6 0x254a73ec0e906fa 0x1b6c07e4a6f94de))) (q (q (w 0x46607481189cff 0x5ca740c4551c25 0x116445d4d199a32 0x3a1602786c29d07) (w 0x3a1e47785ed11e1 0x2122744c37310c1 0xc7c47a43c18782 0xc7c6bc4e8b9126)) (q (w 0x3a0c4564e8d8c8a 0x3a3e0d28d449d07 0x3c00480130ee9 0x24d446a89949d23) (w 0x1dc0594e9390ea 0x9b40b74e958532 0x99c6c343818702 0x217622c885c9d2f)))))))) (q (q (q (q (q (q (q (w 0x146274cc26b0159 0x2b3274dc3ed0a3a 0x97c6ec4e9d8a4a 0x354a750c21b1d3f) (w 0x33d44774ea383d2 0x22ec114894e99eb 0x3a9e6a088be9d4b 0x2192754c0810fd9)) (q (w 0x3aae009800f0012 0x3ab60cb81911005 0x23d2748c9371d21 0x3aaa407c80f0992) (w 0x13243ed49119222 0x15b4407845b0ffe 0x20942648960901f 0x20d429a88f69d57))) (q (q (w 0x3ac674388f69d5f 0x242c4848d7d0d41 0x3ad63008d749d67 0x34541a785431839) (w 0x246a2a1c1410a96 0x172410e4c1d9d4e 0x1fbc09a87e69d4f 0x3ade0c2818100fa)) (q (w 0x2ca27bc3ad09ed 0x11647574eb980d6 0x8a44aa4eaf8ada 0x25944ac4ebb917e) (w 0x19f4338890892cb 0x33544c3892e9d7b 0xb747488d791b42 0x1fec67b898699ab)))) (q (q (q (w 0x368a67bc7ff1322 0x368e00781dd0012 0x1ac260fcc1f1905 0x4a44584ebf9606) (w 0x369465a4ec1905e 0xc5a761c957129e 0xfa457b811b142e 0x215c1d583e307ce)) (q (w 0x23b250bcb330b2a 0x25e441c4af788b2 0x15fc1614ec595e6 0x287409388471086) (w 0x3abc65f42c38242 0x2c32423c9890ede 0x70c2f44cbf8bda 0x3b1e3388ce09d5f))) (q (q (w 0x33b6755853519d9 0x3522755c64b1315 0x9c46c54d498856 0x2b861d28ae084e3) (w 0x16f26c5c0d31b1d 0x75c33145bd8b1a 0x2f060dd8bc08cc7 0x36426c7c1bb1b4d)) (q (w 0x163c5bc4d9181ae 0x30f60d48c3c96f3 0x16da4b7c19912dd 0x2abc5f145b78b1e) (w 0xb260de82c897c7 0x32f2307c1d90c1d 0xdec2a14cbd8aca 0x303660683508a87))))) (q (q (q (q (w 0x344a6d3c5611bad 0x35943be45618ac2 0x183e15c860e8efb 0x261a2aec55d1689) (w 0x2d1647888ed11e6 0x344e4ac8ec3128d 0x2ea267bc46719ed 0x33cc242849f075a)) (q (w 0x2ea63dc8cf6893f 0x1d8a67bcd07122d 0x19344ca4d658afe 0x1ac45d38d3a932b) (w 0xc5a69dc1db13da 0x97c1234dd783be 0x3b262f689229d87 0x17564c987a90ba9))) (q (q (w 0x2982765c2991655 0x2ca42794a618a7e 0x6346344ecd8af2 0x3b460c5884a9d9f) (w 0x349a769c46d1a29 0x2aba76ac2db0a7a 0x304c7664ed7829a 0x17b46834c138af2)) (q (w 0x19a63348c129d9b 0x244a609c26f0c2d 0x71276cc8410256 0x2e8c66e4edb85c6) (w 0xc6014edd847e 0x3b7e22688f49807 0xe3a68ecd1d1ac5 0x20ea1c7c5a1004a)))) (q (q (q (w 0x15fc4aa4ee18316 0x17e62fc82549dc7 0x2462772c1270679 0x21a267bc91319ee) (w 0x341a42ec77510ba 0xed458e4bcb9796 0x2ea65d487d29dcf 0x185a774c1f31a49)) (q (w 0x1bc05b4eeb8386 0x201e19588069ddb 0x211e09e89a3108d 0x261a777c2a104f9) (w 0x209440d88210c96 0x31924c3c7b7103e 0xcac4c34ef184de 0x19dc2b38d1f1312))) (q (q (w 0x347e6b4844c930f 0x27524c3c67d130d 0x35a63b687631d56 0x211c1a880951ad5) (w 0x11643db8357168a 0x211e4c48dbb1752 0xd5c18b8e351b85 0xa8435b8dbb0e1a)) (q (w 0x35a407f82e31116 0x6744458987108e 0x26dc61b87cc908f 0x370e4c68e130f2e) (w 0x1edc34485b5033a 0x36944c48329064e 0x235449a895b128e 0x211e445884710ea)))))) (q (q (q (q (q (w 0x33543e683570695 0x268c3958ca50532 0x1edc0498b451436 0x8f44c48ba908b2) (w 0x335653e8ca28697 0xf946f880e30235 0xed44ff8a0f07c2 0x77c0f98ca5089a)) (q (w 0x1e045a283170136 0x1f4c5d484590f6e 0x19f407f82e31312 0x261c423834b1ad2) (w 0x3b4c5e1434b833a 0x15fc28e8845122e 0x253c4c68b0b159e 0x8f466a4987928e))) (q (q (w 0x185c7788774968b 0x2d165a2823f0bca 0x255c5a2819d130d 0x211c1a5895b1b4a) (w 0x19f4482434b94f6 0x16bc559886a908f 0x230c4808d7d064e 0x12fc33e890b10be)) (q (w 0x19dc1a58847098a 0x255e33e80628697 0x261e2038b5318a9 0x2fca1a5c34b12ad) (w 0x4fc5f14ab3812a 0x2ea60498eb8968b 0x2fce1a883791ce1 0x2fce5f982391ce1)))) (q (q (q (w 0xd5c68485eb0d69 0x1f343ce86490a3a 0xa844c4898b131a 0x1ad4195881a8d6b) (w 0x36ea35ac34b1116 0x276c1d94cd586ae 0x132468d49db877e 0x1ad60ce83070d6a)) (q (w 0x90c11c82dd0cc9 0xd2c33b8351069e 0x1f6266ac88b19aa 0xb8c0e147d9820e) (w 0x2d426b4c351069e 0xe2c3978317130a 0x35a41aa8357043e 0x1f64691801505c6))) (q (q (w 0x1ad444582a119aa 0x19dc33e8d388d6b 0x2616445813d028a 0x19f40a181391a71) (w 0x1ad44c286771a46 0x255c423819d1116 0x3840d481148d6b 0x5c41be8012930b)) (q (w 0x1040218b6d1cd6 0x19f46674b5181c2 0x1f3414c8a1b19ab 0x38d611e835106ae) (w 0x1b1c3e6825b1a0d 0xc9c24b874717da 0x25a44b5898b0652 0x1f4c3c0879d0b5e))))) (q (q (q (q (w 0x39ae4c487b71cc2 0x385271ace3512ad 0x38d435a4e718482 0x117c2318e6a9c6b) (w 0x112c6674e6b931a 0x38d402e80650cfa 0xde46c680129c6b 0xb8c6b487d91baa)) (q (w 0x273c462881111fe 0x39ac264867d1b1b 0x3ae633e89009d57 0x1ad41a589571d56) (w 0xb8c1aa434b9c6a 0x1b6407e46b5847e 0x31a457c89f50036 0x23e447e88371cca))) (q (q (w 0x19f436cc7d70d9a 0x39ac26484bf098a 0x16bc3e9878112d2 0x50c09c8eb9060e) (w 0x38d469180b90242 0x14521a5c9570696 0xdec6b44e358a96 0x3aae0ce834a9cd7)) (q (w 0x7cc3e682991a49 0x8f41a88bf306ae 0x3b4e02180ae9d73 0x3a12755ceab108d) (w 0x2422742c1c90036 0x3aae7558ef18cfa 0x2122779c35b0d8d 0x34e44454ef58a96)))) (q (q (q (w 0x33ac41f8eb89def 0x3ae44854ceb8a4a 0x23fc47e883707e6 0x2634262885f1186) (w 0x19dc77b898919d6 0x6f40df863e87e7 0x31ce10f8c7299d7 0x15fc1bd83510d66)) (q (w 0x240448389031216 0x1dcc2b68acf0a3a 0x3ae63e8878f0fae 0x18ec23984231829) (w 0x35f41b485d5161a 0x1eac3e88eb31216 0x230c4c487c10fa6 0x33822eac90711fa))) (q (q (w 0xdec1a881d318e6 0x148c2ea4c1597e6 0x240c2bf8c151216 0x131448088ff120e) (w 0x1f443c78eb9097e 0x305633b832f060e 0x3aca639cacf1215 0x26243e0890b0a46)) (q (w 0x90c5cb8a8306ae 0x29ec75583f3182a 0x36da1f9c8f90cee 0x1040584b978126) (w 0xfce33e83f2982b 0x240c2eac57f0ba9 0x263425f84c51202 0x2e344838567144a))))))) (q (q (q (q (q (q (w 0xcbc18389cf05c6 0x240c29185d4944b 0x13144858901120e 0xc1c2eacc73097e) (w 0x3ae44628e6a9d73 0xfcc33e832f144a 0x35f42918b76944b 0x131448588c311fa)) (q (w 0x26243e08c73097e 0xe647358d3898e7 0x174c63986010bc6 0x29ec7558619144a) (w 0x28961f9867d1116 0xd542f483990389 0x20da639c6b5047e 0x3ae64c68d398a4a))) (q (q (w 0xe9c1a78b8b1d7d 0x175475c8e6b06f6 0xcbc1f98a7b18e6 0x36321d3ca25060e) (w 0xc1c2ea83a70992 0x29ec5128c73065e 0xe9e33b867d07e6 0x1a2419485b51b85)) (q (w 0x1f4c3dc864b064e 0xe9c33e88f887e7 0x175607f8316874f 0xe9e33e83a700c5) (w 0x2712512cb0f0765 0x1ee428e87a115ca 0x3ba2572c7d3131a 0x9843314b8b856a)))) (q (q (q (w 0x2b22735ceb51506 0x11141d483af085a 0x7cc1474eb59662 0x345924eb9856a) (w 0x30946b44ebf80ce 0x10362068b24984b 0x38e235ac6b518e6 0x192c47988d910f2)) (q (w 0x236443c8dc29c73 0x38e4344863d07be 0x1edc73087d30f56 0xc9c3e6829d0536) (w 0xd5c163890b1312 0x1024033835106aa 0x1db41f989d490f3 0x21e43b181b70e5a))) (q (q (w 0x145c730846d15b6 0x262428e87b70a2a 0xa4a43cc88b131a 0x2c940308067192a) (w 0xd9434448d9801a 0x17741718abc86cb 0x192c34b89510eda 0x1f043c7829906ca)) (q (w 0x26243e887cd0f6e 0x3aac28b83ed131a 0xe9c5578c2506ae 0x1e3c6504abd9606) (w 0x1f44171857f0a3a 0x25344af8955131a 0xd5c46c8abd13aa 0xe9c5578879184a))))) (q (q (q (q (w 0x35a475f835090f3 0x342064abd955e 0x1cb41f9876c881b 0xfce3af8763036e) (w 0x80c10b8b050c4d 0x145c06a85e1062e 0x192c5c4851d0a2a 0x38e2101c2e306aa)) (q (w 0xa7428b8365080e 0x1edc3e082990536 0x26344c487cd0a3a 0x222c1f982031272) (w 0x2af41ab840d1216 0x29ec75588790d6a 0x1f32101c67d074e 0xc9c1ab86a1150a))) (q (q (w 0x217c46188fd1afa 0x1f04262890b157a 0xe9c445867d1312 0x2d0c5e142038406) (w 0x240c3e1857f0a3a 0x242c48089071afa 0x80c61283570cfa 0x38521b2c3a7155e)) (q (w 0xd941018c73047e 0x397a101c3a714f6 0xe542bf86c71602 0x2404483863f037e) (w 0x10240338355058e 0xfce0e28b8c86cb 0x11b4242848b06c9 0x1ff460a882086cb)))) (q (q (q (w 0x6fc1ca8994881b 0xf54206863f0c7a 0xa7c1b284770766 0xb1c3e682990536) (w 0x16c1a8835506ae 0xfcc5f9806100ce 0x2b6c19383290656 0x2e9c4f28e6108da)) (q (w 0x1edc3d585150a2e 0x26243e9851d0842 0x222c5578619131a 0x2b9475583a70406) (w 0x240a033c2031d56 0x1d6c5c0857f17fe 0x1eac34283271862 0xd5c3e687d30532))) (q (q (w 0x240442f890711fa 0x19f425f84f9157a 0x80c1d380671116 0xcac6c640679d56) (w 0x309433e835711b2 0xe9c1018067155e 0xbf4627406792ae 0xbf61be81748407)) (q (w 0xd961f083e50235 0x19a1d3c35d067d 0x1141f540678cee 0x278c75740458b96) (w 0x263469c88f887cb 0x348c09e83f38cfa 0x4e41f9440d80ce 0x140a1f9c067081a)))))) (q (q (q (q (q (w 0x149457c87690182 0x230c41b87d70db2 0x4f4206c67d11f2 0x19c09083071a46) (w 0xfcc26284bf0992 0x18f409c840c8c7b 0x13240338121060e 0xfce1f984c5097e)) (q (w 0xfcc0a181451a45 0x19e33e806300ce 0xc5c10b8b050c59 0xfce06880d71b22) (w 0x35fa033c19d00cd 0x26c6db440d8afe 0x18f615b8ba88993 0x137a342c0671de1))) (q (q (w 0x393c4e846b587f6 0x2b8436cc8ff0016 0x242433d8a1313c2 0x281c16c472d8ce2) (w 0xbb424780c71702 0x1f2431c8cb516ea 0x35f42f68c790f5a 0x15fc2d7872d1216)) (q (w 0xc1c5318901120a 0xcbc338890909f2 0x19ec33b890300c6 0x1b64484472d910e) (w 0x6c236cca130ce2 0x15e42b88541142e 0x303c1f38099005a 0x1cec36c885717ee)))) (q (q (q (w 0x2b8433888ff0e5a 0x1b6650989e10cf6 0xdd463583ab18dd 0x1acc3568301068e) (w 0x1e32396c8ff1c9e 0x2404482857f0b5e 0x351c396890b14c6 0x19c4484800b060e)) (q (w 0x19ec57086771206 0xa5414c8b9b043e 0x1b6404f806303f2 0xdd469d475b93c2) (w 0x303c15a88570012 0x2e6c14a82350eb6 0x2b8436c81f9013e 0x19c400586770cf6))) (q (q (w 0x360c03189e111fe 0x27c53446d993c2 0x19f436c475b83f2 0x241a36cc67d1406) (w 0xb8c5c6476d9452 0xd546a3872c8f1b 0x2f74462814305c6 0x19c45018a1313c2)) (q (w 0x1b644e7867700c6 0x1e743e082548e5b 0x28a457384c3144e 0x9562bf85ed0b5e) (w 0x1f041da877f1639 0x315428e8b75088a 0x216468347ad8afe 0x2b9c513879d0f82))))) (q (q (q (q (w 0x35f42bf87ad07da 0x1cb448585ed120e 0x278448186711212 0x24144808a030cee) (w 0x3152396c6d9139e 0x1cb42038bd51c9e 0x19dc53d86d9139e 0x2c92396c9e11406)) (q (w 0x12123d6c00d028a 0x284c28d85170a76 0x3420489a30f93 0x278439686771406) (w 0x216658c8a128e5b 0x263a396c67d0e59 0x366c2bf8a29133a 0x2b6243cc93b1266))) (q (q (w 0x2dcc0eb826f1526 0x314c30948d98a7e 0x2f7429f8b7311b2 0x10b45cc49339426) (w 0x19dc3e44939875a 0x1b644e784091346 0xfcc62b47c99406 0x12b40558a21144a)) (q (w 0xbf400943f3889a 0x92471a8eb9019e 0x1cc0d885430276 0x32cc22683f31c5a) (w 0x2bac521867711b2 0x14fc2b8857709be 0x2b8447f88c50db2 0x34501872d1426)))) (q (q (q (w 0x28bc63842fd8f92 0x23fc46284df17b2 0xfce5018a1315c2 0x2f643dd8a2f1739) (w 0x23fc46285790aee 0x12b65018a1315c2 0x9bc1328c0d00c5 0x1114055862b1ac6)) (q (w 0x32ac65885cb0142 0x14ec1d985411666 0x231425683f30ae2 0x23fc5018a1315c2) (w 0x32c4055862c8f77 0x1eec6aa8ad70142 0x1f2400686d90ce2 0x280c39682fd095a))) (q (q (w 0x8d40718dd88f77 0x18c171835501ba 0x142428681b101fe 0x32c42e58e2d088a) (w 0x1f2436c8b331956 0x15c429d83b30a82 0x231417e84ad07e6 0x280c3dd88ff15c2)) (q (w 0x18b207fc72d1426 0x2b5c2f48cb1050e 0x1efc07f8a2f1aaa 0x280c39686d90f76) (w 0x1114257851081ff 0x20a42ca8bf685fb 0x2ccc2ca8856895b 0x3fe33e80fe8db3)))))))))) (q (q (q (q (q (w 0x101c25683e717ed 0x8fc15e472d97b2 0x19f407f89e08f77 0x1f261f183d081ff) (w 0x1ad207fc67b01fd 0x11fc54b46b58732 0x241415187ec9053 0x3fc2b2889290af)) (q (w 0x135c19188128acb 0x284c58c8a110ae2 0x1592409c56513c2 0xfec5654565863e) (w 0xbf42cb893b8732 0x21e449f498f9426 0x24ec49789371286 0xbf433c8a13097a))) (q (q (w 0x204c4c78a131632 0x279449d82fc90f3 0xbf64098a1310f2 0xbf456b84af1331) (w 0xbf650985711026 0x5fa257c0ff1129 0xc841758a470182 0xd3416382e914ce)) (q (w 0xd5c10f83950b16 0x3fc34f85dd0bb2 0x389c0d8417f8c96 0x2082190c9cf07e6) (w 0x289c3e789ef02fe 0x1e743cf83230dde 0x215c2d686210f4a 0x27c01788870b56)))) (q (q (q (w 0x28ac71383cd00ee 0x17b400c8589095e 0x24020bfc903120a 0xc84482817f0eda) (w 0x12f44e780631a2a 0x278c26f890915d6 0x240c48588ff17ba 0x284c2bb818905fa)) (q (w 0x14540908813140a 0x18c54b851107da 0x34b456d417f85fa 0x36406d85ab089a) (w 0x2412190c3e107ce 0xc84480872d0eda 0x12145cc84f307da 0x12f4031817f093a))) (q (q (w 0x278c26f890915d6 0x23fc509881317ba 0xbf448185891216 0x204c5178bd682ff) (w 0xdf41ba8d4a8643 0x170c2e280091a76 0x28ac1e6802f0b56 0x23642c480ff0cfe)) (q (w 0x137c190817f1266 0x23fc5098bdd13c6 0xe5628a881305fa 0xe544e78a970099) (w 0x204c17e89a501fe 0x11340ff8d00872b 0x13cc1f383e11442 0x5fc4998395093a))))) (q (q (q (w 0x2bac26f83210b12 0x2f7447f89e301fe 0x15c4509881305fa 0x95444f417f9426) (w 0x213444d88091b56 0x228445488a5111e 0x1eb20ffc0ff1146 0x158c44b42558812)) (q (w 0xc8c36842fd81fe 0x280c509857109ae 0xc860bf8a0d05fa 0xe561cc83fd1595) (w 0xc8217ec31f05f9 0x5fc5018a131632 0x12ba190c67502ff 0x1cec4e743cd863e))) (q (q (w 0xfce4f089a518aa 0xc8619083cd1211 0x27842b886b507e5 0x284c190885911fe) (w 0x5fc33a8a028643 0x19bc508417f8642 0xc8c44e43218aca 0x134c25983ef1402)) (q (w 0x3fc509856f09ae 0x213c08083ee87e7 0x12ec016831f0656 0x2a4422685090812) (w 0xfbe0bf80ff077e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(34,4888595568657619472939853511205009),(36,109962371203209),(38,14362820790),(43,247610677466957843638193053736),(49,1753274),(51,74961887142613322434355294),(100,65289816489413132611166344),(111,10183021592041931055122),(114,64381867629007709475594376),(115,8117409665079062012051),(119,8412710713539151020189),(127,1499231),(140,7969808679346547925142),(146,15089733908563463725062),(155,1825580289944514897476308764278790),(163,123705326968925),(165,119859250954395),(166,107214867234971),(180,121508719665298),(190,1139540463197847709),(191,1802335),(209,1753121),(219,80273610948643),(224,873790146729820294),(225,873792345753075846),(226,873796743799586950),(227,124804368777350),(228,14905419600110310195234),(229,873791246241448070),(230,873793445264703622),(231,873797843311214726),(238,107214464712872),(242,13208413748962376736809),(246,4243174508307478405146),(247,10846928735012546469894),(248,10847144912192706764806),(255,343045836833112709596349481780660742471734),(256,1035927981531660455),(257,139102986346675),(258,1035927981128999046),(261,7302553858654636807934968194465862),(279,10994520702001000833034),(280,10994736874783114616842),(281,10994736881380184383498),(290,139104396075057),(291,1053937981860438154),(292,1053944578930204810),(298,8929210537655454359691),(299,136905372541104),(312,130302598029450),(342,2271877479334687806636249575604240),(352,131953275027600),(353,4126130632637211089326710769436594441137119259),(356,2028404386284037923462673126735878),(360,136355885326525),(364,11289668611578937106450),(365,123709823328401),(372,1089971177462849682),(377,3166841946426044125748030028568937427311501338),(382,14630723679),(384,9335169527061367455956),(400,14430093407),(406,14462787815433876865048),(421,41210936217144999832714471385328238624),(434,905332936777318548),(440,2515266397298923014271456770277404),(448,5111711970866114490478215791067284),(455,59485062437019639940388342522091995207),(456,2332724719933924086383570313297926),(458,71032804631086303169601739),(464,14794739153262386675778),(467,1414162721406165018),(477,1468216364308684806),(478,1468229558448218118),(480,136351656935452),(484,968387731553378443),(486,14362288223),(487,1035945575865450695),(488,1035941177416278150),(489,8486466158039662133442),(492,931039112868096016611281748041),(498,581900130890490747562029564038),(503,66196658585728522669465695),(505,66801158389026733857644639),(507,12175256455500821782538),(508,12175328513094859710474),(518,109412029908202684592807978),(519,1053962173398221003),(520,981897982156300426),(521,1053955576194228362),(522,1053962173263995018),(523,1053962173398212746),(526,1630361895557636173),(530,1080987069697146934),(532,8634067138824709456076),(541,1247046469598402444111371694857565554346160134192789567782743683227720),(548,113813011087375),(570,1522266157712302098),(577,981902380739747986),(578,1089988771796639890),(579,1089990970819895442),(580,1089990970954113170),(585,14942159963120948363279),(586,136351656099865),(588,8670987648569691291822),(589,120410617782426),(591,599233709255209296722970951818),(598,76171477306278366437531848),(599,14362075190),(612,1085481321395208337),(613,297135835857880420980431011864),(620,9187505488733838868674),(623,9187505493132019597506),(625,9187505488733100589209),(626,9335174022963675021472),(632,1117015867454570648),(634,1139544311085883549),(635,9150593986187239162008),(637,9298276025712023183453),(645,133055739748507),(673,9335142492817742848157),(674,66196547657538609962229900),(679,8412728729037172129949),(686,563013731606028348),(687,3506273),(688,12765628834750780792858),(697,1013430876867133593),(704,194620672491619),(705,117657408233487),(706,15705358563),(707,1859799),(713,124806650757288),(715,1974501),(723,128106997825704),(724,128106460790951),(731,307042983687456028022492430370),(733,931039717331005828323848421448),(734,297137347494716228791800496162),(735,13282196226605859799080),(742,1117024664621465800),(743,1117024664621465768),(744,1117020816129196200),(746,824256599484997779),(764,284383374490713567236697926273087931102226819888513058),(765,14905473674646081077292),(766,2515288693821595256373964144181282),(767,13429788193594314162220),(772,1139539913509036205),(775,9187564032778806075537),(776,1135039063399416012),(777,1080994218401956012),(778,1135037413930541228),(779,9298240006267967209642),(798,8892118861434261217419),(802,819754099772031030),(810,13724936103172250435636),(811,1139547611231781052),(812,8276139231400080858977336694308914),(816,1135043461982863572),(817,9335169527061702738093),(818,626472622208523650349258932396),(819,1135041812513849524),(820,614088989948012807706387939480),(825,933990),(834,9150620989088540139614),(852,1094477526070542490),(859,3539038),(860,14351864145614343323654),(861,120410415939723),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,3449143),(869,9150688575524651630772),(870,3514655),(871,3547451),(874,1582191371073917348503010435743750),(876,76171477306278366437540040),(878,16711860410),(879,932353984919879819),(881,3416349),(882,3514653),(883,3383583),(885,28411527860064937077555214),(886,136354475016247),(887,3547423),(888,14499591230488700059682),(889,4612194976866287083552),(890,14794739135668052885538),(891,129206173704365),(892,3187043),(893,29319919527920163138961440),(894,3186983),(896,3186987),(899,3350827),(900,2213825487468602064910),(901,423364206314962958),(902,3547439),(903,120410416398475),(904,3186995),(907,3350835),(908,96768768688143),(910,3547447),(911,1139543211641249949),(912,33067857343278268256500813882572209388418291269666),(913,3416379),(914,132506923163821),(916,13577348635934797389885),(917,932341341543014539),(921,247607957051781782249547120655),(922,37782916841616125345742908),(923,1094504467595583658),(924,3547457),(925,13893189767),(926,2028448957264014187361744988487686),(927,3219787),(928,14647165200672710262850),(929,3285329),(930,14942313105852063088706),(931,15052993570294320398402),(934,3318099),(935,12212194965348715659298),(937,3481935),(938,3514703),(939,891425031574052344718489354278),(941,70729798237272470224715911),(943,80273610948709),(944,11585037196439035723823),(945,1035908187906162790),(946,3383643),(947,2842911),(948,3514715),(953,3514721),(954,1080944184179867760),(956,702641815480746012),(958,1085489020795371696),(959,3383655),(960,3449191),(961,3481959),(966,626468388938756412872705859722),(967,3416427),(968,3481963),(971,122408351372412926619615298),(973,1116972981198831736),(976,1139544862318485724),(977,139104060407989),(979,131955757424657),(980,3416435),(981,3449203),(986,1053922586415644778),(988,3449209),(989,71031291781874734907850896),(990,2040035),(991,1859767),(993,4612231017210527318076),(994,76473708738656327737770163),(996,1049465170840576134),(998,51681073430560),(999,3383667),(1000,3407966),(1001,3440734),(1002,3473502),(1003,3506270),(1004,824242854582894726),(1008,7896138818633998917771),(1009,131953073455153),(1013,131956429406352),(1027,684627416971264121),(1031,7140022261010161706769271583637536),(1036,1053941280395296874),(1044,990912328974688403),(1059,16107626608),(1063,819735405792378934),(1065,837749804301860922),(1070,8855446074956612452486),(1072,117659825176744),(1074,981864992377716826),(1076,1008886590141939808),(1077,4612208498113818460254),(1079,1026919683100868776),(1081,15100805213),(1083,2842718),(1085,481935743771099215),(1087,132505983885488),(1089,1135006073687965820),(1092,14020088508102268911676),(1093,1425454),(1111,16616688715104353167133536463360221190),(1126,990912328102027403),(1133,9298001285247925452954),(1138,981897978128900186),(1141,927840490828922958),(1145,9298248997517256466510),(1160,981883686357368922),(1180,8929291605748087439565),(1181,68917073739274662092333259),(1195,1523895),(1201,13429788191944845393964),(1202,1117024662808625249),(1203,1117015866715603057),(1204,196819561537603),(1205,196819561537571),(1206,1360113478899417105),(1207,423371353475956753),(1208,932341891634348167),(1209,9150621011627119288416),(1210,563001633689305117),(1211,157783945510944),(1212,1288079525166710806),(1213,86447346669393527331102742),(1214,113813010899089),(1215,3088705),(1216,1008908577555570715),(1217,8412692696941886718105),(1218,5792966772361025167496),(1219,76171182131347190535807123),(1220,3383390),(1221,4464634545523806421080),(1222,436900847076180000),(1224,1080990364070625377),(1225,3416411),(1227,4243233078744483151910),(1229,15839617219),(1231,1040451924875927757),(1232,16174678125),(1233,13892804747),(1234,120960977592459),(1235,129206509478030),(1236,118211392708743),(1237,1058448728514674830),(1238,11142297321521979711530),(1239,96768164479022),(1240,113813010628679),(1241,1080949679992578107),(1242,13892116495),(1243,15089999657227509891106),(1244,1288082825849298958),(1245,3288653839),(1246,15033565217),(1247,8965991420966902775942),(1248,981898531575742554),(1249,14351864159359312551942),(1250,139104396075240),(1251,1139543212648317130),(1252,3121505),(1253,136904298405921),(1254,1139513522008596634),(1255,117657543196806),(1257,2028404386283927211470834052063238),(1258,1134987379708313724),(1259,9335079445720152146073),(1260,9335079445721964413122),(1261,5132014196578408429393584810639514),(1262,139103322202272),(1263,3481903),(1264,14362984543),(1265,14765744323),(1266,16980418780),(1267,3800452647788931833870),(1268,16644751415),(1269,16644751542),(1270,9335079443522806939842),(1271,3416445),(1272,136354475720800),(1273,74957828277907669257617432),(1274,14315123807345938333762),(1275,16980418748),(1276,127008023109774),(1277,118211393167502),(1278,1121524414682103910),(1279,1035945575462789254),(1280,68917073707743966135894176),(1281,14631485535),(1284,138548934582331),(1285,1035930179346415677),(1286,136354072559711),(1287,13208413754460270542886),(1289,1835103),(1290,8634085096041432768608),(1292,1008926173768187931),(1293,932347939015483531),(1294,1035930179346415643),(1295,51679194169358),(1296,132505715417264),(1297,3481969),(1299,3383659),(1300,309521584070648513799190675530),(1301,127007485706375),(1302,16174678121),(1304,118211392684167),(1305,118761685803158),(1306,1695939),(1307,8486484158686758821927),(1308,846779546028318867),(1309,1914089222441615402),(1310,1080992567254663265),(1311,1135037413930401964),(1312,113809588076679),(1313,76473450479740094625972418),(1314,2028404384168011861222355525255174),(1315,2170465435547780508135207559380998),(1316,113812742193227),(1317,11142315338119445266446),(1318,16644890744),(1319,16643981414),(1320,2039910),(1321,983142),(1322,136355146186807),(1323,136905372336297),(1324,1630414672786972770),(1325,2039922),(1326,16644989048),(1327,983154),(1328,76473708765680674817933492),(1329,933942),(1330,113810661818503),(1331,13651153631026661179442),(1332,8633913992245169733770),(1333,113811198918791),(1334,16644243511),(1335,9150639005139001606187),(1336,132506990485703),(1337,986402131606552718),(1338,118211325395022),(1339,13825409102),(1340,13208332681418425950255),(1341,16242229475),(1342,129207784136843),(1343,129207784038539),(1344,1135028616763613340),(1345,1139543212648317098),(1347,16644595767),(1348,8633923006042299809964),(1349,8633918497494601515146),(1350,76472970792326687528386754),(1351,986406529451647123),(1352,118211393175753),(1353,1117027414004408500),(1354,68916704763853643288092819),(1355,990912328639144083),(1356,130303873360014),(1357,103915594293390),(1358,96218677321870),(1359,11585073225236054728730),(1360,136905372278929),(1361,8053940323),(1362,3948026603128125538351),(1363,1139547611097522349),(1364,1630433364417462346),(1365,16175136817),(1366,1080949682140356636),(1367,14698438810),(1368,61479147849322818512665291973406031938),(1369,129206508986507),(1370,9298086821201158496334),(1371,139103322202328),(1372,1058466323049865370),(1373,131951059410991),(1375,123709823819987),(1376,15101239507),(1377,1058469622188753101),(1378,1026942225639629000),(1379,1080963428250878096),(1380,9150670557827942875336),(1381,8412728726839155589314),(1382,12765628834750780792861),(1383,563003285842886688),(1384,8412728728488423030978),(1385,8412728729038447247554),(1386,76473745650166568704188588),(1387,129207314800838),(1390,423388948615282714),(1391,14315123791400871985186),(1392,1035948325181448397),(1393,7505387856700126030729720984199195),(1395,13356005721448725102666),(1396,136905372786864),(1397,8412728726838417309849),(1398,16174096433),(1399,9298244509318241878237),(1400,134702725243050),(1401,10551960980964577091606),(1402,12765709902292852490266),(1403,1035941171577012321),(1404,51679194202134),(1405,102815746965565),(1406,423381797829787665),(1407,61057026490673648194666635),(1408,123314123386402266375880770),(1411,8670811983992216232071),(1412,423388396711575574),(1413,4612122919274195189789),(1414,563013732344250460),(1415,76473708761179824573751496),(1416,123709554892945),(1417,123159664533521),(1418,423370803921633306),(1419,15101296673),(1421,130307229155533),(1422,13208413754460270772294),(1423,1010267275345448851108805279782),(1424,1558296054712582203),(1425,13208377723464228552774),(1427,423371354281492506),(1428,15101239456),(1429,132506990280809),(1430,136905372827879),(1431,1288072926284955665),(1432,1053962173465329862),(1433,1135039612953886924),(1434,9335151511563212128460),(1435,4243233078744483184682),(1436,13892698187),(1437,12765709907790410670109),(1438,123709823361169),(1439,123708816728209),(1440,1053937981860438159),(1442,8412701696994047139979),(1443,1085497268139040913),(1444,8486466158039729242251),(1445,579425459663930110101102878920),(1446,579425459663930110101102854338),(1447,114852565067372739238002739),(1448,42041460236456695129922967692427534473),(1449,9298240006267967611082),(1450,9298240006267967471818),(1451,7158129430352400441490),(1452,534850549461060152197859377286),(1453,5132066196407620016681475903127746),(1454,626472924218563573681246240962),(1455,76171182131347190535807180),(1456,1558314196654506013),(1457,1139543212648267957),(1458,544757697290793403921059741836),(1459,1062978719844114637),(1460,7383693401798483610300883088785451),(1461,109412029912708484048838735),(1462,9335079443521531822237),(1463,1139543212715376813),(1464,487304290122605574901487157182466651111458),(1465,9335169527061367455961),(1466,114852565094406983399596124),(1467,63140865388219903370051416335550316610),(1468,277331515939561726010775109666),(1469,1085497267870949576),(1470,130305953980587),(1471,168229171781655),(1472,111838108835827811588194388),(1473,1085496717980950733),(1474,7564079388915934544008),(1475,4624869764775942602002249773301894),(1477,1085468127255666827),(1478,76473192009122789901680778),(1479,986391685037965469),(1480,1089975025887764626),(1481,8929066404872709161106),(1482,1139543212648243401),(1483,1085463728873414795),(1484,8929215044004330766538),(1485,932341341542989959),(1487,563001634427633696),(1488,37783396411923846497009696),(1489,1135039063264878779),(1490,14351864157160289263626),(1491,9335169527061703000269),(1493,599233709292125307270466224332),(1494,2150183021712667094620374800023562),(1495,9335169527061300076717),(1496,66499000730108219589451930),(1497,1139544862318362829),(1498,132506923630797),(1499,1085496717980852429),(1500,1085485170021507217),(1501,1441220604195110944),(1502,1139547609687875765),(1503,8929070911221921120426),(1504,247605539200129040543652315146),(1505,522480785271013458),(1506,1612416766616059942),(1507,7969754636150751019153),(1508,139104597278893),(1509,911200342474988358849300062256),(1510,10551960978765352484889),(1511,130306826453197),(1512,1139544862318100653),(1513,129206509478086),(1514,623994928667413969166757707983),(1516,1035947225669820618),(1517,1058466323519676623),(1519,75264044999739702894657693),(1520,8929215044004330725581),(1521,8412701696994047139994),(1522,5132063721132041249219137427275970),(1523,129207784562827),(1524,64383048328715367900954771),(1525,1612416766616289318),(1526,15089945614031377539106),(1527,1612398074985767010),(1528,13893156879),(1529,76472970648196653763477643),(1530,1094495119531794579),(1531,1135039612953886923),(1532,623997044324487280414646960322),(1533,1117015867454570701),(1534,8634058129426230116553),(1535,139104396075184),(1536,8117553796212002873523),(1537,1338782651207984607975840436797446),(1538,1135039612953657449),(1539,1612345298024734790),(1540,13355924648406880313355),(1541,1855549574715605080),(1542,8154375214670621786268),(1543,113812943519879),(1544,232760536037143348928926007322),(1545,76171182140359338062487722),(1547,423371354281426970),(1548,72846340947973834312057026),(1549,9335174030110165246157),(1550,86447494243346117275418638),(1551,9335151511563211866289),(1552,2292159902540046336915620455915554),(1553,57128644878783260614418486),(1554,58639839069354977142194310),(1555,927841586380546102),(1556,1058448728716075162),(1557,1139543212647915689),(1558,1080977172481187894),(1559,208915598639157),(1560,14315123789751940145186),(1561,14942272563556993163270),(1562,1639378441600868396),(1563,14905419600110645796898),(1564,1058459725644292241),(1565,102816485294234),(1566,8412728714190879137937),(1567,15089981642828396462114),(1568,1139531114798727325),(1569,792729753027223687),(1570,1058449279075868826),(1571,1085463729074946190),(1572,932356186829086859),(1573,981904030141407378),(1574,8486322025257252274310),(1576,896312544523829383),(1578,120960977551507),(1580,71032730812578761746538634),(1581,8117414157133615882380),(1582,932341891634348177),(1583,1049465169229701263),(1584,7637771781922016583734),(1585,1040428282691272873),(1586,103366643761299),(1587,544755278406032920444406988938),(1588,1288079523354746894),(1590,1008925627972501600),(1591,76472970792326687394119834),(1593,581900129672843494267743715462),(1594,1103514961828012178),(1595,132506990272685),(1597,896344759033901351275193958474),(1598,9298086840444423774301),(1599,873796744135131270),(1600,14020088509751536091181),(1601,9335151511563211866284),(1602,16616688737389691836617105506075492358),(1603,8929066404873044705419),(1604,7158124910807975280774),(1605,7969714102104837243027),(1606,1135039063399309484),(1607,60487216347533177735584826015986638892),(1608,1612398074918617126),(1609,2089335797133173826439968242941962),(1611,11031603344631304355874),(1612,1878064824006098994),(1613,423364756406353958),(1614,16644751512),(1615,29922832695026112912244742),(1617,76171182131347188388020378),(1618,842269349196734606),(1619,1089992620221554834),(1620,68916594038347704447410317),(1621,9298244509316563935374),(1622,9187455947484508856399),(1623,8634058074443668545626),(1624,1049465171377447046),(1625,1035947225669755014),(1626,13651113095330943262770),(1627,136905372827849),(1628,129207784546474),(1629,113259361722383),(1630,43433863675926),(1631,4612208498113751269468),(1632,7563957791726800871560),(1633,96768767647759),(1634,927843788289327131),(1635,1080966175620202523),(1636,106390084249006641569333277),(1637,1085496717980573866),(1638,1008903082950590497),(1639,117661569523809),(1640,563001634427650090),(1641,163425616307353245215308726278),(1642,113261979508833),(1643,1062949579429642294),(1644,8412526042313250930856),(1645,837748702038319162),(1646,7158183480145401471146),(1647,76473487157030168680571050),(1648,9335169527061367193780),(1649,986399381686542483),(1650,995415378779332754),(1651,139104395583661),(1652,842269349196808334),(1653,203417369329699),(1654,76171476923427309207920729),(1655,8412728725738905682080),(1656,788223404620783751),(1657,8634062630277010899082),(1658,1053955572166901857),(1659,911198831170329092483483123760),(1660,8486321992267675230262),(1661,96768768532615),(1662,1139513522210095274),(1663,1058470170803527855),(1665,1058466873409249419),(1666,15101263905),(1667,13577348635934797389872),(1668,13577348635934797389871),(1669,65289410570967669760229521),(1670,1121528814205739184),(1671,1139547610761617589),(1672,132506721837225),(1673,7505115550093248009750285254524978),(1674,990912328639144093),(1675,13355929156955920621615),(1676,4787193425973100968219013121548428),(1677,10200989720),(1678,623996742093032377855321178280),(1679,579425459663930110096941596806),(1680,9298212923638247186507),(1681,100615112966278),(1682,96768768655499),(1683,8412728719690920362137),(1684,8634058125027981770890),(1685,8634058125027780444298),(1687,918845935957803149),(1688,123709756276893),(1689,68917073748269213271957657),(1690,7969808679346547925128),(1691,927841582420713487),(1693,5132063721132262569601880192155829),(1694,616555801939071663091001532552),(1695,1085496714558021774),(1696,1288079525166710798),(1697,8707921672962785788108),(1698,423370803787333661),(1699,1080994218401956011),(1700,128657693171867),(1702,1058466322848276625),(1703,9335110967618539217053),(1704,8855256877040266960950),(1705,13208386729564038815782),(1706,129207314800782),(1707,16644489368),(1708,1134986279256858703),(1709,1135020365459718241),(1710,1085496717980688557),(1711,8633913992795529773222),(1712,130305752514731),(1713,623996742093032377854448730280),(1714,69518621698681124309262435),(1715,8892384588107202551974),(1717,113810930253963),(1718,1116971880479072335),(1719,8412728726838350250144),(1720,113812742463633),(1721,824254950418817166),(1722,8707921672960638042284),(1723,14462490573459618586630),(1724,1116991675178483832),(1725,1135024761962668147),(1727,13355924648408021327914),(1728,1035945026109628550),(1729,129207314800775),(1730,119311441715402),(1731,139104395591853),(1732,981870491076845706),(1733,103366643605651),(1735,247606446115881703097323814922),(1737,1085491220020011184),(1738,4612109406824099602464),(1739,72846193301954303540723881),(1740,1139540463198101692),(1742,74960337634145321691955320),(1743,1062978719843836079),(1744,8412557571359201657000),(1745,1026919682631073959),(1746,9298249016208954138736),(1747,409871001766641678),(1748,9150404784419448447030),(1750,8043694750228364476572),(1751,108203325485551235583762502),(1752,932356185419800747),(1753,8670843516337842946223),(1754,990912328102273181),(1755,1085463728873414798),(1756,68915671624569631903293594),(1757,508958438966288416),(1758,6936818042713054355603),(1759,74961702841849758124408984),(1760,824254950485901447),(1762,8670987630975357599883),(1763,626472622208523650349258932401),(1764,9298240006267967250602),(1765,2028374673607142817089751238328326),(1766,120410617364555),(1767,13892935819),(1768,66195846802871445708161179),(1769,9187505493130475733149),(1770,1139513522210095258),(1771,100617260548135),(1772,1026919682631098536),(1773,8486430115490425069607),(1774,119857236893723),(1775,86446239585475346231984142),(1776,8486484121854260568154),(1777,8265123242997524987979),(1778,117657945169943),(1779,8633913996085943459883),(1780,1008905284121591904),(1781,544755279439118145865691332752),(1782,837755298705260571),(1783,117659959230487),(1784,1035926881885814886),(1785,38219077783379907297194162266996858912),(1786,9150620988537844391975),(1787,139103322177693),(1788,119859855179931),(1789,3367548648892260790728930442054176270729756678),(1790,1360181098931675174),(1791,1441214007192444960),(1792,14362542135),(1793,7932973744041330139274),(1794,139103321718941),(1795,747786514375139103323181146126),(1796,9150688561780017922200),(1797,792729753027199111),(1798,68916815309192502525001883),(1799,747805852612901954708832616486),(1800,963869288183488657),(1801,123315045737123898500644930),(1803,8892357563211104788625),(1804,136351656837136),(1805,846779546430816403),(1806,96723215973965194959642656),(1807,1666447868389384290),(1808,963873135131844742),(1809,411078048925814595148352666896638757109794),(1810,9298140877039728304144),(1812,1135039057962598461),(1813,13466420430076284846086),(1815,1914089222441812010),(1816,932341891634380939),(1817,1058466873409659027),(1818,1139531116342124698),(1819,932345739992227975),(1821,16309207222),(1822,10994736881380184383515),(1823,921139219441970303187357696050),(1824,1013431426891825180),(1825,15680817926927519858730),(1826,15503900854),(1827,68916815340722098231640220),(1828,139103321694353),(1829,1085485170021507247),(1830,1139534415279661209),(1832,1139543211708489904),(1833,534854781217969166509856063622),(1834,933943),(1835,139103321694361),(1836,9187564044325020401836),(1837,2515318405289453939240003852140578),(1838,8043627195683057139850),(1841,1932094270068727822),(1842,436900847008981018),(1843,6383294111765278867592),(1844,846779545893945483),(1845,626472622208528154501192302766),(1846,7637672708777528352904),(1847,119857237680263),(1848,1058470171944280203),(1849,6309507128873035325576),(1850,2535548817784198423396314847182882),(1851,1103507265045233832),(1852,76169041687463665823301664),(1853,837769592356388891),(1854,76472675473257231524511897),(1855,14462490561363849658374),(1856,123315045737123898500702274),(1857,1080977172749623354),(1858,16616688715104353277841031299877453839),(1859,8855491110951476633678),(1860,7896057746693142413469),(1861,136353267761230),(1862,1116992775227015336),(1863,436900844861259805),(1864,1080962878159519856),(1865,594245071879327059109264850984),(1866,720655664367935503),(1867,139104395698349),(1868,71635238106271946609098888),(1869,986403777450582091),(1870,12765628837499559862301),(1871,1026919682966642856),(1872,1049464069583937707),(1873,108203104088588605979025455),(1874,8855491099955487432747),(1875,9187564012985918996616),(1876,963849490396471311),(1877,74962256289190918019096670),(1878,85772108308513),(1880,9298240005716868702286),(1881,114857251139428684067995708),(1882,74962293200719308108980422),(1883,708167595791243879978815979542),(1884,1085468127255675049),(1885,9298212957725321977899),(1886,1499256),(1888,981886983817609243),(1889,1053939631262097546),(1890,86446239585475346231984150),(1891,9335142502161846821044),(1892,8634085101539662078048),(1893,132506989699121),(1894,111225787635561995961163824),(1895,1288079523153321998),(1896,1134992876326101017),(1897,7416311777693990502540),(1898,68917073739262014017183889),(1899,120409610993820),(1900,8486484144393913065499),(1901,7158178974346951868550),(1902,76171182131326297667141807),(1903,1117001568769474638),(1904,1008892084880678937),(1905,9298212923639857995875),(1906,1414163272303001629),(1907,13208765039629923311714),(1909,5111761502371808633840335143911558),(1910,6494033124652764766344),(1911,1360149213027319846),(1912,16644497528),(1913,123616354679162591376637986),(1914,9335169515515353694236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b641d9839715ad 0x14f429f859707de 0x1a04509817f0a76 0x7fc54a884e87df) (w 0xb418f868101fe 0xfb428484090976 0xecc1df8445089a 0x14fc5af86790a76)) (q (w 0x7fe2c38a130a7a 0x76c0ea81d91d19 0xfcc1f78a3503fe 0x14ec07f86810cf2) (w 0x76e1908a1302fe 0x134c49f88df0765 0x40453641ff89aa 0x102425d802d0f36))) (q (q (w 0xefc222844d0a12 0x28d4453893f0766 0x3fc0ed81ff0cde 0x284c0bf853b0a7a) (w 0x284a07fc6750642 0x76e07f817f1c82 0x3fc48480ff0799 0x2ac14380a083ff)) (q (w 0x355439d8be70bd2 0x14fc5fc8257080e 0x15e43de853b0766 0x5fc29e81ff09be) (w 0x3fc47f89e1118a 0x324422240a19426 0x2b9c31d83ed0612 0x1f043bf8a270f9e)))) (q (q (q (w 0x95e2f6857f0d3a 0x11141f6836f0e69 0x95c324869307c6 0x2f5448185ed0afe) (w 0x240405089050f7a 0x242c0ed8a5b0cda 0x14744f084af0a7e 0x231426f853b0766)) (q (w 0x23fc509817f0a7a 0x2222050c1ff01fe 0x142422340ff86de 0x28433581fe82ff) (w 0x28450682fd0143 0x2860508a030cde 0x2f94565847d1585 0x3baa0edc4cd13ca))) (q (q (w 0x1420a41ff839a 0x7fe0e381fe84af 0x2bc05a826900e9 0x86c12f87ba85fb) (w 0xc8631585e50c4a 0x240c48280ff1215 0x8f462643cd906e 0xfce06780ec87df)) (q (w 0x26221fec6011a85 0x21dc2b0447d8142 0x6640c787dc895f 0x28409a8502899b) (w 0x13ce03f880089bf 0x239a281cd5b1255 0x674491453d833a 0x15960ca88148ac7))))) (q (q (q (q (w 0x21da2b7c0a1173d 0x65440145878142 0x16ae22c88b28b13 0x1c2a2e1c0a11741) (w 0x26822e2c0a103d2 0x67448646b5856e 0x239c25789228da3 0x10c456444af8142)) (q (w 0x10ac37b887e8e17 0x1cb622c892a8def 0x162239ac1ad0af1 0x3b244924589831e) (w 0x1dfe1f88ae68edb 0x1e7e0ce818f1075 0x45a3d2c2b70529 0x2b223d6c0e10202))) (q (q (w 0x134c4ec47bb8c02 0x1f3605087cc8f9f 0x1712409c4d70af1 0x70c5ab4821811e) (w 0x22ca42bc13d0272 0xad47054859833a 0x21e610f835290ef 0x16ae45685ab1175)) (q (w 0x23dc4778e870bb5 0x1db63b6892a91b3 0x70a497c1ab1ba5 0xa646fe4933847a) (w 0x251c41088a2926f 0x1f4e05087d29043 0x22624a1c19d1251 0x28456e4989833a)))) (q (q (q (w 0x1eee4fb87ba931f 0x602479c8f311e9 0x2840c241818142 0x15b6050856c830b) (w 0x61a0c1c0a10305 0x28428241878142 0x140605085008a0b 0x1102283c0a10a0d)) (q (w 0x28450f44418142 0x1bae05086ea932b 0x26324bac0a112e9 0x28437d498d8142) (w 0x26660508af28df7 0x1ada435c0a110d5 0x2843e846b78142 0x1f5e05087d68fa3))) (q (q (w 0x2c523eac0a10fa9 0x28457c499d8142 0x27460508cd09343 0x2f0a4cbc0a1132d) (w 0x2846a249e18142 0x262e050898a93ef 0x2c32501c0a11799 0x2846ef4a058142)) (q (w 0x28360508df2940f 0x2c9a3e1c0a10f85 0x2846084a118142 0x285e0508aa49427) (w 0x2cda379c0a10de5 0x28464d4a1f8142 0x279e05089e6944b 0x305a513c0a11cc9)))))) (q (q (q (q (q (w 0x2844b74a2f8142 0x2a160508afc92df 0x3a3a407c0a1101d 0x2846ca4aa58142) (w 0x2b0e0508dba957b 0x32fa0f6c0a103d9 0x2847624ad98142 0x2b760508eb695b7)) (q (w 0x2c2a572c0a11991 0x2840334af38142 0x2be60508eaa80cf 0x2c221a5c0a10695) (w 0x2843424afd8142 0x1a1673187d68143 0x2d2a2c3c5871675 0x2c0e31583d3085a))) (q (q (w 0x2232375c1e90dd5 0x4ac5094a0d941a 0xc401383ea9427 0x2c160178204804f) (w 0x2c261478c5f0525 0x25e60c089791bd9 0x240236ec66f0db9 0x5ba375c8950dd6)) (q (w 0x131c3a34b0b80d6 0x1df42bc44c18982 0x33c0ba44c78aee 0x2c560938182961b) (w 0x42258cc1411b71 0x5da084c005001a 0xecc08884350862 0x31439e411189de)))) (q (q (q (w 0x82413e4b25891e 0x841048c84964f 0xa0413f80bd00a6 0x1bbc38681850306) (w 0x9ac5744b3785e2 0x2eec4b14b2d965a 0x8442de4b438452 0x2c9e5938e228b7b)) (q (w 0x2d2e39c8b370715 0x1ada5afc121030d 0x61e0c38b898dde 0x1a8c5cec47d0f81) (w 0x2e866998576973f 0x1c40b78113016d 0x2f0e0c48e049753 0x1f325e6c2990f99))) (q (q (w 0xf8456b4bd786ae 0xa8e151896c97bb 0x7124b6c1f91355 0x33ca5fccb9b013a) (w 0x328a608c14301aa 0x254a60ac5e50c0a 0x2ef44304c178afe 0x1d9c2834c4f80c6)) (q (w 0x314e71585fe8ecf 0x2e1a208c42b0821 0x34fc5c3c00f0012 0x2c402d827098af) (w 0x268c0a442718896 0x31ae1a88c6518bf 0x373c20a8db1048d 0x2d046b54c7184be))))) (q (q (q (q (w 0x171c5a64b41848e 0x18ac574862d0c16 0x1a4a5a6ca3517fe 0x9c6074c798b92) (w 0x4ec5868514804f 0x321614b888a961b 0x1132055c0ab0899 0x29c40554c918056)) (q (w 0xefc03140ab8c56 0x32cc12b8bd8992b 0x95e51a8b3109b2 0x314a64dc7930bfd) (w 0xcfa629c22d044a 0x2eaa650c25b04a6 0x15445d34ca38a7e 0x15540d685748aa3))) (q (q (w 0x332628e8560997f 0x32da668c99b11a5 0x5400b4d018c1a 0x1f40c14d2d8022) (w 0x22dc4f3888c9a67 0x343c0314d399c0e 0x3a5c20a8a831bb2 0x1ab43578b490856)) (q (w 0x1724345862307a6 0x2d343de85970b8e 0x15e42b2468b8cde 0x1a2c3494b49833a) (w 0x2efc69c4d3f8cba 0x31e415a86a71116 0x1dc3ea89df10c2 0x183433582990ce2)))) (q (q (q (w 0x182c3378b4d18e2 0xba41aa80629a73 0x112c20a800d1346 0x31c433586711a72) (w 0x34fc3378b4d0c16 0x19b434589c50c4a 0x2d3665b8b5c8d17 0x27b432d8c79189d)) (q (w 0x2b845a6860d0766 0x1a4a5aec5970cde 0x4844d04d398d4e 0x1e3c16189a09a7f) (w 0x1f446f78a0d0f56 0x2efc0da80c90fa6 0x26f45a0888b161a 0x2a8415a821900e6))) (q (q (w 0x269469c89cf0026 0x2b8455b866b0b2e 0x183433886010cde 0x1a4a064c62d0532) (w 0x372064c0c90d4a 0x1a4a10cc5091a92 0x171c01380c90cba 0x2b845a68b5d0756)) (q (w 0x165c336866f0d16 0x25e44584027946a 0x98435940c995b6 0xb0e3068a830dee) (w 0x1426013868114ed 0x173a345c3a91a85 0x2e7434f46f78436 0x264c2b0890292f3))))))) (q (q (q (q (q (q (w 0x32643e849a58fa2 0x6ec0df85de941b 0x2b6e33b8e3a94ef 0x60a586c67b1c89) (w 0xec05a4b4d8b06 0x388470d4b5d812e 0x28ec3ea4c99939e 0x34e601680ae9477)) (q (w 0x351601e81030229 0x2b414685c90fc5 0xe2c4f58299043a 0xb40c086e70e5e) (w 0x351408a80f10066 0xd1c0b08861007a 0xd5c1bb837302ba 0x58671081210346))) (q (q (w 0x268210ec5230ad9 0x4840d18d4981e2 0x8745d088fa9a97 0x68c47f88c5097a) (w 0x1b9c08e8d5b8ede 0x388401e814111f2 0x1a8a6b4cd4b00c6 0x7241b6838b04b2)) (q (w 0x1ce44f786c3185e 0x2bd43bb877100a2 0x15dc47d821d0a46 0x57c25e8d5b0eca) (w 0x60407c8115023a 0x217c47e8d690306 0x6409081a31186 0x388401e8207112a)))) (q (q (q (w 0x18c0a088f91a96 0x24145dc80b68ee3 0x23ec6b4c8e308b2 0x23fc4628c3d0132) (w 0x23ec30587a69ad7 0x23fc46284e909c6 0x35ac3d3c7ed13d6 0x1acc08e815b03a6)) (q (w 0xf46a5811502be 0x5843b8890b1c42 0x1e9c08e4d6b80c6 0x352c08a815f0d66) (w 0x242c0b08e21007a 0x35ac05780630ee2 0xf46a5811502b6 0x218201ec0631c42))) (q (q (w 0x1dc6074815b1d32 0x56c430826b016d 0x13ac4f547a781d2 0x129c3d381150222) (w 0x27aa088c8ff118a 0x1ac42ac84a789c6 0xec47f88c50222 0x1dc408a41119c42)) (q (w 0x60c0c0807701e2 0x4444858d5b0dce 0x50447c81210346 0x388401d803d02c2) (w 0x23fc4628c3d00c6 0x56c01681168223 0x13ae01d80b7016a 0x47408f802d0ee1))))) (q (q (q (q (w 0x388401d803d0222 0x34e408e411180c6 0x47c710803b02b6 0x1aca3b8ce210076) (w 0x356c057890b02c6 0x3c401681810dce 0x50447c81210346 0x18c710803b02c2)) (q (w 0xc6c36041638222 0x2bd402887a7974a 0x1d941b481830302 0x148c6ad86fb0dce) (w 0x2184359824b1216 0x58c08a80e902be 0x217c47e8771097a 0x23e409081a31186))) (q (q (w 0xf444a81610282 0x23ec0318e210076 0x44447f88c5187a 0xec0ad80b6807b) (w 0x452088c2991c42 0x444710803b02c6 0xa642758063007a 0xf60318e21007a)) (q (w 0x44614f8b4b0d6d 0x30f20afc3771d11 0xf20b0c8ff118a 0x42c08e41638352) (w 0x6a40208e5289d7 0xfae1f58ca88df7 0x6a437d802d0239 0x2ea425346fb8082)))) (q (q (q (w 0x116428e89051772 0x23145a587770ada 0x23fc461885f11fa 0x58447d81a90346) (w 0x1dc625e816303a6 0xf9c08a80eb09d9 0x3a9c02081a90c5a 0x1dc414c82a1120a)) (q (w 0xb4017888711c6 0x1040b080970132 0x330425343e780ee 0x1040d488ff118a) (w 0x1c425344ed8df6 0x72c070816e894f 0x238c2b68e6d0a3a 0x221c5a587710eee))) (q (q (w 0x13b414c82b30152 0x1dc37d84bd07ce 0x230c42f88fd118a 0x58447d81a90346) (w 0x2ba054c1630082 0x6a447f88c5094e 0x2ba1f3c0a90082 0x384085803507d6)) (q (w 0xf9c08f811d01d6 0x6a447f88c50436 0x6a405a80a90082 0xeca054c0a90082) (w 0x8e4034842b1da6 0x5cc07580e1139e 0x23fc462806f02da 0xf402680a902be)))))) (q (q (q (q (q (w 0x1ac64c42398352 0xf443080e902da 0x134054815f0352 0x34f44f542398472) (w 0x10cc03783e790c2 0x57c462817102da 0x6a401e804d0152 0x218201ec2390076)) (q (w 0x2a401e80e91cce 0xf611c803b0352 0x10cc03780a707cd 0x42c070817102da) (w 0x6a4462802d1c42 0xf402680a902be 0xf9e25e898c8473 0x5b428e80a7022e))) (q (q (w 0x23ec0d481a302e2 0x134054815f02c2 0x35a2053c239007a 0xd4211cc03b0132) (w 0x1bc11c89cf00be 0x29c07080e910c2 0x2a40af803d02c6 0x1340d4816111f6)) (q (w 0xafa02fc811007b 0x1f52053c1d303ae 0x17b44bc40a98f22 0xa4c582828e82c3) (w 0x8e63c187d482c7 0xd9c3d343eb8b42 0xd9e56189a106d6 0x204401e88370252)))) (q (q (q (w 0x230c42f88fd063a 0x20c2c188950346 0x48c5234433910e 0x35544818a2506ce) (w 0x68c461885f11fa 0xc6c18c81e90542 0xc74408803d106e 0x20c2c18077112a)) (q (w 0x221c04788e30112 0x279a091c43311f2 0x48c44388950542 0xd9e49788fa8247) (w 0x20dc02fc31d00bd 0x22540d189750867 0x13b606d82e8894f 0x48c44a831f14a5))) (q (q (w 0x1bee2738b108247 0x279a3b8c2db13b2 0x2b6c48347778b06 0x313c1ba8c0c8f4f) (w 0x26ac149821310c2 0x8fc3de85e91a9e 0x1ef430b4adb809a 0x99c58681628c2f)) (q (w 0x185c0eb81d1177e 0x1340918619047e 0x2a8c5f5461793d6 0xd9a3dec69314a6) (w 0x20dc0e483df0f2e 0xe141b7836d0c42 0x1ef43248ad90d3e 0x240c2f687d30f02))))) (q (q (q (q (w 0x231442f88fd0c2e 0xc7c4f588ff1186 0xc7440883190636 0x11f43e0879d112a) (w 0xd9e3d386311216 0x20dc28e83fb1b69 0x874572856d11f2 0x138c65688fb11c6)) (q (w 0x242c1b384bd09d2 0x23fc0d188c5009a 0x225418e881113d6 0x2b821b3c47d0ede) (w 0x14946ec88f903ee 0x20dc14a8293194a 0x2ef4708803d0136 0x15b4233851d0fda))) (q (q (w 0x138c65688fb11c6 0x68c46284bd09d2 0x7de026812311fe 0x2d6c5e4809f15b5) (w 0x31541d5865b139e 0x186447f88c51732 0x1345f082550246 0x19243d58ab08c2f)) (q (w 0x2cd455187d307aa 0x185c203890316b6 0x230c46288fd17c2 0x23e4318861911fe) (w 0x14bc2928533199e 0x1e9c1b3831f0a3a 0x265a299c9eb112a 0x11344818a53076a)))) (q (q (q (w 0x4a44c746179aaa 0x26c246861711f2 0x118c22f87ed0996 0x1164233856d11c6) (w 0x230c47e88fb0a66 0xc7c18e81230346 0x1e9c23e876f112a 0x22bc63444cb906e)) (q (w 0x3ec07c86ef06d6 0xaac4d086b70f9a 0x15e40d787ed0252 0x68c461885f11fa) (w 0x132c2b8853f11f2 0x7dc18c831b106e 0x204423e876f06ce 0xdae4f58895063a))) (q (q (w 0x2c4a265c5550ae9 0xdac01e87ed1c9a 0x11f43b7836703ee 0x22544f5831d1022) (w 0x51e0a383cc83ef 0xd9e47f88c50ee2 0x20dc48585350799 0x24042bf8e3e86d7)) (q (w 0x1a54335866d120e 0xf41b388fb06d6 0x2fb440887ed0f66 0xc7c18c83090556) (w 0xd5c1c589eb063a 0x22540d1885f11fa 0x1cbc2e981f70c32 0xd9e3e987ab0f82)))))))) (q (q (q (q (q (q (q (w 0x320c48086491969 0xc242e981d10cda 0x22545df823510c2 0x1eac0fb81230c32) (w 0xf36483804d0fa6 0xf34299c1d715a9 0x27ac33586190ba6 0x17c3f6436786ce)) (q (w 0x22541b3836b08ce 0x17e3e085d30c32 0x380430c803d028d 0x23ec3e085d3112a) (w 0x24bc41b403d80be 0x27ac18e836f1022 0xf43f682ab0716 0x22540d188c51216))) (q (q (w 0x17c47d872f11fe 0x265201ec47d06ce 0x26ac03b81a3061a 0x7dc01e890303be) (w 0xf644a804d0246 0x1aba02fc1210305 0x2252091c37515e2 0x8fc5414147863e)) (q (w 0x343c72c862683ef 0x87c11a85db0bd6 0xdae271869286cf 0x182c35383cd9022) (w 0x33745848627063a 0x23fc44a88c506ce 0x24143ea8791009a 0x188c1e64367807a)))) (q (q (q (w 0x1974687831d0c16 0x24042bf83671c96 0x23fc44a88c5009a 0x19b401e89051206) (w 0x241c0fb81471212 0xd9e01e8905009a 0x38021e6c1ab1741 0x2bc4311869309c6)) (q (w 0x23fc4628cb90bca 0xc243ab46179c96 0x26dc31d878b0d4f 0x1f343c187ab0636) (w 0x240c2bf87d50fa6 0x24040d1885f11fa 0x1ef411f86168f7b 0x22be48489050532))) (q (q (w 0xf44828a5702c5 0x26ec1878184925f 0x1e0c3d585a10c76 0x1f543e985ad0dde) (w 0x18b43de857f0d6e 0x22bc497823f1206 0x13448388950346 0xd9c485803d120a)) (q (w 0x51c4848e451202 0x15fc72187d48f7b 0x87c11f8903115f 0xf4482804d125e) (w 0x242c32589091202 0x1e4434c85da925f 0x240c2bf87d50f9a 0x24040d1821f047e))))) (q (q (q (q (w 0x176402b85da9377 0x1f343c8831b0d32 0x185c481857f0faa 0x242449782991376) (w 0x24043de864b0ca6 0x23f41b3890b1c8a 0x13419788950346 0x9cc483803d120a)) (q (w 0xd9e7228a7a80af 0x19744f5405780ae 0x241430086af10c2 0x1344308375007a) (w 0xe2c1b784328c2f 0x185a219c8950346 0x2ffc4e2823b0436 0xf4482804d1506))) (q (q (w 0x3aa413f461786ce 0x204401d80388d33 0x273c188831d01e2 0x1fb464f80b905aa) (w 0x234040829d0536 0x9f42d08077010e 0x17141e7820105d6 0x17042e3886103d2)) (q (w 0x51c48485c913fa 0xf448288950b5a 0x1adc38e870d120e 0x221c47187d50f06) (w 0x129c34c408780ae 0x8ec043862d0532 0x2414026821f0486 0x1c3430b890b007a)))) (q (q (q (w 0x238c02b88870d6e 0x10841c286a2810f 0x11f43e08c370e8a 0x129c75489e6811b) (w 0x168c24583b7011a 0x21840f483b305d6 0x24242e489fd0b8e 0x217c47e85ad028e)) (q (w 0x23fc44a88c3118a 0x1f543c1803d120a 0x2364858057110e 0x129c3f680811695) (w 0x234100c62d0532 0x68c461885f11fa 0x221c35b86171216 0x241466588e300ae))) (q (q (w 0x17942f58cb9007a 0xdaa043c367010e 0x197468784310c46 0x279c529408d977a) (w 0x2345dc87ed0102 0xc7c484831d1022 0x241447f88c50532 0x3a8c4fe89ea811b)) (q (w 0x234316827d8b5a 0xf44828895009a 0x1f543c18903120e 0x15c44388e3010e) (w 0xf413e8894811b 0x1f543c18887120e 0x234485820100ae 0x238c04389030d6e)))))) (q (q (q (q (q (w 0x68c461885f11fa 0x15c443803d120a 0x31e43368bd8810f 0x242415e81d30cce) (w 0x15c44a831f094e 0xa64312826b010e 0x242c01e89050c5a 0x24145998bf7075a)) (q (w 0x2042046c5d3007a 0x242418e802709c6 0x2314046860b063e 0x189404388ff112a) (w 0x1baa046c03d120a 0x383c3368583061a 0xda418d86c10e02 0x23f43e684a706da))) (q (q (w 0xcbc44a81a310be 0x1343168299110e 0xf448289c51216 0x23448186b70e1a) (w 0x23644a89e900ae 0x241404685c113d5 0x8e47514201807a 0x2a0a13ec9071206)) (q (w 0x1dda1b5cbff126e 0x11f439788950866 0x38f40c143cf910e 0x3e40c044338b8a) (w 0x10cc04484931866 0xbac61b8c310e02 0xa6c315860510c2 0x24242e483cf0532)))) (q (q (q (w 0x230c42f88fd028e 0x174c026832f0346 0xed456b88f90dde 0x21c3ea87830b46) (w 0x1adc386836b1216 0x7a404685ad04fa 0xd9c1008901112a 0xf44828057110e)) (q (w 0x1361f88a3a807b 0x60c0c280fb0249 0xf671d803c80af 0x3362043cb890305) (w 0x141a046c37706e6 0x12cc75a412587e2 0x10ac22241478cf2 0x6c1128a448403))) (q (q (w 0x26840c1833f009e 0x1f4439187d70d9a 0x104c216830084fb 0x14fc679851708ee) (w 0x2ffc143844c86cf 0xd74517436b877e 0xd7c5cf43cf8256 0x129e3258a048867)) (q (w 0x168e230846513e9 0x112c22683e11589 0x76e26981da8b83 0x2112269c57f13c1) (w 0xc4c1aa4605831e 0x199e0c789748c2f 0x15dc04d85c10af1 0x2a605485de8d33))))) (q (q (q (q (w 0x35ba375c31f1179 0x2cda38ec57909ce 0xa040dc8831107a 0x31a448d47778e1a) (w 0x1bbc3e6877706de 0x21223bbc1a30d6e 0x275c3bb47bd831e 0x135c61e8ed50532)) (q (w 0x1a6444580770af2 0x2de234cc71d0896 0x13d42a1471d884e 0xd3c168851489eb) (w 0xb4633586430c82 0x150e13786ab0c29 0x18ea321c2b11115 0xdbc41d466b8c96))) (q (q (w 0x2046169899c8eef 0xc743ff86710fc9 0x290c284431d8656 0xd6c4e9818290c3) (w 0x1bbc07d83190636 0x221e35b89950f9a 0x2e9419e83590d81 0x270c56f489582f6)) (q (w 0x1b3c16488951342 0x9042f442c98d6e 0x96438e48958816 0x21404582c88e3b) (w 0xe2c443835b0636 0x46a443c47d0e5e 0x6a4685492f807e 0x26ee6158bfe926f)))) (q (q (q (w 0x8fc14982131355 0x1f6608187d893d3 0x2f924f5c13902d9 0x1102270c4e109ce) (w 0xac443744e7811e 0xb7475c828f13fb 0x295e3d5863a9477 0x24822b2c19d0ac9)) (q (w 0x10bc6974a15942a 0x2c413182469547 0x2b5e11e8a3a95ab 0x210a56dccb51229) (w 0x12842434adf996a 0x2b96714838a890f 0x2c2a2f3c4050bcd 0x6243cf89bd027a))) (q (q (w 0x247e0ce891e95e3 0x2b60c480ad1379 0x212a582c4a30909 0x3502585c8bf162a) (w 0x28d44604b0d9712 0x16f61ef85bc9623 0x1ac22d4c5a90c59 0x3442589c67d1c12)) (q (w 0xd1c6e845c98b92 0x2cde0eb8cde966b 0x2b425adcd930765 0x2cdc3094b998a7e) (w 0xf2c5394b9f9a8e 0x11dc6374a73813e 0xb8c2ea4ba18756 0x2ee6082892e8bab))))))) (q (q (q (q (q (q (w 0x1e7a5f0c099181d 0xdec5c74be59c6a 0x151e2a38ba6971f 0x3042218c4311271) (w 0x343c64939801a 0x1a660d786988f1b 0x2bba1d8c3b11741 0x165c5644aef8b2e)) (q (w 0xf4e51a83d29593 0x1c2a4edc39713b5 0x7745c3470b8752 0x2e1e0dd8bac946b) (w 0x51a5a6c1a31699 0x13a427041478cde 0x18465cf861089c3 0x2c92022c3ab0089))) (q (q (w 0x6a45d443938726 0x18f60d4863c964b 0x2d0a5cfc1bb18a5 0x8fc1494b4384a6) (w 0x19e34080669743 0x76a385c3af0e15 0x1a041a541db89aa 0x2ea611f8c148697)) (q (w 0xeca4bbc9770305 0x9bc51f4bad8786 0xb46168864697d7 0x164a323c09f1c15) (w 0x1682608c37906ea 0xd8c6404c158b1a 0x249c50a83ea86c7 0x31f44c649279242)))) (q (q (q (w 0x3ab477088149857 0x313e53f89e8902b 0x3162629c20310dd 0x3a843124c4f989e) (w 0x31be65c86030c56 0x53c0a5805902ed 0x52e1c0817080b3 0xe06405832b1179)) (q (w 0x492160c0af0581 0x18345b74125826a 0x281c76081829017 0x2dbe0308416940f) (w 0x31e6003800d0145 0x223263ecd211235 0xc7c4ac4c818dd6 0x4d45174c999146))) (q (q (w 0x32b663783fc9953 0x1eb24c2c1011309 0x23c4784ccb9306 0x337e08080dc999f) (w 0x2824417836f117d 0x16602c81709413 0xa5a4fec2b513f9 0x27c5184bf997f2)) (q (w 0x348614f87ee9a17 0x329e28b8ca70a35 0xf325a2c4091689 0x129460c4d2f8b2e) (w 0x15b6740856c894b 0x1a8c61782590d81 0x2e1a60cc38b041a 0xcec0298d39849a))))) (q (q (q (q (w 0xf741794d3d867a 0x352e1bd858885e7 0x353e06980cd0229 0x15e416d86fb1589) (w 0x3844f54ac592fa 0x2cfe59f8cee93d7 0x20fa677c6790079 0x356e2aa883f831e)) (q (w 0x16242aa88330ee1 0x13346ad8555031e 0x35a652a88a09ab7 0x7540ec85970589) (w 0x35be6ee8ec09ad7 0x20ca6bec35d1069 0x8a45174d8d831e 0x364e0cc87e49b23))) (q (q (w 0x2d2a6cace7b112d 0x235455d87fb0332 0x1a1246ac875126a 0x21146cdc08f031e) (w 0x37fc64c4dab922e 0x21244c588409b63 0x19c43654dbb908a 0x31aa365cbc903ae)) (q (w 0x155429f826506f2 0xde40eb8ec70d96 0x2ebe3388bae9793 0x31ae1bc81d71d8d) (w 0x33da18ec31d0fb5 0x288c6d582a1134a 0x19c454c87d51116 0x174090851d0cfa)))) (q (q (q (w 0x17ac1328e5d06a2 0x155429f8baf18d6 0x238a365c3790d96 0x19ec5e486cb0cfa) (w 0x1b2c33886628d97 0xb02365c67706f2 0x2ed4565426984d2 0xe3e1c7859e8583)) (q (w 0x17a24d2c32b1005 0x288e11f839d0732 0x106e20d84230bb1 0x82610882090b41) (w 0x2a6645c857f116d 0x26b25d7ccf91141 0x76c2b84bb58452 0x2f6c5ee83b283b7))) (q (q (w 0x16fe3c585be9793 0xaf65ff89bb0579 0x21a5edc7050465 0x1bec5694bdd80ee) (w 0x18045b383fc98d7 0x14c1dc873c96cf 0xf5c239846f1afe 0x15fc2b084410836)) (q (w 0x1e443a983f110f6 0x1cf63eb87690faa 0x1fea554c3ed1551 0x1fd41e64cf78332) (w 0x6540cc87db0fd2 0x111a3fac4cd137a 0x77c6a9861b14b2 0x33e60d68d3094b3)))))) (q (q (q (q (q (w 0x25b25f7c5ad17dd 0xd418b496d813e 0x19dc653844f0692 0x36ae0fc8b9b013e) (w 0x36aa6e1c5ed1299 0x240c4838a1f07da 0x25b410f867b1202 0x36ae33b81f91736)) (q (w 0x107c12d874f07ed 0x1f45a543f78b1e 0x2d360908b4c8e9f 0xd4410f858304fd) (w 0x1c3444587cd06ae 0x2c146334dd38d6e 0x26f426685410a2a 0x329c1fd8dd30312))) (q (q (w 0x222c3eb86cd169a 0x1682582c6771b56 0x176413a85eb1656 0x15fc39d83ed143e) (w 0x2aec14f87fd0fee 0x1e443c18b050532 0x36ac445867b0faa 0xa7c3a747fd8cee)) (q (w 0x21c43fc81990e9f 0x1adc3fe88d11262 0x1ff66c18dab1116 0x31ea468c0991aa9) (w 0x2aee4928923142a 0x1762582c0991921 0x1e443c1857f1646 0x240448189070faa)))) (q (q (q (w 0x3b0c56a4b2387da 0xed452c803895ab 0x1f543c887831646 0x240c483857f0e76) (w 0x241433b867b1202 0x2645208b050132 0x2c16256873a94b3 0x19ec52c8be10ce2)) (q (w 0x2b0a52cc7fd11a2 0x2bee4458ad515f6 0x2102591c4ad0895 0x2962595c94d06de) (w 0x9c252cc005000e 0x2bec1a28ce11b8e 0x385c1384afb8c32 0x2412138c5971592))) (q (q (w 0x371a2cbc27315f6 0x222c5cd82950686 0xbf40c482710b2e 0xc5c16e8a5909ea) (w 0xdc01580350ce2 0x28ac46886770786 0x1ff404c873b07f6 0x314a138c005000e)) (q (w 0x9c422644f593ca 0x1400387fd0132 0x17ac31088d484e3 0x1e7413f821f0bca) (w 0x1adc23e80770e1a 0x222c3f1844d1662 0x1bdc32383a90786 0x29ec33885cf0b9a))))) (q (q (q (q (w 0x2c0a2cbc5ad0cee 0x2c69585d10436 0x1433d85970ce2 0xc475a45cd84e2) (w 0x19ec2cb86710b9a 0x217c08845cd84e2 0x4463f688fd1186 0x36846cb8b290312)) (q (w 0xb40178623062e 0x2c226832100ee 0x165c6ae8bb70b2a 0x19dc33d8a7b04e2) (w 0xbe2e6896d1116 0x26f4088c5830221 0xbc2e6896d1116 0x62459480ac805f))) (q (q (w 0x17441d9821b0222 0xbc1e180310056 0x2edc6ae888b00e6 0x165c33885cd12da) (w 0x29ec13880050016 0xbe2ca86770cf6 0x25744af8ecd12a1 0x36bc48140319292)) (q (w 0x371c01889011212 0x1e743c183170686 0x1f541da803503a6 0x113414c82c508fa) (w 0x211c14a8671046a 0x27c0fc8b9b12da 0x1d3a018c67b0cee 0x1fb40d188c310be)))) (q (q (q (w 0xc447e86b71116 0x1ce0168a408063 0x1b341ab8b4d06a1 0x17843fa87d70f9a) (w 0x189414c842d082a 0x14445873b0c5a 0xbe018802f04e2 0x27c607867b1609)) (q (w 0x2b6018802f12da 0x2b46b58b0f18e1 0xa545cd8c0f0cf6 0x25b404f827103f2) (w 0xbe3388031005e 0x129a018c1951045 0x180448580ad8a46 0x2b242f5842d082a))) (q (q (w 0x242448388f911f6 0x9c40028c0f0e76 0x44601786770132 0x1cec6978b8505f9) (w 0x2c0028111035e 0xbc64e803b0132 0x9a40ea82be8223 0x86e0d780b50d32)) (q (w 0xe45fd84a91759 0x7541098d45178e 0x40c05a8269057e 0x2c04c803b0436) (w 0x118c3bb896284d3 0x72436387450f32 0x34244b4842304b6 0x122c5728b2b0b5e))))))))) (q (q (q (q (q (q (q (q (w 0x17840dc83b319c2 0x2b5451285d3134e 0xf0c6d68909043e 0xafc10382130072) (w 0x11f43ce81031116 0x6a447e87d50f06 0x1f341788357014e 0x1ce400282990e76)) (q (w 0x62413886770d6e 0xec088821b04d2 0x3274005802f0132 0x84e12f8dac814f) (w 0x84c15f81d5014d 0xa643e683570e76 0x9a40d4818904e2 0x29e64e802f0222))) (q (q (w 0xd420eacaa30e75 0x2c40ea826d04c6 0x9a40d48e6f014e 0x26401d811104e2) (w 0x29e33d8c9d005e 0x31c418b83af1b41 0x35cc14a8ca51736 0x2c1c138844d006a)) (q (w 0xbc04c80a703f2 0x29e6d08316805f 0x1ada017c671005d 0x143ad41118e9e) (w 0x1404e83ee83ab 0x86e26b8d048427 0x1e7a12fc79f0b12 0x32cc50042699a0a)))) (q (q (q (w 0x19ec59486fb0af2 0x20fc2c48189000e 0x97e266879f04be 0x1a2136c18f0ef1) (w 0x268c1ff806d1b9e 0x1a6405a4069812a 0x9c600580990076 0x1a64059806d1a4d)) (q (w 0x9c41368011012a 0x16243cf818904be 0x2b1a036c83f099a 0x1a1c2fc425f83a6) (w 0x129a138c3270652 0x26dc34f42bf8c36 0x844413883d0c36 0x20f434485b91c26))) (q (q (w 0x1f043db864b1062 0x20ec424856908fa 0x1e743e08270858b 0x20c4413883d08fa) (w 0x12fc26282fd8c96 0x302a190c83b1092 0xb14190847d057e 0x20da15fc8490c96)) (q (w 0x192c30c8dbb0cf2 0x367c41542c59092 0x6bc3ee874f1412 0x27842be85790312) (w 0xbf4261848d1006 0x1f0c25385eb07ba 0x210c16284bd0d6e 0x20c4413883d15b2))))) (q (q (q (q (w 0xafc424864b0d2a 0x1ca433d8840858b 0x1f3418f869b105a 0x6240d787dd0556) (w 0xb14439847d0f3a 0x21244d28849057e 0xb1660985e4857f 0xf217ec0771741)) (q (w 0x35fc43843218cde 0x270a1d7c1bb037e 0x1ee0c2818100f6 0x274a1f7c1ad167d) (w 0x372476e43ff864a 0x36d2162c23f058a 0x147c580448b8a96 0x130e22884c1131a))) (q (q (w 0xb6c2bc86990ef9 0x3042834583835e 0x1f5c3b4812f1342 0xaf474b8662825f) (w 0x16561f68af4857b 0x1f5c57986e505e5 0x108c2fe45358a6a 0xcc01689aa8847)) (q (w 0xa542d4844c8067 0xa6417e81828b2f 0xbf635b87cd0dde 0x357a2d4c0770305) (w 0x1b2c59b45b983be 0xbd40b045cd846a 0x298a2e7cbed136e 0x296c4ae45e1860e)))) (q (q (q (w 0x1d1425f898c8bf3 0x119423081c90f2e 0x17f61938329054a 0x7ee0fc81fb00cd) (w 0x101c1e5809f089d 0x191e2cd86728c37 0x2320fec1fd160d 0xc7c2fc467398c6)) (q (w 0x188e3118b088bf3 0xea4343c60b1591 0x17e433e88a48d33 0xfb457145f9920e) (w 0x38d42a5846d0a2e 0x18fa37bc1210d37 0x1ae43a082cf08e2 0x17fc2db87930f2a))) (q (q (w 0x7c12c820f0c3a 0xa0c51283db00a2 0x1e0c35b870d1aa6 0x107c3e887a90faa) (w 0x582167c57f0152 0x19d42fc44718c96 0x208c18f8d1a8c3b 0xe145e5475b8cde)) (q (w 0x15fc3bf477786ae 0x147c29089f48eff 0x1f9403f88928a43 0x1ffc03f88f48f2b) (w 0x1ffc0cd89288fc7 0xd9401580468337 0x39da015c4bb0236 0x3dc3ad40478b32)))))) (q (q (q (q (q (w 0x16661da8a4886cb 0x1fd607b875b1bdd 0xf23fec53f0a29 0x3ad2401c5f90cea) (w 0x278a1f1c5d107c6 0x16642d245d18a7e 0xd84166833c8b33 0xd861b28de4867b)) (q (w 0x26821b2c1471635 0x11341da8997061a 0x1ef434280771057 0x8fc4a986750bf2) (w 0x2124453894b0242 0x1e6c0a189190272 0xbf2418c6790426 0x20de63282fd86ae))) (q (q (w 0x1134695867d13fd 0x60c03b8c4d10e7 0x48441b87d70d9a 0x166c0a1800d000e) (w 0x24a456287fe906f 0x62c0c8818d1046 0x62e424893f0312 0x20de5278139106e)) (q (w 0x22964d18a6b0f35 0x3192468c0770309 0xa3c0cc829917ae 0x1ffc395809f0f36) (w 0x212246aca9d0136 0x263434284fb06f6 0x135c24d89291232 0x46c0c484bd1306)))) (q (q (q (w 0x3dc48488231a9e 0x33406d88df127e 0x64c08a88228937 0x1c6c36688d10312) (w 0x31fc066849b0622 0x237c6328355058e 0x77c04d87ff00ee 0x27c3cd8837042a)) (q (w 0x7cc453872b153a 0x29340b1411591aa 0x30ec1718d7904ce 0x45441b8c6506aa) (w 0x38c404f81cc8937 0xd446bc82671536 0x126c08a88df1876 0x45424d88a4822b))) (q (q (w 0x126e3188a5e822b 0x25646e080971ad9 0x24fc5c881f91476 0x1c24d811511ea) (w 0x20de6ce871b86a2 0x256439e89fd0e31 0x24f446e877f0d2e 0x1eac31d893f10fa)) (q (w 0xfc42ec82c70fa6 0x1c663ea87910afe 0x1ab4424851d1599 0x17ac38c896106f6) (w 0xb7c47a83f10bb2 0x1da441b871b0f36 0x19243ea87910fae 0x17e44a5857f0c76))))) (q (q (q (q (w 0x4543e987ab0936 0x33cc48c48a5858e 0x1e6c06d8953114a 0x2582452c1150e36) (w 0x20a428e86ab0d46 0x31646cf85eb1212 0x45423e87c1114a 0x1c6c3cd849b14f6)) (q (w 0xb1238dc83706ae 0x254c53f8c4f18ae 0x237c49f89610e32 0x1c6648c811511ea) (w 0x334c3de808b0d09 0x18fc2ec825308e6 0x254c2bf83f11afe 0x2fcc42481f31b8a))) (q (q (w 0x1eac3c8871906f6 0x237448c87d30faa 0x23d4139832f127e 0xd4461d804b14f6) (w 0x4542fc82c7190e 0x1c6638d849b1296 0x24a40d28bcd1a49 0x2fcc3fe884903e6)) (q (w 0xd441ab893f1882 0x222474d8ae6906f 0x3041078a44914b 0x354c12587cd0046) (w 0x33640cc8a85132e 0x27f45c587ff03be 0x22944ac8b9715ae 0x11b441b89610ca6)))) (q (q (q (w 0x1f043c8863f0c76 0x11f43ea87810f56 0x39c44a9857f0fa6 0xd4464383570e32) (w 0xb1c38d804b1876 0x24fc43e893d11ba 0x17e408a894b11ea 0x1d0224dc49b14f6)) (q (w 0x334c38183b9180e 0x1e041f880a9045e 0x126c1aa47198fa6 0x1f3414c8dd08937) (w 0x25842c3836f1232 0x161e08a88f511be 0xabc1598047183d 0x174c2c3834d19ba))) (q (q (w 0x18643de884911be 0x3e43628658808f 0x1f444d0808b0f52 0x12c0a289190d0a) (w 0x29ec2cd81fd0f36 0x25846298c0d0bd2 0xb8445385f90cce 0xb1c6bc8da105d6)) (q (w 0x319414c82af0566 0x11c4a98db3069a 0x237c49f887d11ba 0x23d43de81211092) (w 0x48411f82fd022a 0x26ec60840478f7a 0x1a8c12c82ac8097 0x25841c1852b05d6))))))) (q (q (q (q (q (q (w 0x1cbc1c5820d0096 0xd5c37486e713de 0x36cc0c189190e4a 0x36dc15b80771ba2) (w 0x24f43de804712b2 0x29413988df10fa 0x11e0908849047e 0x12e11f8a4d0935)) (q (w 0x12c0908199010d 0x35c3cd80970ffe 0x296025805d00ee 0x2d5c14c819912ed) (w 0x45446f807718f2 0xd341ab804b0242 0x2963ff823f014a 0x4e40a1804718b1))) (q (q (w 0x17405280970f36 0x11e025823f022a 0x50c679847f1211 0x1e6a025c047001a) (w 0x2122052c0970126 0x6240cd818d1a62 0xdbc60c40d78ffe 0x145c09b86b90a3a)) (q (w 0x641f683f512c2 0x8f40e180a906ce 0x252c24d857f043e 0x2cbc09080bd0cf2) (w 0x1cbc3e086cd1252 0x11f43eb8a8508b6 0x237419786750bf2 0x254c46f887d127a)))) (q (q (q (w 0x1ffc27c804711ea 0x242402580a501ae 0x24fc1e683608097 0x125c26940d791be) (w 0x11bc33d887b1296 0x35c45386770bf2 0x212409986b913ea 0x11047678b2f0046)) (q (w 0x114c3a986cd1252 0x2a14097845708b6 0x24f446e87d50fae 0x254c48c83f110fa) (w 0x11c47a80770332 0x237c26340d78096 0x4de0c482b71286 0x87c24d867319b9))) (q (q (w 0x1dc44b085ed009a 0x24fc3de80310272 0xdcc6de403191be 0xacc6bc87bd05be) (w 0x6360528287055e 0x256422c80311251 0x246447a8953026e 0x63405280470096)) (q (w 0x2632018c0d70ffe 0x14844fa887b091a 0x60c01181330d72 0x11443a986cd0882) (w 0x1f543eb899508aa 0x21f449e88dd00ee 0x254c025891907e2 0x29405c88f5008e))))) (q (q (q (q (w 0x4de01880d70ffe 0x24241de873d0c39 0x8c43e893d11ba 0xfc43ea87530882) (w 0x38144b0418d91ea 0x63421089f50a4e 0x1ae436281ad0e96 0xf5c01181331092)) (q (w 0x1b34220818318d2 0x1f543eb89950ea6 0xfc443e893d11ba 0x1ffc47a89531232) (w 0xc409b89290172 0x12c06b87ff014a 0x2652018c04700ee 0x62c02b404b8332))) (q (q (w 0x16c407087471092 0x11b4248895901ba 0x16b431f863b0c5e 0xed42d2859f061e) (w 0x21f449e88dd00ee 0x3c404e809f0f36 0xa1c22280f71046 0x1e0433e88a71062)) (q (w 0x1f5c36687d30f56 0x176c20f85eb07da 0x15fc05487d50f22 0x242433c894b0bf2) (w 0x11c4a98a5d013e 0x2960188115043e 0x246427f81990305 0xb1c06d863f0a36)))) (q (q (q (w 0x1eac36683ed014a 0x15fc3e987d70152 0x19f441886791296 0x87c4a980771212) (w 0x1e6c04d87ff022a 0x17e4018809d013e 0x1ffc025804714ba 0xc603b80310136)) (q (w 0x22ec4d986050f99 0x20fc0c48ed4808f 0x2d3a025c589099a 0x11f4508898f0f82) (w 0x29621e8504813b 0x162413484d70345 0x23c04340d78f3e 0x62e15b8ae8826f))) (q (q (w 0x1f6a0c6c25916f1 0x234a0cdc199032a 0x17dc50241fd9746 0x2c7445b42698a52) (w 0xc6469e42fd9176 0x2bfa1b3c20d05a6 0x1cdc2fc43bd8126 0x115e04788c088a7)) (q (w 0x1982170c2e10bf1 0x26fc2fc44d38c62 0xba631882e889ff 0x1222242c6310909) (w 0x12042fc44898c62 0x149e318867e8903 0x17e2294c6410bf1 0xb9c2fc42e585ca)))))) (q (q (q (q (q (w 0x161e3188a7a85cf 0xc022fbc6311525 0x18c45d543018c62 0x19665fa85f88c83) (w 0x2e9a330c63116e5 0x18c45ea46738c62 0x19de3188c868ceb 0x198a285c6310a15)) (q (w 0x18c46d246638c62 0x195e32b85f88cff 0x199238dc63119c1 0x18c475946658c62) (w 0x1cde3188bbe8e4b 0x34ea3a0c63114c1 0x18c468947538c62 0x20c63188e6a8f7b))) (q (q (w 0x151a218c6310861 0x18c412a45478c62 0x20de3188b9084ab 0x154241fc63111e5) (w 0x1aa42fc45518c62 0x127e318849e8d53 0x31d2452c6311945 0x18c430848d18c62)) (q (w 0x23563188b928c23 0x1382479c631124d 0xb442fc44e18c62 0x121e318848685a3) (w 0x329a2fcc631166d 0x18c415e49078c62 0x13b631884ec857b 0xb6a2e6c6310b99)))) (q (q (q (w 0x9341c5463198d6 0xc2c360835b0672 0x1b3c39c831b0632 0x249e4d988ba8673) (w 0x2a24a4cde31575 0x254633c861d1aca 0x257615982af001d 0x257e3ea857f1c5d)) (q (w 0x176a4b1c8ed11de 0x1f543c8804d1bc2 0x25a61af869e809b 0xb343b082f71419) (w 0x5ca17bc6b70d9e 0x354a0a7cc5b029e 0x16f431047618b5e 0x25b62318c208b7b))) (q (q (w 0x18724bbc51d1319 0x2632285c4bb0a16 0x135440488990342 0x20b425e851d09ba) (w 0x226425e89768343 0x26ce448889d0f9e 0x22743e78899034a 0xdbc3e147cf9122)) (q (w 0x68445387cf1152 0x22620d0c82d0a3a 0x12f45798d5709ae 0x20a442747cf905a) (w 0x224c44b83c914e6 0x12f44c684590a4a 0x19cc44c88a30793 0x224444e898309ae))))) (q (q (q (q (w 0x63c3e788a90342 0x20b24dfcd57105a 0x224426c81a10792 0x226426e8815113a) (w 0x22a21e4c9bf09aa 0xf244518af31836 0x13640d0882d097a 0x137440a889d1122)) (q (w 0xf264df84d51132 0x135c3ad866f0929 0x20564c18d56892b 0x1dda4dfc891113a) (w 0x262c561879d0c92 0x26fc33988a308fa 0x22640d287cf1152 0x229c33c889f092a))) (q (q (w 0x6841e4888b0cde 0x228a0d0c82d097a 0x14bc44b896d0a8e 0x2a944c683270a4a) (w 0x223c426889b114e 0x20b40d2888d097a 0x25b460d88a28793 0x213444d8aa5064a)) (q (w 0x2234297851d111e 0xf2426e8809105a 0x12f40d2898d0342 0x135c6ab41a1905a) (w 0x22a40d0889909aa 0x227426c88148343 0x69457943c99122 0xf240d0882d097a)))) (q (q (q (w 0x1d6c0cf87ce892b 0x125444c84d509ae 0x68641683c90342 0xf21e4c3a909ed) (w 0x22741e641a18342 0x1a046ab81a11122 0x229c26a803c892b 0xbec1a74495892a)) (q (w 0x5c406780ed09ab 0x33e24e81a10282 0x5bc6ab842f09b1 0x1274067837307e6) (w 0x224444e8db51a2a 0xf44bb81a10282 0x226425e8809032e 0x3b2c45140cf892a))) (q (q (w 0x11c40ce87cd0d12 0xd5c1bd88a91b52 0x11f445081730f6e 0x229c200842d085e) (w 0x136c26e854917c6 0x12f4448889d1306 0x6840a084951132 0x2622067c03d019e)) (q (w 0x44c05743f3892a 0x1c462d817718c2 0x116423388930fca 0x147461186731146) (w 0xfcc567898d1152 0x227401e898309ba 0x22640d084bd1122 0x2d92089c897092a)))))))) (q (q (q (q (q (q (w 0xeb41e48071177a 0xc0c35843f386f6 0x316c0bb84a901da 0x1352076c1a106f6) (w 0x224a0adc37b02b6 0x3cc35c80851352 0x5c409089a10306 0x39c427801902b6)) (q (w 0x1ac1bd888f109a 0x1adc37784f101da 0x125444c8809032e 0xf7c29040e78342) (w 0x19242fb868901ce 0x229c23e87b70d62 0x225c25e888f1136 0xdec24a8899019e))) (q (q (w 0x1362073c51d0342 0x227428e80e707e6 0x125401e81a11122 0x20240cb84bd131a) (w 0x2d92073c4951132 0x15643598bbd086a 0x3b61bd84d9099e 0x17dc18181d71bd5)) (q (w 0x3b41e489b30d62 0x224444e837b01ce 0x202401e81970342 0x65c73c84951132) (w 0x33c44b81131012 0x33e24a8899097a 0x147424a83e71131 0x39e24a8899033a)))) (q (q (q (w 0x227c076c67900c5 0x1a0c25e88a31316 0x3bcc1c54113914e 0x56e231896d0e8e) (w 0x4d431986f7112d 0x8941ad8a2f0676 0x27e434c898282ef 0x26e4449807700c6)) (q (w 0x1dac3a3853908aa 0x22840bb86f50d8e 0x22a40ad88a30f42 0xca4324864d0c96) (w 0x226c3448d57064e 0x224444e888f109a 0x229c44681a102a2 0x1f5c36687b70e5e))) (q (q (w 0x1adc36787d30f56 0x263421087d50f22 0x22640ce847d097a 0x27145d7415b892a) (w 0x123c454859b13c2 0x1e1c3a38e130b76 0x213444d86f10d8e 0x125444c84bd111e)) (q (w 0x5de30c847d0f6e 0x5dc1ad8aab0715 0x1a0c19383290226 0x10840ad85ad07be) (w 0x11f4397819d131a 0x125444c84bd114e 0x39e07380cf111a 0x125444c845919ad))))) (q (q (q (q (w 0x56e0c7882c8227 0x224444e8c3d1311 0x20220adcd9302b6 0xf20bbc15b032a) (w 0xf9e448889d07de 0x103a1f9ccff1119 0x2234622803d17fa 0x103e44b83ed1642)) (q (w 0x176444985f50e31 0x22845d78a910836 0x4cc2378c45007a 0x4bc2828501111a) (w 0x5dc447889b1642 0x1e443eb8769113e 0x228221ac8850faa 0x1e541f88b0d07e6))) (q (q (w 0xf21f9c1771126 0x103c21a83f31522 0x1f5c0888769110a 0x5dc447884d1136) (w 0x59444b87e50b0e 0x153c2a9854102b2 0x37dc45485710a3a 0xf9c24a8891113a)) (q (w 0x355a0acc4950af2 0x12542bc81ab0cda 0x15ca0acca6302b2 0x116c70c43e78356) (w 0x103e183803c87e7 0x18340ec8d0d13d9 0x7b2133cbd104ce 0x99c41988ab024e)))) (q (q (q (w 0x39545e8835706f2 0x123455842678a96 0x1eac3c889e10836 0x1f542bf898d07ba) (w 0x232446781a50fa6 0x232c3368cd11066 0x2044f341a5871a 0x20614c82b11116)) (q (w 0x19240d28d0113d9 0x14742a5853f04ce 0x395430681d909f2 0x3a5c33141a59016) (w 0x69672a81a504cf 0x198a1c6c2b90c55 0xde438d43dd86fe 0xae46c3441b83ae))) (q (q (w 0x6744644435937a 0x2a1c4eb8434891b 0x10d60c481d914da 0x1394419819f1019) (w 0x34b20cfc1891396 0x2c46481a7071a 0x171c5a341a78c1a 0x12745b6871e893b)) (q (w 0x69c4de860d03b2 0x67a0d3c4350f3e 0x62421a81a71c0a 0xb4c52b419f83b2) (w 0x233c455857f0fa6 0x69e306866d19a2 0x5f61bf860d02f9 0x15fc09088790151)))))) (q (q (q (q (q (w 0x69c17483f10ac2 0x544638cd1119e 0x1abc3248d0116da 0xc1c59687d11326) (w 0x183432b81d903ae 0x1c7c28e81a506fe 0x263446441a78a12 0x10d626c803c86ff)) (q (w 0x15640d384bd06fe 0xc1c0be871f0a3a 0xf740bec19f03b2 0xc645da8370834f) (w 0x38743ff829f0636 0x1adc39c870d071a 0x24f443e89531296 0x1a54673888b063e))) (q (q (w 0x5440cf824b060e 0x191a0cfc60d02fa 0xfaa0cfc19f034e 0x252c6fa86250b5a) (w 0x2a0c229857d063e 0x2ffc1588e9f1116 0x7440eb8307033e 0x18340d3817d03b2)) (q (w 0x67e1ae81ec82fb 0x1ebc3c586a71c7d 0xc6418d86f50d8e 0x186445a8851034f) (w 0x1eac3c0824b0d2a 0x8d40b141ed8fa6 0xc2460a416383a2 0x192431d81bd034e)))) (q (q (q (w 0x18640f683790d5e 0x1e04306824b0d2a 0x21820e8c7d30f56 0xb0c1fe8cd10872) (w 0x7b630681d90ba6 0x14243488cb70949 0x234c30681d9053f 0x183c04087f88587)) (q (w 0xb0c469860d0c56 0xde435986af0cb6 0x18340e8857f1532 0x6942c381ed0d02) (w 0x183420d8c808103 0xa7c566891283a3 0xde435986af0a3a 0x22dc4a28841119e))) (q (q (w 0x264c0e881ed0102 0x18340ec83070fa2 0x2062c381a502fa 0x67e76c819f1081) (w 0x243c5418caf034d 0xc7c09581bb043e 0x18641ae8a9f0676 0xb4c2c3824b0d2a)) (q (w 0x1eac3c086b70d9e 0x5f4040819f0fa6 0x15fc421412b834a 0x19240f68ade83a3) (w 0x76630686af0cc6 0x2a0c18f81d1034d 0x209c41e81d904c2 0x1e043d5819f0256))))) (q (q (q (q (w 0x161c04082d30fa6 0x5f412586950c32 0x2a9c1334081834a 0x225a040ce550102) (w 0x332a095c88d161a 0x10c0d1817d802a 0x26f400a891f16da 0x67e2ac85650312)) (q (w 0x1e7a0d2c2b91dd9 0x6443bc419f833e 0x34d46f4419190d2 0x1e7c02181a50576) (w 0xb443441a58312 0x2d40b3806b022e 0x10c0c481a5199a 0xecc4de819d0aca))) (q (q (w 0x155c2ac819f091a 0x136c0d140b58f3e 0x159424683b3016a 0x247c3cf85590aae) (w 0x4400a8190816b 0x356c3cf41178016 0x6463fe8be482cf 0x22745a28c55109d)) (q (w 0x6842a483a90e76 0x3014344419f87f6 0x224426c88a71b52 0x1ee434a84bd113a) (w 0x387c68a41a58fa6 0x287c2ec8de70d2e 0x1e3c0d28bd907da 0x1f4c3e8851d0f56)))) (w 0x5dc44f8baf131a 0x125444c81a1097a 0x22440cf8bc91142 0x1a5913a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(19,1139547611097399503),(21,534855084482477764892679110800),(23,963884132261617799),(24,1116995523670302840),(25,1058448728514551943),(30,1753270),(34,596752388456989396940082192529),(35,1080966175620202544),(36,109962371203209),(37,1013430325702000673),(38,69521277926230652866912298),(43,1012721392766761445256486690830),(44,544759510679549847462585991314),(47,157240564908046),(49,1753274),(51,1035928528602734689),(52,113813211979915),(54,113811735674913),(57,13892771975),(61,963203791195364248659031146513),(64,139104395567159),(67,2147696654),(70,68915745429563624255717533),(78,37783175028475312430604314),(80,1117019163707097185),(82,12765561280205808680975),(83,68915671624570731414995094),(84,58830449360938),(85,8892393606853006991505),(86,4612231017211466883163),(90,1139543211910078497),(100,10552519497145680920598),(103,8006729201186560172086),(107,1277985),(111,10183021592041931055122),(114,64381867629007709475594376),(115,9150562441745373487158),(118,1892538),(119,8412710713539151020189),(127,14020088508102268911645),(132,117657945956491),(136,3689646078158121992209),(137,71334630063943008175906870),(138,9150517408498885935224),(139,123158389817377),(140,7969808679346547925142),(145,1139540460647653546),(146,12765628834200420999227),(149,8043618185727237685262),(151,50032745381907),(155,43433863675930),(163,8892384605702140387535),(165,623988277582909994478114914452),(166,107214867234971),(167,544759510679549847462585925770),(172,123707273224246),(173,100065826226209),(175,963874236656844957),(176,563013732679901244),(177,8486344547104082747565),(179,139103053250593),(180,121508719665298),(187,12214255649),(190,564565645203929936007949082760),(191,8154447284910385840270),(192,157232310468630),(193,157232310468622),(194,157232310435854),(195,1745010702),(197,1121528813869981841),(198,277331515939561726011110653986),(200,1139531116342100001),(205,10201727009),(207,66196695443186772282859574),(208,977381185167450166),(209,1753121),(210,40047658869512759625907119972415881263),(211,4126125166683064173642484422404038145540980770),(219,80273610948643),(224,873790146729820294),(225,873792345753075846),(226,873796743799586950),(227,124804368777350),(228,14905419600110310195234),(229,873791246241448070),(230,873793445264703622),(231,873797843311214726),(234,8634008573885799587975),(237,76473229073770815925444802),(238,107214464712872),(242,13208413748962376736809),(247,10846928735012546469894),(248,10847144912192706764806),(251,9335137998015013806255),(253,824254950284402785),(254,1135039060580458602),(255,76171182131329593450250374),(256,121509928083654),(257,139102986346675),(258,1035927981128999046),(260,196819494387753),(261,7302553858654636807934968194465862),(265,8486434621845811880075),(268,579422739617679909790434885779),(269,123709487783969),(270,12987070831177367224352),(279,10994520702001000833034),(280,10994736874783114616842),(281,10994736881380184383498),(284,359),(290,139104396075057),(291,1053937981860438154),(292,1053944578930204810),(298,8080637788417044865139),(299,616564870211096047189250138316),(303,131953543487632),(308,563013732679770189),(310,702641815480746017),(312,4237642504136567911247601883830629527078846498),(318,145657469730896578290034604044681839067154),(337,1360149213027319825),(342,2271877479334687806636249575604240),(350,76473708761182569728442483),(351,9150287690829002579996),(352,596758131887771846591286796482),(354,9298240006267967332527),(356,136123914096138964260731154650879536218118),(359,1382802750310584181911351040286974821047517218),(360,68312389427989571186147442),(364,11289668611578937106450),(365,123709823328401),(368,102816485367922),(370,102816619585650),(371,102816350888050),(372,819754100241612915),(377,386577386038335462755241181948123470340122),(379,4243233067197262110767),(382,886437612163849164542370693178),(384,9335169523761758765171),(398,10201726992),(400,2039990),(406,14462787815433876865048),(412,8783244030076981202545581972733975),(414,11585073224685896048666),(421,594280738843722252984926347296),(432,10200997911),(433,14020088509751536082989),(434,596758736424455115553405264077),(435,6368961373795883989433495669055534),(437,626470506329972302883050610859),(440,2515266397298923014271456770277404),(448,136351925338170),(455,7261360160768999016160686343028808),(456,2332724719933924086383570313297926),(457,2028471242300489109506482273075206),(458,71032804631086303169601739),(464,14794739153262386675778),(467,1414162721406165018),(471,1630431714076123171),(472,9335038907827223019674),(477,1468216364308684806),(478,61057211016662830317445259),(480,136351656935452),(484,1117015867454496920),(486,1026944423119003801),(487,50031738830877),(488,1035941177416278150),(489,1035945575932575944),(492,931039112868096016611281748041),(497,614091105900306089425457766568),(498,581900130890490747562029564038),(499,1013430876867109017),(503,8412728725738234290321),(505,1116992772810481743),(507,2211005499581924213504224828604426),(508,12175328513094859710474),(510,76473450479738995181469900),(511,2028404386283632045547957185093638),(518,109412029908202684592807978),(519,1753143),(520,995415378242396298),(521,1053955576194228362),(522,1053962173263995018),(523,1053962173398212746),(526,1630361895557636173),(529,307042076882518938999410982946),(530,1080987069697146934),(532,8634067138824709456076),(536,1067473522573025395),(537,68726725247035),(538,9187505488733100589238),(541,1247046469598402444111371694857565554346160134192789567782743683227720),(544,1504245711217672206),(548,113813011087375),(555,113262784274447),(568,4612231017211802509372),(570,1522266157712302098),(574,413),(576,120410684416114),(577,981902380739747986),(578,963886882650996851),(579,1103501769634365555),(580,981902380672106611),(581,1139531115805499549),(582,15033983009),(585,14942159963120948363279),(586,1013429225384730678),(588,8670987648569691291822),(589,74961887160650264221007992),(591,579422134970316159343226077299),(594,72846340947973834647601346),(595,563016481593196636),(598,76171477306278366437531848),(599,70730425516595134570651674),(608,123314123386405014953541657),(609,1010189298781438891347935494169),(611,1085491218274975904),(612,1085481321395208337),(613,1139534415279685789),(614,10470162465),(617,1135043461982617715),(623,1558296054712647739),(624,626468692683033505400716730483),(625,9187505488733100589209),(627,1504245711217672239),(629,534854781217969164310363046022),(630,950359589014364275),(633,1134986279256711183),(634,1139531664017686696),(637,9298276025712023183453),(639,7158178972145177116786),(640,1558296054712647754),(641,1135030265225281660),(642,1558296054712582170),(643,1558295504352788506),(644,1139547611097399374),(645,8154433776309922652310),(656,117269494288334069109948482),(659,1117019165787865203),(660,16443400306),(665,9335174029561348718773),(666,20771215915279992792381778674554478618),(670,123159127375905),(673,130307833176253),(674,66196547657538609962229900),(675,9335169526510470668403),(680,9335169526510873321587),(686,563013731606028348),(687,3506273),(689,128657893703713),(690,15033630753),(694,8276094665860160089353458796740640),(695,68723436552224),(697,1013430876867133593),(704,194620672491619),(705,72846193360502747963793553),(706,15705358563),(707,15436898419),(708,10470228001),(713,124806650757288),(714,12766061198457352970266),(715,8892262988718240293006),(716,108206498447123605403295782),(721,14315123814493300736017),(723,128106997825704),(724,157239759601690),(725,1080987069697179706),(731,307042983687456028022492430370),(732,8633913992795529773095),(733,931039717331005828323848421448),(734,7464223873909382567507512227364898),(735,15053083657681976754216),(736,1026942225639661710),(737,4612231007314788188192),(738,463901001343385614),(740,136905372328105),(742,9335065914029274144883),(743,1012672735236750122826550542370),(744,139103322202307),(746,842273746773549203),(752,1499250),(755,1062978718434410635),(763,1117027412326383731),(764,9334894774494520754291),(765,14905473674646081077292),(766,2535600812172690321000476742778897),(767,13429788193594314162220),(770,131951865233441),(772,1139539913509036205),(775,9187564032778806075537),(776,72544293987523164351414387),(777,1080994218401956012),(778,1135037413930541228),(779,842273747042099354),(781,8670956121173276352647),(782,1761394),(785,72846525437937515333279914),(792,8412728727937257513105),(798,8892118859784725340299),(800,579422437386274564424498511987),(801,132503030833198),(802,819754099772031030),(810,13724936103172250435636),(812,986399381619105906),(816,9335169523761758806131),(817,9335169526508390031475),(818,626472622134709627167352127603),(819,8389001245),(820,614088989948012807706387939480),(821,13651153631026661310514),(825,9335169526510537777267),(826,623994324019996184869802205299),(827,6899902034917157068915),(831,9298239943588489093232),(834,50029926785038),(835,9335169526511208865992),(837,8707921672962785788105),(844,1139547061341700301),(845,503678055741790088286143465109240276279323),(852,842273747041992818),(858,132502896386157),(859,432),(860,14351864145614343323654),(861,120410415939723),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,3449143),(869,1139534413333717165),(870,3514655),(871,3547451),(872,123159932780577),(874,1582191371073917348503010435743750),(876,76171477306278366437540040),(878,2039994),(879,932353984919879819),(881,3416349),(882,3514653),(883,3383583),(885,136351924568119),(886,136354475016247),(887,3547423),(888,14499591230488700059682),(889,563012079788089376),(890,14794739135668052885538),(892,3187043),(893,123708548259985),(894,3186983),(896,3186987),(899,3350827),(900,2213825487468602064910),(901,1117025214175879373),(902,3547439),(903,120410416398475),(904,3186995),(907,3350835),(909,9335169523759611019379),(910,277331515939638287204775952418),(911,1139543211641249949),(912,33067857343278268256500813882572209388418291269666),(913,3416379),(914,114857251139413284261429308),(916,13577348635934797389885),(917,932341341543014539),(918,1135030259722100815),(921,247607957051781782249547120655),(922,123709554925713),(923,6936818044912748806259),(924,3547457),(925,13893189767),(926,19109822912281631034617071769791774734),(927,3219787),(928,76473708689116180537311347),(929,3285329),(930,14942313105852063088706),(931,15052993570294320398402),(934,3318099),(935,130869909619361766283935761),(937,5132063720829219372387287820574835),(938,3514703),(939,891425031574052344718489354278),(941,14429650968),(943,80273610948709),(944,108203325485551235583762470),(945,1035908187906162790),(946,3383643),(947,1292583126337929242),(948,3514715),(950,9298240005718076661856),(952,9335079445720152088721),(953,3514721),(954,1080944184179867760),(956,702641815480746012),(958,1085489020795371696),(959,896306371617738378730550288463),(960,3449191),(961,3481959),(966,76473192009125538680750227),(967,3416427),(968,3481963),(970,927841588460568591),(971,122408351372412926619615298),(973,1116972981198831736),(975,15033663521),(976,1139544862318485724),(977,139104060407989),(978,1085463728604979342),(979,1753202),(980,3416435),(981,3449203),(982,65289927079803932852248712),(986,1053922586415644778),(988,3449209),(989,76473708761182573486997692),(990,7505115550093174195750185911320626),(991,1859767),(993,563016481593065532),(994,76473708738656327737770163),(996,1049465170840576134),(998,4026925088),(1000,416),(1001,420),(1002,424),(1003,428),(1004,100615582834826),(1008,7896138818633998917771),(1009,1117005966950203407),(1013,131956429406352),(1018,100065759125527),(1022,1139534415481421978),(1025,1491058),(1027,684627416971264121),(1031,871584748658467005220858331168),(1032,517946396431958042),(1033,123709487841433),(1034,74961813508803950718501046),(1036,1053941280395296874),(1040,72544035498868367010684970),(1044,990912328974688403),(1045,512550097373976831885805092890),(1048,626472622171607639805522198643),(1051,851280397144834163),(1055,9298276019114752237646),(1059,16107626608),(1063,819735405792378934),(1065,837749804301860922),(1067,58639802126322834567553158),(1068,123157785034785),(1070,8855446074956612452486),(1072,626472924403062544563535626318),(1074,981864992377716826),(1076,1008886590141939808),(1077,563013732679909480),(1079,1026919683100868776),(1081,579425459663898571705410470022),(1083,1085463728806281351),(1085,481935743771099215),(1087,132505983885488),(1089,1135006073687965820),(1091,247611886577249404253492232224),(1092,14020088508102268911676),(1093,1425454),(1098,1058470171138973835),(1106,5132029053672416166341365542256755),(1111,8892123340291521175594),(1126,990912328102027403),(1128,1103481976277581939),(1130,6899902032168378056819),(1132,896344759624742151614636867626),(1133,9298001285247925452954),(1138,981897978128900186),(1141,927840490828922958),(1145,70730646958599258543751206),(1155,8080637785666051260531),(1160,981883686357368922),(1171,1080966175620202557),(1175,7969898747490334834823),(1177,7158178969948368552070),(1179,65289410557456870878118033),(1180,8634062628076712550547),(1181,68917073739274662092333259),(1185,136354475212833),(1188,492770742851743850281249112283767907377248),(1192,64985149875126264366972970),(1195,1523895),(1198,8412526042863006523531),(1199,517973337956999210),(1201,70730646877534465519370282),(1202,1117024662808625249),(1203,1117015866715603057),(1204,1711436585663037499),(1205,196819561537571),(1207,32988503130129),(1208,932341891634348167),(1209,9150621011627119288416),(1210,68722698223645),(1212,68727262249020),(1213,86447346669393527331102742),(1214,113813010899089),(1215,3088705),(1216,1008908577555570715),(1217,8412692696941886718105),(1218,7932807100959110078600),(1219,76171182131347190535807123),(1221,544999334170386520),(1222,53332488683552),(1223,50583642456090),(1224,1080990364070625377),(1225,3416411),(1226,2147663886),(1227,517972787932479526),(1228,1288061931168702486),(1229,15839617219),(1230,32438948806682),(1231,1040451924875927757),(1232,2147696662),(1233,13892804747),(1234,85772108505116),(1235,129206509478030),(1236,118211392708743),(1237,1058448728514674830),(1238,11142297321521979711530),(1239,96768164479022),(1240,113813010628679),(1242,13892116495),(1243,15089999657227509891106),(1244,1288082825849298958),(1245,139104396075177),(1246,15033565217),(1248,981898531575742554),(1249,14351864159359312551942),(1251,1139543212648317130),(1252,3121505),(1254,1139513522008596634),(1255,117657543196806),(1256,68723436568618),(1258,1134987379708313724),(1260,9335079445721964413122),(1261,626466576730762747728709083290),(1262,139103322202272),(1263,3481903),(1264,63779392733266),(1265,14765744323),(1267,463901001410535438),(1268,1058448728514699406),(1269,56826413324833400894414988),(1271,3416445),(1272,136354475720800),(1273,74957828277907669257617432),(1274,14315123807345938333762),(1275,32438814507037),(1277,118211393167502),(1278,8892357563211104788655),(1279,1035945575462789254),(1281,1288059731944095769),(1283,10552519497145680920590),(1284,138550948626493),(1285,1035930179346415677),(1286,63779392602162),(1287,13208413754460270542886),(1288,32989308665882),(1289,27808651491857247890653213),(1290,8634112177563386011744),(1291,481918149437308975),(1292,1008926173768187931),(1293,932347939015483531),(1294,1035930179346415643),(1295,517972787932512298),(1296,132505715417264),(1297,129205704024239),(1298,26391433527334),(1299,53332421484570),(1300,309521584070648513799190675530),(1302,16174678121),(1303,32989308600346),(1304,118211392684167),(1305,118761685803158),(1306,8412526041763293757582),(1307,8486484158686758821927),(1308,846779546028318867),(1309,596756014607177867081553363110),(1310,1080992567254663265),(1311,1135037413930401964),(1313,76473450479740094625972418),(1315,2170465435547780508135207559380998),(1316,113812742193227),(1317,11142315338119445266446),(1320,2039910),(1321,983142),(1322,136355146186807),(1325,2039922),(1330,113810661818503),(1331,13651153631026661179442),(1332,8633913992245169733770),(1335,9150639005139001606187),(1336,132506990485703),(1337,8080642292017880490119),(1338,118211325395022),(1339,199018785882147),(1340,13208332681418425950255),(1342,129207784136843),(1343,129207784038539),(1344,1135028616763613340),(1345,1139543212648317098),(1347,16644595767),(1348,8633923006042299809964),(1349,8633918497494601515146),(1350,76472970792326687528386754),(1351,986406529451647123),(1352,118211393175753),(1354,68916704763853643288092819),(1355,990912328639144083),(1356,8634112156672665083962),(1358,96218677321870),(1359,11585073225236054728730),(1360,136905372278929),(1362,53330273763357),(1364,1630433370859987042),(1366,1080949682140356636),(1367,14698438810),(1369,129206508986507),(1370,9298086821201158496334),(1371,139103322202328),(1372,1058466323049865370),(1374,562999985160183840),(1375,123709823819987),(1376,15101239507),(1377,62126433886240),(1378,68917073685208373128274065),(1380,1117025214578606280),(1381,8412728726839155589314),(1383,563003285842886688),(1384,8412728728488423030978),(1385,8412728729038447247554),(1388,563013732679901276),(1389,916146359274931756155043266610),(1390,86446239720610822038487062),(1392,1035948325181448397),(1393,7505387856700126030729720984199195),(1395,13356005721448725102666),(1397,8412728726838417309849),(1398,16174096433),(1399,1135039612953886941),(1400,8265132239754171080737),(1402,12765709902292852490266),(1403,1035941171577012321),(1404,9150666050926625734753),(1406,50031738748950),(1412,8597218666330316988586),(1413,86447494099214436525146126),(1414,50031738748942),(1415,76473708761179824573751496),(1416,1597518),(1417,626472621396763309622911492248),(1418,1288061931168702478),(1419,15101296673),(1420,68916852234211894783967389),(1421,130307229155533),(1422,13208413754460270772294),(1423,1010267275345448851108805279782),(1424,1558296054712582203),(1425,623996742093032377856529334414),(1426,544759209075239204665674637457),(1427,50180425894264476946820393908281098274),(1428,15101239456),(1429,1135033560404377661),(1431,1288072926284955665),(1432,1053962173465329862),(1433,1135039612953886924),(1434,66195846811884692344004763),(1436,13892698187),(1437,12765709907790410670109),(1438,123709823361169),(1440,1053956123936522411),(1441,7383589410300383433029353218596896),(1444,118757994463265),(1445,1072086299601816100144589045774),(1448,42041460236456695129922967692427534473),(1449,9298240006267967611082),(1450,9298240006267967471818),(1451,7158129430352400441490),(1452,534850549461060152197859377286),(1453,596756016009297068013580206256),(1454,6494042131851751071879),(1455,157240564826126),(1456,1558314196654506013),(1457,1139543212648267957),(1459,76473450479738995382894798),(1460,7383693401798483610300883088785451),(1461,109412029912708484048838735),(1462,9335079443521531822237),(1463,1053962173398212751),(1464,487304290122605574901487157182466651111458),(1466,114852565094406983399596124),(1467,63140865388219903370051416335550316610),(1468,277331515939561726010775109666),(1469,1085497267870949576),(1470,130305953980587),(1471,168229171781655),(1472,111838108835827811588194388),(1473,1085496717980950733),(1475,262473513392659557448776220682),(1476,287),(1478,76473192009122789901680778),(1479,1139531114798792861),(1482,1139543212648243401),(1484,76472970819353233967382722),(1485,932341341542989959),(1486,381),(1487,20605305834445075151186452002658992134),(1490,14351864157160289263626),(1492,76170997623352613364146330),(1495,8634112154473641828406),(1496,66499000730108219589451930),(1497,1139544862318362829),(1498,91277847448039477437923375),(1499,1085496717980852429),(1500,7969961824273598414983),(1501,1441220604195110944),(1502,1139547609687875765),(1504,247605539200129040543652315146),(1505,139103321694241),(1506,1612416766616059942),(1507,7969754636150751019153),(1508,71032804604064704868483266),(1510,11878760480),(1511,130306826453197),(1513,129206509478086),(1515,12683968544),(1517,14905446625006609326090),(1518,9596829722),(1519,75264044999739702894657693),(1520,113812943544455),(1521,8412701696994047139994),(1523,129207784562827),(1524,64383048328715367900954771),(1525,1135037413930401981),(1526,15089945614031377539106),(1527,1612416773058781282),(1528,13893156879),(1531,1135039612953886923),(1532,62569069307998211073687698),(1533,1117015867454570701),(1535,139104396075184),(1536,8117553796212002873523),(1537,1338782651207984607975840436797446),(1540,13355924648406880313355),(1543,113812943519879),(1544,1139535512979595432),(1547,9150638968851158327395),(1548,7870515857365382719099762496520224),(1550,86447494243346117275418638),(1553,57128644878783260614418486),(1554,58639839069354977142194310),(1555,927841586380546102),(1556,1058448728716075162),(1557,76169927396920719559032864),(1558,1080977172481187894),(1559,208915598639157),(1560,14315123789751940145186),(1561,14942272563556993163270),(1562,1639378441600868396),(1563,14905419600110645796898),(1564,1058459725644292241),(1565,102816485294234),(1566,8412728714190879137937),(1567,15089981642828396462114),(1569,792729753027223687),(1570,1058449279075868826),(1571,1085463729074946190),(1572,932356186829086859),(1573,981904030141407378),(1574,8486322025257252274310),(1576,896312544523829383),(1578,120960977551507),(1580,71032730812578761746538634),(1582,932341891634348177),(1583,981898528690495634),(1586,103366643761299),(1590,1008925627972501600),(1591,8892389114799929794740),(1593,581900129672843494267743715462),(1595,132506990272685),(1596,113259563843727),(1598,9298212975317508284491),(1599,873796744135131270),(1600,136351925583930),(1601,9335151511563211866284),(1602,93469629595694),(1604,7158124910807975280774),(1605,7969714102104837243027),(1606,1135039063399309484),(1607,60487216347533177735584826015986638892),(1609,2089335797133173826439968242941962),(1610,113812943986874),(1611,11031603344631304355874),(1612,136355549462640),(1613,14315231909132372639788),(1615,29922832695026112912244742),(1616,1414190210337841178),(1620,50031806079018),(1621,9298244509316563935374),(1622,626470506330030860124707995828),(1624,1049465171377447046),(1625,1035947225669755014),(1626,13651113095330943262770),(1628,129207784546474),(1629,113259361722383),(1630,43433863675926),(1631,1139534415279661201),(1632,7563957791726800871560),(1633,96768767647759),(1634,927843788289327131),(1635,1080966175620202523),(1636,12766142253354638237722),(1639,1080977167783157775),(1641,163425616307353245215308726278),(1642,113261979508833),(1644,8412526042313250930856),(1645,837748702038319162),(1646,7158183480145401471146),(1647,64987511238522682488291475),(1649,986399381686542483),(1650,995415378779332754),(1651,139104395583661),(1652,842269349196808334),(1653,203417369329699),(1654,76171476923427309207920729),(1655,1892534),(1656,788223404620783751),(1657,8634062630277010899082),(1658,1053955572166901857),(1659,131951059927073),(1660,123709756252305),(1661,96768768532615),(1662,1139513522210095274),(1663,1058470170803527855),(1665,1058466873409249419),(1666,15101263905),(1667,13577348635934797389872),(1668,13577348635934797389871),(1669,118211392954503),(1671,1139547610761617589),(1672,132506721837225),(1674,990912328639144093),(1675,13355929156955920621615),(1676,4787193425973100968219013121548428),(1678,623996742093032377855321178280),(1679,579425459663930110096941596806),(1680,981863889644167215),(1681,100615112966278),(1684,8634058125027981770890),(1685,8634058125027780444298),(1686,107212048482320),(1688,123709756276893),(1689,1288055334098911249),(1691,927841582420713487),(1692,262473513392673069347169959946),(1695,10402136086),(1696,1288079525166710798),(1697,8707921672962785788108),(1698,6752269527285920596103),(1699,1080994218401956011),(1700,10133700634),(1701,1139514622124163105),(1702,1058466322848276625),(1704,8855256877040266960950),(1705,13208386729564038815782),(1706,129207314800782),(1707,16644489368),(1708,1134986279256858703),(1710,1085496717980688557),(1711,8633913992795529773222),(1712,130305752514731),(1713,623996742093032377854448730280),(1715,8892384588107202551974),(1716,136355146809450),(1719,119859250954267),(1720,113812742463633),(1721,824254950418817166),(1722,8707921672960638042284),(1723,14462490573459618586630),(1724,1116991675178483832),(1725,1135024761962668147),(1726,927827290380279867),(1727,13355924648408021327914),(1728,1035945026109628550),(1729,129207314800775),(1730,119311441715402),(1732,981870491076845706),(1733,103366643605651),(1734,13087506465),(1735,247606446115881703097323814922),(1736,481918149437284378),(1738,981886985562406939),(1739,72846193301954303540723881),(1740,1139540463198101692),(1741,50033081049117),(1743,1062978719843836079),(1744,8412557571359201657000),(1745,1026919682631073959),(1747,409871001766641678),(1748,9150404784419448447030),(1752,96723216235194864068059168),(1753,8670843516337842946223),(1755,1085463728873414798),(1756,68915671624569631903293594),(1759,74961702841849758124408984),(1761,9298194903193631940710),(1765,2028374673607142817089751238328326),(1766,120410617364555),(1767,13892935819),(1768,66195846802871445708161179),(1770,1139513522210095258),(1771,100617260548135),(1772,1026919682631098536),(1773,8486430115490425069607),(1777,8265123242997524987979),(1779,8633913996085943459883),(1784,1035926881885814886),(1786,9150620988537844391975),(1787,139103322177693),(1788,119859855179931),(1789,3367548648892260790728930442054176270729756678),(1791,1441214007192444960),(1793,7932973744041330139274),(1798,68916815309192502525001883),(1799,747805852612901954708832616486),(1801,123315045737123898500644930),(1804,136351656837136),(1810,9298140877039728304144),(1817,1058466873409659027),(1818,1139531116342124698),(1819,932345739992227975),(1823,921139219441970303187357696050),(1827,68916815340722098231640220),(1828,139103321694353),(1830,1139534415279661209),(1832,1139543211708489904),(1835,139103321694361),(1837,2515318405289453939240003852140578),(1844,846779545893945483),(1846,7637672708777528352904),(1847,119857237680263),(1848,1058470171944280203),(1849,6309507128873035325576),(1850,2535548817784198423396314847182882),(1854,76472675473257231524511897),(1855,14462490561363849658374),(1857,1080977172749623354),(1858,16616688715104353277841031299877453839),(1861,136353267761230),(1864,1080962878159519856),(1865,594245071879327059109264850984),(1866,720655664367935503),(1870,12765628837499559862301),(1871,1026919682966642856),(1873,108203104088588605979025455),(1874,8855491099955487432747),(1880,9298240005716868702286),(1882,74962293200719308108980422),(1884,1085468127255675049),(1885,9298212957725321977899),(1886,1499256),(1895,1288079523153321998),(1896,1134992876326101017),(1897,7416311777693990502540),(1899,120409610993820),(1901,7158178974346951868550),(1903,1117001568769474638),(1905,9298212923639857995875),(1906,1414163272303001629),(1907,13208765039629923311714),(1911,1360149213027319846),(1912,16644497528),(1914,9335169515515353694236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7c3a287890b75 0x108429687b90d12 0x229c6d4898d0fa6 0x223c44d859b0cda) (w 0x125444c84bd02ee 0x69645181a503a3 0x76644e88910869 0x1e242dd8e7508e1)) (q (w 0x1a241ef82110e8a 0x213444d852d1b52 0x125444c84bd111e 0xf20f6c8a70842) (w 0x227444881d9102a 0x6840d480e683b3 0x39e0ec84950792 0x1f9423386731145))) (q (q (w 0x156424a889901ce 0x44a108c1d90342 0x1acc1be86450576 0x1164451871f0c16) (w 0x6842ac84951132 0x19bc108411383b2 0x7b2108c8a9007a 0xe843ae8b810afe)) (q (w 0x229c3dc868907be 0x1eac44784191136 0x36a44c6852d0fa6 0x5dc25e8899159e) (w 0x35420f6c49503b2 0x7b445085811706 0x1dec3ae8b810afa 0x1a241ef87970742)))) (q (q (q (w 0x225c29687b90f56 0x36a4567898d0fa6 0x223c44d84bd114e 0x106424a889902ee) (w 0x309a0f6c21103b2 0x2b3c44b81d9033e 0x226425e81770422 0x7445d7419f892a)) (q (w 0x225c0ec857d1706 0x84424a8899159e 0x67c4518177097a 0x74421d889e8497) (w 0x1e040f686811142 0x1f443c787d30f56 0x1d743cb87890496 0x69444984550742))) (q (q (w 0x2b3c44b8885033e 0x12f44c6852d1136 0x84424a889902ee 0x74644781d90832) (w 0x7442008603086d 0x224c22d87e500e2 0x14740cf88a3034a 0x12f4567898d112e)) (q (w 0x125444c81a102ee 0x67e108888503b2 0x12541e4866f09dd 0x6960ec83ad0752) (w 0x22a473a85fd0715 0x13744538b0f0652 0x119c23288a3007a 0x12f44c6847d0e5e))))) (q (q (q (q (w 0x5dc447884d1136 0xea424a8899113a 0x6940d487e503b2 0x19e45fd41d18342) (w 0xf20f6c1d9092a 0x6940e881ed09ba 0x228c0c587e4834b 0x62e449845908b6)) (q (w 0x213a067c1a5019d 0x2d740d2c13b027e 0x1f9415b81a9164a 0x147422c845b1146) (w 0x74625e8177131a 0x269c31b80a91141 0x14444983410a0e 0x1c8c09a8085009e))) (q (q (w 0x2c3403b87d11326 0x168c36a41ed82ee 0x7b436286b90986 0x2bf428f80f501e6) (w 0x213444d898d161a 0x226425e8177111e 0x67c13981d9092a 0x137440480cf111a)) (q (w 0x267c0c54211807a 0x1b142b688a88317 0x224c3ca80850226 0x60400c8a7301e6) (w 0x226c09081a50306 0x7640d0888f109a 0xf426e8809033e 0x12f40bb8211112e)))) (q (q (q (w 0x11f43b784951132 0x2c2089c7d70d9a 0x183c12482910092 0x1c404b8b83056e) (w 0x116c22c87e51146 0x22440028a731126 0x359a024c3ad0752 0x17245c182b7040a)) (q (w 0x224c1fd897c8497 0x92e12588a308b2 0x224c1fd8bb10889 0x12412587e508b6) (w 0x15240c585870226 0xf426e8211112e 0x76424a88990342 0x3612024c0cf033e))) (q (q (w 0x6840e8889307f6 0x7641e48bfb033e 0x44e24a88990092 0x1dc073844b0f29) (w 0x225c067888d161a 0x62e0bb80490226 0xfb42d1812f0d71 0x6c073818b0fca)) (q (w 0x2c3457e81ed0a3e 0x1244c68113112e 0x226c25e80cf111a 0x22640bb888f109a) (w 0x2a7a024c1d9092a 0x33e3e88723070e 0x5c417d80cd05d1 0x2e7444440cd869e)))))) (q (q (q (q (q (w 0x19bc338803c81cf 0x44c18f893e8227 0x44e47f867d113a 0x8ca0c5c5ed12bd) (w 0x150468a419f84a6 0x7460ea80668343 0x5360a6854113c5 0x76608985d10ee1)) (q (w 0x7b603b80f116bd 0x254108c19d10d1 0x9542444095937a 0x15e44de424b8bc2) (w 0x2b7409a876684cf 0x2682148c7ef0fce 0x2fc44ca429f9ade 0x5fc2b842c381e2))) (q (q (w 0x1cd467c8c4a82ff 0x3542b285890336 0x21a461e80168613 0x664184810304da) (w 0x3541cd82c3033a 0x111a081c1130972 0x10240368d31012a 0x5ba161c189000a)) (q (w 0x2544de806b0dbe 0x35e06b8189000a 0xc2602d806502dd 0x128c0c4857b01ad) (w 0xb0c6258ce50906 0x120c1d587e081af 0xb0e08180d50972 0x22c441c8229074d)))) (q (q (q (w 0x1c8c4c98507122a 0x3260648d6f0dd2 0x6a41ab896f0521 0x222c064830902ea) (w 0x102c02d80650586 0x35c23680f107da 0x120c2518ce50212 0x35425c81030496)) (q (w 0x222c5c48adc80b7 0x34fc0b740659892 0xa7c03281a900d6 0x120c251824b00b6) (w 0x42406b80f119ca 0x1c3c06a84b90206 0x92c031405b8206 0x273c02d84b701aa))) (q (q (w 0x35402d84b7006a 0x354039810a806b 0x1e7a01ac4b9006a 0xa8a02dc1890612) (w 0xfba032c95b1d76 0x44c63740738226 0x35e08983b28193 0x260a081c11313b1)) (q (w 0x44c54a41098226 0x5be0898aca8217 0x4a0bac11315d5 0x44c00740138226) (w 0x260898008801f 0x290a0d4c11316f5 0x44c077424b8226 0xa4608984e281df))))) (q (q (q (q (w 0x21ba14fc11316d9 0x44c54642a38226 0xc260898cd88587 0x36e219dc1131b41) (w 0x44c61e437f8226 0xe360898bde870f 0x38321d0c1131c8d 0x44c6ec43a78226)) (q (w 0xece0898be2875b 0x24ea1e4c11313b5 0x44c1ca43dd8226 0xf7e0898ad2872b) (w 0x95a1f5c1131469 0x44c58c42578226 0x236089808c87df 0x17021e6c1130799))) (q (q (w 0x44c3b843fb8226 0x102e0898e9e8803 0x365a20cc11310c1 0x44c6d1441b8226) (w 0x10d60898a3a8843 0x2e6221dc11309c1 0x44c25244478226 0xb0608982c088a7)) (q (w 0x2b12232c11313f9 0x44c65644838226 0x125608985828913 0x2f22053c113014d) (w 0x44c318449d8226 0x12960898b5a8947 0x2d42254c11312b9 0x44c56844b78226)))) (q (q (q (w 0x44e089817c899f 0x2eea0bec64b13c1 0x230a26ac35f06ce 0xc7c46e44d98cde) (w 0x2e542b844d989b2 0x19f444744e18a7e 0x360c03344d989b2 0x13961ae8ee489c7)) (q (w 0x70226cc4d91185 0x39c45118c730286 0x2b0424244ef83f2 0x13c63528570890b) (w 0x13de04281330305 0xb0a297c08f1bb5 0xba2161c0d708ee 0x30ec1f542038406))) (q (q (w 0x14e611f89e919d2 0x2fa22a7c50d0d65 0x654406455388f2 0x8744e4869c8aaf) (w 0xa742db421d8a46 0x20022acc2590542 0x65c0c9892b00e6 0x36c20c9c8e11da2)) (q (w 0x2d2a0cbc47d0e5e 0xa040dc830d1136 0x277c35b8cbd011e 0xa842b0c4d90faa) (w 0x14c5d2457b9d16 0x32622c1c4d9026e 0x16d41ec457b8af6 0x166e5b38b6287b3))))))) (q (q (q (q (q (q (w 0xc02121c2431505 0x2e9429045a396fa 0x2634366845509ee 0x12222dac4d90fae) (w 0xcec67e44898b36 0x1b0c2fd40098012 0x6c20f805104ba 0x14140ab86a30182)) (q (w 0x1b8c4f7818116c2 0x1cbc39886e70eca 0x2c5212ec4d90a56 0x28bc366859b84ee) (w 0x211445d87d7008e 0x2c522ddc605124e 0xb34126820d1d0a 0x284451780470d9a))) (q (q (w 0x24d443a87d71342 0x181449388451176 0xc2c508404789b2 0x19bc64c430b9342) (w 0x11a2e0c9050cfa 0xc7c4514047998e 0x292c3998a248b8f 0x17ee26c87d513be)) (q (w 0x35fa301c57f129d 0x291a305c3f116d2 0x136435f460f89b2 0xe26c80028c63) (w 0x1b12319c4d90d85 0x13643a2464789b2 0x196e26c89f48caf 0x1ae2336c4d90e8d)))) (q (q (q (w 0x136435e469189b2 0x1a8e26c8c328d2f 0x324a353c4d919a5 0x13643cb46b989b2) (w 0x1afe26c8dfa8d7b 0x124a361c4d91c25 0x13645d2449389b2 0x1b7e26c89c28d8b)) (q (w 0x2d2a371c4d916ed 0x136426046e789b2 0x1ba626c8b9e8983 0xb2213ec4d904f9) (w 0x136402b42c989b2 0x1bde26c888680af 0xbca36ac4d90da9 0x13642b642f389b2))) (q (q (w 0x44626c81108adb 0x9c238cc4d90e79 0x1364261427189b2 0x1c7e26c874e8987) (w 0x300a1ffc4d907fd 0x136429a473189b2 0x1ee26c807a8a6b 0x17f2167c4d9059d)) (q (w 0x136473a45fd89b2 0x136626c85208e67 0x18a290c19d1249 0x1744223415f82be) (w 0xd2e30c834a888f 0x2c4a39ac6091751 0xcd413f473d8ce2 0x1ce438681830716))))) (q (q (q (q (w 0xcd63eb86b70d9a 0x17844ab867d04a9 0x17602e86ba84ab 0x162235dc127145d) (w 0x6243cf84cd0906 0x1f341558e188907 0x1d1e0c48d308e8b 0x1c3a12ac2550079)) (q (w 0x954204851b096a 0xb54188405d80ba 0x17471983e484ab 0xf9662a805d038e) (w 0x22044a0827d12a9 0x64c40988248813 0x67449541938312 0x1a9a0c9c1930e1f))) (q (q (w 0xfc46bf85d904a6 0x1d76534888a8e9f 0x1b0211cc2391aa5 0xc9c3e6836d0652) (w 0x1dae04b87a48ecf 0x27c00287bf18b1 0x10d418b477192ae 0x30043a0477783f2)) (q (w 0x19f416284850a7e 0x19ec18b86710b0e 0x1784147877704be 0x25c3b88957047e) (w 0xb60fc8007005a 0x7e401689ab12ad 0x121666385ba805b 0x1ae21fac3f51811)))) (q (q (q (w 0x285c6c880c3064e 0x1d0636286c08b77 0x6544928387103d 0x235c3028cf7033a) (w 0x1dc60278b868c0b 0xf923bbc6910d81 0x47a3bdcd83080e 0x19e44e7411f8522)) (q (w 0xb3e167895e8523 0x222c2e284571115 0x1e1c22485c48f0f 0x1d8c1cb821f109e) (w 0x70c1cc888b0522 0x2c440e144499a46 0x3f626180fc8f0f 0x6b465f8e7d0e79))) (q (q (w 0x1de40ee88e10aaa 0xd746b9835f1192 0x1a5c32386db01fa 0x28bc16b889106ae) (w 0x4d457e8811133a 0x8fc11b88531bf2 0x1f543c8840d11a6 0xe8c3af81b7043e)) (q (w 0x1d8c3c384490386 0x273a07ec8650522 0x1fc3f480fd0c3a 0x1e1c04580850386) (w 0x13a427540fd80ee 0x8140208a870cde 0x33c0fe88aa835b 0x395c4e7861d081a)))))) (q (q (q (q (q (w 0x9b40d687a5109e 0x1e440c4884f0aae 0x33e3b1848d0faa 0x9843da8cc9029d) (w 0x112411b823504c6 0x1620d6c8650f0e 0xd7c1ab88e10aaa 0x1ed202cc853145e)) (q (w 0x1642f08a23081a 0x9b40d681dd01d2 0x1e440678d730aae 0x12343eb87d50ed2) (w 0xa443b18787043e 0x6240e1844910ca 0x3f403f81790fd2 0x16603b87870386))) (q (q (w 0x33e4ea835f145d 0x3f6429848d0ba2 0x3f424681a11b19 0x1a4207ec39b02f2) (w 0x55460c89a10176 0x1cbc3e081210a3a 0x33cc4f1836f0dca 0x27543bc87d708fa)) (q (w 0x1d7c0db85d10342 0x14d43e640bb8736 0x1ad42ee415586de 0x1e4422c843d11ae) (w 0x21a43da821f0faa 0x1fa407e8a230176 0x21410f844900fe 0x1e1c21c80590116)))) (q (q (q (w 0x152c06740bb8386 0x2abc4f18ed70242 0x214c10f81c300b2 0x53455740598176) (w 0x278c2a58ed68177 0x18ac3068248819f 0x235c3f489c7056e 0xe640e3845908b6)) (q (w 0x2ec43487870892 0x17c28c40fd8386 0x17ac219851d0ad6 0x235c3f482b70c56) (w 0xe641cd845908b6 0x3f44ea87d70d9a 0x112442980590f0e 0x2ee0e180bb10d2))) (q (q (w 0x116c31582b70fd1 0xe9451f845911ae 0x12ec4e740fd9446 0x26544c680f1097a) (w 0x278c28e854b022e 0xe5c1cd856701fa 0x112405d823500b2 0x60a07ec7870386)) (q (w 0x68455781211b1a 0x1f5c36680fd1192 0x70c05d80590736 0x273c10f89508177) (w 0x288c3da878707e2 0x2ec43284490386 0x1f5c36689b881fb 0x219402c80fd10a6))))) (q (q (q (q (w 0xd7c65441178176 0x1b3458b8d40829b 0x23842aa88530fae 0x214c1e78779029a) (w 0x219408b88c901fa 0x87c0e180590176 0x3f61f98e8a80b3 0x26343e686e505e5)) (q (w 0xb6208bc1290abe 0xc9432a4129864a 0x22c1dc8440829b 0x6de34b8e7e835b) (w 0x1b142da84bf0cb5 0x7763eb86cd09ee 0x26f20fec6e70d6d 0xec08e4237855e))) (q (q (w 0x9863e189428493 0x1a043e1852b057d 0xa4634b874884c7 0xafe42582bf1089) (w 0x1b0436f86c5030d 0x89c11081e103ce 0x1adc386827f0502 0x88620183b2830f)) (q (w 0x922113c3f313e1 0x62413381050312 0x2482082c1891692 0x279c0bb4249833a) (w 0x222c33c867d0492 0x2dc03b80970532 0x26f401d8071015e 0x62426b81090f3e)))) (q (q (q (w 0x66a01dc1050016 0x1594082c58900e6 0x11c201dc00b0076 0x4fc2b1817306ae) (w 0x1e7c0c4806b1a06 0x4ec2894173937a 0x2334108426788fe 0x99e3cf803b04ce)) (q (w 0xbd41c481871115 0x5e410f86a1077a 0x11f450889d10f82 0x219c48e835f05a6) (w 0x6744de88590f3e 0x5da0bcc03b0422 0x187428e81790cfa 0xec108813f04ce))) (q (q (w 0x42449b41798f3e 0x5408080e101de 0x1594133854902f2 0x64a0bcc9bd0f3e) (w 0x1e7c23f813b0322 0x1c3c2a58516830f 0x5e40c38211027e 0x35a0bcc79f0076)) (q (w 0x100c07581919da6 0x152c035805b00c2 0x6240c3870f0422 0x26f43cf85650076) (w 0x64202dc1790732 0x1ac03084030a8a 0x26f43cf85650312 0x10c08941878732)))))))) (q (q (q (q (q (q (q (w 0x52a0c8c54901de 0x337c0c8817105f2 0x61c10880e108fe 0x1e7c2b2803b0312) (w 0x52e34a8399137a 0x52c09f813b0421 0xec3cf817900b6 0x6542b9875a80b7)) (q (w 0x4fe02d85410312 0x162426680110945 0x16c01d813f04da 0x52e00a804a827f) (w 0x1cc2ba84d70335 0x4fc00a814b0a82 0x5a02dc18900b6 0x36425b40178332))) (q (q (w 0xa34445413f8f5a 0x66c40989bc8297 0x132444541718312 0x61e33e89f082f3) (w 0x36da0c8c09b1115 0x64e04d8ac91ac2 0x373c70181190815 0x62414a82970566)) (q (w 0x77c0b8809b0f3e 0xed40c98605141e 0x1e0404d844b089a 0x9244a181710fa6) (w 0x40464541199a0a 0xec0c480950327 0x6240c940958f3e 0x2ed433e815a8327)))) (q (q (q (w 0x2acc05985630532 0x2540c9821100d6 0x1adc38681191116 0x1e7c0b8803b0312) (w 0x256682824910b2 0x10c73681130421 0x34143cf80950752 0x10e0b8803b0312)) (q (w 0x62402185790919 0x87c2be8cb88087 0x1dc1da85c50b4a 0x1f4c3c089a717a6) (w 0x3a54525409583d2 0x7a404a8563176a 0x1adc386867d02ee 0x92442c81891116))) (q (q (w 0x136c26880d700e2 0x135c3cf8171091a 0x28a430240958086 0x4c1be861d0e1e) (w 0x10415b8237029e 0x2cc1fd856307da 0x26c61c897d015e 0x6240348211012a)) (q (w 0x92425e805b0076 0x134406b80711286 0x1e7c0b8848d09b6 0x1622021c04309ae) (w 0x10c2b2855700e6 0x155c082404382e2 0x25610d80698aca 0x322a082c64b10d5))))) (q (q (q (q (w 0x179420282111c06 0x4142f585e31a86 0x1a401d81890b5e 0x16c246879f0b0e) (w 0x2544a180430492 0x4663458ac8820b 0x18120a7c64b12d1 0x17ac2c381050232)) (q (w 0x11f43e0870f029e 0x216402d89430086 0x15740c34105812a 0x15fc206863b0662) (w 0x1f443d4878f0ac6 0x35d208cc9430c96 0x181431782b70572 0x12f4344898b0b5a))) (q (q (w 0x192c4de8587020a 0x1f040a781190bd6 0x11f43db870f1286 0x1b44021853d0492) (w 0x41604a885900b6 0x193408cc6c70cd9 0xb4c0f2863b0c9e 0x2c741db867d02ee)) (q (w 0x25ac2bf85ef0be2 0x163c3e987810b5e 0xf4409f84ba82b7 0x10141d482111c06) (w 0x6242f18d430bca 0x12344de879f0076 0xfc40ad85d8827f 0xe24683415b8afe)))) (q (q (q (w 0x56c2b1813f0bd6 0x1e744a186d10b0e 0x1f443d4878f08fa 0x2164082853d0492) (w 0x16c0218069012a 0x2b2209fc0950a42 0x17ac180815b8756 0x158c2bf83f10bb2)) (q (w 0x161c05a867307fa 0x9243e8878f0da2 0x12a405940b58a7a 0x10dc1be8b6f082e) (w 0x8a42f5888b1a32 0x15fc1f8840d0bb2 0x1b4442c81890ac6 0x1e7c4de80710a7a))) (q (q (w 0x5c4303830082e3 0x134426d8109053e 0x1e3c08280b5027e 0x1e7c24682490fa2) (w 0x1a4021805b012a 0x1dc4f3888a8087 0x2dc05782990952 0x16e03580e9021e)) (q (w 0x19e433780430c39 0x1a615b888a8087 0x16e124805b178d 0x2be074837302d9) (w 0x27ac108813d1cd1 0xec0c4806f06ee 0x26f43cf85650086 0x2d61a8804280df)))))) (q (q (q (q (q (w 0x31b2074c2bb1981 0x179c36885eb015a 0x148423885630442 0x4244a1867d01d2) (w 0x12340c484db09ba 0x3c020813d0c3a 0xd5c4de856500de 0x1e7c021837b0e1e)) (q (w 0x179c2f58978820b 0x43e32584710ac6 0x43c09fc66f1285 0x10407485210c3a) (w 0x26f4037800f0aca 0x2f1a074c1890f3e 0x3a43874107820e 0x47c28e826081d3))) (q (q (w 0x104246818915e2 0x16a087c9bd0aca 0x3ac06b8177078a 0x3a43878107021e) (w 0x2d41ab837b020a 0x26f430e806f001e 0x15943cf813d015e 0x16e24681890086)) (q (w 0x1f0c368852313e1 0x148430e868102e6 0x35c02d8045027e 0x3a408780eb02d2) (w 0xdec3878105020e 0x12344de80b506ae 0x2bc007800d0c3a 0x10c2b2879f027a)))) (q (q (q (w 0x104739806f0312 0x62409e80af001e 0x26f43cf85650086 0x1044c2400d80de) (w 0x84409c80af0026 0x10c01d8189001a 0x1bc4de879f0aca 0x4c16f8552801b)) (q (w 0x38449b804101ae 0x42408981390202 0x3403580710422 0x1e7c4de848d00de) (w 0x10c01d81890aca 0xa840fe400d812a 0x2bf422881dc801f 0x7400f89968077))) (q (q (w 0x14c02a80a8803b 0x10e11a888a803f 0x222a022cce91115 0x7c0c1405b8a72) (w 0x1be623888a80d7 0x222a038c5c91115 0x2604486409599fe 0x2d61c28366815f)) (q (w 0x541cc80590bd1 0x3a6158816281c3 0x1352075c6910f09 0x1f44391847d0e5e) (w 0xa0a082c6f30203 0x3a2a083c1bb0372 0xa4c445410988b2 0x44e30e8062821f))))) (q (q (q (q (w 0x24f445385690b69 0x162c3058930823f 0x340d1413f8f26 0xfc4097869082c7) (w 0x13dc44d88a10cb6 0x4fa0b4c7d70d9a 0x11540b4803b0d8a 0x1144052811f0a3e)) (q (w 0x22c4d084f7075e 0xee3eb86cd0306 0x229c3f1840106c1 0xd7c54f40a591be) (w 0x1f9a08fc8a712c2 0x19ec677413f8802 0x5b61008b3082d3 0x1a220b8caf513e1))) (q (q (w 0xa642d68bbb12fe 0x5ce325862b0c4a 0x1ee45dd8aed0d11 0x1a7c3e587c70e72) (w 0x192c1af81730bd6 0x15c428e87c282e7 0x19a20b9c173097a 0xfe40974177879a)) (q (w 0x13c1548740830f 0x2c3457e835b06b2 0xb4c508899d0dee 0x24f443e88a712b2) (w 0x15541f34193826a 0xf340cd419580c6 0x16342c786208333 0x7761148b268347)))) (q (q (q (w 0x22a20f2c2271d15 0x8062b781fd863e 0x1c12108c6c500f5 0xa0a10dc2310c66) (w 0xc02110c1f100a6 0x5d42b842278c02 0x8d63a3804a8463 0x229c42482d309c9)) (q (w 0xca41564237917a 0x19b425f856c84c3 0xc2a133c45108aa 0x612136c12706ba) (w 0x3bbc43a429381f6 0x23c00741b98372 0x624698806c852b 0xc7c23888a8852f))) (q (q (w 0xbb405f827c8553 0x13944cc889b109a 0xf04106812704da 0x1f5c3668a090f9a) (w 0x2432158c6b70d9e 0x35f46c842b9895e 0x1a443c942f3826e 0x19c305812f0032)) (q (w 0x2a6422883f109ee 0x22f445988b9111a 0x1b344588851115a 0x1344b142f98fae) (w 0x224c6ca803a809b 0xbe44ab88971132 0x1f5c3e887690f1e 0x1a5407685870912))))))) (q (q (q (q (q (q (w 0x1dac66d42f98c32 0x22cc446806703f6 0x89a185c8ad117a 0xd7435d415b82b6) (w 0x38d40908a2e86cf 0x1e8435984a106ae 0xd9c416854b044e 0x2a0c10f830b12ae)) (q (w 0x3b42c386011062 0x255c446422785f2 0x292c1c285ba8617 0x210c424883d0536) (w 0x28740938131066a 0x1c340768137011e 0x3314179437d8d6e 0x2f32179c37d11de))) (q (q (w 0x2cbc130437d86ae 0x49c19e8367049a 0x1b3441682f3154a 0x226435b86cf0fae) (w 0x2134453889b1126 0xca419b827c84c3 0x1ab41ab85eb12be 0xb5c16686490d62)) (q (w 0x10a4236863f0c72 0x22845d782610a96 0x227c44d88a7109a 0x1f4c3d5830b12ae) (w 0x3b417c8547044e 0xadc0f242278c32 0x20c4113830717fe 0xea0f2c0ed0b0e)))) (q (q (q (w 0xee3eb8769026a 0xec130c31f1231 0x1bac74586ed060e 0xee3e8878f060e) (w 0x9b613683070781 0xc7c52a857f1295 0x1eac214846d0c7e 0x152c13642b78fa6)) (q (w 0x151c37582d3056e 0x3b411381e50076 0x32020f2c6190d2a 0xd74509422792ae) (w 0x18040ad426d8a4a 0xadc1b5829e856f 0x161c300899b1506 0x225c136882d00c6))) (q (q (w 0x2a0c10f88311132 0x161c4e3840707da 0x14740ad426d92ae 0xd0439387691642) (w 0xfb4541821f026a 0xb4c2c389c70c02 0x101c113826d04c2 0x7940768587138e)) (q (w 0xf4c5548ac882b7 0x4443f389a917c2 0x22d403381d51116 0x9b645c88bd10a2) (w 0x223215bca910585 0x1f443c7826d063e 0x3b445e88b31532 0x1ba2136c15b03ca))))) (q (q (q (q (w 0x6c05485d9025e 0x2ce4161cafd161a 0x1f4451380770f1e 0x4d4586857f05e7) (w 0x3b448c894b12a6 0x1a1c69442f98c32 0xcd2185c005181e 0x1dc04c8d411a42)) (q (w 0x222c3eb86cd0616 0x3b417c806703aa 0x9b40ad81e50d2a 0x2c8421382c28617) (w 0x1dc3c78b390bb2 0x1f5c58687d10ed2 0x186450a890d1246 0x2ebc179812a8587))) (q (q (w 0xc2c44b8d951142 0x186434a80ed0586 0xb0e136815b03ca 0x79434a831f05f1) (w 0xbce13682c302b6 0x89411683290591 0x24845868811003a 0x248c433891d1252)) (q (w 0xb0c179890d015e 0xb0e136815b01da 0xa642a589f71091 0x339c6bc862b0f46) (w 0x87c53785eb1d72 0xbce4a980a90bb2 0x4840938ef50a2d 0xfb415b806285f3)))) (q (q (q (w 0x229a185c0cf056f 0x2a41798225034e 0x1e043d5878f0616 0x254c2bf87d30fa2) (w 0x3b449e887d1296 0xbce2a386190d2a 0x4443fc89a900c5 0x21c403381d51116)) (q (w 0x2b8a185c8a11262 0x1245d784bb08da 0x1dc0c280f10cfa 0x4841d883c9089a) (w 0x1f4c3d587d70d9a 0xd065188066866f 0x139419582d7036d 0x191443b81a486d7))) (q (q (w 0x152c18087a30762 0x222c63b836b105a 0x1764114822d0bd6 0x1dc1a08baf0152) (w 0xcdc4d081830036 0x1adc36787d70d9a 0xc2c067806314ee 0xc7c0678547056e)) (q (w 0xbcc07687d10f1e 0x7940ad826d0586 0x49c34d883a819f 0x255c4f8415b8242) (w 0xd02067c0cf034b 0x18c640834b0132 0x22ec23387e70b56 0x33c07688bd1166)))))) (q (q (q (q (q (w 0x79675e88a68133 0x33c031867d0849 0x24640c988f484db 0x33c1368307063e) (w 0x9b65188af88327 0x3e402786910671 0x18c13688a71022 0x4d4586801b00ee)) (q (w 0x24f443e891912f6 0x9b63eb86cd0d6e 0x18dc31a83d9071d 0x2c84283899d0a3e) (w 0x11f43db8051009e 0x1f4c3c087d70ed2 0x1b4c39f83f8856f 0x24636a8091025e))) (q (q (w 0x34241ac835b1cb5 0x6c15b8091032e 0x2c3457e8a2708ce 0x225c6ca88a30b5e) (w 0x1e7444f889b109a 0x255c18f80ed08fa 0x69421c80ed04da 0x174c06786950326)) (q (w 0x33c74140918132 0x119c6a687e68133 0x161c45d80990932 0x26607680cf0122) (w 0x64e031867d1931 0x422136c31f113d 0x426067819312ae 0x1dec04d854b1559)))) (q (q (q (w 0x17a410f83671aaa 0x2640848499080e 0x3b406780910b0e 0xec4514091834a) (w 0x116404880cf0d2a 0xb2201dc9571d16 0x2044112822d0636 0x229c09a8b0d01f6)) (q (w 0x21f448c895312f6 0x2663eb86cd127a 0x4ac116c9b51639 0x1f4c3c0889f175e) (w 0x255c64080991932 0x33c07680910076 0x255c6408099063e 0x11bc32d403b8122))) (q (q (w 0xedc20e812f0d22 0xae46f183f5024a 0x24343eb876911ce 0x2fc448e88671246) (w 0x2c343b083b5004a 0x24a44908925163a 0x243405789231166 0x1f4c3c0803b142a)) (q (w 0x33c04887d10f1e 0xfdc054403b81da 0xc9c194808304f6 0x3c68487611586) (w 0x22e445d88b71532 0x1e7445a8851117a 0x3b43e9878108fa 0xd6410483f68133))))) (q (q (q (q (w 0x2b0c05485db0106 0x2564537800f0afe 0x24f443e894b12a6 0x2be44587d30f02) (w 0xbdc65083290b6d 0x144428b846d0242 0x2a42ed83ed083e 0x1214752857f0a96)) (q (w 0x1a5443a8947129e 0x1f443c786b70d9e 0x24b443681dc824b 0xb5c4ce412b928a) (w 0x1e6436f86911686 0x25ac2c786c70d82 0x20c09585af1a12 0xd6c19a845f0652))) (q (q (w 0x49456182a106b2 0x7544458099015e 0x1cbc1838af90032 0x1f4c3c0847d0f3a) (w 0x1f443c786b70e1a 0x26621c84f901da 0x1e6c03b8a3100c5 0x1454090813b0306)) (q (w 0xb4c2a5863f08da 0x254c45382370afe 0x1eac3eb86cd1296 0x17435b86cf0fa6) (w 0xd6404183f6815f 0x3424092c1e30152 0x222c6f38197001e 0x1d8458e83b51ae2)))) (q (q (q (w 0x228444d87e5175e 0x11f423384390f3a 0x1e0413685af12d6 0x326418f80ed0fa6) (w 0x42404c8c81015e 0x13e407680cf0122 0x10fc47340998076 0x8a40928ac2815f)) (q (w 0x1d7423e879d1a12 0x1dc057843900ba 0x2c743b0818303be 0x24a4490892502b6) (w 0x285449188b310ce 0x1e3c01d84f90132 0x1f4436687810f56 0x33c04887d70fa6))) (q (q (w 0x63434f403b81da 0x7ec3b58d588123 0x160c618409980ce 0x40418c89d1197a) (w 0x2584453856f05a6 0x632057c93d10fa 0xc9c34f884d0652 0x192c18f845106be)) (q (w 0x3a2c057820103fa 0x1f0430c822712ae 0x2be2e9803b08fa 0x1a8434f83290e39) (w 0x192c1af856f064e 0x22cc43389291256 0x11f43e080af019f 0x2be30c85d30076))))))))) (q (q (q (q (q (q (q (q (w 0x246427d81350139 0x14741f2409d92c2 0x17ac45384331c6e 0x101c13985e30202) (w 0x15bc14c809d0932 0x24f445e896106be 0x1314371409d8ba6 0x1f042918acf097e)) (q (w 0x138c640410988fa 0x22fc32581091162 0x7f2092c5d3116a 0x307403b80630682) (w 0x2de2095c7d70d9a 0xca4298825910c6 0xc9c2e1869f0aba 0x4ac325835f0ade))) (q (q (w 0x7f209dc47d0f82 0x138c2f185eb029e 0x274092813b080e 0x11f43e085d30b0e) (w 0x11f43e080cf01da 0x2bc30c85d30076 0x12fc2628270813b 0x11f44c5879d0f82)) (q (w 0x22ec45f88b70c96 0x2be45a8851117a 0x126402e861b03fd 0x23dc09589870cea) (w 0x2584470895b08b2 0x38dc57c40cf8b0e 0x222c453829912ca 0x256437981050ade)))) (q (q (q (w 0x187c34f4105927a 0x64c23e856f0f82 0x33c082864b06be 0x174c04e80ed015e) (w 0x11aa04ec1a50076 0x1d9c25385f30bfa 0x1c443a186bd04ce 0x33e38987150e2e)) (q (w 0x31c067831f05b1 0x1eac19383d90c76 0x18643b987b70f02 0x1f5c4f0847d0fa6) (w 0x22dc54c80af0c96 0x214445e88b9117e 0x26447b40af916a 0xa6c2ff409983a2))) (q (q (w 0x23c36f83350f26 0x1cec47b40cf826e 0x2a420f83ed019e 0x2644458ebb1a2e) (w 0x220430c80670032 0x1e3c4a689550afe 0x2bc4b081fd0fa2 0x266076803b013a)) (q (w 0x33e11285f50bb5 0x4b416686b90bf5 0x29bc6c88a170262 0x254c43e893d1116) (w 0x1b0410882ac820b 0x229c08f83190262 0x33c082827312ae 0x1b34367878f041a))))) (q (q (q (q (w 0x15fc35b87d10ade 0x21f44a589530fae 0x2641af8619127a 0x3b401d809d015e) (w 0xc9c1948090819f 0x15bc2e187c10a62 0x246438835f08fa 0x47e0fd8c771abd)) (q (w 0x4c409681bd0eed 0x47c4458d91142e 0x17ac2c782590122 0xa6419383290d3e) (w 0x6423e856f0f82 0x47e1af861900ce 0x226c42683d90231 0xca41b18baf113e))) (q (q (w 0x14c4296831f064e 0x2443db87c10f02 0xd7c23e87d30b86 0x33c325811f0c96) (w 0x27405786190132 0x242a048c0ed0076 0x25840fe80998cfa 0x173c23186c2819f)) (q (w 0x21f44a989591112 0x47e23e87c1127a 0xf62092c61f129d 0x11c44a38e930afe) (w 0x14c42968259024a 0x192c19385c30d3e 0xd7c2b7820d023e 0x1edc3e08781019e)))) (q (q (q (w 0x2bc048847d0fa6 0x24604e803b01da 0x83420e848f0231 0x1f0c19383d906c6) (w 0x1edc3e087810f1e 0x1f441af856f13c2 0x24ac325847d0fa6 0x219c48e89291242)) (q (w 0x24450a89231166 0xee076803b013a 0x92c1b38df71091 0x161c5418551043e) (w 0x323c71f409191be 0xd6c36387990f66 0x2763e987ab06b2 0x48409a87fd1231))) (q (q (w 0x11b416b82cd04fa 0x21f449e89e10c76 0x176a057c7d30f56 0x1d5a067c22504b2) (w 0x4143c58ce70b72 0x2bc17a80cf0d8e 0x82404e87cd0532 0x15fc30c887d127a)) (q (w 0x1f4c3c0894b12a6 0x1e3c45e89610122 0x246076803b0fa2 0x181c2b8816f00c5) (w 0xd7442485550d66 0x27645e88df06ae 0x1f3456180b503c9 0x1b3c45e893d013a)))))) (q (q (q (q (q (w 0x18ca04ec5d30d6e 0x60c054801b00a2 0xb5c19983311342 0x1b1c0e487b31c7e) (w 0x1f5c366835906b6 0x246205ac7d30f56 0x2b8c26f83ed05f2 0xb5c31a849704fa)) (q (w 0x1ecc4118e3f029a 0xbd43ff8bed0802 0x2d43e680af0556 0x237c43e893d0412) (w 0x1e043eb876912c2 0x254c2bf87d30f56 0x25643e8878f013a 0x252c45e89610122))) (q (q (w 0x206a048c03b01da 0x104204ec841079a 0xa1c2708a71089a 0x18045ff87bb0d66) (w 0x9143e640af8482 0x2a0c4e380af06ae 0xec07685871062 0x18cc03c8182815f)) (q (w 0x1ec07a80f307fe 0x1ee0e486c1055a 0x28241e6832b1049 0x13c69c40b591c2) (w 0x212c585836704ee 0xcac1948825079a 0x1b3405a87cd064e 0x23844a088bf0fae)))) (q (q (q (w 0xec04885d3015e 0x151c29f8230815f 0x3ce1e6807f140e 0x2adc0818c9502d9) (w 0x3d634c81750ae2 0x10043f380f3115a 0x46645587d70d9a 0xe0208fc547088d)) (q (w 0x3b4057803b0232 0x276467809c8233 0x20d2031c75b00c5 0x10043ee80f301ea) (w 0x18c72b80f39066 0x3d607687d70d9a 0x3d2092c4010fb9 0xd7401d80f58656))) (q (q (w 0x15fc11487208257 0x210c4208827107a 0x2bc0958090825b 0xb5c13e412b8232) (w 0x205c402812709ca 0x1adc36789a5103a 0x4c6194832b064e 0x3ce3eb86cd01e5)) (q (w 0x3cc1b38cc31629 0x3ce14c87d70d9a 0xa6c096859b06cd 0x186409880f31116) (w 0xc9c3e687d70d9a 0x54407a40f38652 0x46409580f30076 0xec07687d10f1e))))) (q (q (q (q (w 0x1022079c0af0122 0x212c09384e505ae 0xcac1948825079a 0x1adc36780b5064e) (w 0x2bc07988bf11c2 0x108a057c0910076 0xca41c28d0704b6 0x11f43ce80b5864e)) (q (w 0x22ec42888b501e7 0x3b445b8091015e 0xaac09f40f58ba6 0x46645587cd0702) (w 0x1f9c2f881111b95 0xca41c284011a0e 0x1e741c0831f064e 0x214445a88ab08fa))) (q (q (w 0x1d8417e80250232 0x46407a88b91532 0x24401d88b71176 0x3b43e98781015e) (w 0x201405a881a81eb 0x466195881f102e 0x233c420843b1c99 0x209c41e80b48257)) (q (w 0x1ca446b412d924e 0x132c359843b0bd6 0x4ac09685550356 0xd741ab85d30232) (w 0x2c5208cc47d0f3a 0x1f5c36683670ee2 0x4ac72489a48257 0xaac15082a70fb6)))) (q (q (q (w 0xcac193881f102e 0xaac092412b8652 0x86a092c8451066 0x934027801b05ae) (w 0x2c5427281bb04ee 0x1f5c36683671332 0x492096c6b70d9e 0x1f34095812d032a)) (q (w 0x2bc04885d30232 0x46607a803b01da 0x1f7437f811103dd 0x10043788b1d004a) (w 0x209c41e857f0ec2 0x249c50588431066 0x18c18f87d30f02 0x18c72b832b0652))) (q (q (w 0xd6c1ac835d0656 0x2c740128d7680c7 0x1d8406782a10de2 0x205c402881b0afe) (w 0x24b2095c81d103e 0x11c13e81df0ec2 0x1dc16b888b051a 0x4b46c881bb043e)) (q (w 0x49c1b38b1509ca 0x1e043eb86cd024a 0xc9c35b86cf0fa6 0x395c3e682990652) (w 0xc9c19583290256 0x46403187cd063e 0x2bc048803b01ea 0x1f443c787d30f02))))))) (q (q (q (q (q (q (w 0x3cc4a6404781da 0x174c4ad88811282 0x20041c382be80c7 0xcac155812d104a) (w 0xec2e980630f9a 0x238445f80ed0122 0x18e057804712b6 0x7bc09b806508d1)) (q (w 0x1bfc36f85ef07ae 0x1bc43608d070eb2 0xc7c19483850d8e 0x1adc386847d0f3a) (w 0x25544ad88811282 0x22fc1ad8359004a 0x25542bf8b1d0ec2 0x256c3e98781129a))) (q (q (w 0xca41538dca80cb 0x1f3418f8ac3064e 0x1d8458e802500ca 0x256c03189550afe) (w 0x11c4a689411102 0x159c07687d30f02 0x9605780910076 0x2af419f824d00f5)) (q (w 0x1b3c3eb86cd026a 0x15bc106835f0d6e 0xa9403d4047864a 0x150459e87ff0222) (w 0x208c19280471232 0x8340968849079a 0x21f446f88bd0ade 0x1f5c3668619127a)))) (q (q (q (w 0xca429b818c808f 0x20bc3e687c30d3e 0x21441c083cd1412 0x1f0430c86951156) (w 0x174c02383270c96 0x18e012847d0076 0x189c5bc85ad12d5 0x17ac12c8427013a)) (q (w 0xa64106812d0656 0xd7c2b787c30d3e 0x11c325832700c6 0x11f43e987c10f02) (w 0xec30c802501da 0xc9403d40478ba6 0xcf44f94063841a 0xac44248307024e))) (q (q (w 0x9cc0318823079a 0x1b3c3c780cf020a 0x1adc3e8820d0d9a 0xd7c2b787d70afe) (w 0x237c4a588bd12a6 0xec076893d10fa 0x11c30c80250d2a 0x1a7c2fa86f480c7)) (q (w 0xf3416c8a090e26 0x1a541c0831f0652 0x31c42888b51156 0x1f043d583270c76) (w 0x2a6423e87d313c2 0x5ca032c64b1172 0x11c031806506be 0x11e01280ed0076))))) (q (q (q (q (w 0x174c0808957114d 0x256445e86f3127a 0x16c41eb859e80c7 0x173c20e86510cda) (w 0x254c2bf80e702c2 0x1e0c3c8820d00c6 0x25641af87d50ade 0x24f443e894b117a)) (q (w 0xafc4ab815880c7 0x18c18f8695025a 0x123c74940658ade 0x251c2bf89e107b2) (w 0x109c12c80650bda 0x1e0410683270d3e 0x15bc3e187b70f82 0xd7c325847d0fa6))) (q (q (w 0x11c01d8063044e 0x96089802501da 0x1fda01dc9fb01ad 0x11e490881b0802) (w 0x355a031cd0b1115 0x25c44540658802 0x2461b687cc80f7 0x1d9a04bccab1645)) (q (w 0x20c2498691186e 0x30dc1c5409d864e 0x33e4dd8592815f 0x12a012c1630049) (w 0x35c4445404b9b1a 0x1c3408386e681cf 0x3d6045829281db 0xcb2012c6dd0049)))) (q (q (q (w 0x3132080c6f10982 0x11d2082c44f18a2 0x44e31f863b0922 0x2b6430e864b14a5) (w 0x244c4a689470a46 0x49652480a88233 0xeea04dc09b0b2d 0x49e07d80f90522)) (q (w 0x22416a82cb0c1d 0x1f4c36489950622 0x9343198bda8257 0x5ec2e289e700a6) (w 0x382096c0f901f6 0x3861ce800b0022 0x32d2084c64b0211 0x4c647688f5156a))) (q (q (w 0x4ee3de813588b2 0x203a09fc5cb01ad 0x2a20a6cc2b19da 0x1eac31f846d1b9a) (w 0x7cc445414f8fa6 0x56e11f888a82a3 0x222a0b0c1f91115 0x7d4445409f813e)) (q (w 0x5ce147888a82db 0x91a0bdc2b51115 0x8f4445418d84e6 0x656145888a8327) (w 0x222a0d2c2891115 0x24c44541ab850e 0x746159888a8127 0x222a0eac2af1115)))))) (q (q (q (q (q (w 0x286c44541dd850a 0x79654e888a83c7 0x222a0f7cc4d1115 0x317444541f39912) (w 0x7e633b888a83eb 0x222a100c2731719 0x3374445421199ce 0x896678888a8437)) (q (w 0x222a113cb571115 0xc24445422998b2 0x8de4be888a8463 0x222a11ecdb71115) (w 0x28e4445423f99f6 0x91e6e8888a8483 0x222a12cc72b1115 0x3ae4445425b9736))) (q (q (w 0x9f6612888a84e3 0x222a142ce711115 0x18f4445428798e6 0xa2e42b888a8513) (w 0x222a146c2731515 0x9cc5a0428f9612 0xa4e1f5888a8523 0x222a156cc451115)) (q (w 0x1cd444542af9852 0xace139878c8563 0x2a22046c08d1115 0x367c44542b584e6) (w 0xae6304888a856f 0x222a0fbc1f71115 0x36cc44542c3912a 0xb2e43b888a8593)))) (q (q (q (w 0x222a166cb351115 0x29cc44542d3886a 0xb5e5fc888a85ab 0x222a179c4651115) (w 0x9cc15e42f59886 0x84e109888a84e7 0x222a15ec2c51115 0xcc44542c592e2)) (q (w 0xbde2e6888a8067 0x222a17cc6231115 0xc444542fd8936 0xc26511888a8063) (w 0x222a08ac1151115 0x7ec445430b8b2e 0xc96499888a83f7 0x222a074c0e91115))) (q (q (w 0x3444445432b89de 0xcc6241888a865b 0x222a199c76b1115 0x26c445402d805a) (w 0x416082888a8137 0x156a19ac1df1909 0x15dc594870b093a 0x19bc20743378af2)) (q (w 0x16442c5863a8673 0x360c5a983e4867b 0xe3458b433f880e 0x6ac31643418312) (w 0x26e034809a8697 0x92e2a8824b0af1 0xcc21acc2a10c41 0x8dc00b43318682))))) (q (q (q (q (w 0x2c00880150732 0x28f449142378662 0xd0630189468663 0x16f20dcc1bb0371) (w 0x16f21adc5ed06da 0x11f418c836d0f3a 0xd7618f82a11586 0xd7e111829b1359)) (q (w 0xd8e1d484531765 0x1adc377807900d5 0x1e618d8b7080d7 0x112c1da8bc517ed) (w 0x1a42634367889a 0x3ce079819686d7 0x13c21c0cdd71ddd 0xbc41ad43878bee))) (q (q (w 0xe261ab870886b7 0xcca1c6cbf70895 0x21a2199c06703f6 0xc9c2ac438f80ce) (w 0xe8e32b8c36873b 0x2352197c32f0049 0x27c202fc02500be 0xe9664c8e8b08b2)) (q (w 0x56c2c385e9080e 0x1e7c3e643b7804a 0xd5c16681410532 0x940ad834d06aa) (w 0xede1db8802877b 0x196404a809f038d 0x56c1098407020a 0x7443f54105804a)))) (q (q (q (w 0x101c01283bd0676 0xaf42f482b902e6 0xedc0ad85870656 0x71e1db85e1004a) (w 0x2542c385e10209 0x71a04ac025080e 0x1ec3f541058642 0x71c33881048573)) (q (w 0x71e4688c82820b 0xfb44c88a1f0ff1 0xf24233844501ce 0xc021d8c5270762) (w 0xb5422786110a1a 0x2ec32f83cb013e 0xd1c0a18c830cca 0xb5601281930086))) (q (q (w 0xb5464c83b113e1 0xec6082821f0a4e 0x152c71a8b7d0f89 0x5041bd848b171e) (w 0xec41d243b7804a 0x1d840c883348763 0x119c44f88a10fca 0x45464c89f1063e)) (q (w 0xef601287d50f06 0xec608283b1074a 0x113c547809f0175 0x2a458e83ed076a) (w 0x87c3ea87830afe 0x25821e2c0250326 0x9b21e4c94b0316 0x326410f83c9078a)))))))) (q (q (q (q (q (q (w 0x23621e2c5271ad2 0x1f543c8857f08b2 0x10f402b43cf95ee 0x256c1a082670152) (w 0x228c43a893511e2 0x1bbc23e876f079e 0xf244ac40578d6e 0x24b418d8732879f)) (q (w 0x62c5ba8471113e 0x11f43e0846303fa 0xd0433f89e087a7 0x33cc2368ceb07a6) (w 0x1eac02b82bf0282 0x946b483cf0fa6 0x24843b6895e87a7 0xf5c0b183d287af))) (q (q (w 0x87c0c983c51ad2 0x1d8459543c5804a 0x31940a082d703be 0xaa41ab8351069a) (w 0x4546b487d50f06 0x941d88105078a 0xdbc39643d39932 0x50416382bf0262)) (q (w 0xaa41ab8351069a 0x35a41e287d30f56 0xf4c64c8967004a 0x33ca098c1050762) (w 0x30ec1aa81f909da 0x2ce450f43b1804a 0x4c61908130878b 0x248a1e9c57f1299)))) (q (q (q (w 0xb7401243d787ae 0xb7e16f802485bb 0x92170c2e10049 0xdcc012437586ea) (w 0x8ee11d802486e7 0x920adc15b0049 0x51401243e589fe 0x50e0a18024828b)) (q (w 0x920a0c1410049 0xd1401243498692 0x4f609e8024868b 0x9209cc1390049) (w 0xd44012434d869a 0xd4e1a9802486a3 0x921a7c34f0049 0xd54012437b86f6))) (q (q (w 0x8ce197823286ab 0x8ba16cc32f05b1 0xb94012422f865e 0x10e021802485cb) (w 0x920c9c1930049 0xb8c01242e785ce 0xd0e1a1802485c7 0x921bcc3790049)) (q (w 0xd1c012437786ee 0x78e0f18024868f 0x921f3cbbd0049 0x2a5c01243eb9846) (w 0xfd6632802487e7 0x920fcc1f90049 0xcbc35342018402 0x86e10d802487ef))))) (q (q (q (q (w 0x2dfa114c2290049 0x11401243f9865e 0xff66878024808b 0x9219dc33b0049) (w 0x362c012437f86fe 0x100e1978bc087ff 0x92202c32f1b1d 0xcbc707440799c6)) (q (w 0x103e6ea80248813 0x92120c2410049 0xcbc1b84247848e 0x9f613e802486e3) (w 0x92143c2870049 0x236c012428b8516 0xa361468024882f 0x9220ec6a90049))) (q (q (w 0x1cdc01243a18742 0xab615680248847 0x92157c2af0049 0x24e401242b18562) (w 0xfbe1f78024884b 0x92159c2b30049 0x23401241238246 0xad615a8024811b)) (q (w 0x9215bc2b70049 0xb2401241f783ee 0x10a630b80248593 0x92219c6110049) (w 0x304401244359052 0xb361668024886f 0x92169c2d30049 0x3574012443b91aa)))) (q (q (q (w 0xb461688024887b 0x9221fc5d50049 0x1b2c01244418bf2 0x11266a58024888f) (w 0x1cc2109c2130049 0xaf40124453865e 0x29e0538024857b 0x92017c02f0049)) (q (w 0xbdc01240338066 0xbf617e802485ef 0x9222ccc3b0049 0xc2401240318062) (w 0x45608a80248613 0x92192c3250049 0xcbc0cf40cd819a 0x3a60748024833f))) (q (q (w 0x920d0c1a10049 0x3b6c012432b8656 0x117e547802488b7 0x9202dc05b0049) (w 0x2401242438486 0x118e197874e8013 0x4a2012c9cd0049 0xcbc0964129865e)) (q (w 0x7960f28292825b 0x2fc0608baf0c7d 0x1140f2429381f2 0x4c4401404588b2) (w 0xf9424082d08263 0x74417a42d1864a 0x22a40aa882c85eb 0xba0aac84d1136)))))) (q (q (q (q (q (w 0xd418b432f80c6 0x77c1f6851b006b 0x25cc50a88f30152 0x2be422d81431246) (w 0x211c2f0832f064a 0x127a1f2c193043e 0x1c0c984658cfa 0x352418b446995f2)) (q (w 0x1206090834908d7 0x178457c816108d2 0x120e33e88fa88d3 0x4c408283e508d2) (w 0xe3c0a18354820b 0x17408a832f08b6 0x58415c8c8487cb 0x4141f2848315f2))) (q (q (w 0x58c09886710262 0x10d40bd8e50820b 0x3a41ba85270026 0x3bc2e5832c8263) (w 0x11ec09f40ef886a 0xf144a9413f865a 0xf215cc0311296 0x3a41b9801301de)) (q (w 0x337c6ab40ef864a 0x105c17f852708fe 0xd3c192813101de 0x28c429340ef820a) (w 0x3be0778131813e 0x104c0bd8e510a2d 0x56c1ba8547075a 0x12b41d943c58326)))) (q (q (q (w 0xeb40bd862d0b96 0xd3c1e2815b06e6 0x36a431c43b381d2 0x358a234cbaf1152) (w 0x12160ad8357179a 0xecc24281d30705 0x3a41a780ef078a 0x46c6ab40ef820a)) (q (w 0x142c01486b10606 0xf1c11f8a21135e 0x2ec1a387530a4e 0xa608281930286) (w 0x380c01f84db0239 0x64c0348d57036a 0xfc2d48028807f 0x2ec35b86ef0ea6))) (q (q (w 0xd1c0a081930286 0xa608285270242 0xeb408dc5a90595 0x1bbc08280e90052) (w 0x64c0a180bb0d6e 0x1bbc08d40298242 0x1f8c0c1411b8d6e 0x358c08ec069063e)) (q (w 0x3a4014811b02aa 0x4c435b86ef020a 0x5040c981430176 0x3bc4f8815b0242) (w 0x110c18540299006 0xbcc293877d0976 0xb7c20383f319e6 0x4141928c7f01b6))))) (q (q (q (w 0xa41a183490326 0x46e09880ef82b6 0x6d64918a15029d 0x6cc407807b0165) (w 0x1d428e803f125e 0x151c3a984b10972 0x74c1a183b709ea 0x127c67982e905f6)) (q (w 0x1dbc1a48193000e 0x252a01fc15b08fa 0x3b8c4a64075982e 0x18fc01f80750c96) (w 0x11b43e98a0d0f56 0x3bc0da811b19e6 0x56c10f810501d2 0xa41a482c70326))) (q (q (w 0x2f3416640299006 0xfe1a6835506ae 0xe0c0b58165016d 0x4c1f98173042a) (w 0x116463c80db05e6 0x2ce02d82ad0876 0x12f43b7802b0299 0x1fc205bcc2b08fa)) (q (w 0x2dc37788e7165e 0xcc17d85270d6e 0x714174806902f6 0x5040a182470a1e) (w 0x17a401f80b30242 0x3a42c381f7050a 0x2ce04a8029020a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,9334876754598251790471),(6,1761313),(7,4169414546461900931086),(9,98967590600851),(11,657604719695413281),(14,517972787932028935),(15,58830448975883),(18,139100167577754),(19,1139547611097399503),(20,5030607101831611986187285227225120),(21,534855084482477764892679110800),(22,1058469619772219438),(23,117661637206151),(24,136349039394862),(25,129202750808110),(26,950373333111029926),(29,7933054828629255012494),(30,1753270),(31,8080547700480437239840),(33,11611234350),(34,93468824289326),(35,76473044466653610939449360),(36,119309226369078),(37,123709756244001),(38,579425459663894030720105799722),(43,23021327195928059557989263635332054543251800326173),(44,94018043199622),(45,129202952192046),(46,14698537099),(47,86444911482981024987873294),(49,118211392626734),(50,9335169517712699736209),(51,1035928528602734689),(52,132503030603822),(53,481939038346027019),(54,113811735674913),(55,1085462629361762350),(56,136905372278830),(57,1013428126678753425),(58,9150639029324633497699),(60,487304290122605574901487170697663848169506),(61,79724190687278),(64,139104395567159),(67,2147696654),(70,851277097871843374),(72,68722698330144),(73,79724190720046),(74,1058472370967797806),(75,76171477306278366437564558),(76,16912932988),(77,1085481321864765486),(78,2535600812170845502468570789044230),(79,113809051148334),(80,1117019163707097185),(82,626472621581181200863936569359),(83,824253301084438678),(84,58830449360938),(85,8892393606853006991505),(86,4612231017211466883163),(87,1000352269497775491762478137376),(89,41210834805109376200288694835893092384),(90,7464233779847732975262146411077666),(93,986382336437338246),(100,1085496717980836020),(102,66497856874319423049252979),(103,9335137998015080857772),(107,116561924391106),(111,10183021592041931055122),(112,1925315),(114,64381867629007709475594376),(115,113812742217774),(116,1085493966248714286),(117,1625818158386462726),(118,15975330754186642194446),(121,2765619105932493592988688393765520571315273760),(122,1288072927828508679),(126,1117005969500536929),(127,14020088508102268911645),(128,555360763263389493744512957350278607470626),(129,1139534415615557826),(130,8855473106454880731182),(131,166029410197518),(132,2535600816706715727049574304145440),(133,7933045819780329840787),(135,96768432914478),(136,450385803542265873),(137,111838108831314865574789138),(138,1117006518450847790),(139,247617327702812479853590478877),(140,623994323835492713129482960993),(142,5801383237749244777372413646340122),(143,76473708761177075190784115),(145,139104060088490),(146,7637843837314480750634),(147,23576710133417695477161994),(148,1378131176212078610),(149,19109822904840388723010964683852349462),(150,32040334496790677607899159),(151,50032745381907),(152,74961887250726102709985326),(154,61481906586360259663500903227872518194),(155,43433863675930),(156,10537361555),(157,503659778755488014430909014126751134785586),(158,10537361547),(159,596753295409622033542077898798),(160,14698127515),(161,14698111123),(162,14698111115),(163,8892384605702140387535),(165,792727004046802990),(166,7140032177226189398198473196314656),(167,66194370739048437453832234),(168,100616656707630),(170,76169041953179340091162650),(172,123707273224246),(173,15771983918),(175,117660429123741),(176,100616522227758),(177,33),(179,139103053250593),(180,231),(182,92919940833326),(183,1013429227600052418),(184,856729468851260326118670549018),(185,96768433111086),(186,1013429226861772953),(187,5030617005654120920730732281987229),(188,1085481321059459118),(189,132503030800430),(190,563016481593114706),(191,68010158000120707742744718),(192,157232310468630),(193,157232310468622),(194,157232310435854),(195,817072465820229513076214489098),(197,4612203994514123972650),(198,1053936882281431087),(200,113809185431598),(201,11476754478),(202,94019452526638),(203,9150666024530091565088),(204,1013416579323527201),(205,10201727009),(207,1342132619454013450),(208,123709756686493),(209,202317723639856),(210,97317987409966),(211,4126125166683064173642484422404038145540980770),(212,132506990600392),(213,97318255845422),(214,1504258905692782599),(219,16321753051493542756696070),(220,166042362306595),(224,873790146729820294),(225,873792345753075846),(226,873796743799586950),(227,5132043911671826842771677682745459),(228,14905419600110310195234),(229,873791246241448070),(230,873793445264703622),(231,873797843311214726),(232,97318121644078),(234,97318390079534),(236,1139534415480955025),(237,76473229073770815925444802),(238,97318256042030),(241,113811265773614),(242,810742502336348206),(246,157240565883023),(247,8486322022506594091054),(248,10847144912192706764806),(249,7157994304219489812526),(250,932341891030196270),(252,819739803905843246),(253,824250549150687278),(254,138550679928953),(255,76171182131329593450250374),(256,9335106441476708581423),(257,9335043393282626437235),(258,1035927981128999046),(260,196819494387753),(261,7302553858654636807934968194465862),(264,139104395567150),(265,1035941725963640878),(268,579422739617679909790434885779),(269,873801693615439918),(270,37783211994024354503131168),(272,50184320121860138040179832348880232454),(274,765704855117422638),(275,7158129427602614665262),(276,8670987648019867975726),(278,108206498352553511122386959),(279,1342097980676988938),(280,810744701494034478),(281,1342130966025822218),(282,123709756555297),(283,1121520016165290017),(284,517972787999858726),(285,15772000427),(286,1085460978416599086),(288,103365704048686),(289,1139543212648317067),(290,139104396075057),(291,8080547699380926505006),(292,126458870415393),(293,626472622171607639256303140979),(298,11437499269896189689875),(299,75264266383184937822576844),(300,932338592696590382),(301,932338592495231022),(302,436943330585811472800078864689718356033551),(303,131953543487632),(304,136354072313911),(305,47152719195987749615919164),(307,1010265462141227400649450840096),(308,563013732679770189),(310,126456051998822),(312,1085468126920122414),(313,76473708761182567714938927),(318,7158183477944901484590),(323,71032730654924184197578798),(324,8892037792791872495662),(325,7158129420455788986414),(326,1053940179675463727),(327,8597218666330316947502),(328,1053956123802296367),(329,111834272426507672301527059),(330,4169414564054959407136),(331,1013430326574637089),(335,1139532215182966941),(337,98968060395688),(340,76169041795563252697882684),(342,129205233991726),(343,129204562903086),(344,1058470168857100334),(345,9335106444225487724591),(346,1053945678844493871),(347,129758144512046),(348,614088990132430657164360925226),(350,1135039063265132590),(351,9298276037809067155484),(352,72846451646454874437771458),(353,1058470171138678830),(354,932341891030114350),(356,1058452577677869102),(357,1085460428459401262),(359,20605366676720917908702815054700265506),(360,4584366846801696243785426157846574),(361,8892154900677513232430),(362,2821381867603695898037479314666647900323209262),(363,62569069307995462026018862),(364,1378131176279400466),(365,123709823328401),(366,12282405043),(367,12148170899),(368,12148170866),(369,12282388627),(370,12282388594),(371,12013690994),(372,819754100241612915),(377,1085466478256726062),(378,92918464438318),(379,1139534412393635886),(380,72846525437937515333238830),(382,9150620981943056924718),(384,9335169523761758765171),(388,15772180526),(398,10201726992),(400,2039990),(402,873792345753042990),(405,8670987648568080523310),(406,132506721787950),(407,113811735502894),(408,1080992568463442026),(409,72846266958293768692572206),(410,93468018196519),(411,41875712501564687424706410917567660188),(412,2039863),(413,100617327837352),(414,203417369485362),(415,9298240006267967594703),(416,8855491124144945102947),(417,12685041835),(418,12685041819),(419,12684976283),(420,12013887643),(421,1085495065021898798),(422,12617924778),(423,12617924762),(424,12617859226),(425,103366039781530),(426,11946770586),(428,1657386792527921199),(429,7464236255425580095622086169853986),(430,309519165960705299321945604128),(431,11142315362309238022189),(432,10200997911),(433,76473561187228333670768834),(434,596758736424455115553405264077),(435,886441239347352598115571785766),(437,8892344060107528740910),(440,307039355139001662269479469084),(441,12685058205),(442,16980091061),(443,12684992669),(444,16980091053),(445,16980091037),(446,12685025312),(447,824252201572737178),(448,91280651690958685013925930),(451,76473708779198071172399219),(452,6973085458485666381838),(454,9298244509318241706126),(455,69521499593425204844478585),(456,2332724719933924086383570313297926),(457,2028471242300489109506482273075206),(458,8670983143871089336523),(462,37481165011053486241341474),(464,981883686357368988),(465,247613398103517349160107237410),(466,1117024664017289398),(467,8043591158639566749851),(470,98967590625448),(471,1630431714076123171),(472,579422134675060176569446064174),(477,1468216364308684806),(478,41210936227062728346179266251047460910),(480,136351656935452),(482,344406966280462051900908043597930692501550),(484,623996741686690534649171370026),(486,123708078530713),(487,623996742056120814831286444074),(488,1035941177416278150),(489,9298194909241348546659),(491,623994323983120713863026966570),(492,113652235457531251960594505),(494,8302021240799134081227),(495,1013431426891710658),(497,614091105900306089425457766568),(498,5030607101831612044740678259130414),(499,139104932823221),(501,6973688968326947758134),(503,986388935117963421),(506,12617859219),(507,1697298636805591089158),(508,20535730199),(509,121510599188622),(510,139104932954293),(511,12617703571),(512,1139534413803233425),(513,30225064158939170161885194),(514,30225396227355194209665034),(515,120410080772243),(516,91284894117780385517895718),(517,98967926169768),(518,109412029908202684592807978),(519,139100369076378),(520,995415378242396298),(521,1053955576194228362),(522,1053962173263995018),(523,1135006074090520730),(524,76473745654670719161221198),(525,8892285518812213018793),(526,100616723710066),(528,98967590600871),(529,846776797584769139),(530,1053962723153600659),(532,100616723816602),(536,1067473522573025395),(537,8855504637148823732339),(538,120960977658003),(539,139103456174248),(541,819748601005752435),(542,132506923581613),(543,100616455266451),(544,1139510772894089331),(547,139103321907373),(548,139100905734177),(553,16322417255883433553510406),(555,113262784274447),(556,12148097178),(557,873798945037435014),(559,120410953302163),(561,7342497225312352008637223834566662),(562,579422134675064671372443730035),(564,7505115550092952816780514607906870),(565,824256599484006426),(568,4612231017211802509372),(570,1522266157712302098),(574,413),(576,824252751194316832),(577,15033884768),(579,1103501769634365555),(580,9335137998015014060238),(585,1823983689890152463),(586,8892344067256636088465),(591,579422134970316159343226077299),(593,1013430325701976209),(594,72846082657523057020125360),(595,563016481593196636),(609,123314123386406114666217497),(614,10470162465),(615,1013430876867494082),(617,1135043461982617715),(620,14315123814493904920648),(627,1504245711217672239),(630,950359589014364275),(633,1134986279256711183),(634,1139531664017686696),(635,1288079526508888075),(637,9298276025712023183453),(640,1558296054712647754),(641,1135030265225281660),(642,1558296054712582170),(644,1139547611097399374),(645,8154433776309922652310),(659,1117019165787865203),(660,16443400306),(663,8486430115488344629263),(665,9335174029561348718773),(673,130307833176253),(675,9335169526510470668403),(679,9335115471219240435867),(680,9335169526510873321587),(681,64987621918987124745617555),(686,563013731606028348),(688,819698566112337952),(689,128657893703713),(690,15033630753),(701,9150666037732418379808),(704,194620672491619),(706,15705358563),(707,15436898419),(708,10470228001),(714,12766061198457352970266),(716,108206498447123605403295782),(721,626472621396740794924316057715),(723,128106997825704),(724,157239759601690),(735,15053083657681976754216),(736,1966192),(738,463901001343385614),(739,131953610137712),(744,139103322202307),(752,1499250),(775,264949393471234821048244518918),(777,1080994218401956012),(778,1135037413930541228),(782,1761394),(792,1787947744971800582),(793,1823976541990764550),(800,579422437386274564424498511987),(801,132503030833198),(802,819754099772031030),(803,1841990940500246534),(816,9335169523761758806131),(817,9335169526508390031475),(818,626472622134709627167352127603),(819,8389001245),(821,13651153631026661310514),(822,1837523629186318408),(834,50029926785038),(840,1751918947952836614),(844,1139547061341700301),(849,1824007879146037254),(859,432),(860,255045873156951779398740230154),(863,411077715827796721407849408258558233034758),(864,14315123789751604543522),(866,1751930493898776586),(867,15089887040847405711394),(868,3449143),(870,3514655),(876,76171477306278366437540040),(883,130869909538296972991266830),(887,3547423),(892,3187043),(893,123708548259985),(894,3186983),(896,3186987),(899,3350827),(900,2213825487468602064910),(902,3547439),(903,138553498501153),(904,3186995),(908,2332742054721878788405404268511246),(909,9335169523759611019379),(911,15975330753636013965329),(914,114857251139413284261429308),(924,3547457),(930,9150404794864540024864),(934,3318099),(937,5132063720829219372387287820574835),(938,3514703),(939,891425031574052344718489354278),(941,14429650968),(944,108203325485551235583762470),(945,1035908187906162790),(946,3383643),(948,3514715),(954,1080944184179867760),(955,247603725516224686323537100806),(959,896306371617738378730550288463),(960,3449191),(961,3481959),(967,3416427),(968,3481963),(970,927841588460568591),(973,1116972981198831736),(975,15033663521),(979,1753202),(981,3449203),(989,76473708761182573486997692),(990,7505115550093174195750185911320626),(991,1859767),(993,563016481593065532),(996,1049465170840576134),(998,4026925088),(1000,416),(1001,420),(1002,424),(1003,428),(1004,100615582834826),(1009,1117005966950203407),(1018,100065759125527),(1022,1139534415481421978),(1025,1491058),(1027,684627416971264121),(1031,871584748658467005220858331168),(1036,1053941280395296874),(1040,72544035498868367010684970),(1045,512550097373976831885805092890),(1051,851280397144834163),(1055,9298276019114752237646),(1059,16107626608),(1070,8855446074956612452486),(1081,579425459663898571705410470022),(1085,481935743771099215),(1087,132505983885488),(1089,1135006073687965820),(1106,5132029053672416166341365542256755),(1111,8892123340291521175594),(1128,1103481976277581939),(1138,981897978128900186),(1141,927840490828922958),(1155,8080637785666051260531),(1160,981883686357368922),(1185,136354475212833),(1188,492770742851743850281249112283767907377248),(1199,517973337956999210),(1201,70730646877534465519370282),(1202,1117024662808625249),(1210,68722698223645),(1221,544999334170386520),(1222,53332488683552),(1223,50583642456090),(1226,2147663886),(1227,517972787932479526),(1232,2147696662),(1233,13892804747),(1235,129206509478030),(1236,118211392708743),(1238,11142297321521979711530),(1239,96768164479022),(1240,113813010628679),(1243,15089999657227509891106),(1245,139104396075177),(1246,15033565217),(1248,981898531575742554),(1251,1139543212648317130),(1262,139103322202272),(1263,3481903),(1264,63779392733266),(1265,14765744323),(1267,463901001410535438),(1271,3416445),(1272,136354475720800),(1273,74957828277907669257617432),(1279,1035945575462789254),(1281,1288059731944095769),(1286,63779392602162),(1290,8634112177563386011744),(1292,1008926173768187931),(1295,517972787932512298),(1298,26391433527334),(1302,16174678121),(1305,118761685803158),(1307,8486484158686758821927),(1311,1135037413930401964),(1320,2039910),(1321,983142),(1322,136355146186807),(1325,2039922),(1330,113810661818503),(1331,13651153631026661179442),(1336,132506990485703),(1338,118211325395022),(1340,13208332681418425950255),(1342,129207784136843),(1343,129207784038539),(1344,1135028616763613340),(1345,1139543212648317098),(1352,118211393175753),(1360,136905372278929),(1372,1058466323049865370),(1375,123709823819987),(1377,62126433886240),(1380,1117025214578606280),(1383,563003285842886688),(1389,916146359274931756155043266610),(1392,1035948325181448397),(1395,13356005721448725102666),(1398,16174096433),(1399,1135039612953886941),(1402,12765709902292852490266),(1404,9150666050926625734753),(1421,130307229155533),(1422,13208413754460270772294),(1423,1010267275345448851108805279782),(1429,1135033560404377661),(1431,1288072926284955665),(1432,1053962173465329862),(1433,1135039612953886924),(1437,12765709907790410670109),(1450,9298240006267967471818),(1452,534850549461060152197859377286),(1461,109412029912708484048838735),(1466,114852565094406983399596124),(1468,277331515939561726010775109666),(1470,130305953980587),(1495,8634112154473641828406),(1499,1085496717980852429),(1500,7969961824273598414983),(1505,139103321694241),(1511,130306826453197),(1515,12683968544),(1518,9596829722),(1523,129207784562827),(1525,1135037413930401981),(1527,1612416773058781282),(1528,13893156879),(1535,139104396075184),(1558,1080977172481187894),(1559,208915598639157),(1560,14315123789751940145186),(1562,1639378441600868396),(1563,14905419600110645796898),(1567,15089981642828396462114),(1578,120960977551507),(1583,981898528690495634),(1596,113259563843727),(1598,9298212975317508284491),(1599,873796744135131270),(1601,9335151511563211866284),(1602,93469629595694),(1606,1135039063399309484),(1611,11031603344631304355874),(1612,136355549462640),(1613,14315231909132372639788),(1615,29922832695026112912244742),(1624,1049465171377447046),(1625,1035947225669755014),(1628,129207784546474),(1629,113259361722383),(1630,43433863675926),(1639,1080977167783157775),(1642,113261979508833),(1655,1892534),(1657,8634062630277010899082),(1658,1053955572166901857),(1678,623996742093032377855321178280),(1679,579425459663930110096941596806),(1685,8634058125027780444298),(1686,107212048482320),(1689,1288055334098911249),(1691,927841582420713487),(1698,6752269527285920596103),(1699,1080994218401956011),(1705,13208386729564038815782),(1706,129207314800782),(1707,16644489368),(1713,623996742093032377854448730280),(1716,136355146809450),(1724,1116991675178483832),(1725,1135024761962668147),(1728,1035945026109628550),(1732,981870491076845706),(1740,1139540463198101692),(1741,50033081049117),(1747,409871001766641678),(1748,9150404784419448447030),(1759,74961702841849758124408984),(1761,9298194903193631940710),(1777,8265123242997524987979),(1784,1035926881885814886),(1786,9150620988537844391975),(1791,1441214007192444960),(1793,7932973744041330139274),(1804,136351656837136),(1810,9298140877039728304144),(1823,921139219441970303187357696050),(1828,139103321694353),(1832,1139543211708489904),(1847,119857237680263),(1861,136353267761230),(1864,1080962878159519856),(1870,12765628837499559862301),(1873,108203104088588605979025455),(1880,9298240005716868702286),(1882,74962293200719308108980422),(1886,1499256),(1895,1288079523153321998),(1903,1117001568769474638),(1907,13208765039629923311714),(1911,1360149213027319846),(1912,16644497528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200a05bc4371505 0xa3c19640b38166 0x11641aa82f30026 0x1912077c0e90876) (w 0x91a08dc17b063e 0xa4077816586fa 0x12f45dc416b820a 0x11f43b7898d101e)) (q (w 0x6d608e88988367 0x1d4c293851d0365 0x6ce17d80e909ea 0x6d40d9811d02a9) (w 0x71409887d70d9a 0x5ec0b5834d0846 0x5140a1824700d2 0x41407781210282))) (q (q (w 0x150c31441558052 0x5b40e580610a2e 0x89c10d810f051e 0xb9c17982a302e6) (w 0x2cc0aa803f05c2 0x58c08280e90052 0x161c19540298642 0x56c157841d05a6)) (q (w 0x2ce0b08316807f 0x2dc1c181cf0066 0x91c321833b069a 0xfbc01f81450286) (w 0x248a019c15b04e2 0x19c1f68921143e 0x26bc728803118aa 0x103c009815102f6)))) (q (q (q (w 0x9f422d85e10066 0xf9405d8043043e 0xfe02e832f0ce2 0xc405bc06711f5) (w 0x556338832f135e 0xfc0aa81511ac5 0xcc1f280430cfa 0xfe01481050ce2)) (q (w 0xa6403489bd0f99 0xcbc13e8357007e 0x127a01fc1050052 0x64c1e28413080e) (w 0x10a40b941558a8e 0x19c4108867d02aa 0x54418b41558066 0x10940b6cd6302d7))) (q (q (w 0x64c33e849f05c6 0x55433880330086 0x2854335892a8367 0xd540b981fb058e) (w 0x1eac0aa81b305fa 0x6ce01986710fa6 0x5ec19d8bd7069d 0x17840d982990c86)) (q (w 0x11b40be870e8367 0x1a42bf8cf302aa 0x1e7c4de82490512 0x6cc4a185630aca) (w 0xcc338803f0bc2 0xf9201fc029020a 0x26ba05dc32f0176 0x89c19281610b52))))) (q (q (q (q (w 0x1bbc0a0879f0242 0xa401f81430d6e 0x4840ee846a82ab 0xcec01f81410f3e) (w 0x4140aa817b0c86 0xe3c3cd417d8052 0x6cc0be80088367 0x190c01f81450286)) (q (w 0xa4338815502f6 0x1f640534009820a 0x29e23e876f029a 0xd320a6c6671075) (w 0x29c0a6417d86ae 0x1a40bd80090a06 0x1e7c0aa82990c86 0x6cc0b080bb0282))) (q (q (w 0x19c401f81450286 0x355a004c029020a 0x110c27685270216 0xabc2f484590876) (w 0x161c0ad8cb900b6 0xec21780b08053 0x380c02080e50896 0xe843a28d570322)) (q (w 0x9420783571932 0xee02181f9069e 0xfe1a182df0cc9 0x2401480430076) (w 0xb12020c03d064a 0x347a053c09f14ca 0x10400689bd0322 0x2401481f9014e)))) (q (q (q (w 0x7442338e188083 0x29e19282df0816 0xd3c05383cb0079 0x1f3464c89f106ae) (w 0x1040d5844d0532 0xdec14f80cc814f 0x34ac05381890f3e 0xa40fc80410356)) (q (w 0xe9401483bd0012 0x10615485c68053 0x2002053c76104d9 0xc92058ce2516ea) (w 0x7441e582a305be 0x2c40c881f5089a 0x1ef423380a703be 0x1041ab834f058e))) (q (q (w 0x1f046b483cf0a4e 0x1eac3ea878308fa 0xf5c02180090fa6 0x161c01482bd043e) (w 0x227c0c588a88177 0x1f4c3d5813a819b 0x22a418d837081cb 0xbbc0de85ed0be2)) (q (w 0x15c0208c9901ca 0x35a4026858f079e 0xf5c05d819d00af 0x161c01482bd043e) (w 0xcd405340bb8012 0x326423380b10322 0x1f543c1847d0f82 0x161c15e8d6905fa)))))) (q (q (q (q (q (w 0xb1c09a40a793e2 0x10464c835706a6 0x35a417e87d30f56 0x25240538587057a) (w 0x1e4405d80a71ad2 0x161c01482bd0faa 0xfac08b40298012 0x213444d8897105a)) (q (w 0x29e1ab837b063e 0xa4058c61d0f4d 0x2ebc11681828053 0x1e0c35b86ef113e) (w 0x56c090831f0faa 0x20ac4a940bb9932 0x2ec018894b114e 0x2ee0ad80290242))) (q (q (w 0x1dc2bf8ee70899 0x1adc37781830232 0x326401e87d50f06 0x416031832481cb) (w 0x2ee0b180bb0161 0x73c12f803701cd 0xd341fa842305ae 0x45410980a70592)) (q (w 0x299201bc587057a 0x86c16b81cf034a 0x29c1a683f50846 0x35a2073c1150426) (w 0x2401b80e701ca 0x2ec08a80290242 0x2ee2d481e4806f 0xde0ce80370161)))) (q (q (q (w 0x227c44b840d1125 0x245c20688f081cb 0x103448c40e7928e 0x39418f894b11ea) (w 0x1e4410f815b0662 0x45e01b80090faa 0xd3208cca7d0451 0x29c09ac3f5038e)) (q (w 0x46408b89650882 0x2401480370b0e 0x45e127838a814f 0x13c14983f7049a) (w 0x15c4d0818301f6 0x1eac08c80a7185a 0x1adc3e987390dde 0xa409080090b0e))) (q (q (w 0x27c40ce80b1006e 0x4640fc82288053 0xa61908028806f 0x1b1409387850415) (w 0x29e097846280af 0x16a058ceb112c5 0x6040c2812100ee 0x180409180ce8277)) (q (w 0x225a067c15b1506 0x110c02d4123863e 0x141423681210976 0x4ec07883ed0a02) (w 0x1f0401e86ef0eca 0x87434e84bd0f96 0x48c0fe864b0a46 0x161c2f285e90bd6))))) (q (q (q (q (w 0x56c08a80e9019e 0x4ee147862c819f 0x2401480cf1005 0xc844f840cf8642) (w 0x26f2067c0cf029b 0x56c01480cf02f2 0xde2c38036819f 0x33e00480cf1006)) (q (w 0xfb42f58a910351 0x87c18f82b882ab 0x67418f8114833b 0x176c0aa85de833b) (w 0x1f320aac7d50f22 0xc9c2018405054a 0x1f94035832902aa 0x226c45088a7175e))) (q (q (w 0x33c293809b033a 0x95a035c8030052 0x1424346868f06c6 0x33c004806b0872) (w 0x33c0ce406b8052 0x19b41938c3e82ab 0x11842fa84c5097e 0x22a43f280ad159e)) (q (w 0x226c45088a7112e 0xa404d8155109a 0x200c00480cf00d6 0x11345f7838c815b) (w 0x28fc21685a682ab 0x1c4074862d0c56 0x67619c80ac80e3 0x1f341b689b70201)))) (q (q (q (w 0x82461780710532 0x1f94567852308c2 0x227c44b8baf1152 0x1e0c0ce884d1136) (w 0x26c23e87d50f82 0x1ac05686810012 0x2b452d8029019e 0xa404d89bd029a)) (q (w 0x1c6130889680d7 0x13dc07a8075014d 0x3a2c18f8a5507e2 0x1f543c886b70dde) (w 0xdec10d409b80e2 0x39474e821f105a 0x1c404d88a11126 0x1f543c887d70ed2))) (q (q (w 0x26e067806b0012 0xa404d806901f9 0x118a014c80300d6 0x21ec07a84f708e6) (w 0x13ec47a895300ea 0x1e4435b86ef063e 0x8ba04dc0710faa 0x99c2ae824f0e0e)) (q (w 0x22a46d480e509ee 0x226c45088a71126 0x1adc37780710136 0x1f543c8847d0ede) (w 0x33c03580090052 0x29a014c9f11006 0x25344aa8c7d0afe 0x1bbc27b87d50f22))))))) (q (q (q (q (q (q (w 0xc84014406b8d6e 0x19c08a402982c6 0x140504071865e 0x26e0ad80710452) (w 0x161c04d84830051 0xa42f080290012 0x64c01888728137 0x120c197807100ce)) (q (w 0x1c601480090136 0x21ea050ccd5108d 0x1a4433684d908de 0x13dc22a812f0c8e) (w 0x238c1f883af08a2 0x1bbc47e8cf511ca 0x19f43ea87910d6e 0x29e03383330032))) (q (q (w 0x2b609e8139039d 0xbf40378d7902c2 0x87c4248271190a 0x23d44a9840d1d3a) (w 0x1da4018894b1232 0x1be3ea87910fae 0x1bc19989bd014d 0x26c01480090142)) (q (w 0xee46d3406f80e2 0x4bc27b84630116 0x28546f188e702c6 0x1bc490890d1246) (w 0x1adc3ea86ef0f22 0x1784004809b00e2 0x2601486710052 0x902014c57f02a9)))) (q (q (q (w 0x118a037c01306f2 0x1c61f8857f035a 0xfbc1b983770759 0x1dc07889948137) (w 0xf7c1df844d0976 0x11fc22f843507ba 0x28619285270012 0x17041ab81910e89)) (q (w 0x3bc22c842303de 0x33ca050c1310142 0x29e0ad832508fe 0x14ec64681d10835) (w 0x10d400980a30ffa 0x32e415b82b108fe 0xec421d845900b6 0x2429381f9014e))) (q (q (w 0x145a009c0a10b0e 0xf4a053c53f0b46 0xd3c163814f14ce 0x35a41e7804106ae) (w 0x2423b80a7043e 0x33cc3e987ab08da 0x7e421d815b093e 0x33e00980070142)) (q (w 0xfa40d581dd0071 0xf7c30a8aef0c56 0x12c425a80cf0ae2 0x11dc05380430972) (w 0x7e40ad849f19e6 0x28400980070876 0x64c16840138012 0x11603080448073))))) (q (q (q (q (w 0x149a009c0131005 0x1863558571072a 0x18415e82f30275 0xab42f482b708b2) (w 0x161c0ad8037055e 0x40c259857080c3 0x64c050cd2b089a 0x29c0d5803a814f)) (q (w 0x4c00480610a4e 0x29e1a186648077 0x4c030803f0075 0x40a01dc0090086) (w 0x15442678b31077e 0x33c01d8104819f 0x2400980610a4e 0x19603287448077))) (q (q (w 0x3d61a780ef86ae 0x42a01fc5c1007e 0xeac23c8d5707a2 0x103c1d6817b0836) (w 0xc9401f85270aa2 0x3f600480610086 0x40625d8d810835 0x36c63f83ad05e6)) (q (w 0x149c0b780fd05be 0x184192803f0aa2 0xfe0c980430012 0x71a07ac0f51931) (w 0x48a07ac0f5106e 0x1dc01883c11d9e 0xeb417a82cb1c32 0x1b34021840f004a)))) (q (q (q (w 0x1346b440fd8fae 0x20dc46886af0bd6 0xfc00380f501fa 0x2400980610076) (w 0x245201dc043043e 0xfe489891b0316 0x35a4066831f079d 0x3f603b868481eb)) (q (w 0x87c07ac0f50b81 0x24030803b020b 0xd9451f41238026 0x6ac316862b1962) (w 0x48c04b8eb5013e 0x10c004801300c2 0x10346e141318076 0x358c10b89ae829b))) (q (q (w 0x154c269414f8c5a 0x38c1ab82df060a 0x355c3e683ad1c06 0x64c021829902f6) (w 0xdac0d78d5681c7 0x676004814f18f2 0x48c0ce80e30079 0x4c401d8043064a)) (q (w 0x38e009800900c2 0x39a01fc03f122d 0xfc6b4804d029a 0x1f543c8821f0162) (w 0x103448d40e780c2 0x3a2c1e08b2b12ea 0x355c3e68d69079a 0x562091c7d50f22)))))) (q (q (q (q (q (w 0xc41748417063e 0xa646b1814f03a6 0x38c00380e70246 0x87c021803b0262) (w 0xc6004801300c2 0x170201dca6504b5 0x24018835101de 0x39e1ab835081c7)) (q (w 0x1840718d690082 0xc417e80090026 0xbcc06781008083 0x1c06d80d300de) (w 0x11641aa852702de 0x2403085510876 0x15c418f804881a7 0x1a1206dc3e315de))) (q (q (w 0x225c0ac882d0f2a 0x1a40bd80db063e 0xbf402080d30276 0x4c00480610062) (w 0xdbc1c540139006 0xc60ac882d1152 0x20b44548b3b1125 0x10644b81591142)) (q (w 0x1acc16a84310865 0x1861a3815b0a7e 0x1a645080cd1145 0x135c1e5817f0975) (w 0x26840788361007a 0x27c0308069019b 0x4840048143064a 0x1860ad821f0026)))) (q (q (q (w 0x16a40c9815b0141 0x4c09080090a4e 0x18603087d70d9a 0x186030815b0209) (w 0x15c40d5887f0db1 0x3ad40a38097077e 0x18c1928143019e 0x56c00480610a4e)) (q (w 0xc8c03a40618026 0x12426b86390eb6 0x10c45e78b1b08da 0x320c35986490866) (w 0x18e3e987ab0a7e 0x1fec3fc818b0fed 0xd8425180a189e6 0x1b340c189a1165e))) (q (q (w 0x18c03480b10fae 0xa6408e803080c7 0x1cbc0c18077029e 0x33e3eb86cd08fa) (w 0x240318527023e 0xd1c021821f0242 0x34e0ad80610026 0x228206dc0d9090d)) (q (w 0x74c01540e381ca 0x1994200830301b6 0x142a015c4d71906 0xb6c37d8e6f07a2) (w 0x284039c4d700e6 0x60c01580b1165e 0x3c43eb86cd007a 0x4844d080e306c2))))) (q (q (q (q (w 0x18b2015c7d50f22 0x36408587c9023a 0x33c73781490aa2 0x38c1b0802b079a) (w 0x1e4406989a1007a 0x1843eb87d50d9a 0x56c0218193068e 0x4c0908009043e)) (q (w 0x240ed85268057 0x149c160857080c3 0x143403082bd05f2 0x161c00485e9056e) (w 0x19603288a280c3 0x4843eb86cd0175 0x80c1a683750026 0x50c00482f70a7e))) (q (q (w 0x228a050c0130056 0x77c44f88a10ec2 0x1dc0f78c85019a 0x1e0c3eb86cd0306) (w 0x27c0e740bb8faa 0x2ec07480970236 0x4840048115048e 0xac0308143028a)) (q (w 0x1f8a04fc0a10026 0xd8425180bb863e 0x11c445140cd8306 0x34e45388a11152) (w 0x37a066c357019a 0x34c0ab81531406 0xfdc36b824f04a2 0x18c0dd804f0d22)))) (q (q (q (w 0x33421181d705d6 0x60c4d082930036 0x11f437081210012 0x1f4c3d587d70d9a) (w 0xafc0158061013e 0x18e00981410142 0x27c03180e9019d 0x48400480610142)) (q (w 0x7ba030c02b0026 0x4c0908bdd0076 0xc7c032403b8056 0x60c052800906ae) (w 0x1f5c36680091342 0x48400482f7026a 0xec01b802b0026 0x1cc05d406380c2))) (q (q (w 0x60c01e80f106c2 0x48400480411342 0x1f5c3b486cd0026 0x18c030803b006e) (w 0x8141e68e6e806f 0x43c3ca817b06c2 0x60c03b823d190a 0x1b3409080091342)) (q (w 0x18401d80370fae 0x58c40180130056 0xae0cc84cc8027 0x5da00bc139002d) (w 0xaa01bc00d0312 0x12a015c18906d6 0xc84009403b8282 0x10610f83508027)))))))) (q (q (q (q (q (q (q (w 0x3a44475877f1105 0x12e4888df11032 0xdd46c4816b0741 0x1860ad834d06f6) (w 0x15c40658a8116b1 0x5d424a8d890292 0x6c419b4063879a 0x19f4031817902be)) (q (w 0x9bc03082bd04e2 0xb0c22d8287069a 0x161c33882b71972 0x2401680950bc2) (w 0x29fa030c15b0026 0xabc20e845b0b0e 0x4c004802d00b6 0x764403405b82b6))) (q (q (w 0x7fc05186711af2 0x7340e781cb03e6 0x240168143028a 0xb602d80610026) (w 0xb408c85870bc1 0xb602d80610026 0xb401987bf0231 0xb6009806100b6)) (q (w 0x26c0d081510069 0x17422d827d0012 0xc02019c013065e 0xd629f87fd08f6) (w 0x113410c83e10ae1 0x11ec0ca80d70896 0x19f457080dd062e 0x17422d8355064a)))) (q (q (q (w 0xcbc13e82ff0012 0x1dc4d7405b8026 0x3c418a8061830a 0x1f3414c801300b6) (w 0x9f41ab8035082e 0x1b340048ae11a8e 0xd54192867d0fae 0x1784197805d08b6)) (q (w 0xa5c01680330026 0xce00980090ce2 0x72c21f81f50639 0xaac11881e302a2) (w 0xdcc1bb87cd0532 0x9f4423832f06ae 0xc5a01ac013065e 0x1dc0c2805b81e2))) (q (q (w 0xcbc0c983431a3e 0x116a031c7d70d9a 0x544031835504b2 0x111c1ba83a10cfa) (w 0xd4019802d0012 0x18e009832f04fa 0x19f401f80fd1a3d 0x78c22d8355043e)) (q (w 0x18c15f87cd0532 0xb4197827d06ae 0xd400985e10066 0x1b201ac0130ce2) (w 0xcc01a8237006e 0xce009802d0012 0x1ff41ba813f00dd 0x2fac0d5862a806b))))) (q (q (q (q (w 0x2b841928035012e 0x9f422d867d06aa 0x24009832f00ba 0xde33e8012806b) (w 0xdc68f8cb10695 0x3ad4009832f0326 0x19619d835480c7 0x9c41f1862d0c86)) (q (w 0xd6009803500c6 0xd4031c6710025 0x14a2019c02d0066 0x15c45be86ad0cc2) (w 0x33cc004853f0a2e 0x11c43fc40358326 0x43425189f31002 0x1ce1ef8dbe80df))) (q (q (w 0xea4320851d0e49 0xeb4175806f00e6 0xa9c155831702a2 0xc1c00487cd041a) (w 0xdc23e87c1108e 0x11ec212845b0086 0xd5c0c98cf3064a 0xe401a801304fa)) (q (w 0xcc00482350b0a 0x127c2f04035805a 0x4c0c98035000e 0x1e0168033006e) (w 0xb8c4838045093d 0xdc003841d06aa 0x1e009802d0066 0xd616e80a705c9)))) (q (q (q (w 0xa6418b80f100c1 0xe63eb86cd0f9a 0x11622484010999 0xd5c1d681510072) (w 0xd41a7840f004a 0x10c01680130012 0x1a140458632806b 0x23417582bf0392)) (q (w 0x77410682a70096 0x13dc01c87cd02a2 0x1f5c3668043108e 0x2c43ea8791075e) (w 0x58c1ab821f007e 0xe2030c5e111fa 0x2e4192816302c2 0x4c1a7835700c2))) (q (q (w 0xcc0038035006e 0xbd43f64061805a 0x1174030833b08b6 0xd401b85e10162) (w 0xcc10f80430326 0xd60098847005a 0x1161bd80450011 0x1143e6829902e5)) (q (w 0xd541ab833b02a2 0xd4004844706a2 0x98c48540458026 0xd5c20e815106fe) (w 0x75419d406186a2 0x24c22d406f83a2 0x1bc030814b00f6 0xd54471845d0fda)))))) (q (q (q (q (q (w 0xbf4022867d11f2 0x211c0198007006a 0x111c03240078026 0x4c3388006806b) (w 0xd5c0a88038800f 0x10c207834f075a 0x15341c386b0808b 0xd0c19d862b0836)) (q (w 0x154402282dd05e6 0x2400385e10056 0xc5a022c0430026 0x354171816d03ba) (w 0x178401b8cf3093e 0x1860c980430026 0x10c0a881dd1ac5 0xe41ab834e80cb))) (q (q (w 0x17ac026890280df 0xb74179867d0c56 0x114030806500de 0x1c2f0802b043e) (w 0xb401980130012 0x1f3414c8d1c8067 0xd41a8804586ae 0xac016803304e2)) (q (w 0x19c40098009000e 0x10c42f040078026 0x4c6cc86130cfa 0x1c1a38043005a) (w 0x65418b40338012 0xc9433e80d11a3e 0x64c0168013065e 0xd601980070692)))) (q (q (q (w 0x3c46c48bc31341 0x217c1c840618242 0x14144c783d511c6 0x1f5c3b4851d0206) (w 0x251425e898a80df 0x184c0268b1b12a6 0x6c4d0404d8bd6 0x6e3eb86cd0306)) (q (w 0x1bc00d828b02cd 0x5840ee804d0d66 0x23e447e8061062e 0x87c09080350cfa) (w 0x4c42383490326 0x10c0168c830c92 0xcc0048007068e 0x11aa019c0130bc2))) (q (q (w 0x50c19281610076 0x1c1a481210012 0xf244a940358026 0x4e42668182809b) (w 0x347c19280770322 0x4840168013065e 0x98a030c193000e 0xc92037c2bf06de)) (q (w 0x1ac03781390166 0x58c4d0801b01e2 0x13401b80610162 0x1f5c3668035007e) (w 0x1c1a4821f0242 0xcc0168013108e 0x1292019c0130bc2 0x32c182865f0d4a))))) (q (q (q (q (w 0x77421083250c56 0x3c418b815102c2 0x10c09085511342 0x178401583470692) (w 0x4c00380090066 0x1c0158480806b 0xcc004803500ca 0xd32019c013005a)) (q (w 0xd6003803302ca 0xde16e83450cc9 0xdc4ee81890069 0xb40038009088e) (w 0x7b418b403f8026 0xfc1d3815103ca 0xdc1a6837506f6 0xcc00387d70d9a))) (q (q (w 0x240098447005a 0xd201bc0130bc2 0xd600380090076 0x1f3414c85a9021d) (w 0x4840be87d70d9a 0x5a01dc033000e 0x268c68f806d0322 0x1c197803b001a)) (q (w 0x3601a802d0026 0x72c1128d450335 0x5741b983770096 0x4e40c4802d0026) (w 0xafc1a68007027a 0xd4006803b031e 0x1f543c880370066 0x60c03b8c84801b)))) (q (q (q (w 0x48418987d70d9a 0x4c00680070066 0x3600985e102c6 0xd5c1ba84210071) (w 0x11200bc447069a 0x9c400b834d04e2 0xb4019800d0056 0x89a004c0090026)) (q (w 0x2416e82e305e6 0x1c0098033001a 0x5143b1400780c6 0x33bc00340098286) (w 0x162416d84cc801b 0x32009c02502ce 0x73a003c0070cf6 0x1e7a006c143028a))) (q (q (w 0x65c00340138026 0xd5c1a1837b0026 0xc7c079889e8027 0x3bbc0dc81a31bea) (w 0x277c23e879d0542 0x1a5410f80178faa 0x58c64c80070ba6 0x1c6c1328664804b)) (q (w 0x9fa009c0250026 0x961508eef0a5e 0x277c012882111e1 0x1c2c3833f0faa) (w 0x124c13481868057 0x724041864b0ea2 0x9fc6fa8a370d8e 0x3bbc1b683690346))))))) (q (q (q (q (q (q (w 0x65c0dc80170542 0x1f544ef847d0f3a 0x58c2bd84391932 0x8ec1d682070056) (w 0x3d410f80070ba6 0x60a009c013043e 0x5c64c402b825a 0xae0158994802f)) (q (w 0x4c00380e7032d 0x1022009c32102c6 0xce127802d992e 0xd61298c97033d) (w 0xde48986a30391 0x253419f89a106da 0x28944d68025061a 0x22418c831b1586))) (q (q (w 0x1e7415081a3001e 0x1f544ef81b908fa 0xe63808232804b 0xee4a2835b1299) (w 0x30dc3e6836d0811 0x4bc31884930e06 0x269c48b8b5507da 0x333c0448083067e)) (q (w 0x256c2e9802b00ee 0x1f544ef893510ea 0x253c1af8078807f 0x26ec1d640438682) (w 0x4c2c3843d1506 0x1c18f8df4808b 0xb3c227885a8097 0x2a41da858d07da)))) (q (q (q (w 0x29542bf89970472 0x1362e28077011e 0xa7411c858d0c1d 0x279c015829301f6) (w 0x1eac3eb86cd132a 0x1860dd87d30632 0x93c49e8075034d 0x18413b87cd063e)) (q (w 0x1e0c30c804d0376 0x1363e987ab0faa 0x134031c31f1295 0x12e00386950096) (w 0x1c6c1ab839d0f99 0x257c05485eb083e 0x9d407640658d2a 0x4a431d406b84f6))) (q (q (w 0xc0db864f0e26 0x2bb42d040038c1e 0x2ebc35b889b00d6 0x1b644f87d50f06) (w 0x15843738bf11125 0x1ac2d283b500da 0x2ebc45388a100ca 0x12c426889b113e)) (q (w 0x1c3ea87830d6e 0x11600980450097 0x32420c82450ac1 0x2a8440c406d800e) (w 0xa64457806f8ff2 0x1ce2e289ad00fa 0x3a8c1af858d034d 0x18403e806f0afe))))) (q (q (q (q (w 0x18640f480730376 0x1f543c189df0d02 0x1fda037c7d30f56 0x37c438f80739542) (w 0x204037886d125a 0x326a037c6b70d2a 0x2a40f5841f0d22 0x1f544ef828312be)) (q (w 0x1d5c1dc80ea80f3 0xa6c03c8275132e 0x158405e801f053a 0x142409b8cbd011e) (w 0x227c0248baf1142 0x1a5430c806f109a 0x1be3ea87830d02 0x161c003804500da))) (q (q (w 0xc7c4b040458026 0x1b34083802a80db 0xae3ea89df0fae 0x24203dc08f1d15) (w 0x16942498c9f186e 0x11341f683b5025e 0x81c6aa89190896 0x21f46bc88f50632)) (q (w 0x23c041831f127a 0x1b401580770112 0x174c022800703d2 0x1e0c0098587087a) (w 0x3a2a040c0630faa 0x15444b84e71572 0x7ac35c859d0d46 0x8ca02ac89b109a)))) (q (q (q (w 0x11b402a828300a6 0x1c4416c8a0d0c76 0xa6c61b8c310e02 0x26540c180ed017a) (w 0x1adc44d884d0ba6 0x277c3eb87550d9a 0x14e3e987ab0faa 0x225c22583ed025d)) (q (w 0x34dc04e80559aaa 0xc9c02980770112 0x227c45488a71b52 0x1c040884d1136) (w 0x1e0c1b34081808a 0x191c58f408b8faa 0xa4c07d820f0456 0x1eac4ca89e70b8a))) (q (q (w 0x1e0c0f485a10fa6 0x23c76f408d8faa 0x29e404683b500ee 0xc7c43e807512a6) (w 0x2463ea87830c32 0x1dda049c00700c6 0x2a400e85f500a2 0xe4a00ec5c512be)) (q (w 0xbbc3e1869f084e 0x265a028c0c708a6 0x7c02881eb0046 0x1f5c36689950306) (w 0x1f4c3d5863b0f82 0x1edc3ea878307b2 0x25c69b405188fa 0x36a4450805100ee)))))) (q (q (q (q (q (w 0x11a44548baf114e 0x24c426889b113e 0x1c04087d30f56 0xeea009c0450026) (w 0x7a453c85a107b6 0x1ce03e8072808b 0x232009c3210025 0x277c083802b0afe)) (q (w 0x7a404540818faa 0x72045c00700ee 0x30c17682090c1e 0xf6c02b89a10622) (w 0x216c2bf8ea3132e 0x22c47788f711d2 0x204044808f0106 0x1e0c340861903d2))) (q (q (w 0x1c3e986c90faa 0x83c32385be803b 0x8e4140802307b6 0xa469b4057932e) (w 0x58c009402980ee 0x1c13b80168027 0x116200bc6950ba6 0x5c512808b843e)) (q (w 0x174c01581e90026 0x24f435f4017800e 0x5c031408d8372 0x161c01240178642) (w 0x1b340f4803e812b 0x87c04a89470fae 0xbac2c3801708b2 0x1b0200bc0070026)))) (q (q (q (w 0xcc77740398072 0xce1508ac30636 0x17ac34985ad0c41 0x2d445383fd0cba) (w 0xfe44d884d0d2a 0xfb4777812f0d71 0x11645aa836d043e 0x269c44b803f1152)) (q (w 0x1dc0418d371aaa 0x228c1508ac3001e 0x213444d889f0092 0xbac2c385d3002e) (w 0x277c23e879d0026 0x49a00bc0070faa 0x265c115803f87b6 0x10e40d1812b1d46))) (q (q (w 0xc6c6b48eef070a 0x65c2bd8c990372 0x11f43ce83750a66 0x7a43ea878313be) (w 0xa54093812a812b 0x163411581bb0b66 0x1f543c18ea307b6 0x326404bc1e9132e)) (q (w 0xe204dcd6901ea 0x68c12780970106 0x6e418d8eef00c2 0x11f43ce82a11586) (w 0xe60f487d513be 0xe443a89350085 0x7a404a809b0d02 0x1f543c189df05d6))))) (q (q (q (q (w 0xec299894a8087 0xa84561831f06ae 0x1e74021886d128e 0xed4092403b88fa) (w 0x1e0c3b08b1d04f6 0x265a021c0770faa 0x2b9c03583ed1362 0x229c29988a900d2)) (q (w 0xd5c03b8d370086 0x2ebc4508ac3001e 0x213444d889f1146 0x1adc3c880170076) (w 0x5e00980070faa 0x9fa01dc1e91449 0xda030c7d513be 0xdb447681811aaa))) (q (q (w 0x79c0f0830d00ee 0x1843e685610d9a 0xbac00387d7144a 0x2534496886d0026) (w 0xc3c3518112806f 0x9e44ca818301f2 0x1f5c366874d03ce 0x95204ac7d30f56)) (q (w 0xa0c04184930d8a 0x1f4c4ef86c9012a 0x30c437c85810faa 0xbac0038037186e) (w 0x24b443685d30026 0xff201bc0130116 0x5c00980370c02 0x24f4016403780c6)))) (q (q (q (w 0x1f3418f831b06da 0x277c0f4803b0376 0x1c2e9806d0faa 0x22e07c8254805b) (w 0x16941da8bf100f5 0xa7414d808b193e 0x2240418321005a 0x174c00982eb0056)) (q (w 0x1b243ea878303d2 0xb600380370fa6 0x2ffc10f82990075 0x1c01b802d1506) (w 0x1022016c0170b0e 0x355444b40378e0a 0x226403b8d370212 0x1864175803100a6))) (q (q (w 0x11f4397889b0ba6 0x22a46d488a7000e 0x34dc02a849280f7 0x1ec0298c3700ee) (w 0xbac45483211b52 0x226c42680170026 0x14e003802d113e 0x1dc69b8a710899)) (q (w 0xff414c827f0f76 0x2a0c3008bff043e 0x1f544ef805306ea 0x4c2c38007005a) (w 0x2944049402d802e 0x1422029c02d002e 0x8ca02ac3e707f6 0x1d2c022857f022e))))))))) (q (q (q (q (q (q (q (w 0x23c31886470e06 0x6ec0f4808b0112 0x1cbc01d89e7009e 0x1b243ea878308fa) (w 0xee00380530fa6 0xa6c64f8a2d0b41 0x2040448083053a 0x1e0c30c82eb0116)) (q (w 0x7a43e986c90faa 0x24c340803b0532 0x14c01680170026 0xa4c35c403b800e) (w 0xa044ca822b0446 0x1eac3ea89df00c2 0x1e0c01440458fa6 0x1ae2014c8a10faa))) (q (q (w 0xbac34080570536 0x13e44d884d0c32 0x229c2348da900a1 0x114149801f009e) (w 0x22a401489950306 0x277c3eb86cd05d6 0x21343e987ab0faa 0x22845d7889f1136)) (q (w 0x177c03589968053 0x112c22683ed076a 0xbac02280771a6e 0x226c3ea87910d6e) (w 0x1164508baf113e 0x18cc35c80230b49 0x26540c18293003e 0x1f543c187d70d9a)))) (q (q (q (w 0x1692027c7d30f56 0x13c13c8277059e 0x1a54022829b186e 0x227c5d788a10052) (w 0x1e0c01d884d1136 0x1c00b802d0faa 0x4e0b1801305d6 0x4c00bc121010d)) (q (w 0x124c12e80ae8053 0x2b405c88411656 0x244c01e89a90ec6 0x1dc03e87f71aaa) (w 0x18642e982eb0052 0x24b4436858714fa 0x1c09b88ed129a 0x18a014c0130242))) (q (q (w 0xa46f8801700e6 0x4c0038587087a 0x1fcc04e87fe802f 0x5c2014c07d0fbe) (w 0x2744118919092a 0xfb453c81bf0b16 0x3554226844b076a 0x6c190806d0052)) (q (w 0x1da42e9802b00ee 0x3dc3ea87830fae 0xa600389a101f2 0x23a442d809d14e9) (w 0x3e401e802911ee 0x5c01589a10036 0x4c0908007026e 0x133c44c40178ba6))))) (q (q (q (q (w 0x141401e8af50a3a 0x3554225889707da 0x1da45db818300ee 0x4dc3eb88930d9a) (w 0x161c00380171152 0xd200bc0130242 0xd74012831b06d2 0x24b44a689471586)) (q (w 0xda012c5d310da 0x3264249836d0542 0x19bc03681b9032e 0x3e43ea89df0ba6) (w 0x1b3401e81831342 0x1c0f481210fae 0x161c0c18083004a 0x1f5c36680130242))) (q (q (w 0x2d52012c007002e 0x269c44c88970b2a 0x1dc69b8031067e 0x22a4451800f0542) (w 0x1cbc012884d1136 0x5c3eb847d0ed2 0x4c0908587000e 0x113403b8060802f)) (q (w 0x12ac14c80d714e2 0x2ffc286842b0822 0x87c1a386b30d5e 0x2a0c3008243138e) (w 0x1afa012c587000e 0xa8418d8319061a 0x21b449689471bfe 0xa8418d808c8053)))) (q (q (q (w 0x32640cb8319063e 0x6c01481e90cde 0x1f544ef847d0e5e 0x944d0803d01f2) (w 0x4c0908007002e 0x271c1a3854e8053 0xae2448a830c02 0x2b0c05a8321114d)) (q (w 0x1a542e9847d0f3a 0x1c44f889b109a 0x4c00b80251146 0x16c409340178052) (w 0x1682012cea3132e 0x21d41a08a79007e 0xa60f487d50f06 0x216c751803f132d))) (q (q (w 0x274529402d91de 0x6c436892d129a 0x1f5c3668183000e 0x74048401b8242) (w 0x4844d082930036 0x1c00b87d30f56 0xc6401c401d8026 0x20c00d801d0052)) (q (w 0x4dc4d081830526 0x1f5c36680130242 0x1c00b87d30f56 0x149409c88408037) (w 0xfb44e087630a0a 0x112c22689a30012 0x23b43fb80471352 0xb3c4cb40098242)))))) (q (q (q (q (q (w 0x13402a806e803b 0xb2018c1e90d2a 0x7a4012402d83d2 0x24c418c8032804b) (w 0xc401481b9004a 0x20c00481e9005a 0x60c01e80f700ee 0x4844d08d33026e)) (q (w 0x1da435b86ef0e1a 0x1c3e987810fae 0x2600b80130036 0xfe417880431c7d) (w 0x6e3e987ab1586 0x10543a983c30019 0x1a64226844b06ea 0x228c013804b1346))) (q (q (w 0x227c0248baf0036 0x1dc09b88931142 0xa4c24987b10e2a 0x60c3e987ab1342) (w 0x1adc37780130242 0x244268017000e 0x9ec2cc400d8d2a 0x1e04451806915ce)) (q (w 0x2ebc3e8878f0fa6 0x22a403b88a1113e 0x224c03b800d02aa 0x2ebc44f81370306) (w 0x1f4c37787810012 0x4c00b81210d6e 0xa0a004ccef000e 0x19ec004400d8c1e)))) (q (q (q (w 0x191c26181b68027 0x2200bc0bd0266 0x19c4004401b8cfa 0xa840d18294804b) (w 0x238c482847d0f3a 0x6c35b870d0372 0xb743324027800e 0x1444f04029856a)) (q (w 0x1e413a8056805b 0x41c05e857f003e 0x32018c6b70e1a 0xa7461886fd03e2) (w 0x18cc37e8220801b 0x41c14e8c371862 0xa0c2eb863a8067 0x8c01082d909ce))) (q (q (w 0x36618800d0e22 0x8401ac2330505 0x30c401987010002 0x32000c29b017a) (w 0x1f4c3d587d70eaa 0x23c35b870d020e 0x3140618a66801b 0x26844ca8089013a)) (q (w 0x2832010c7d30f56 0x272019c0bf0182 0xcec1a740378112 0xa6438483571376) (w 0x2a0c0158bff043e 0xe8a01cc43d000e 0x26201dc64f0c9a 0x1c2c3808f0072))))) (q (q (q (q (w 0x23ac19d840e8073 0x1c6c65d8388807f 0xa6401f81d30576 0xac3008bff043e) (w 0x10f401c88f71506 0x161c01280270012 0xc2015c0070026 0x254c4a586e70536)) (q (w 0x41c09b8cbd127a 0xc635b870d011e 0xacc033800508c9 0x265a01cc1370242) (w 0x1e435c860f0772 0x7c193829b053a 0x248c4908a150dce 0x23c0838039123a))) (q (q (w 0x4dc05e86b70e1a 0x244a01cc031197a 0x1b9c01d801715b6 0x6410082c7067a) (w 0x19c2288455000a 0x32f43e987ab060e 0x1adc386808f020e 0x1032002c1370242)) (q (w 0x2864486837b0082 0xe400289231242 0x4dc09087d10f1e 0x2afc45240058062) (w 0x154408f87fd0a7e 0x1fdc7248840802f 0x24b448981111b36 0x1adc386808f020e)))) (q (q (q (w 0x1c6427e89e08033 0x41c48188f90afe 0x1adc3868007011e 0x240c5b588f88073) (w 0x193c3638799186a 0x1b9c14d829d0072 0x23c08387d10f1e 0x1c09b86b70e1a)) (q (w 0x5c00c867d11fa 0xc409b8121000a 0xa002c0070c32 0x1e413a89970772) (w 0x15fc14d829d003e 0x25344a089550dce 0x41c05e8031000a 0xc1c0478cbd026e))) (q (q (w 0x1eac35b870d0c32 0x183a001c0070fa6 0xb1c011863b0c9e 0x87c13a8355132e) (w 0x7c14d829d00f2 0x60c3738121017a 0x1f5c36686b7132a 0x162bf87d30f56)) (q (w 0x5e13b82790039 0x194341806b1aa5 0xad416382dd0c76 0x5c3e683570cc6) (w 0x23dc477857f000a 0x23b4474885b11ea 0x1f4c3c087ab0006 0x1864004802b0d6e))))))) (q (q (q (q (q (q (w 0x940098007004e 0x1b9c19380008007 0x1c34083892d1296 0x123c5bc84a68003) (w 0xb645338475073e 0x30dc618874d0e22 0x41c373829b053a 0x23f200cc3270e1a)) (q (w 0x1eac18380190cfa 0x2f435b808f0fa6 0xd200eccbd026e 0xa6c61886b90e02) (w 0x8e38681070dce 0xcf42cf83b908a5 0x13dc011858d0b16 0x475e8327003a))) (q (q (w 0x32f409b8107017a 0x1b3430c8307011e 0x1e0435b870d0fae 0x174c00387d30f56) (w 0x8c09980188003 0x1eac3eb86cd0306 0xcc35b83270fa6 0xcc01b80198042)) (q (w 0x216c47a883f0042 0x174c00088ed11d2 0x1a540038619060e 0x1c541fc863a8003) (w 0x7ac35c86330ca6 0x1b9c00f829b00ae 0x24f44a9894b00ea 0x23c08387d30f56)))) (q (q (q (w 0x4dc05e86b70e1a 0x34373401d997a 0x23c083892d128a 0x4dc05e86b70e1a) (w 0x15fc016400d997a 0x1adc38681070032 0x7ac22940198c96 0x24c419e8d53003e)) (q (w 0x3400c858d0b16 0x2f400e864b064e 0x23c65e8137020e 0x1eac3c086b70e1a) (w 0xcc01b400d8fa6 0x23d441f80190042 0x3447688e910b6 0x4c00186950002))) (q (q (w 0x241838007004a 0x24d2000c0270c32 0xe2c6858f06b2 0x1c02e845b0519) (w 0x84019809c801b 0x224484890b1af6 0x70c1ff8380803b 0x2b0c1ab834d043e)) (q (w 0x1c342e0845b000e 0x7e2c38be70d6e 0x7c010c67d005d 0x2854021800e803f) (w 0x248449289231252 0xe23e879d0006 0x12011c4470051 0x251c4a78959002e))))) (q (q (q (q (w 0x8c1ab838b1586 0x1c340dc87390d2a 0x7400740058d6e 0x6e457c8003000a) (w 0x1adc386867d11fa 0x19f44828007003e 0x2400080250026 0xe00480010042)) (q (w 0x92c13980ab1591 0x1804484806711f6 0x1633e802f000e 0x3bc200bc0b71211) (w 0x6200fc009004a 0x217c4858901003a 0x19f447e8005003e 0xc30c8307000e))) (q (q (w 0x2400080250026 0x26840e0805a800b 0x3422d81210286 0xbc00b400d80ba) (w 0xfd462f8350802f 0x2ccc2a185550522 0x18941d4857104d6 0x32c44ff8cb30c5a)) (q (w 0xbc00680171d6a 0xc00980050036 0x940008009000e 0x75c0c6400182c6) (w 0xe146843b05d2 0x178401e80010c39 0x1600580018002 0x2003c39b0001)))) (q (q (q (w 0x440004009872e 0x3600a80008017 0x2008c3990001 0x232c000401390aa) (w 0x140068058802b 0x3442e40178016 0x3a00cc0050016 0x3e009801502c6)) (q (w 0x3a009c0e10001 0x2c000877508ae 0x3fa007c00d000a 0x278c41988e10a3a) (w 0xc2446981a10ba2 0x28ca003c0070002 0x265407887f509ae 0x41838163118a))) (q (q (w 0x4bc038861c802b 0x1f5c3aa8163118a 0x234c1f887d10f1e 0x5404280010612) (w 0x1f444f78007118e 0x19f446240078002 0x3c00c80071122 0x5a446787751182)) (q (w 0x14005800d0002 0x3e11e8d2c800f 0x4c30e867d0005 0x58c46281370242) (w 0x4006800b1182 0x19f402f861c8007 0x23140b187d70d9a 0x2e0008017001a)))))) (q (w 0x230403b807f001d 0x5c0028001000e 0x4422280030016 0x12) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h28 h31 h32 h40 h43 h55 h59 h61 h64 h79 h95 h96 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3917,(R u1 Z8 1),(R u1 Z8 1)⟩,Z965,Z1886,Z2781⟩,⟨⟨Z310,Z4015,Z310,Z310⟩,(R (R Z1154 u31 31) u55 55),Z2109,Z3071⟩,⟨⟨Z542,(R Z4118 u43 43),Z542,Z542⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3517⟩,⟨(R (R u15 Z747 15) u31 31),(R Z1548 u96 96),Z2511,Z3787⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3937,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,(R u40 (R u34 Z1916 34) 40),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z347 u79 79),Z4045,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u32 Z1191 32),(R u98 Z2151 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,(R u28 Z1403 28),Z2331,Z3589⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),(R (R Z2616 u55 55) u59 59),Z3829⟩⟩,⟨⟨⟨Z184,Z3955,Z184,Z184⟩,Z1065,(R Z1984 u55 55),(R u123 Z2941 123)⟩,⟨⟨(R u1 Z421 1),Z4080,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1232 u96 96),Z2236,Z3323⟩,⟨⟨Z654,Z4151,Z654,Z654⟩,(R (R Z1473 u31 31) u61 61),Z2359,Z3635⟩,⟨(R u82 (R u65 Z859 65) 82),Z1778,Z2678,Z3873⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3996 u43 43),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1107 82),(R u40 Z2026 40),Z3012⟩,⟨⟨Z486,Z4102,Z486,Z486⟩,Z1268,Z2262,Z3451⟩,⟨⟨Z705,Z4167,Z705,Z705⟩,Z1506,(R u63 Z2396 63),Z3726⟩,⟨Z922,(R u98 Z1827 98),Z2736,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 (R u18 Z972 18) 28),Z1893,Z2788⟩,⟨⟨(R u15 Z317 15),Z4030,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1161,Z2116,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z560 u79 79),(R Z4122 u43 43),(R Z560 u79 79),(R Z560 u79 79)⟩,(R u28 Z1343 28),Z2307,Z3536⟩,⟨Z777,(R u32 (R u28 Z1623 28) 32),Z2539,Z3799⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u34 Z1924 34),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z382,Z4049,Z382,Z382⟩,(R u32 Z1200 32),(R u98 Z2158 98),Z3222⟩,⟨⟨(R u15 Z622 15),Z4139,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u32 (R u28 Z1412 28) 32),Z2337,Z3596⟩,⟨Z814,(R u98 Z1735 98),Z2630,Z3835⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3959,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1074,(R (R Z2007 u104 104) u119 119),Z2965⟩,⟨⟨(R u65 Z434 65),Z4086,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1236,Z2242,Z3333⟩,⟨⟨(R Z666 u79 79),Z4155,(R Z666 u79 79),(R Z666 u79 79)⟩,Z1490,Z2364,Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),Z1789,Z2691,Z3877⟩⟩,⟨⟨⟨Z244,Z4000,Z244,Z244⟩,(R u82 Z1114 82),(R u40 Z2033 40),Z3017⟩,⟨⟨Z497,Z4106,Z497,Z497⟩,Z1285,Z2268,Z3462⟩,⟨Z716,(R u32 Z1513 32),(R u40 Z2446 40),Z3739⟩,⟨Z935,(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3929 u43 43),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u28 (R u18 Z985 18) 28),Z1900,Z2800⟩,⟨⟨Z323,Z4037,Z323,Z323⟩,(R Z1178 u119 119),(R u34 Z2125 34),Z3111⟩,⟨⟨Z598,Z4126,Z598,Z598⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3553⟩,⟨(R u15 Z781 15),(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2561 18) 34),Z3806⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3947,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1046,(R u98 Z1948 98),Z2912⟩,⟨⟨(R Z402 u104 104),Z4055,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1212,(R u123 Z2199 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u15 Z632 15),Z4143,(R u15 Z632 15),(R u15 Z632 15)⟩,Z1452,Z2343,Z3615⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1742 98),Z2653,Z3848⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3985,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1082 18),(R u40 Z2013 40),Z2971⟩,⟨⟨(R u65 Z443 65),Z4093,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1247,Z2253,Z3341⟩,⟨⟨Z671,Z4159,Z671,Z671⟩,(R (R Z1497 u95 95) u125 125),Z2369,Z3670⟩,⟨(R u82 Z906 82),Z1795,Z2697,Z3882⟩⟩,⟨⟨⟨Z288,Z4007,Z288,Z288⟩,(R u82 Z1121 82),Z2074,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z512,Z4110,Z512,Z512⟩,(R u28 (R u18 Z1299 18) 28),Z2272,Z3488⟩,⟨Z720,Z1525,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3759⟩,⟨Z941,Z1866,Z2757,Z3909⟩⟩⟩,⟨⟨⟨⟨Z88,Z3933,Z88,Z88⟩,(R u82 Z1008 82),Z1905,Z2859⟩,⟨⟨Z333,Z4041,Z333,Z333⟩,Z1182,(R u34 Z2135 34),Z3195⟩,⟨⟨(R Z614 u92 92),Z4131,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u32 (R u28 Z1395 28) 32),(R Z2327 u125 125),Z3575⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2587 82) 98),Z3817⟩⟩,⟨⟨⟨Z139,Z3951,Z139,Z139⟩,Z1057,Z1958,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,Z1224,(R u123 Z2212 123),Z3317⟩,⟨⟨Z650,Z4147,Z650,Z650⟩,(R Z1468 u31 31),Z2354,Z3619⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,Z2664,Z3860⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3992,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),(R u40 Z2019 40),Z2998⟩,⟨⟨(R u65 Z450 65),Z4097,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1256,Z2257,Z3422⟩,⟨⟨Z701,Z4163,Z701,Z701⟩,(R u32 Z1501 32),Z2375,Z3696⟩,⟨(R u82 Z912 82),(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4011,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1135,Z2094,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u15 Z524 15),(R Z4114 u43 43),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u82 Z1319 82),Z2276,Z3495⟩,⟨(R u15 Z726 15),Z1535,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3765⟩,⟨Z960,Z1875,Z2768,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3918,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z966,Z1887,Z2782⟩,⟨⟨(R u15 Z314 15),Z4016,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1155 u31 31) u55 55),Z2112,(R u28 Z3086 28)⟩,⟨⟨Z546,(R Z4119 u43 43),Z546,Z546⟩,(R u82 Z1334 82),(R Z2299 u61 61),Z3521⟩,⟨(R (R u15 Z748 15) u31 31),(R Z1552 u96 96),Z2525,Z3789⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3938,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u40 (R u34 Z1917 34) 40),Z2898⟩,⟨⟨(R Z348 u79 79),Z4046,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1192,(R u98 Z2152 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u15 Z619 15),Z4136,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u28 Z1404 28),Z2332,Z3591⟩,⟨(R u32 Z791 32),(R u98 Z1730 98),(R (R Z2619 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨Z185,Z3956,Z185,Z185⟩,Z1069,Z1997,(R u123 Z2942 123)⟩,⟨⟨(R u1 Z423 1),(R Z4081 u43 43),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1233 u96 96),Z2239,Z3325⟩,⟨⟨Z663,Z4152,Z663,Z663⟩,Z1478,Z2361,Z3637⟩,⟨(R u82 (R u65 Z862 65) 82),Z1779,Z2679,Z3874⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3997,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1108 82),(R u40 Z2028 40),Z3013⟩,⟨⟨Z488,(R Z4103 u43 43),Z488,Z488⟩,Z1273,Z2265,Z3452⟩,⟨Z706,Z1509,(R u63 (R u15 Z2398 15) 63),Z3730⟩,⟨Z924,(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3924,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z974 18),Z1894,Z2793⟩,⟨⟨(R u15 Z318 15),Z4032,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1167,Z2117,(R u123 Z3099 123)⟩,⟨⟨(R Z564 u79 79),(R Z4123 u43 43),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u28 Z1344 28),Z2309,Z3540⟩,⟨(R u15 Z778 15),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u34 (R u18 Z2551 18) 34),Z3800⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3943,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u98 Z1936 98),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨Z387,Z4052,Z387,Z387⟩,(R u32 Z1202 32),(R u98 Z2160 98),Z3223⟩,⟨⟨Z628,Z4140,Z628,Z628⟩,(R u32 (R u28 Z1413 28) 32),Z2339,Z3602⟩,⟨Z816,(R u98 Z1736 98),(R Z2643 u119 119),Z3837⟩⟩,⟨⟨⟨Z194,Z3960,Z194,Z194⟩,Z1076,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2966⟩,⟨⟨(R u65 Z437 65),Z4089,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1239,(R Z2247 u43 43),Z3335⟩,⟨⟨(R Z667 u79 79),Z4156,(R Z667 u79 79),(R Z667 u79 79)⟩,(R Z1494 u95 95),Z2365,Z3651⟩,⟨(R u82 Z901 82),Z1790,Z2692,Z3879⟩⟩,⟨⟨⟨Z275,Z4003,Z275,Z275⟩,(R u82 Z1115 82),(R u40 Z2034 40),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z498,Z4107,Z498,Z498⟩,Z1288,Z2269,Z3464⟩,⟨Z717,(R u32 Z1514 32),(R u40 Z2450 40),Z3746⟩,⟨Z936,(R Z1850 u104 104),Z2753,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3930,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),Z1901,Z2802⟩,⟨⟨Z329,Z4038,Z329,Z329⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z606,Z4127,Z606,Z606⟩,(R u123 Z1382 123),(R Z2324 u111 111),Z3559⟩,⟨(R u15 Z782 15),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2577 82) 98),Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3948,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1048,(R u98 Z1949 98),Z2921⟩,⟨⟨(R Z403 u104 104),Z4056,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1214,(R u123 Z2204 123),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u15 Z633 15),Z4144,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1453,Z2344,Z3616⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 (R Z1745 u66 66) 98),Z2654,Z3849⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3986,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),(R u40 Z2015 40),Z2972⟩,⟨⟨(R u65 Z446 65),Z4094,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1248,Z2254,Z3384⟩,⟨⟨Z692,Z4160,Z692,Z692⟩,(R Z1498 u125 125),Z2370,Z3684⟩,⟨(R u82 Z907 82),Z1796,Z2700,Z3883⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4008,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1129,Z2083,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u15 Z513 15),Z4111,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u28 (R u18 Z1302 18) 28),Z2273,Z3489⟩,⟨Z721,Z1532,(R (R Z2483 u104 104) u111 111),Z3762⟩,⟨Z948,Z1867,Z2761,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3934,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),(R u40 (R u34 Z1906 34) 40),(R u40 Z2871 40)⟩,⟨⟨Z336,Z4042,Z336,Z336⟩,(R u32 Z1184 32),(R u34 Z2137 34),Z3197⟩,⟨⟨(R Z615 u92 92),Z4132,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u32 (R u28 Z1399 28) 32),(R (R Z2328 u111 111) u125 125),Z3578⟩,⟨(R u15 Z786 15),(R u98 (R u65 Z1694 65) 98),Z2594,Z3823⟩⟩,⟨⟨⟨Z172,Z3952,Z172,Z172⟩,Z1058,(R u40 Z1959 40),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z408 1),Z4061,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,(R Z2218 u111 111),Z3318⟩,⟨⟨Z651,Z4148,Z651,Z651⟩,(R (R Z1469 u31 31) u61 61),Z2356,Z3620⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1768 u43 43),Z2670,Z3861⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3993,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1094 18),(R u40 Z2020 40),Z3003⟩,⟨⟨(R u65 Z452 65),Z4098,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1259,Z2258,Z3424⟩,⟨⟨Z702,Z4164,Z702,Z702⟩,(R u32 Z1502 32),Z2380,Z3697⟩,⟨(R u82 Z914 82),(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4012,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1141,Z2097,(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u15 Z529 15),(R Z4115 u43 43),(R u15 Z529 15),(R u15 Z529 15)⟩,(R u82 Z1322 82),Z2277,Z3496⟩,⟨(R u15 Z735 15),Z1536,(R (R Z2487 u104 104) u128 128),Z3773⟩,⟨Z961,Z1880,Z2776,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3920,(R u65 Z24 65),(R u65 Z24 65)⟩,Z967,Z1888,Z2783⟩,⟨⟨(R u15 Z315 15),Z4017,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1156,Z2114,(R u28 Z3087 28)⟩,⟨⟨Z547,(R Z4120 u43 43),Z547,Z547⟩,(R Z1337 u92 92),(R Z2300 u61 61),Z3524⟩,⟨(R (R u15 Z749 15) u31 31),(R u32 (R u28 Z1617 28) 32),Z2537,Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3939,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,(R u40 (R u34 Z1918 34) 40),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z353,Z4047,Z353,Z353⟩,(R u32 Z1196 32),(R u98 Z2154 98),Z3220⟩,⟨⟨(R u15 Z620 15),Z4137,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u32 (R u28 Z1406 28) 32),Z2333,Z3594⟩,⟨(R u32 Z793 32),(R u98 Z1731 98),(R (R Z2620 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨Z186,Z3957,Z186,Z186⟩,Z1070,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2948⟩,⟨⟨(R u1 Z424 1),(R Z4082 u43 43),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1234 u96 96),Z2240,Z3327⟩,⟨⟨Z664,Z4153,Z664,Z664⟩,Z1479,Z2362,Z3639⟩,⟨(R u82 (R u65 Z864 65) 82),Z1780,Z2680,Z3875⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3998,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),(R u40 Z2029 40),Z3015⟩,⟨⟨Z489,Z4104,Z489,Z489⟩,Z1274,Z2266,Z3456⟩,⟨Z713,Z1510,(R u63 (R u15 Z2402 15) 63),Z3733⟩,⟨Z926,(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3927,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u28 (R u18 Z981 18) 28),Z1898,Z2794⟩,⟨⟨Z319,Z4034,Z319,Z319⟩,(R Z1176 u95 95),(R u34 Z2119 34),(R u123 Z3100 123)⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,(R u28 Z1349 28),Z2311,Z3543⟩,⟨(R u15 Z779 15),Z1659,(R u34 (R u18 Z2557 18) 34),Z3801⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1043,(R u98 Z1937 98),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨Z400,Z4053,Z400,Z400⟩,Z1205,(R u98 Z2161 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u15 Z630 15),Z4141,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u28 Z1418 28),Z2341,Z3613⟩,⟨Z818,(R u98 Z1739 98),Z2647,Z3839⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3983,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),(R (R (R Z2009 u104 104) u111 111) u119 119),Z2968⟩,⟨⟨(R u65 Z440 65),Z4090,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1242,Z2250,Z3337⟩,⟨⟨(R Z668 u79 79),Z4157,(R Z668 u79 79),(R Z668 u79 79)⟩,(R (R Z1495 u95 95) u125 125),Z2367,Z3663⟩,⟨(R u82 Z902 82),Z1791,Z2694,Z3880⟩⟩,⟨⟨⟨Z277,Z4005,Z277,Z277⟩,(R u82 Z1119 82),Z2064,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R Z509 u66 66),Z4108,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u28 (R u18 Z1290 18) 28),Z2270,Z3465⟩,⟨Z718,(R u32 Z1515 32),(R Z2458 u64 64),Z3756⟩,⟨Z937,Z1852,Z2755,(R Z3907 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3931,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z999 82),Z1903,Z2804⟩,⟨⟨Z330,(R Z4039 u43 43),Z330,Z330⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2132 34),Z3177⟩,⟨⟨(R Z612 u92 92),Z4128,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u123 Z1387 123),(R (R Z2325 u111 111) u125 125),Z3560⟩,⟨(R u32 (R u15 Z783 15) 32),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2583 82) 98),Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3949,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1051,(R u98 Z1950 98),Z2922⟩,⟨⟨(R Z404 u104 104),Z4057,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1215,(R u123 Z2210 123),(R Z3228 u125 125)⟩,⟨⟨(R u15 Z634 15),Z4145,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1455,Z2345,Z3617⟩,⟨(R (R Z827 u79 79) u96 96),Z1746,Z2655,Z3854⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3990,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1087 18),(R u40 Z2016 40),Z2991⟩,⟨⟨(R u65 Z447 65),Z4095,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1251,Z2255,Z3385⟩,⟨⟨Z694,Z4161,Z694,Z694⟩,(R (R Z1499 u95 95) u125 125),Z2371,Z3686⟩,⟨(R u82 Z909 82),Z1799,Z2706,Z3884⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4009,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1130,(R Z2086 u43 43),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u15 Z517 15),Z4112,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u28 (R u18 Z1303 18) 28),Z2274,Z3491⟩,⟨Z722,Z1533,(R (R Z2484 u111 111) u128 128),Z3763⟩,⟨Z949,Z1868,Z2762,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3935,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1021 u92 92),(R u34 Z1910 34),Z2872⟩,⟨⟨Z342,Z4043,Z342,Z342⟩,(R u32 Z1187 32),(R u98 Z2145 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z616 u92 92),Z4133,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u32 (R u28 Z1400 28) 32),Z2329,Z3579⟩,⟨(R u32 (R u15 Z787 15) 32),(R u98 (R u65 Z1695 65) 98),Z2610,Z3826⟩⟩,⟨⟨⟨Z175,Z3953,Z175,Z175⟩,Z1063,(R u40 Z1962 40),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),Z4063,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1229 u96 96),Z2223,Z3319⟩,⟨⟨Z652,Z4149,Z652,Z652⟩,(R (R Z1470 u31 31) u61 61),Z2357,Z3632⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1770 u43 43),Z2671,Z3866⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3994,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1095 18),(R u40 Z2021 40),Z3004⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,Z1262,Z2259,Z3428⟩,⟨⟨Z703,Z4165,Z703,Z703⟩,(R u32 Z1503 32),(R u63 Z2385 63),Z3703⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u34 Z1810 34) 40),(R (R Z2724 u55 55) u61 61),Z3896⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4013,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1151 u31 31) u55 55),Z2102,(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R Z536 u43 43),(R Z4116 u43 43),(R Z536 u43 43),(R Z536 u43 43)⟩,(R u82 Z1323 82),Z2283,Z3498⟩,⟨(R u15 Z739 15),Z1545,Z2488,Z3774⟩,⟨Z962,Z1881,Z2778,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3921,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,Z1892,Z2787⟩,⟨⟨Z316,(R Z4023 u43 43),Z316,Z316⟩,Z1158,Z2115,(R u28 Z3091 28)⟩,⟨⟨Z548,(R Z4121 u43 43),Z548,Z548⟩,Z1341,(R Z2302 u61 61),Z3525⟩,⟨(R (R u15 Z750 15) u31 31),(R u32 (R u28 Z1618 28) 32),Z2538,Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3941,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1037,(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z380,Z4048,Z380,Z380⟩,(R u32 Z1197 32),(R u98 Z2157 98),Z3221⟩,⟨⟨(R u15 Z621 15),Z4138,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u32 (R u28 Z1407 28) 32),Z2335,Z3595⟩,⟨(R u32 Z797 32),(R u98 Z1732 98),(R u123 Z2628 123),Z3833⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3958,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1072,(R (R Z2006 u104 104) u111 111),(R Z2963 u125 125)⟩,⟨⟨(R u1 Z426 1),Z4084,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,Z2241,Z3328⟩,⟨⟨(R Z665 u79 79),Z4154,(R Z665 u79 79),(R Z665 u79 79)⟩,Z1481,Z2363,Z3641⟩,⟨(R u82 (R u65 Z866 65) 82),Z1781,Z2690,Z3876⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3999,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),(R u40 Z2031 40),Z3016⟩,⟨⟨Z491,Z4105,Z491,Z491⟩,Z1280,Z2267,Z3460⟩,⟨Z715,(R u32 Z1512 32),Z2435,Z3735⟩,⟨Z934,(R u98 Z1839 98),(R (R Z2750 u119 119) u125 125),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3928,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z983 18),Z1899,Z2795⟩,⟨⟨(R u15 Z320 15),Z4036,(R u15 Z320 15),(R u15 Z320 15)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),(R u123 Z3105 123)⟩,⟨⟨Z593,Z4125,Z593,Z593⟩,Z1355,Z2320,Z3546⟩,⟨(R u32 (R u15 Z780 15) 32),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2560 18) 34),Z3803⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1044,(R u98 Z1938 98),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R Z401 u104 104),(R Z4054 u43 43),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1211,Z2198,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u15 Z631 15),Z4142,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1447,Z2342,Z3614⟩,⟨Z821,(R u98 Z1740 98),Z2652,Z3847⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3984,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R (R Z2010 u111 111) u119 119),Z2969⟩,⟨⟨(R u65 Z441 65),Z4092,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1245,Z2252,Z3339⟩,⟨⟨(R Z670 u79 79),Z4158,(R Z670 u79 79),(R Z670 u79 79)⟩,(R (R Z1496 u95 95) u125 125),Z2368,Z3665⟩,⟨(R u82 Z903 82),Z1793,Z2695,Z3881⟩⟩,⟨⟨⟨Z287,Z4006,Z287,Z287⟩,(R u82 Z1120 82),Z2070,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R Z510 u66 66),Z4109,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1293 18),Z2271,Z3467⟩,⟨Z719,(R u32 Z1516 32),Z2474,Z3758⟩,⟨Z938,Z1854,Z2756,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3932,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1000 82),Z1904,Z2805⟩,⟨⟨Z332,Z4040,Z332,Z332⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2134 34),Z3194⟩,⟨⟨Z613,Z4129,Z613,Z613⟩,(R (R Z1388 u92 92) u95 95),(R (R Z2326 u111 111) u125 125),Z3561⟩,⟨(R u15 Z784 15),(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2586 82) 98),Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3950 u43 43),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,(R Z1955 u104 104),Z2932⟩,⟨⟨(R Z405 u104 104),Z4059,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1218,Z2211,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z643,Z4146,Z643,Z643⟩,Z1464,Z2349,Z3618⟩,⟨Z830,Z1752,Z2656,Z3858⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3991,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1088 18),(R u40 Z2018 40),Z2992⟩,⟨⟨(R u65 Z449 65),Z4096,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1254,Z2256,Z3412⟩,⟨⟨Z695,Z4162,Z695,Z695⟩,Z1500,Z2374,Z3692⟩,⟨(R u82 Z910 82),(R u40 (R u34 Z1800 34) 40),Z2719,Z3885⟩⟩,⟨⟨⟨Z300,Z4010,Z300,Z300⟩,Z1132,Z2091,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u15 Z518 15),Z4113,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u18 Z1306 18),Z2275,Z3493⟩,⟨Z723,Z1534,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3764⟩,⟨Z950,Z1874,Z2767,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3936,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u34 Z1911 34),(R u40 Z2875 40)⟩,⟨⟨Z345,Z4044,Z345,Z345⟩,(R u32 Z1190 32),(R u98 Z2148 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R Z617 u92 92),Z4134,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u32 (R u28 Z1401 28) 32),Z2330,Z3582⟩,⟨(R u32 Z789 32),(R u34 Z1723 34),(R (R Z2615 u55 55) u59 59),Z3827⟩⟩,⟨⟨⟨Z176,Z3954,Z176,Z176⟩,Z1064,(R u40 Z1965 40),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4064,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1230 u96 96),Z2235,Z3321⟩,⟨⟨Z653,Z4150,Z653,Z653⟩,(R (R Z1471 u31 31) u61 61),Z2358,Z3633⟩,⟨(R u18 (R u1 Z840 1) 18),Z1777,Z2673,Z3868⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3995 u43 43),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),(R u40 Z2025 40),Z3010⟩,⟨⟨(R Z483 u2 2),Z4100,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1267,Z2261,Z3445⟩,⟨⟨Z704,Z4166,Z704,Z704⟩,(R u32 Z1504 32),(R u63 (R u15 Z2392 15) 63),Z3704⟩,⟨Z917,(R u40 (R u34 Z1811 34) 40),(R (R Z2726 u55 55) u61 61),Z3898⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4014,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1153 u31 31) u55 55),Z2103,(R u123 Z3068 123)⟩,⟨⟨Z541,(R Z4117 u43 43),Z541,Z541⟩,(R u82 Z1331 82),Z2294,Z3500⟩,⟨(R (R u15 Z745 15) u31 31),Z1546,Z2499,Z3784⟩,⟨Z964,Z1882,Z2779,Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
