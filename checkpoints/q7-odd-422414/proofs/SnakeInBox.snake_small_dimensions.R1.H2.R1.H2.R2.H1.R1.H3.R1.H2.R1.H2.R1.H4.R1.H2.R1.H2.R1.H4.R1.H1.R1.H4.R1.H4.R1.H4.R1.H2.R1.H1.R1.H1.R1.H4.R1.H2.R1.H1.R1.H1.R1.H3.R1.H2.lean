import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2576197 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126458199326806) (lf 90119) (lf 90119)) (lf 1548459) (lf 48934106587159) (lf 3293443)) (node (lf 3154255887) (lf 7852236853) (lf 122059885199514) (lf 3195205)) (node (lf 84626873552489231146975240) (lf 68723839311925) (lf 108807456308923179341512744) (lf 3277179)) (node (lf 53328528777233) (lf 15638143177) (lf 134706483716307) (lf 16912449571))) (node (node (node (lf 4764852231) (lf 131956831289446) (lf 4764852231) (lf 4764852231)) (lf 1360112928808026126) (lf 48934106603545) (lf 3391773)) (node (lf 792721505079378056) (lf 100617260679318) (lf 16980353181) (lf 3342675)) (node (lf 3959644171) (lf 1441187618913452080) (lf 15906463915) (lf 117657408552976)) (node (lf 864779649611399312) (lf 14832738445) (lf 139104933028083) (lf 12214362166))) (node (node (lf 110511187370119) (lf 62126769446929) (lf 136904298930391) (lf 3244331)) (node (lf 10403111059) (lf 94300641405253634983526424) (lf 123709958095064) (lf 3228003)) (node (lf 88521223397525) (lf 1630403) (lf 1974509) (lf 123155503644696)) (node (lf 56628003266567) (lf 7584096273) (lf 136905641238713) (lf 126456320278586))) (node (node (lf 13624270987) (lf 92487031319405306755432466) (lf 9150593986187843141784) (lf 3473719)) (node (lf 5838659603) (lf 11584825526706189451290) (lf 1612345848116297798) (lf 3441009)) (node (lf 157232310435854) (lf 127008023060679) (lf 7584194609) (lf 126454307012636)) (node (lf 7046832169) (lf 6241820755) (lf 14020088509751603462204) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 1450125) (lf 1540278906820018198) (lf 3482023)) (node (lf 122887) (lf 30239992635415) (lf 68725987057741) (lf 3342661)) (node (lf 101715094446217) (lf 106115557187741) (lf 132506789404873) (lf 3391869)) (node (lf 53330676293657) (lf 1663051) (lf 134156727894226) (lf 11677491246))) (node (node (node (lf 11208302727) (lf 133057014022256) (lf 11208302727) (lf 11208302727)) (lf 8781442908838841073806) (lf 66526426882121) (lf 3473695)) (node (lf 3422724115) (lf 66524279136309) (lf 139103322218653) (lf 3490135)) (node (lf 102814874558603) (lf 106115557171361) (lf 15235375275) (lf 131951059927056)) (node (lf 319523) (lf 581647) (lf 138555110105330) (lf 12214640694))) (node (node (lf 109961364447366) (lf 16174686383) (lf 136903762043033) (lf 3440943)) (node (lf 14161240211) (lf 136902151184537) (lf 123709958062240) (lf 3359079)) (node (lf 6936696433977169445004) (lf 11953940565911115726914) (lf 139104396091597) (lf 136349643374616)) (node (lf 100617059360903) (lf 12470512451469814947906) (lf 136904768684216) (lf 138550948364346))) (node (node (lf 7453250302387237781643) (lf 133603213598867) (lf 14967087259) (lf 3391803)) (node (lf 100615582834835) (lf 102816351084699) (lf 131407277777123) (lf 3277173)) (node (lf 2214830097) (lf 963880284776317062) (lf 1085498367919587504) (lf 138548935098396)) (node (lf 1342104577679573002) (lf 7852433429) (lf 139104127525053) (lf 15435874371)))) (node (node (node (node (lf 1597587) (lf 133055940280416) (lf 1597587) (lf 1597587)) (lf 1941645) (lf 8191327264458147414166) (lf 3293449)) (node (lf 79174434898054) (lf 1396146124410372118) (lf 15101305045) (lf 3359055)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 131957033582792) (lf 85771570872336)) (node (lf 123705863938201) (lf 630859) (lf 133605831098546) (lf 11677769774))) (node (node (node (lf 13355835527) (lf 138554706460786) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 66526963769417) (lf 3195173)) (node (lf 5570224147) (lf 31339772715033) (lf 1843423) (lf 3293533)) (node (lf 12550627467) (lf 106115490054304) (lf 129757540335786) (lf 85772107743256)) (node (lf 434217) (lf 794697) (lf 2039929) (lf 136351656640566))) (node (node (lf 2885804043) (lf 12953460881) (lf 136904298930377) (lf 3211569)) (node (lf 117108525703317) (lf 136352328261784) (lf 16309346531) (lf 3539303)) (node (lf 8117414155484147122316) (lf 1679561) (lf 1974511) (lf 100066027552796)) (node (lf 100067236438150) (lf 16309199059) (lf 207816020082746) (lf 123158187999296))) (node (node (lf 112710479126669) (lf 133053390676114) (lf 14967005387) (lf 3375425)) (node (lf 118209782161559) (lf 846779546229620890) (lf 127008828350631) (lf 3375481)) (node (lf 4362346521) (lf 598087) (lf 1990771) (lf 12885426211)) (node (lf 12550758539) (lf 14295916693) (lf 139104060407996) (lf 16241279043)))) (node (node (node (node (lf 2617319431) (lf 16107044965) (lf 2617319431) (lf 2617319431)) (lf 11142049619144025096206) (lf 999917328870719638) (lf 3522841)) (node (lf 6493974569610265067656) (lf 100617327796375) (lf 16980353237) (lf 3539279)) (node (lf 1946378259) (lf 16980091037) (lf 16040960203) (lf 102264245534736)) (node (lf 106113677861009) (lf 14832738507) (lf 68727597867093) (lf 136351119769646))) (node (node (lf 7305658333200028598407) (lf 62126769446959) (lf 123709622509781) (lf 3326245)) (node (lf 82814444134824463330082835) (lf 66524816023605) (lf 6510288929) (lf 3490145)) (node (lf 51131384569883) (lf 581699) (lf 1639371844329701452) (lf 105563317338136)) (node (lf 56628003282983) (lf 925713) (lf 1693419988130267192) (lf 13087752250))) (node (node (lf 9597722763) (lf 1466419) (lf 9150593986187843240136) (lf 3326259)) (node (lf 3691192343) (lf 4094124059) (lf 893029) (lf 3244397)) (node (lf 1288047087359016974) (lf 1630279) (lf 1958063) (lf 13087506460)) (node (lf 3825541159) (lf 16309182611) (lf 8389501021) (lf 133053792796736))) (node (node (lf 1140973579) (lf 4094107701) (lf 122060556353738) (lf 3506497)) (node (lf 963853893275631750) (lf 35738222026781) (lf 1071983720075411622) (lf 3506553)) (node (lf 6510092321) (lf 7047159881) (lf 64329148424243) (lf 15435874339)) (node (lf 12550791339) (lf 16443482325) (lf 3162371) (lf 16912449603))))) (node (node (node (node (node (lf 155659) (lf 131955757547606) (lf 155659) (lf 155659)) (lf 1400973) (lf 1540279456911474758) (lf 3326211)) (node (lf 3154239499) (lf 7852171285) (lf 1810525) (lf 3227973)) (node (lf 84628054252200188107210772) (lf 68723839311901) (lf 108807751456828358694338600) (lf 3309947)) (node (lf 53330676293661) (lf 14564270217) (lf 134706483716275) (lf 100067235512366))) (node (node (node (lf 2617434119) (lf 133056342933606) (lf 2617434119) (lf 2617434119)) (lf 96218744414351) (lf 53332287348809) (lf 3359007)) (node (lf 792721505079361672) (lf 1515577) (lf 139103322218709) (lf 3359063)) (node (lf 10404224881745549475850) (lf 1441187618913452064) (lf 16040878283) (lf 123154966773776)) (node (lf 1008894837687255184) (lf 15906480269) (lf 136905641320661) (lf 13087719478))) (node (node (lf 110511187435657) (lf 11216124826914795094032) (lf 123709622509721) (lf 3309867)) (node (lf 12013723795) (lf 106115288719513) (lf 1013431976714764448) (lf 3260771)) (node (lf 121506840682651) (lf 1663171) (lf 16980484301) (lf 126454038577176)) (node (lf 56628540137479) (lf 1728595) (lf 136905574121688) (lf 131953878499386))) (node (node (lf 11476885643) (lf 102816619585683) (lf 9150593986187708924056) (lf 3506487)) (node (lf 3691175943) (lf 103916399648939) (lf 1612345848116297766) (lf 3457393)) (node (lf 157231907782670) (lf 118210990497927) (lf 7584161841) (lf 131951865233436)) (node (lf 7046897705) (lf 5973385237) (lf 139104664527069) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 15033213024) (lf 1597575) (lf 1597575)) (lf 1941681) (lf 119311441748119) (lf 3514795)) (node (lf 385039) (lf 1396146674501828646) (lf 53332555702301) (lf 3162443)) (node (lf 6789122479188201341064) (lf 139101174472891) (lf 136904835915977) (lf 3416479)) (node (lf 53330676293649) (lf 1486229663507824650) (lf 134156727894194) (lf 13087653934))) (node (node (node (lf 13355786375) (lf 136355548954736) (lf 13355786375) (lf 13355786375)) (lf 1071953480082866318) (lf 66526426882073) (lf 3490079)) (node (lf 5570207763) (lf 35737953558569) (lf 139103053717661) (lf 3539287)) (node (lf 10537361547) (lf 106115557105825) (lf 130857723248842) (lf 133050571571216)) (node (lf 352291) (lf 183623408467982) (lf 136355885498580) (lf 126456051843126))) (node (node (lf 1138699) (lf 106114751783057) (lf 136904298930389) (lf 3457327)) (node (lf 14161436819) (lf 105565532897432) (lf 123709823844512) (lf 3424615)) (node (lf 8117288054694580748428) (lf 1646787) (lf 16980517101) (lf 138548666662936)) (node (lf 127005875364007) (lf 12470512450370236071954) (lf 1024115) (lf 12885450816))) (node (node (lf 9731940491) (lf 102266796662930) (lf 14832787659) (lf 3522875)) (node (lf 118207768879251) (lf 103366643826858) (lf 128108608643271) (lf 3309941)) (node (lf 4362346525) (lf 1035937878814244998) (lf 132507124990128) (lf 11677319203)) (node (lf 12550791339) (lf 14564368595) (lf 139104597410012) (lf 15436636262)))) (node (node (node (node (lf 106662426919046) (lf 136354475212896) (lf 106662426919046) (lf 106662426919046)) (lf 1062952877965000844) (lf 999917878962176150) (lf 3391763)) (node (lf 95667109314694) (lf 101717107957927) (lf 15101305037) (lf 3440975)) (node (lf 7969822190145161576584) (lf 12953559197) (lf 136355080093896) (lf 9663963152)) (node (lf 106113677893777) (lf 761933) (lf 2007157) (lf 126455514972206))) (node (node (node (lf 11208417415) (lf 138555109113976) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 53332287234073) (lf 3227941)) (node (lf 3422773267) (lf 66524279136297) (lf 15101321431) (lf 3318163)) (node (lf 837755303000948874) (lf 106115489988768) (lf 130857051963562) (lf 95667712540696)) (node (lf 1315106070263562274) (lf 925769) (lf 66528306077753) (lf 138550679928886))) (node (node (lf 2885902347) (lf 16174817457) (lf 123709622395033) (lf 3162419)) (node (lf 116558702747794) (lf 1531963) (lf 133056343859394) (lf 3211625)) (node (lf 8117414157133615890572) (lf 1745097) (lf 16175194343) (lf 102265050841116)) (node (lf 126456052433063) (lf 16309215443) (lf 2072701) (lf 12885729344))) (node (node (lf 13758505101) (lf 3825639475) (lf 14967005339) (lf 3408193)) (node (lf 118209782145171) (lf 102816283967642) (lf 1071984270166999238) (lf 3424633)) (node (lf 6509830169) (lf 729161) (lf 7852679267) (lf 1597475)) (node (lf 1532075) (lf 14832836821) (lf 1139544861982818492) (lf 16241942642)))) (node (node (node (node (lf 4764803079) (lf 16241279077) (lf 4764803079) (lf 4764803079)) (lf 1360113478899417126) (lf 1777753) (lf 3162395)) (node (lf 720655664502898824) (lf 101167352135846) (lf 14832803997) (lf 3162451)) (node (lf 1946378251) (lf 1581121) (lf 16040960171) (lf 105562780467216)) (node (lf 123705863905425) (lf 15906480331) (lf 68727597867061) (lf 138550143057966))) (node (node (lf 9740205152083120300038) (lf 62125695688721) (lf 136903762043093) (lf 3162407)) (node (lf 10403094675) (lf 66524816023593) (lf 1585320401323098144) (lf 3514795)) (node (lf 51131384569877) (lf 614467) (lf 1639378441399468108) (lf 10201096216)) (node (lf 56628540153895) (lf 7584096333) (lf 1693419988130136120) (lf 117660227125306))) (node (node (lf 11476770955) (lf 32439284441139) (lf 8265118743802991411352) (lf 3359031)) (node (lf 5838675991) (lf 3959840811) (lf 958565) (lf 3309933)) (node (lf 1288047087359016974) (lf 6912925767) (lf 16040911023) (lf 117658213859356)) (node (lf 7046766631) (lf 8929188018558074372242) (lf 8389500989) (lf 136352327729216))) (node (node (lf 1140973575) (lf 3825639445) (lf 122060556353690) (lf 3522881)) (node (lf 963870386017198226) (lf 68723839311931) (lf 1908841) (lf 3539321)) (node (lf 35736342732825) (lf 14564270279) (lf 7718330419) (lf 16107044899)) (node (lf 11745452171) (lf 16443416725) (lf 3187075) (lf 16913031292))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133055269191766) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1941675) (lf 1540279456911474710) (lf 3350935)) (node (lf 122891) (lf 1499191) (lf 68725987057749) (lf 3260741)) (node (lf 84628054252200188107210760) (lf 11658900734477227950108) (lf 108807751488355205353373736) (lf 3342715)) (node (lf 35736342700049) (lf 15638012041) (lf 134706483585203) (lf 102266258800686))) (node (node (node (lf 4764917767) (lf 136354877866086) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 66526963769431) (lf 3408159)) (node (lf 1204243) (lf 35737953558581) (lf 139103322218701) (lf 3424599)) (node (lf 102814874558611) (lf 1441187618913386528) (lf 16040878251) (lf 9664503824)) (node (lf 1008911880453062808) (lf 1062970472097464460) (lf 139104664576213) (lf 117659958689846))) (node (node (lf 83572548509830) (lf 12953460911) (lf 136903762043081) (lf 3359023)) (node (lf 14161207443) (lf 136902151184567) (lf 1013431976714764448) (lf 3309923)) (node (lf 103914386186389) (lf 1728707) (lf 2072813) (lf 131951596797976)) (node (lf 88858040197222780681601030) (lf 63227757764691) (lf 136905574121656) (lf 133053390143546))) (node (node (lf 13624369291) (lf 133603213631667) (lf 14967087315) (lf 3522871)) (node (lf 5838659591) (lf 103916399648923) (lf 1612345848116068390) (lf 3482023)) (node (lf 1318945) (lf 127007083520135) (lf 1657386792527921200) (lf 133051376877596)) (node (lf 1400875) (lf 7852499029) (lf 139104664527037) (lf 15033983072)))) (node (node (node (node (lf 1204363) (lf 126458870415456) (lf 1204363) (lf 1204363)) (lf 1548429) (lf 122610110881943) (lf 3547567)) (node (lf 96216999387275) (lf 1396146674501828630) (lf 68725987057693) (lf 3244363)) (node (lf 7969714099905612644488) (lf 12685107357) (lf 136905372803273) (lf 3383707)) (node (lf 88521223381137) (lf 1679563) (lf 134156727763122) (lf 117659421818926))) (node (node (node (lf 10134610055) (lf 138554572243056) (lf 10134610055) (lf 10134610055)) (lf 1071953480082833550) (lf 66526963769429) (lf 3522847)) (node (lf 1812127763) (lf 35737953558553) (lf 139103053652125) (lf 3293529)) (node (lf 12550643867) (lf 106115288670369) (lf 130857723248810) (lf 136349106503696)) (node (lf 417827) (lf 794701) (lf 138554908754132) (lf 131953610063926))) (node (node (lf 1006739467) (lf 132504104607919) (lf 123709622493337) (lf 3506479)) (node (lf 7748434236364146507923) (lf 136352328261814) (lf 1859683) (lf 3457383)) (node (lf 8117414157133615939732) (lf 1679555) (lf 16175177933) (lf 10469269532)) (node (lf 127005338427527) (lf 14430150867) (lf 1024059) (lf 13087801408))) (node (node (lf 10537246859) (lf 133053390700723) (lf 14832787611) (lf 3277117)) (node (lf 100615582834823) (lf 103366643826842) (lf 131407277777063) (lf 3342709)) (node (lf 6509830173) (lf 1035945575395639430) (lf 132507124957360) (lf 12214255651)) (node (lf 11745452171) (lf 14832804051) (lf 139104597409980) (lf 16107044931)))) (node (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 972895731106496662) (lf 3424537)) (node (lf 1187857) (lf 101717107957911) (lf 16980386013) (lf 3457359)) (node (lf 7969822190145161560200) (lf 16980123837) (lf 136355549880520) (lf 95667175669776)) (node (lf 123705863938193) (lf 893005) (lf 68727597867123) (lf 131953073193006))) (node (node (lf 13355901063) (lf 62125695688745) (lf 66526963769369) (lf 3260709)) (node (lf 5570256915) (lf 66524279136281) (lf 1827031) (lf 3375457)) (node (lf 1286173) (lf 106115221553312) (lf 1941613) (lf 100065759117336)) (node (lf 1368103) (lf 925793) (lf 66527500640313) (lf 105565599039546))) (node (node (lf 5033385995) (lf 16174686353) (lf 136904298930329) (lf 3277107)) (node (lf 1237015) (lf 4094124083) (lf 827491) (lf 3309929)) (node (lf 2214813711) (lf 1745101) (lf 16175194287) (lf 105563585773596)) (node (lf 126455515504774) (lf 14430134419) (lf 8389566557) (lf 126456722931776))) (node (node (lf 13758603405) (lf 4094074931) (lf 14966939803) (lf 3440961)) (node (lf 118209782145159) (lf 1548349) (lf 1071984270166999206) (lf 3449251)) (node (lf 4362346513) (lf 860233) (lf 7852679251) (lf 14362001443)) (node (lf 1400971) (lf 16443449557) (lf 1958111) (lf 16643981379)))) (node (node (node (node (lf 1543626759) (lf 16643981413) (lf 1543626759) (lf 1543626759)) (lf 1360113478899417102) (lf 53332287348821) (lf 3244315)) (node (lf 792713258540826760) (lf 101167352135830) (lf 16980353229) (lf 3277139)) (node (lf 3959660571) (lf 35738222010417) (lf 15906660555) (lf 9664225296)) (node (lf 123708011454617) (lf 13758980237) (lf 112434528969722038816768052) (lf 102266795671606))) (node (node (lf 84122371432583) (lf 35737416572945) (lf 119311441764505) (lf 3309863)) (node (lf 12013707411) (lf 66524816023577) (lf 123710025212065) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 680003) (lf 16980517101) (lf 13087473688)) (node (lf 30239724199943) (lf 7584096329) (lf 1693419987324829752) (lf 123157785346106))) (node (node (lf 10403045515) (lf 32439284424723) (lf 9150593986187843240088) (lf 3408183)) (node (lf 47832447000599) (lf 3959840795) (lf 1892455) (lf 3285391)) (node (lf 157232310468630) (lf 5839052807) (lf 1974385) (lf 123155772080156)) (node (lf 3825606697) (lf 1744981) (lf 8389369917) (lf 138551351017536))) (node (node (lf 3154255887) (lf 7852204085) (lf 122060556288154) (lf 3547567)) (node (lf 963870385950048390) (lf 68723570860061) (lf 66528037642343) (lf 3187075)) (node (lf 53328528777241) (lf 15638012103) (lf 7718199347) (lf 16241279011)) (node (lf 12550758539) (lf 9003002018649834406036) (lf 3227907) (lf 123159664394326))))) (node (node (node (node (node (lf 1138823) (lf 136353804124246) (lf 1138823) (lf 1138823)) (lf 1548465) (lf 1540279456911376406) (lf 3449251)) (node (lf 3154239495) (lf 31339772796951) (lf 53332555767837) (lf 3293509)) (node (lf 119307817394327) (lf 12953559227) (lf 136905372803303) (lf 3375485)) (node (lf 53328528744465) (lf 1044953874296258696) (lf 133605898215603) (lf 105564793733166))) (node (node (node (lf 9597689991) (lf 138553901154406) (lf 9597689991) (lf 9597689991)) (lf 1071953480082866342) (lf 53332287348761) (lf 3440927)) (node (lf 1812111379) (lf 31339772813337) (lf 123709890863261) (lf 3473751)) (node (lf 10537361555) (lf 1441187618644951072) (lf 16040681643) (lf 126453501706256)) (node (lf 1008911880453062800) (lf 614471) (lf 139104933028053) (lf 123157516910646))) (node (node (lf 109960827576454) (lf 11879702673) (lf 119311441666201) (lf 3408175)) (node (lf 12013756563) (lf 136901614297241) (lf 123709958095008) (lf 3342691)) (node (lf 121508719763613) (lf 1859779) (lf 1941709) (lf 133051108442136)) (node (lf 88859811120682653817520134) (lf 63227757748243) (lf 136905573990584) (lf 136351925076026))) (node (node (lf 13624500363) (lf 133602945163411) (lf 14967087307) (lf 3211577)) (node (lf 5838921751) (lf 103916399583387) (lf 1612345298024710182) (lf 3539313)) (node (lf 2214830105) (lf 127008023044231) (lf 132507124990184) (lf 136349911810076)) (node (lf 32438747488267) (lf 6241820693) (lf 139104664395965) (lf 1597541)))) (node (node (node (node (lf 1597579) (lf 131956428636256) (lf 1597579) (lf 1597579)) (lf 1941693) (lf 999917878962176198) (lf 3383707)) (node (lf 96216999387271) (lf 1396146674501730326) (lf 12839492372788570325020) (lf 3342667)) (node (lf 7969822190145161576596) (lf 16980091067) (lf 136355549880550) (lf 83572547584016)) (node (lf 106113677893785) (lf 1663115) (lf 1099011914909499570) (lf 123156980039726))) (node (node (node (lf 11208351879) (lf 136355683172466) (lf 11208351879) (lf 11208351879)) (lf 1071952929991475342) (lf 53332287332377) (lf 3178789)) (node (lf 3422740499) (lf 66524816023607) (lf 9298167940976408625308) (lf 3244381)) (node (lf 12550627475) (lf 106115490054320) (lf 130857723052202) (lf 138548129792016)) (node (lf 811043) (lf 925773) (lf 138555110105300) (lf 133053121708086))) (node (node (lf 1812062219) (lf 132503030849681) (lf 136903762026649) (lf 3522863)) (node (lf 86321931657363) (lf 136351858475160) (lf 13060808269526108487714) (lf 3506535)) (node (lf 8117414157133615939724) (lf 1745091) (lf 16980484301) (lf 95667980976156)) (node (lf 127005875298439) (lf 133605092925651) (lf 942139) (lf 117660629778496))) (node (node (lf 10537279629) (lf 133053122240658) (lf 14832722075) (lf 3350935)) (node (lf 118207768879239) (lf 103366643761306) (lf 128108608413863) (lf 3252619)) (node (lf 2214797329) (lf 1646665) (lf 132506990739632) (lf 12482723875)) (node (lf 1433771) (lf 16443416787) (lf 139104597278908) (lf 16107724912)))) (node (node (node (node (lf 1006706695) (lf 15435874405) (lf 1006706695) (lf 1006706695)) (lf 26941189316623) (lf 999917878962077846) (lf 3490073)) (node (lf 88520417992841) (lf 101717107859607) (lf 15101304989) (lf 3490127)) (node (lf 1269787) (lf 139101174472861) (lf 16040960227) (lf 100065222246416)) (node (lf 123708011454621) (lf 630797) (lf 66528306159701) (lf 133052584837166))) (node (node (lf 13356032135) (lf 35737416622097) (lf 103972048137830297449857048) (lf 3309861)) (node (lf 5570453523) (lf 35737953542169) (lf 1843297) (lf 3440993)) (node (lf 33537051025429) (lf 1597507) (lf 68727060930637) (lf 102264782405656)) (node (lf 30239724216359) (lf 794641) (lf 1693419988130267224) (lf 12482797626))) (node (node (lf 5033517067) (lf 132504104607889) (lf 136903761928345) (lf 3309875)) (node (lf 1677910035) (lf 4094124075) (lf 860261) (lf 3342697)) (node (lf 1812127759) (lf 116561924391106) (lf 1958119) (lf 10469531676)) (node (lf 126456052375686) (lf 133605092909203) (lf 8389566525) (lf 131954281152576))) (node (node (lf 1171471) (lf 7852171315) (lf 14161633435) (lf 3473729)) (node (lf 819738705199775878) (lf 35738222026805) (lf 1071984270166769830) (lf 3473785)) (node (lf 6509830161) (lf 598025) (lf 7852679219) (lf 15033172003)) (node (lf 102816082649227) (lf 14564368533) (lf 1949918) (lf 16644595832)))) (node (node (node (node (lf 2617368583) (lf 16912449637) (lf 2617368583) (lf 2617368583)) (lf 1360113478899384334) (lf 66526426882133) (lf 3326235)) (node (lf 792721505079378060) (lf 101167352037526) (lf 14832738461) (lf 3293523)) (node (lf 3959644179) (lf 35738221944865) (lf 15906660523) (lf 13087408144)) (node (lf 123708011454609) (lf 15906611405) (lf 112434676543674628493180980) (lf 105565330604086))) (node (node (lf 110510650499207) (lf 62126769446953) (lf 123709622509769) (lf 3162411)) (node (lf 14161191059) (lf 66524279021593) (lf 123709890961569) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 811075) (lf 16175177933) (lf 117657945423896)) (node (lf 56628540203047) (lf 7583899665) (lf 136905641238745) (lf 12483076154))) (node (node (lf 11476787339) (lf 63225878470707) (lf 9150562459341049888920) (lf 3424567)) (node (lf 3691175955) (lf 3959775259) (lf 57731273252903) (lf 3375473)) (node (lf 157232310468622) (lf 6912794631) (lf 7584194665) (lf 10469810204)) (node (lf 3288670217) (lf 5973385299) (lf 68727329235005) (lf 14362001475))) (node (node (lf 139279) (lf 4094074901) (lf 120960373571738) (lf 3178821)) (node (lf 1253401) (lf 35738221977629) (lf 66527500754985) (lf 3219847)) (node (lf 35736342732817) (lf 13490512009) (lf 63228563054643) (lf 16643981347)) (node (lf 1450155) (lf 1761367) (lf 3285391) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14ea41ac3d3081d 0x9043c3453b89b2 0x8e438d48378476 0x138a41bc8370e2a) (w 0x1cb241cc1a9035e 0x1f410e483b8482 0x1b2638686c8907b 0x19c441fc70d0c45)) (q (w 0x1922421c15d1083 0x211e36588458dea 0x212640684fd1025 0x19c2425c4350e85) (w 0x10d43a2484d8e1a 0x19ea427c82b101e 0x1bd4313467b8c1a 0x212c40648518d96))) (q (q (w 0x182c33c484b904a 0xbb2429c62b064e 0x1bd43794855822e 0x16e442cc67510af) (w 0x1b8242ec32710b7 0x1bea370c6f30dea 0x217e31685bb0c1a 0xd5a430c4d109e5)) (q (w 0x1c343224863888e 0x219e37a86b690cb 0x13f42db48698de6 0x21b641f86b490d7) (w 0x1c34378486f82c2 0x181c37985ba90e3 0x21ce38686b48de7 0x18da43ac6c90de1)))) (q (q (q (w 0x21de0d986870d66 0x182436648798692 0x2136426864490f7 0x14aa438c8710cb5) (w 0xa8c14e487d868e 0x22061d2835690ff 0x57c316c60d0c59 0x22160fc822e9107)) (q (w 0x45c443c1e505dd 0x188c322815f043a 0x72414f46238c1e 0x1604295488981da) (w 0x223608b82ee9117 0x18a2447c239064d 0x1d8a448c64b0dca 0x3a414e489385f2))) (q (q (w 0x225e0778416912b 0x22660bc81750e45 0x194a44dc2690025 0xabc14546538dfa) (w 0x227e030852e913b 0x22440af48a18456 0xb64452c2211147 0xbd442a48a785ae)) (q (w 0x18a4191815f10ab 0x192c30786090ce2 0x3640b046458c8a 0x8142f648a982e6) (w 0x12543ee48ab8402 0x14f42b348ad8fa2 0x22c625884c6915f 0x22d624a88b3833a))))) (q (q (q (q (w 0x154c28381cb09e9 0x22e622485c8916f 0x14aa45dc5a10b19 0x21040b048bd8a7a) (w 0x114c26448bf864a 0x230e18882ec9183 0x1ae2462c7e10025 0x231e33c86b98d76)) (q (w 0x1a5a34ac6e50d29 0x181c32f46978d76 0x49c09580129193 0x19a638586689197) (w 0x233609687b91195 0x4a467c7fb0025 0x1f9400948d18f9a 0x23563dc801291a7))) (q (q (w 0x235e19882070669 0x128e25284a306ad 0x17c4252c20b0665 0x10f443148d9862a) (w 0x218e24a88b0887b 0x87c325c6090c95 0x4409948db8cee 0xd1423c48dd801e)) (q (w 0x1c3432d48df8686 0x238e42c85ba91c3 0xa3c472c8e10ce1 0x23a6305866291cf) (w 0x131a475c62b051e 0x1bd435248ed892a 0x101c478c62711df 0x23d638686a291e7)))) (q (q (q (w 0x232431348f78de2 0x18ac474829091f3 0x23f63d1801291f7 0x1a4a327c60d0c9d) (w 0x91419948ff91de 0x201a481c3151203 0x24163e787a5055e 0xd5a483c1cb0541)) (q (w 0x10943d84909893a 0x1ad2485c7a70f4a 0x1c2c384490d91ea 0x182e305862a8e13) (w 0x1e9c3e882af1025 0x199c37f86308c57 0x23cc0ad46678366 0x9842ff865482b7))) (q (q (w 0x19fc1a445ff8c6a 0x6cc3028638921f 0xd2413d88768c0b 0x21de2d085c68c73) (w 0xbba488c4b30bed 0x7fc17549138262 0x245e183832f122b 0xc9248cc30b05d9)) (q (w 0x7dc469491b918e 0xf54209491d8f1e 0x24860fc8226923f 0x248e1a083450831) (w 0xcba492c1f90a5d 0x13442964927849a 0x24ae46d83249253 0x562348c70d0d21)))))) (q (q (q (q (q (w 0x141c416415991f2 0x16842e1492d904e 0x24c634a8628925f 0x24ce40185071001) (w 0x240e40a89030f1d 0x197a49ac87b0d4d 0x94c1994845908a 0x67446b4937862a)) (q (w 0x23cc0b049398586 0x8ba49ec78d1277 0xbe43b4493f8396 0xbe43e2494185f6) (w 0xc0c3cd49438eca 0xd1c27c49458e9e 0x13f427249478682 0x252e42981609293))) (q (q (w 0x4a160c6670581 0x248c00946678f16 0x253e24f814a929b 0x254610f889102c1) (w 0x254e3e0811d0ec1 0x255607482630539 0x1b8a4abc3810ad9 0x10943cc46e38c12)) (q (w 0x83c29749598f1a 0x13ec2b6495b8402 0xc9a4afc5bd12bb 0xf0c2404961846e) (w 0xd5a4b2c38912c7 0xf044014967879a 0x25ae0f5822a92d3 0x8824b6c6710645)))) (q (q (q (w 0x1bf42fc496f908a 0x6cc002862f12e3 0x25d627d85b892e7 0x16ea2cbc5970b75) (w 0x8c42b54977886a 0x874426832492f3 0x17ec2fc800492f7 0x183c32d828c8bf3)) (q (w 0xa3c43885bc8bf7 0xab415787488c1f 0x1e0c157878692fb 0x260617a888692ff) (w 0x16ea306c60d0cd5 0xad44bb466b856a 0x260e0df84e692ef 0x14ca304c6090cc1))) (q (q (w 0x203a4c2c06300ca 0x18429949878772 0xabc193498980be 0x263629e852c9317) (w 0x17ba4c7c5930bd5 0x17aa4c8c59305ea 0xabc3fb49938a7a 0xf0439049958f9a)) (q (w 0x242624c8908932f 0xf54240499988f2 0xfd42d5499b825e 0x267e472828c933b) (w 0x56414649a18646 0x263a0acc2b501b2 0x11b4177498f8a6a 0x120c2c985ee9347))))) (q (q (q (q (w 0x269e097847a934b 0x26a610082070455 0xf6a304c6090d99 0x14242b349ab87de) (w 0x181c32f828a935b 0x6fc145460784b2 0x26be118856c8cbf 0x12024d8c3f90be1)) (q (w 0x1a6a4d9c343068a 0x26d633f869b8dfa 0x1a2a4dbc4fb09c1 0x1254260468b8dfa) (w 0x26ee1c180a29373 0x1ca24dec30b0bdd 0x8e44dfc795046e 0x20dc4df49c1842a))) (q (q (w 0x270e15a87da937f 0xfac4e2c3ed0981 0x12024e4c357138f 0x1bd436549cb87a6) (w 0x273624984c08d97 0x13024e7c49306ad 0x1d524e8c4390922 0xdc20c42fd85fa)) (q (w 0xfcc1ab49d38066 0x275e1dc871a93ab 0x144c2b349d98fae 0x10e421f835693b7) (w 0x86a4efc41313bb 0x11441ab4845908a 0x278e2d685c293c3 0x16ea4f2c491139d)))) (q (q (q (w 0x238436f49e78856 0x1394304828e93d3 0x27ae28885c28c13 0xa824f6c64b0439) (w 0x1cf400949ef83aa 0x27ce464828c93e3 0xd2400289710cfd 0x96c12e897292e3)) (q (w 0x27de2f385ae93eb 0xa824fcc2cf0661 0x99417949fb84ca 0x27fe18382ee93fb) (w 0x17aa500c3b91005 0xab43994a0387ea 0x246c25d4a058f06 0x281e1e984129237))) (q (q (w 0x282624e838d08f9 0x162244bc43d112d 0x109c25d4a0b87f2 0x283e24a85ee941b) (w 0x284620c837b0825 0x1e0c509c07d0e2d 0x17fe2ff81b2942b 0x20a250bc2770aee)) (q (w 0x24a250cc5cf07a6 0x23c420249298aae 0x21b425d4a1b82ba 0x12041cc847a943b) (w 0x288606d815c943f 0x131a511c2650b21 0x13442c44a25833e 0xa3447c8160944f))))))) (q (q (q (q (q (q (w 0x28ae18183229453 0xc8a516c5850b55 0x14a41794a2f91c6 0x28ce283856c9463) (w 0x11341ab4a358bea 0x8c44ae4a3788a6 0x257615e83270b7a 0xd5a4f0c44b13c1)) (q (w 0x28e64ab85690a9a 0x23ca51dc11d02b9 0x28f651080db084e 0x1cc24b3c34312cd) (w 0x12251fc70f02d2 0x2906051809f004e 0x1e5a521c5430a55 0x1452522c5cb07a6))) (q (q (w 0x1e3a523c5a30a82 0xe3c2994a49876a 0x293626885f51497 0x29342c881fd04d5) (w 0xcc2527c00d09a2 0x1aa2528c5f512b6 0x1292474c28d11d2 0xbba252c5f512b6)) (q (w 0x9641464a5385ea 0x295e47c828c94ab 0x15044f54a5982ba 0x1714151828c94b7) (w 0x198c36784e109f6 0x297620386a90d76 0x1cca52fc2590f06 0xd6c52f844f01ba)))) (q (q (q (w 0x296c20d843b0f1a 0x168c2c4858d099a 0x12ea52fc7930f06 0x5b4433c6a510ce) (w 0x2564073874f080e 0x1e3c241849b06b6 0x12d4258847f0f1a 0x1e0c527879314be)) (q (w 0x1014478816094c3 0x168c21d8a5a94c7 0x299e1da879494cb 0x113c39980dd14b9) (w 0x163412c8a5b0836 0x29763c187930b46 0x39c534c8f302b9 0x1d3a536c11714d7))) (q (q (w 0x232e3c5816d1196 0x29b63c6895914da 0x29b4537c4b10f1d 0x12d43c6835b14ba) (w 0x18c29984cd0f06 0x293c3c985f514c2 0x168c5138a64949f 0x29860fe89fc94bb)) (q (w 0x1e6a526c1f51499 0x11fc24c8a658b9a 0x1d3a538c78514db 0x29845384a7382da) (w 0x5cc51e4a75949e 0x113c3c7873314ef 0x1e2c2d18a5b13c2 0x1e4c1ad811706aa))))) (q (q (q (q (w 0x76c0e24a79949a 0x1aec36784e709c2 0x1a841e584030d52 0x180c359866f0c7a) (w 0x39407080050c02 0x12c534876b0f12 0x25643c6835b022e 0xa141ee857114de)) (q (w 0x17d40318533099a 0x29420edca4d0f26 0x29ba526c7870586 0x29d453c81db1196) (w 0xe3c52784b50f1a 0x164428f82f283b7 0x232e3c58a711136 0x4bc527c5cd0f09))) (q (q (w 0x31c2c685a50f36 0x1e2c0ed80131196 0x164444d8a4e9197 0x14742c485a50f36) (w 0x76e0ed88cb0f16 0x6243c382c514a1 0x45c51e48cb82ca 0xd6c3c788cb08fe)) (q (w 0xfcc3998a5f0f1a 0x297452d89e1089e 0x1e4c1aa878b0b46 0x5e452687329197) (w 0xbaa526c16502e6 0x99428f8a4f92b6 0x1a241a44a519446 0x299252dc3ad0d13)))) (q (q (q (w 0x8440a94a5d8b4a 0x1c54068818d12b6 0x11a451e83b70e66 0x17d453681170266) (w 0x29343c28009000e 0xd6c2fa878314a2 0x29cc0ae41538f1a 0x12ea51ec117025a)) (q (w 0x2936241849b14e6 0x5940bc84a50f0d 0x293423f811702ba 0x1c3437a86b50c4e) (w 0x39c20386a30d4a 0x1e341ad895902a6 0x76c46584b514de 0x29743c241538f26))) (q (q (w 0x1d3a252c5891446 0x17844bf848d0612 0x1c3437887070b76 0xbbc20382f50d46) (w 0x12943c1826b01ce 0x1e343c7835b12b2 0x1e6c25a84b108ea 0x164c2d185a50f32)) (q (w 0x147429085890b22 0x2429a879302a6 0xdc27a415383b6 0x162452384f3094b) (w 0x17d40ed815309a2 0x76e266853282a7 0x1e1a383c4c10f1d 0x3c439948cb857a)))))) (q (q (q (q (q (w 0x138443a85bc948f 0x21d63c9879509fa 0x12ec32dc8730cb5 0x145c2fb4873851a) (w 0x1aa2528c589149b 0x66c2644a5d8d76 0x29b6436815c94bf 0x28aa538c5190bed)) (q (w 0x1992539c6bd0cf6 0xd420946658cfa 0xfe45284a75881e 0x54c538815308f2) (w 0x294617a888c82a7 0x130253cc165098d 0x219c2034a7b8836 0x29f6332829090cf))) (q (q (w 0x29fe53a836b081d 0x27aa540c41b0975 0x11042604a838882 0xa7401981d4950b) (w 0x12c45244a878536 0xe7c1cd84791513 0x54c1ab853f0f2a 0x39c0ae41538f16)) (q (w 0xd5c29f8a669517 0x1e3c3c5815307a2 0xd5c1cf84c0951b 0x28821e7c3cf0882) (w 0x1bd4313847d022e 0x115420187330d4a 0x131c26081650836 0x14643c683c3073e)))) (q (q (q (w 0x27841f789ea951f 0xd6c5474a9186ae 0xf3c54885f70f1a 0x1e4c3c58153151a) (w 0xd5c4f089c4879f 0x54c3c583cf0a7e 0x29143cd43cf951a 0x29161dc8714938b)) (q (w 0x13044e2845f0336 0x150c1aa8153098e 0x66c39949c5873e 0x1afc37e867e951f) (w 0x2714546467f8692 0x27221e7c3cf0f2a 0x54c54683cf0f16 0xf3c29f89c8879f))) (q (q (w 0xf3e0a9878b151a 0x13824e2c3d106ad 0x299c53749c989fa 0x23bc20243cf879e) (w 0x14fc4e24a8d8d6e 0x54c3c583cf1527 0x2a562ab85f6879f 0x1a0c1a443cf879e)) (q (w 0x1e5454483ce8d07 0x13d401b8368879f 0x141c2e14a9789e6 0x1e2c54983ce9533) (w 0xb1414f415382a6 0x2a4e2d085ea879f 0x2a6e1c6849308f1 0x2a7620380db0e65))))) (q (q (q (q (w 0x11e2343c6870691 0x29243ca4a9f871a 0x2a8e15e87329543 0xa7a552c5af0b11) (w 0x2a6c5504aa793a6 0xc8a550c78b06ae 0x12ea554c2bd02f6 0x2a245504aab82da)) (q (w 0x15442fb4a898f2a 0x2ab60ff856a9543 0x15441c68aaf8a5e 0xf2c4da83489563) (w 0xd5c5588a88936b 0x299a544c1530f16 0x95c38a4ab18aa2 0x2ace0bc81770f0e))) (q (q (w 0x159a55ac44f0b8d 0x17da55bc4e109f6 0x2ae63c78ab19562 0x2ae44f08aa113d5) (w 0x2a242d183550f16 0x2aee1f984789573 0x2a4a55ec1310901 0x1b3c4db4abf8932)) (q (w 0x101c35486bb0ace 0x106c227873301b6 0x2b06073828c8d53 0x17343c282650f06) (w 0x1b34372866104b2 0x171c27d82a309c2 0xd6c53386a90b86 0x12c43cd878d0f1e)))) (q (q (q (w 0x2ae42fa8abf096a 0x168c2c4858d099a 0x1aa6544879302a6 0x1e5455cc55113b5) (w 0x1c1c3548153076a 0x2afe54483f907ea 0x276e1da89db0f29 0x1e5423c84911491)) (q (w 0x162454485510a46 0x12642f54a89957e 0x2a2654485f6957f 0x1e52539ca730975) (w 0x291a561c7931392 0x291e3c3897f057a 0x1e3a4dac3ad1369 0x2a242fa84b113b6))) (q (q (w 0x15aa354c1530d52 0xc2417649db9566 0x8c427d85689513 0x2b1e25185ea958b) (w 0xfe4564c4b10981 0xd5a565c58907ea 0x1e2c5658acd871a 0x1aa426885570a56)) (q (w 0x2ab45334acb82a6 0x155c0a989290f1e 0x159a354cacb0d52 0x17d44e34aad8a0e) (w 0x2b2e3c589cf0d52 0x1b943538a7b0805 0x1e341ad8ac30d9a 0x1e4c1e18acb07a6)))))))) (q (q (q (q (q (q (q (w 0x154435484cd0bea 0x36c0b3815c8d9b 0x17343c2812d0e9e 0x124c23e81170dcb) (w 0x100c35286f50c4e 0x11543c6873306b6 0x27ac5418a910836 0x2b1c3cd86cd0f32)) (q (w 0x54c3c585810a46 0x17d43c986a90786 0xaf451746cd8aa2 0x2a4603f815e9507) (w 0xba45638a650f09 0xa6a532c78b0b0a 0x1cca565c29d0066 0x168422a879b0dca))) (q (q (w 0x1bc4313886b0f32 0x1a8c352870d0dea 0x164c4e6841b0806 0x11f408b8a650b16) (w 0xd6c1c684930a62 0xf4c1e8878d06ae 0x1aa41e181530f16 0x15443ca85f50f26)) (q (w 0xb142e346a38d9a 0x134e1a384d28d4b 0xdb2366c0bd01a5 0xd041b4436d8682) (w 0xf6e1a283da86d3 0x272a1b5c34106d5 0xc6c4df46e5896a 0x26ae1a289aa8e1b)))) (q (q (q (w 0x2a124dfc3f913ed 0x135c28049cb8966 0x167e26d859e8a03 0x7a21c5c33b0715) (w 0x135c28141e98356 0x141626b85048a07 0x9822cec4db0b39 0x6a40e24261835a)) (q (w 0x14e626c8538838b 0xf221e5c33d0795 0x6a40e343c9867a 0x133e0d784ce838f) (w 0x285a4e6c4b313a1 0x180400249d189b6 0x180e30180048c03 0x2e2002c5fd0009))) (q (q (w 0x18bc0d940b98c26 0x184e31881b28bfb 0x6ca317c6330365 0x18dc0d946318c6a) (w 0x18ce34083488367 0x17421a4c6850691 0x1c0c2e846358e02 0x174638285d08c6f)) (q (w 0x2e2310c70b0c41 0x1bd430a40b98e16 0x185e35d86168c2b 0x1afa30cc67d0c31) (w 0x1bf430d467d8dfa 0x18ee37e863a8c37 0x184a31fc6fd0c7d 0x1bfc31946138dfe))))) (q (q (q (q (w 0x1a0637786c08c67 0x18ba002c6ef0009 0x1bbc341462f8dde 0x1a1636e86c28d07) (w 0xd22318c6dd0c61 0x1acc30843498dba 0x1a7e359869e8c23 0x1ac2356c6b30d59)) (q (w 0x1acc30046b18d66 0x1a1e35986868c03 0x196230fc66f0c3d 0x19bc30146598cde) (w 0x135419f84ce8c07 0x19be1f78a2c899f 0x4a359c3470025 0xcdc00946bb8ee6))) (q (q (w 0x1b063f380128d7f 0x4a361c7eb0025 0x1fbc00946dd8fe6 0x1bd63ac80128ddf) (w 0x4a37ec7f70025 0x6b44e846ff8e3e 0x1c0e49a84e08e03 0x1c163c589c50d51)) (q (w 0x1a1a385c4b10bed 0x133a3b9c429083e 0x1a8c38547e78d8a 0x27461c6852a8d47) (w 0x1a8e2588a950d45 0xc8a4fbc31d0b71 0xe7c2b54a1785f2 0x299615e8326945b)))) (q (q (q (w 0x2a1600480c513dd 0x1012567c6010cad 0x16f2568c5bb11ee 0xeaa569c62710ae) (w 0xfb45054ad591fe 0x162c1f785909417 0xeac498815e95af 0x2b6e2a985f695b3)) (q (w 0x58407280e10c05 0x20dc4a2832495bb 0x2b86189833295bf 0x1b1a522c19f1489) (w 0x6542634ae38c06 0x16f2573c4a715cb 0x2bae1938ae990b2 0x15ac2b3823109f6))) (q (q (w 0x20fc03b815e95db 0x2bc618585f095df 0x17c42c982f5145d 0xbec096878495e7) (w 0x5c451583230e9e 0xf0c23d4af5857a 0x272a57bc405022e 0x36c50d4af98926)) (q (w 0x2b4606e8ad095f7 0x2bf63c5849106ad 0x15aa57fca450f0d 0x2bf42604b018a82) (w 0x2c161f785ee9607 0x1012583c2050a65 0xbc0094b0981ba 0x2b4615a8ad09617)))))) (q (q (q (q (q (w 0x298a586c6870da9 0x2c3e21580db02de 0x2c4619189910b75 0x1aac47a867b0de2) (w 0x14e434386da9627 0x184c36985008a73 0x2c5625984c08db7 0x56a581c4b11605)) (q (w 0x199a0adc35b00fe 0x2c5e2098a750182 0x2bec31385750de5 0x19433346f39442) (w 0x29d423c847b0182 0x2c6e1e68b198826 0x15e614685790b75 0x36c0ad8adb0f25))) (q (q (w 0x5940ce87330856 0xaf40b886f2963b 0x12c423d8aff022e 0x2bfe20d88b10f2a) (w 0x131c0cf8b1d0e29 0x2bd258ec1170962 0x2c743c382bd11c6 0x11ec4c9879b0b2a)) (q (w 0x1e343998aff0962 0x10e41f5844d07ea 0x1e2c1ab8b030836 0x1a8c3cb879915fa) (w 0x14de29b887891c7 0x94c57ac3070665 0x2bfe1518a2a95fb 0x11f258ec11702b9)))) (q (q (q (w 0x17aa58fc389022e 0xe2423c4b218b4e 0x112c5814b238786 0x238e3c5835711c6) (w 0x2a12581c35b09c1 0x29943994a858196 0x65c0c88787106e 0xbb2532c19502ca)) (q (w 0xc420c4b2584b2 0x2ca62d585ea964f 0x1402595c1831235 0x12b41ab4b2d83c6) (w 0xfcc5014b2f8956 0xc8a598cb291407 0x14242794b338312 0x2cde12b8332966b))) (q (q (w 0x218259cc37d0acd 0x95c2b648618aae 0x2cf62688aa49677 0x167a59fc4d10a55) (w 0x9f62db85bd04fa 0xf2a5a0c1c509cd 0x2c620184070162 0x2d0e0a9850910c1)) (q (w 0x17c45a2c2011251 0xdbc1a44b478a7a 0x2c41e1869d0d52 0x1e5c3c487910806) (w 0x2d261b286668d3b 0x16ea5a5c86107b2 0xcca596c5b7165a 0x147423f4b4d8326))))) (q (q (q (q (w 0x1a0c357848e969f 0x1abe29f89d08d07 0x264c59483f51635 0x26a4e8c4b50a7a) (w 0x15444574b1b873a 0x12d41e98b18915f 0x2d4628488ae9633 0x1c125a9c6050dad)) (q (w 0x2d0c2848b3f071a 0x26c38a4b4390c2 0xedc0b2805b00be 0xdfc1b284bb0cce) (w 0x14cc47781530d6e 0xf642358403167e 0x16e1ac84d10786 0x2d56372812b095d))) (q (q (w 0x231e19188c70975 0x2d5e59e83530d51 0x2d525acc4b50bed 0x1aa41c7835106a6) (w 0x4ac3724b5587a6 0x4c41c7847c96b7 0x2d7e2ba886a96bb 0xedc2b582550e29)) (q (w 0x1e6c29e85f516c3 0x2d8e55887970b96 0x2d96098838f08fd 0x10125b1cb6314cd) (w 0x7f45a44b678aea 0x134459f853302a6 0x2d243824b698aae 0x1e145b4838d071e)))) (q (q (q (w 0x1e6c5ab85cd07b2 0x2d1e2ab8b43168e 0x2d262688b07167d 0xd9427c4b698aae) (w 0x2d1c5334365839e 0x11ac5b44b4796c6 0xdf427a4b5796ae 0x119c2fb4b6b89f2)) (q (w 0x155c2c485e3167e 0x2d0c5334b3f89a2 0x120c5ab8b3f00b6 0x25643c68557168e) (w 0x18b40ae405b96c6 0x5e45894b3f81aa 0xbba5a1c78712fe 0xea42034b478616))) (q (q (w 0xbb25b6c16116af 0x12ea5b7c58d0bce 0x9542b54a8d951a 0x1e545b9c53d16e3) (w 0x2dd61db8715076a 0x1e6c5bbcab10bea 0x16ba5bcc7850b9a 0x1634354835316ea)) (q (w 0x17d45b18b7904ca 0x147455b4b759562 0x1aa41a98aa5099a 0x2df629e85f096f7) (w 0x2dec5a18b7f8616 0x28f423f83b50f2a 0x1aac353862d10f6 0x2dd43c180e7080e))))))) (q (q (q (q (q (q (w 0x1e645bc8ab10bea 0x1e4c1ad8b6312b2 0xbb251ec78d00b6 0x12bc4df8b43825a) (w 0x9941a883530b1a 0x1e6c2e687850d52 0x2cae17c8b2a96eb 0x8c459582530f0d)) (q (w 0x2cae2a8853d0ad6 0x15b24dbc9b7115d 0x138425d84fb1566 0x2a9443d86b7099a) (w 0x101c1a986a711de 0x2dd43c180e70d52 0x120c4ac878d096e 0x1e0c07384069567))) (q (q (w 0x2dbc35a826511ea 0x2cac0b687850976 0x11a455984a10e9e 0xed43ca8ab10bea) (w 0x2d8c4ac8a3d0906 0x1e3402d879306b6 0x14a42d7858a947b 0x2ace132847d05e6)) (q (w 0x4b43a7848d1555 0x59411880a09557 0x16ec2eb83230642 0x1aac33d878712fe) (w 0x2c025b7c8f50de2 0x1c5401f8b6f04ae 0x1e5403b83b70aa2 0xe341da83ab0e0a)))) (q (q (q (w 0x199c23e8ab30712 0xf641e8879916ba 0x2aac353869516c6 0x1adc3cd85cd0f0a) (w 0x28f41e1840311de 0x1e3402d879306b6 0x2adc561466792b2 0xbcc2c584cd0a3e)) (q (w 0x1e4c3cc82650b5e 0x13ec59d4ab38bea 0x16ec2db871512fe 0x1adc25d85d5076e) (w 0x25fe47a86f111de 0x1e644bf854113b5 0x199c5598a670bea 0x1e6c2e687851556))) (q (q (w 0x1a9c43d8b6307a2 0xf0c20188ef0d6e 0x1e4c1ad8959147a 0x264a02dc78d00b6) (w 0x199e2a8853d1116 0x2ac202dcb7700b5 0x16e51e805b08ca 0x172c3cd89d114cd)) (q (w 0x105a445c05b0f2e 0x9bc179497f86ce 0xe044578a6693a3 0x276e2e6879b0d52) (w 0x1e6c41f86b51555 0x1e5406a88af02ba 0xdec1c083b50832 0x45c58c841b0d52))))) (q (q (q (q (w 0x11ec096874f02da 0x17c251ec4b507a6 0x28f43c24aab85ca 0x222c1e98b1913b6) (w 0x2ce4207488b80b6 0x2cac29e841b13b7 0x299c2e6879b0aa2 0xf4c48484a10e9e)) (q (w 0x173c2e687970f36 0x28f624184b50f16 0xa32558c381115d 0x226c1794ab38aee) (w 0xe042b34ab786c6 0x14a428e8ab7081e 0x2a94257812d0dca 0x15445aa835106a6))) (q (q (w 0x12d425b878b0d52 0x2ac44ed4ab787a6 0x24244edc5510a7a 0xf4c25a878b156e) (w 0x28f43c28b6314ce 0xbba02dc05b1116 0x332445c1fd0252 0x3241ed4a3d819e)) (q (w 0xe3454d8ab788fa 0x2c6625883550926 0x2a7620d84531539 0x100a595c35b0805) (w 0x2b7c3c34b558786 0x1d3c4a28aa895bf 0x1e1c0bf8ade9553 0x2a3a56fc7150e9e)))) (q (q (q (w 0x2a3e3c38adf1552 0x2a3a56fc8610f25 0x12c45504a6594ca 0x2d8e02d878f151f) (w 0x2dbe5b4846b1679 0x1ccc37d867b1551 0x2aa620d84530b7a 0x13f426484531546)) (q (w 0x131c24b8b6f0f26 0x1a8c1a984b10f32 0x2cf2551c7870f2a 0x2d525a5c3531696) (w 0x1bc423d8b5591ea 0xaf455485bd025a 0x12c420d84530e66 0x1bc45aa8aa49553))) (q (q (w 0x13f443a85bd099a 0x21d63cc87950f26 0x1e5a5aac1f30a65 0x1e3c3cd85cb1546) (w 0xbba551cb6300b6 0x2dde1838b7583e6 0x16c3c784b10991 0x21d415188d696f3)) (q (w 0x1e4c1ad8b790836 0x1e3455184c716de 0x1e5c35183530962 0x16c3c7879b0b96) (w 0xe04260487596c6 0x2a8e35184b11696 0xd6c27e8aa90981 0x1a8c3c68aa30f26)))))) (q (q (q (q (q (w 0x1e543c385cb0f2e 0x12c45ae879916c6 0x17343c2805b0f1e 0x16644354aa38f36) (w 0x1b141d787730d3a 0x1e4c1ad8ac3099e 0x1b2442b8aa316de 0x2994338867511ea)) (q (w 0x1e343cc87890f22 0x172c3cb86a306a6 0x1e5402d878f0f36 0x21d4522887516c6) (w 0x16c3c78b630f2a 0x21d625984c68d3b 0x1322522c9dd0985 0x172c3cb4aa3887e))) (q (q (w 0x10fc58a4aa98f36 0x1e3c34e8aa90d46 0x12cc2644b4b80b6 0x1a7455486a3087e) (w 0x2c5a5b1c05b0f1e 0x173437287850262 0x19c42a886c916f6 0xd845238a2b0f26)) (q (w 0x103c209874f06b2 0x1e6c3cc83d3092e 0x1a8c21f87870966 0x2d8c0b2869d1552) (w 0x291e02d878f1696 0x13341ac83611585 0x1e641e98aa5081e 0x19c43648ac386a6)))) (q (q (q (w 0x2d8c523879514ca 0x1e6455486a3087e 0x16c3c7869d0966 0x1b2c5508ac2948f) (w 0x104c06a81610c4e 0x67c38a807f07a6 0x1a8c21f8b6302ca 0x1a742598a471552)) (q (w 0x23b434ec05b0f1e 0x2ca2523c05b0f1e 0xd5434e8a658a86 0x238e02d878f11c6) (w 0x1bca383c05b0e0d 0xaf458980db15ee 0x1ccc34e81650f0e 0x16c3c788e308a6))) (q (q (w 0x1e6452387070836 0x16ac50746f38f2e 0x173c3c286f30616 0x1e5c02d878f0d3a) (w 0x1bce3c688e306a6 0x238c379843f0981 0x1e3c24a805b0f1e 0x1e3c258869d00b6)) (q (w 0x99414d46f380b6 0x1e3c2588a468e0f 0x16c53748e380b6 0x26464c88322948f) (w 0x1a745238ab10981 0x16c3c786f30d46 0x16c564878e948f 0x16f40cf88ca94df))))) (q (q (q (q (w 0x23d403f86f10e2a 0x13f41ad8a9d127a 0x1e5420d80db02ca 0x1e343cc88e3148e) (w 0x29bc2298733087e 0x16c3c786f30d46 0x29bc1bd838115be 0x16c3c786f30d46)) (q (w 0x16c3c7869d092a 0x127c24d835680b7 0x1bce583852a8d3b 0x1e662ab853d1559) (w 0x22ba465c363082d 0x24241da87950a1a 0x24f6162832e91c7 0x742523c2570ad5))) (q (q (w 0x29be27a84f3006e 0xbba54ec41b0b8d 0x14fc2b34aa98bd2 0xf1c07084089587) (w 0x2bde2868356878f 0x2c1e222843b06ad 0x2a5a58bc0f512fd 0xd5a54bc4f306f6)) (q (w 0xcd25a5c457089e 0xfe44f14b638592 0x171a5b7c5071532 0x2adc23c4b798b5a) (w 0x15144ad85f0956f 0x2e0616485c896f7 0x17c25c1c2fb0645 0xe345214b85862e)))) (q (q (q (w 0x151418785f09487 0x17c41738530970f 0x2e261c68a090a86 0x2e2e17780c704dd) (w 0x2e1c3c24b8d85d6 0x1e5c2e5879b0b9e 0x1e6c3c7878b11c6 0x238e02d87970b96)) (q (w 0x2e2652185f51711 0x17dc5c7c55709a5 0x26e43cd4b919712 0x238c25887970b96) (w 0x27842208b189727 0x16c3c588e31726 0x2e4e2a0856691c7 0x10525cac2630541))) (q (q (w 0x171c14f83ef09de 0x2e5e16380f10b92 0x2e662a283190be1 0x103a5cdc4fb115d) (w 0xf4c25a86a906fa 0x2e761ec85908d53 0x15ba5cfc9091525 0x17ba5d0c54d04aa)) (q (w 0x3640ae4ba3841e 0xe7c1cd8478974b 0x2ea624e8a92974f 0xf4c25a8ba7160d) (w 0x2eb613282ec9757 0x1e545c9c5511725 0x2eac5d44baf9492 0xd6c56f4ba9960e))))))))) (q (q (q (q (q (q (q (q (w 0x19fc2674adf86b2 0xe340f9852e8cff 0x14342a8870502a6 0x1e6c2e6878514ce) (w 0x1c164ad82ee82a7 0x2eba533c06f0131 0x16c471878f02a6 0x2eae2a585ec82a7)) (q (w 0x2d8629e855116c1 0x24241ab85491525 0x2d843ca4baf87a2 0x54e0a9878f1492) (w 0x2a1a524c307065d 0x10844b84b6184ca 0x13940278119003e 0x1b245108161080e))) (q (q (w 0x2ec606d883f11ea 0x28ac1518b611409 0x1e1c3998bb10ce2 0xee438a819f0336) (w 0x125c1ad874f075e 0x1324260878d02ca 0x17343c284b10d52 0x1e4427d850b0f26)) (q (w 0x11441b7876b0f12 0x16c0a988e30d46 0x46457146a98f36 0x57400f84cf009e) (w 0x35427284e102c2 0xf4c41a841306b2 0x2b7c5d847858ae2 0x17842af87850f1a)))) (q (q (q (w 0x19cc41f86c90e12 0x1e1c4a28a2b0ce2 0x66c0cf874f0e66 0x130438a8165092e) (w 0x1e4c1d783b90992 0x164c15184b1152a 0x1e4435485c30b92 0x11441b7876b0f12)) (q (w 0x16c0a988e30d46 0x14345c9455f8f36 0x238c351855f0f2a 0x2b222afc05b02a6) (w 0x1a8c228855f0906 0x157e02d815311c6 0x238c35184511371 0x16e2af815300b6))) (q (q (w 0x16e02d84b102a5 0x27aa0a9c5491695 0x7522afc3530b4e 0x15142f646a38a0e) (w 0x1c562a08b708d53 0x29ba399c4271611 0xd5a3a7c5c9058e 0x2b723b5c9091642)) (q (w 0x11f23c2c15f0236 0x29941ab47918d3a 0x2ac450184588f27 0x3540b044598a7a) (w 0x21a643484ba8f2b 0x138a11fc23f0c09 0xbaa471c4ff0376 0x39c0b049458616))))) (q (q (q (q (w 0x29961628330940b 0x2b7634386eb0b39 0x275256fc3d30b11 0x9441994b098732) (w 0x29825c9c30b1643 0x3cc2094bb18262 0x168c2c44bb387ae 0xf640978480976b)) (q (w 0x2ee61e88588976f 0x14f45588a0306ad 0x2ef613482f29777 0x1d3a5dfc53d0ad5) (w 0x1baa3a7c5f50a0e 0x15245944bc18d0e 0x158c1934b2986aa 0x2f0e42b86710b7a))) (q (q (w 0x28ba5e2c2810b71 0x124c55b4bc78b2a 0x1e4a5e4c9e10882 0x36451447938946) (w 0x2f3606583da9797 0x15242f585bf0acd 0x16fe1fa85ac8a93 0x133c2704bcf8b8a)) (q (w 0x2f4e268858a97a3 0x4a5eac4cd09c5 0xbba062c033018a 0xf8c31c4bd783ee) (w 0x4fc09e81dd072e 0x2f661dc87168c73 0x1eb45edc3b50f4d 0x29ce2468a7297bb)))) (q (q (q (w 0x246a5efc3b50f59 0x1c5a5f0c303091a 0xaf43d84be3876e 0x2f9e0fc82f297cb) (w 0x1e725f4c4d10a65 0xaf44634beb8b9a 0x213410e4bed886a 0x47c090860297df)) (q (w 0xae4180832297e3 0x2fd611985fc97e7 0x6ca5fbc529045d 0x4b41774bf98466) (w 0xfd41f5858897f7 0x2ff60fc82ee87d7 0xfaa5ffc4d30a65 0x9241154c0189a2))) (q (q (w 0x273e1f989ce9807 0x301623e80c908f1 0x118249dc0db1275 0x9f222ec45d06a6) (w 0x944570427d9782 0x2f0613482ec88c3 0x2bae11c84fd15d5 0x1e8c47e889b1739)) (q (w 0xbbc06382ea980f 0x302e35a84ba9813 0x1bac13085cd0b3d 0x204232bc2770cae) (w 0x17342e587bd04ca 0x18ac22487408dd7 0x242423d4c0d855a 0x30460da821e981f)))))) (q (q (q (q (q (w 0x13e427d81b50c1d 0x9242b544f389e6 0xd5c1f9847a9827 0x305e14c82f2982b) (w 0x4a473c8e7064d 0x9ac2c84c198186 0x30761bd836a9837 0xf5460fc4190826)) (q (w 0x308e42b85b89843 0x1642612c3b90e45 0xf4c60d4c2787a6 0x305650f8c149853) (w 0x1eea615c1cb053d 0x30b617a82fb05da 0x13e2473c2ad11cd 0x5fc19241d183a2))) (q (q (w 0x30343d34c2f85f2 0x30c6250875a981b 0x17f2619c23b0e31 0x213410d4c358c7e) (w 0x30e61298a48986f 0x30ee1c0837d082d 0x30f633888e10515 0x2aea61fc4770831)) (q (w 0x15443794abb8a46 0x310e2f385ac9883 0x106420980311839 0xbc01884f8983b) (w 0x104c1b08c14988b 0x25ea60ac9230832 0xfb423e4c478472 0x25ca624cabd07b6)))) (q (q (q (w 0xfb41ed4c4b83ce 0x313e0df880c989b 0x31461ab83d1181d 0xd4c24c8b05181d) (w 0x153c2f84b059366 0x13be27781d498a7 0x14c262ac50d0acd 0x17ac2f6846b05c6)) (q (w 0x268e2f489a298af 0x316629985f508f9 0x316e28c84710bed 0x268c2f782e518b1) (w 0x17dc23285ee9347 0x316c4d1851b05c6 0x1624065826b18ae 0x14ca4d1c5a10b16))) (q (q (w 0x1c6262bc52d0736 0xed43e84c598772 0x317e1c0851098bb 0x1e9a630c3b50fad) (w 0x318e1da8c4f989e 0xc0c11c80e7117d 0x20543ae87d10ffa 0x24ea632c80f0f4e)) (q (w 0x39c2024c6786b6 0x31ae181875c98d3 0x1c6a636cc5d0fad 0x11f2637c7d102ee) (w 0x31c6258838d0926 0x31c417485470a61 0x9ac1a289e1071a 0x31ce2c4858b0196))))) (q (q (q (q (w 0xe342a381f30a61 0xd14065826b06ae 0x1dc07d803898eb 0x100c35386950756) (w 0x1ff207dc41b06b6 0x31e64018c77876a 0x23a439940fb81f6 0x20343d5874301ba)) (q (w 0x74c07d87339002 0xe3c2fb80130ab2 0xd1412c838908e2 0x3ee06582a30786) (w 0x19945ee865f00b5 0x106c1ad84030d56 0x2d542ac873318f2 0xdec22b838301f6))) (q (q (w 0x9641e98c7318ea 0x9ac15183eb0786 0x16240658c5f0b8a 0xed441040fb8b16) (w 0x1f0c08e87628cbf 0x31ce2e688148e67 0x123425d4c758f7a 0x155c2388b4898f7)) (q (w 0x252a63ec589152a 0x31f407d4c7f81b2 0x11c45aa826a81f7 0x32c07d8aa10aa2) (w 0x14b207dc58b0b12 0x31ba63ec5510a82 0x59405188999132 0x1eb4502880298df)))) (q (q (q (w 0x19dc41f86e30aca 0x28a2640c3270ce2 0x316c2c44c8381ce 0x31b4386894a98b7) (w 0x316c2964c8598de 0x32c13581f30a66 0xbba62dc58b0b12 0x844106853108ee)) (q (w 0x22c6424c8783e6 0x321606a802d013a 0x5843cf80e70f9d 0x322633d862d0646) (w 0x322e410835b0755 0x322434c83b51006 0x43403b816518ca 0x200a01ccc850072))) (q (q (w 0x1b3401c4c85876a 0xbd4186820700b6 0xbbc26080130596 0x11dc235838f16ee) (w 0xd140f982a30712 0xe60e980cb04d6 0xed40e9cc830f59 0x1f3c11c8c809913)) (q (w 0x32066378c891006 0x31966408c6f18c9 0x32063d38c830ff9 0x32041da81d31005) (w 0xa8c632833302ca 0x130402d808b00b6 0x82c177846d025a 0xe42988535041e))))))) (q (q (q (q (q (q (w 0xdf41c28adf190e 0x15642ab89eb06a6 0x7cc63e8c5b0bea 0x171c2e1826b09f6) (w 0x32c12c89a301f6 0xbba01cc58b0b12 0x180432140fb841e 0x1cac12587d883a7)) (q (w 0x8942ad81d693d7 0x1745854c5b8456 0x1c62585c22b044e 0x30245854c65876e) (w 0x321e0f58c8185de 0x32262f683f90b55 0x32360e480ed0541 0x16ba647c5551825))) (q (q (w 0x89a648c58b15ae 0x21a42dd4c938aaa 0x32561db871a90d3 0x325e179820105d9) (w 0xda264cc0cb0901 0x134427c4c9b96d6 0x1f541ad87ce993b 0x328626884f4993f)) (q (w 0xc3c2a28c89170d 0x328e36484e29913 0x2e32652c26f05d5 0x26c42d54ca7861e) (w 0x2e8e5d185ea9363 0x32a638c83b70f79 0x323a655c1ef045d 0x15142964cad8a96)))) (q (q (q (w 0x32c62ac81ef195f 0x32ce0f589a905dd 0x1f0a2d4c9b10b51 0x14f42b449b198b2) (w 0x32de4ee84c8996b 0x1ca265cc3d7183d 0x155c27b4cbb876a 0x17062e0856e997b)) (q (w 0xbba65fc3b70e59 0x16842f64cc180be 0x33162a8856c9987 0x1d02663c0610dc9) (w 0x15644424cc9876e 0x33360fc85329997 0x1c82667cc25101d 0xedc65d4cd1876e))) (q (q (w 0x3da669cccf1977 0x8b266ac41314ea 0xc8266bcc45039a 0xcc1164c3d987a) (w 0x30642fa8cd9805a 0x300a66dc29f0536 0x7bc63e4c038ab2 0x171462f85c699bb)) (q (w 0xd4c28885c899bf 0x337e66f85ad07ea 0x33861c7812b08f9 0x89a671c1650991) (w 0x33962fa82050416 0x8e4673c4fd0ac9 0x33ae0cf84c899d3 0xcba676c31117f5))))) (q (q (q (q (w 0x154c4d64cef8616 0x15be286856e935b 0x15a628385530ad1 0x11ea678c0650265) (w 0xdec4304cf3825a 0x12d460a4cf58702 0x2b462158ad0982b 0x33de29f850906ad)) (q (w 0x292267cc50b06ad 0xb1414d4cfb858a 0x25664ac878e99fb 0x33fe3e3842b0e6d) (w 0x34063d8842b0e69 0x1722681c20f0ad5 0x10ac3a04d05858a 0x109c4094d07884a))) (q (q (w 0x1cfa684cd070e92 0x9c2685c7fd086a 0x201a686c5850196 0x204a684cd091a16) (w 0xe1404e4cbf997e 0x103c1be83569a1f 0x13044e6846d0926 0x156c49f49cd8962)) (q (w 0x103c1be8a7e927f 0x1d1c21388109a23 0x34561da87449a27 0x345e1228315065d) (w 0x9c268cc05f044d 0x346e14f829b0186 0x228268ec5590bed 0x346411648a183f6)))) (q (q (q (w 0x347e51b84c89a33 0x17225d2c1671749 0x17da690c40f06fa 0x120c23d4d238ab6) (w 0x349e24b88b09a4b 0x273a694c4a71a3d 0xd1406249cf887e 0x310e1fc8c42818b)) (q (w 0x1aba41ac4b51069 0x156449246af8aa2 0x2ab62a98aac924b 0x2c22683cd071a15) (w 0x169455f4b098686 0x195e2bb8656957f 0x32d2601c1ef1805 0xc6c6064cb58aa2))) (q (q (w 0x22862ac88a0981b 0x225a685c4451a41 0x136c56e48978016 0x2ebe1a28bae95bb) (w 0x2e5a5f0c18317c1 0x1544561443b8876 0x14de26c85369587 0x2f225cbc5550bed)) (q (w 0x12c454d4bc98896 0x2e2624e8b889537 0x2e425f6c18917d9 0x12c45e44b91893a) (w 0x20540b687689793 0x2c9e0168b269a43 0x34ae00380090265 0xda2696c24f0ad9)))))) (q (q (q (q (q (w 0x129643084d1094a 0x1cba697c2cf065d 0xedc3884d31876e 0x1a964f086a49a67) (w 0x34d6007801111a1 0x8b269bc35b09c9 0x34ee03b8d39836a 0x1c9a69ec6c7099d)) (q (w 0xd6c4134d3f876e 0x350e2aa856a9a83 0x4a6a2c02d053d 0x7b669a826703da) (w 0x145269ac0631615 0x1cb228ac4f516d6 0xed44064d478772 0x209c27e88329a93))) (q (q (w 0x35360ff89289a97 0x20ba281cb530a05 0x13e25a9c82309fa 0x30407b4c9b9936) (w 0x35460f78c929a9f 0x33ea6a9c4b108f9 0x3041764d5584a6 0x3566078829c9aaf)) (q (w 0x32426adc5510ad5 0x16a45d54d5d84ca 0x8141754d5f8a96 0x358e24a85f09ac3) (w 0x14da6b2c4a713b9 0xee439543bf877e 0x29226b3c8290a6f 0xfbc2d64d69848a)))) (q (q (q (w 0x35ae1dc872e87df 0x1e92336c6310cd9 0x13f42dc4d019a02 0x4bc64c82ec9adb) (w 0x7e42ac8c809933 0xd1c1a18b549adf 0x35c61e98a7496ab 0x35ce08d81190c05)) (q (w 0x10226bac12d08f9 0xe3c55e4d7794ba 0x35ee18682ee9af3 0x14c26bec08f045d) (w 0xbaa5c7c52f171e 0xd414f4d7f84ca 0x1c1c019829c9b03 0x16a42f64d8384ca))) (q (q (w 0x248c1bd89d49b0b 0x32224eac4130832 0x361e18381f31afe 0x362612c82f505d5) (w 0x362e2d383f30b8d 0x35126c6c0ed0221 0x115407c4d45805e 0x364613285ac9b1f)) (q (w 0xa726c9c5590a65 0xf0c6924d9581e6 0x365e294847e9a4b 0x2c2a5e7cbcf1a09) (w 0x2a042e44d05825e 0x17142df85c89b33 0x10ac06e860e9b37 0x97c146460f856a))))) (q (q (q (q (w 0x18c03386e49b3b 0x367e0f58c0880cf 0x213610e884d0641 0xcba423c847043d) (w 0x17126d0c31504a6 0x2c342824da38b42 0x2c362a98a6e8a0b 0x17b26d2c5511319)) (q (w 0x36439f4da78616 0x17042f64da981ce 0x14f418a82531b42 0x18260df86088b83) (w 0x5f60c0817d0e1d 0x36ae39b80db0f75 0x36a439a80db0f49 0x5bc0b987229b5b))) (q (q (w 0x36c60df89509b5f 0x36ce3d881bf1049 0xf4c50f89d508f5 0xe0441a4db5896a) (w 0x13ac688437d86fa 0xd5c5848a0b106a 0x287c4d986e506fa 0x13ae1e984b508f6)) (q (w 0x233600588cd11b9 0xd6c6dbc08b0755 0x36ee073828e9b73 0x23ea6dec11d1749) (w 0x30dc1904dbf81ce 0x15ce2b984e2986f 0x35fa657c1f3195d 0xe240ed4dc183e6)))) (q (q (q (w 0x370e1ad8db909ce 0xc8a6e2c2390649 0xa426e3c2ad02e2 0x4a6e4c0ad04ba) (w 0x25426e5c0eb01de 0x172c4084dcd8116 0x36ea6e8c8151b9f 0x1f44a54dd38cca)) (q (w 0x39c3fe4dd5846e 0x19643764dd7896a 0x1d6c25085ee8cb3 0x20dc3eb4dd99012) (w 0x5c43a148379382 0x376e12583329383 0x37761758293044d 0xd1c1a2834f1549))) (q (q (w 0x3786132858c9bbf 0x291a6f1c0c30825 0x57a523c5510a7a 0x12143434de580fa) (w 0x37a615e8b329bcf 0xc826f5c3010c09 0x7e4676485990b2 0x37be02881e89bdb)) (q (w 0x37c624484850d11 0x37be10d8def043d 0xa7a6f3c4891bcd 0x23126f9c1cf01da) (w 0xaa43024df58262 0x7f44894df78566 0x71c00081e89227 0x37ee076810e9bf3)))))))) (q (q (q (q (q (q (q (w 0x37c26fec1fb0455 0x12343ad4dff8c06 0x380e045815e9c03 0x14e4302859b0bc1) (w 0x12ec1d6842d0d12 0x1ae41d886730e12 0x4842fc4e058cf2 0x382628385c49c0f)) (q (w 0x1d6a705c4550b8d 0x15046094e0d823a 0x14fc1c6852e9827 0x38465738d1e9c1f) (w 0x5ac3fe87210eb6 0x1f840b2817902ea 0x1ff2709c1710e7e 0x17343dd4e15876e))) (q (q (w 0x38660da82909c2f 0x8b2570c18f15c1 0x65c4584e1b80ee 0x4743ad8e1d892e) (w 0x38861228ae09c3f 0x1cfa711c3c10ff9 0x5b40b9875b1c42 0x389e71187209c4b)) (q (w 0x371a714c5090ad9 0x1cfc6d682ad133e 0x38c2fc499f8f4a 0x2d361258b4c9c57) (w 0x200a70ace150e41 0x16842e38cc302a6 0xc9415189050482 0x54e3e787e10646)))) (q (q (q (w 0x25d2716c24912d1 0xc6440449758b26 0x15545df4e2f9c2e 0x38ce70b88091c63) (w 0x1ff40c687211c5a 0x1ff439089690322 0x1c82716c191031a 0x38de4018e358772)) (q (w 0x128471cc20b0be1 0x38ee70b88090632 0x15aa71eca370989 0x2f4c4004e3f8bd2) (w 0x150c5a54bd389fa 0x150c2588e3c9c83 0x17c463c8e3d8fc2 0x1a22721ce171012))) (q (q (w 0x12847214e45885a 0x38b471d8e2f1c66 0x25c2716ce171012 0x38c02683bd07c6) (w 0x57c1dd891b01be 0x1ffc3ef87fd1476 0x4fc338883f0eea 0x19cc310811d027a)) (q (w 0x120c24a82f9064a 0x81c12488031c72 0x1f3c70b88090f4a 0x8c43dd8e2d0eb6) (w 0xef62a18ac68777 0x2b1e70b89931011 0x15542f2c5e50ad5 0x38bc71f8ac69c5f))))) (q (q (q (q (w 0x38be2aa8e171012 0x17962aa85e5158d 0x2b1e1dd8e2f18f1 0xc94338883f1521) (w 0x2b1c0cd87210482 0x4741dd8e2f1006 0x1f3c716875b05f2 0x38c463c4ac78f76)) (q (w 0x38e601781d69c5f 0x2a4441f867102a5 0x2b1c717819b0e42 0x1f3c17c8e171012) (w 0x1eec716875b023a 0x38cc64241538776 0x38f42f54ac78ffa 0x57a719ce171012))) (q (q (w 0x2bbc3384e3b907e 0x168448283231352 0x1f3c17c8e171012 0x2bbe3dd875b023a) (w 0x202457784951c65 0x38b42ac8ac71c2e 0x17c2563c1530776 0x2b1c71784951c7a)) (q (w 0x385c40483bb02a6 0x16e44c7856482a7 0xb740ae43bb89fa 0x19c44cf898f907e) (w 0x1cfc1568dad0646 0xb544f9499f8f4a 0xb644f9c15d0c4e 0x1e94156899f158f)))) (q (q (q (w 0x1f3c0a9873f1b5a 0x19c46e341538f76 0x644263499f907e 0x2012716c4a915df) (w 0x14f42b44e2f8b9e 0x38f671787ba9c67 0x54e3dd81531c5d 0x11ea71fc1910995)) (q (w 0x12c43fe4e438962 0x54c0bc8e131c8f 0x164c4c941538f9e 0x392e2d085ee9c93) (w 0x31e2726c24502a5 0x385c4048e4d0bca 0xb3c0cc89968bcb 0x17c42a588030ffa))) (q (q (w 0xcbc1998e171012 0x179672685e502a6 0x20224cbca7b0b79 0x29ee0a98e17062a) (w 0x29ec199819d1a5d 0x17962f281531c9a 0x20242f48d4318f1 0x17a62f28e4d1c2e)) (q (w 0x1af43168dbd1861 0x1e9439f8d090976 0x25a2618c7fd0906 0x30c40cc87211c62) (w 0x1eec71285e90666 0x39340a98e171012 0x202424a87fd0bca 0x38ba2f2c5e51c2e)))))) (q (q (q (q (q (w 0x17943dd8a7b1c96 0x31e22f4ce171012 0x20240a985e50b82 0x385c40484951c2e) (w 0x151466141538bd2 0x17a62e788050bcb 0xd5a4b4c4cf09cd 0x255e2b58957073e)) (q (w 0x1eec53dc5cd1011 0xacc0db828a9863 0x133c0f084e298f3 0x180c2fc86c70bfa) (w 0x86c1108083010e 0xa240b145f9837e 0x47c70342898442 0x381e06f8e2a9a87))) (q (q (w 0x138a70bc64b0441 0x6dc4fa4e25899e 0x238a715c1e7037a 0x9744fa86031a7a) (w 0x129c4f084c891c7 0xb6c2fc4d3d898e 0x1b2444e825b04ba 0x173c338886511c2)) (q (w 0x1f7c0df81790646 0x17e63ff87750ffa 0x200c718c53d1ab5 0x393e11882391c9b) (w 0x24142fc4e518642 0x17e63d287cf100e 0x2292729ccb51005 0x54c3c681790116)))) (q (q (q (w 0x32d2452c7cf0ffa 0x8e44018baf0a1a 0xa8c6d14e558462 0x19c42718e5109f6) (w 0x86c32488650d96 0x96416d858d1caa 0x13342d087a5037e 0x17e42e788051346)) (q (w 0x54c3c68c310f9e 0x14345cf4e558f76 0x8e4401853d196a 0x2e7a72bc7e10462) (w 0x2e7e22b8b4b0a86 0xa8c15688770e7e 0x201472a8e57187a 0x1f840df85f90b9e))) (q (q (w 0x54c3c687a50f76 0x15aa2fcc7cf1862 0xb6c4524d4d9a9a 0x1e9444e87bb05ba) (w 0x201c728867111c2 0x1e3461887cf120a 0x16945dc48a582a6 0x2ee60da8b6b06ae)) (q (w 0x155c2688a43114a 0x1eec3f085cf100a 0x22962fc88011862 0x2014728c4d11345) (w 0x17e440088a50b9e 0x167a2fccc310f76 0x25d427a48a587ca 0x39562ab84d10b16))))) (q (q (q (q (w 0x6fc67489e91139 0x2116422889c93d3 0x155c2688b6b036a 0xd5c11c89e91002) (w 0x14d429e85431006 0x12842f785f10b4a 0x173c16a82d7100a 0x1e343d287e1100e)) (q (w 0x1d6c17a8c3102a6 0x1f3c3dd85f905f2 0x37642d0880493d3 0xbd417c89e90b9e) (w 0x174c3dd87cf0bf2 0x13f472945f99862 0x87c272823109f6 0x39324f4c01d004a))) (q (q (w 0x8c404189f5046a 0x1f7c110821b003a 0x33a60df87750ffe 0x1394267802515c5) (w 0x1ba42cf402589c6 0x16f4267842d0d0a 0x32d2571c4e30b72 0x13ec27e880304a6)) (q (w 0x215c3658ae29bb3 0x6fc674828e9c9b 0x21ec3788ae299d3 0x1924674866111c2) (w 0x6fc40385d31c9a 0x21c4fa4ce984b6 0x1ffc3ef82210106 0x393640382b30eea)))) (q (q (q (w 0xd7c300808302c5 0x138c27284cf0d8a 0x192432686cb0c16 0x6fc3ba87df1c9a) (w 0x33a414382dd04ba 0x17e42e78dd905b6 0x54c3c68c310ffa 0x33a63d288070f76)) (q (w 0xb84110802117e1 0x162a726c7750fbe 0x1f7c01280a504d6 0x138c26688050eea) (w 0x54c3c687a5037e 0xd7c05c86009ca7 0x39340f382df1ca6 0x1b14363869f0792))) (q (q (w 0x133c2c9842d0506 0x13942dc85bd15c6 0x21ec33486f109c6 0x198432e88e10c96) (w 0x174c3ba87df0516 0x1e343d281bf0ffa 0x1eec2e78dd902a6 0x33a461885f9100e)) (q (w 0xa440ab82e08173 0x138c36886650c1a 0x8846fb86c7099e 0xa0e0df87750ffe) (w 0xa446e481210049 0x19a446486cb05c2 0x1f7c14186470c92 0x87a012c1bf0eea))))))) (q (q (q (q (q (q (w 0x381c14842838462 0x133c27186d10cca 0x79c6fb85fd0d8e 0x2e415482b3004a) (w 0x1f7c0df8dd919d2 0x1e343d287750ffe 0x201c2fc8c3102a6 0x200a012c7bb0b9e)) (q (w 0x1e3411a8a6f0a12 0x20c00e89f48173 0x1dd43ff87df051e 0x1c840cc80a086bf) (w 0x1cfc430823b06fe 0x16e44bb84fb0a02 0x1b5c1af88e10de2 0x1dc11880b90c0a))) (q (q (w 0x1dd43ff82210436 0x200426885570f1a 0x2e61b787a504b6 0x215c2dc84fb14dd) (w 0x290c1ab80b90c92 0x20043f084d10aae 0x96e043878c8173 0x88412d808313e9)) (q (w 0x1eec3ba87ff0fbe 0x96e0a9878d0f4a 0x182c1afc08b02c5 0xacc143825b0c9a) (w 0x162c56b85930172 0x1e9412c82dd05b6 0x1ff461881530f1a 0x173c402880109a2)))) (q (q (q (w 0x1e3205cc5f90f76 0x2634642425b8116 0x155c3fe822103ca 0xa1e2e7880509a2) (w 0x1f7c1708d430bf9 0x37c62587750ffe 0xa2c14882a901c6 0x192433488c918f2)) (q (w 0x1f7c05c82870c8e 0x1e343d287750ffe 0x200412d88071862 0x2ee40a987bb004a) (w 0x20042ab84d11486 0x1f842e78805004a 0x1802012cc310f76 0x17a205cc0870106))) (q (q (w 0x17046424287862a 0x17e43fe8c31004a 0x15c46ec8e24804b 0xf26065826a86ff) (w 0x24241ab85a50bdd 0x1bc45e28ae28bd3 0xa2c33088e110f6 0x37c00e86008c1b)) (q (w 0x199411082910106 0x1b1c1bf86d10c9e 0xaa41598df70366 0x1f7c0df8dd90c1a) (w 0x174c3d287750ffe 0x12845cc40df900a 0x229c0b6875b06ff 0x2dac2f4460d8ffa))))) (q (q (q (q (w 0x290c12d860d036a 0x37c400855709a2 0x30c40a9878d0fc2 0xb5417a85f90ffa) (w 0x173c402802505ae 0xa1c40340258f76 0x30c43dd85f9004a 0x238c4f4828e804b)) (q (w 0x79c43288e10d92 0x393c1908c370ce2 0x6fc3ba87ff0fbe 0x393c42c8e5481bf) (w 0x17a61298e3083cf 0x79a2fcc3f312ad 0x37c61b8801036a 0x173c402825905b6))) (q (q (w 0x2a5440040df9c9e 0x1e343d281bf03cf 0x183601284b102a6 0x37e72780df1879) (w 0x37c16a82d71089 0x1e9440389050c1a 0x30c43dd87cf1c9e 0x2a4a06fc1530f1a)) (q (w 0x201406f89a3149a 0x12c461884950b9e 0x87206fc0250f76 0x8ec6de860d9122) (w 0x1c8439f875b00fa 0x191e0cf819d032e 0x16ec2de859317a5 0x96c144465d900a)))) (q (q (q (w 0x197437d864f0c5a 0xb6c32384c50836 0x54c3c687a504b2 0x17a440184b1092a) (w 0x37c70f88070b9e 0xa263dd8c31004a 0x1c8439f807d02b1 0x22c40b2819f033a)) (q (w 0x54c3c687a50512 0x37c70f8807092a 0xad43dd8c31004a 0x22d439f87a5100e) (w 0xa1c618802501be 0x963dd8c3101be 0x14ba06fc24f0ad5 0x82c297415383de))) (q (q (w 0x153457b428783fe 0xa7a144c56b0ada 0x19c406a88651822 0x30622a6c325117e) (w 0x30ac14d8d1919b2 0x346466d45e98396 0x1976357876a8c8f 0x1b5e43b8c5f1b45)) (q (w 0x368c7258381165d 0x954668484590ee 0x1ff4642853d0ad6 0x8046af48599862) (w 0x238e0da84e4914f 0x38c24f4c2071c61 0x12842f849f58462 0x142c22b85c8949b)))))) (q (q (q (q (q (w 0x15446424ad7858e 0x1cfa42cc8590ffa 0xbe415e875b1c5a 0x2e72571c325064e) (w 0x393c5714af784ce 0x13f44fb8ce695c7 0x2cbe385885893ef 0x2e76507899d0981)) (q (w 0xaf4263819b0e7d 0x1b8c1dc83bb0e42 0x200433a867710ae 0x201c2fa855715c6) (w 0x154440185590f1a 0x216424a8b2f0f76 0x131a1ddc7cf1862 0x393c3c64ae38336))) (q (q (w 0x2cbc3e783bb0ab2 0x146455b43bb9862 0x16845d14b2f8b4e 0x1eec2e788051773) (w 0x216461883bb092a 0x29e642c8a790777 0x29e25e2c5cb1009 0x1d6a53cc8590962)) (q (w 0x30c453c84a902d6 0xeee1dd88590f9e 0xc54590485988c2 0x1f6444e87ae94f3) (w 0x1f7411b883c97a7 0x30de15783229823 0x246a61ec7dd0f66 0xabc3a84c4b846e)))) (q (q (q (w 0x2b3e567826098bf 0x44263cc5d5145d 0x28143cf4cd98052 0x33a627d8ad299b7) (w 0x8724c5c2371315 0x8624c0c3251302 0xbbc14f81e5036a 0x58417a811701aa)) (q (w 0x193c316832502be 0x72432342198cf6 0x1dc45f46478016 0x4b40ff8d7a9a87) (w 0x37262e587d89b7b 0x16ec19185df0975 0x215c33886b50bbf 0x177a6ecc627107e))) (q (q (w 0x238435c86710de2 0x34ec6dd45df8cc6 0x172c3954d3b940a 0x15ac1028d7a9bef) (w 0x36f409683b50e52 0x36ea6dec3b7034e 0xc341764e1f91f2 0x35ee0968d7a9c4b)) (q (w 0x2a2c25d81390645 0x238430586b90ce2 0x172c3d74e2d8cc6 0xabc47e812f177a) (w 0x2f4c6ef889a9c9b 0xbcc17a8259178e 0x45c0af4bd385de 0x39346ec85df17a6))))) (q (q (q (q (w 0x1dc047808d036a 0x91c0f5822b044e 0x39360da8cca97a7 0x20b25e9c42517a5) (w 0x13ec2b182310ada 0x215c33885bd064e 0x394e0ae8627107e 0x20fc47a8b571409)) (q (w 0xbb417a8c3d0ce2 0xa3412c8e53022e 0x1da415780e71c5a 0x10945e98b578f66) (w 0x281403b896a97a7 0x12ec11886bd0c5a 0x20cc24687b117c2 0x306405e81109c5b))) (q (q (w 0x23c04680970dfa 0x39563fb8c971966 0x2a2c0448d7314b5 0x1dfc40e87f5140a) (w 0x38b420d8e549caf 0x36f40c68bd30ece 0xe5c43c4e5582ca 0x188472a8117027e)) (q (w 0xaac1528e570c4a 0x1ec43bf881d0fea 0x108c4198303091a 0x2f4c3b38e2d083a) (w 0x21e60b28dbd031a 0x93c716c3b51055 0x19c441f88e11a76 0x1d9c3d888791456)))) (q (q (q (w 0x6340b28bd31066 0xf7455248799b7a 0x172c1e587d909a2 0x846b986a1193e) (w 0x31a420381190786 0x18b447a8a051516 0x39c25d86bd0d6a 0x1d543cf8425091a)) (q (w 0x1dc43e587dd0fb6 0x46c30043dd87fe 0x5840af80e501c2 0x6cc316808b1a77) (w 0x12ec11982b90d7a 0x1d442468be114e6 0x10943d4876d0f42 0x1430e81229cab))) (q (q (w 0x6f404180b30c3b 0x5840ae87570e9a 0x177c5398dbb051a 0x395415780e71bb2) (w 0x96464b45df884a 0x2d5a72ac28d022e 0x2d5e16984250bbe 0x281454581190171)) (q (w 0xa9435e8bf90c5a 0x12345f08a730976 0x39660458a049caf 0xe542f085cb0b39) (w 0x2fe430286870dda 0x28ac2cec2ab054a 0x20fc3848671064a 0x108c20e8e590c4a)))))))))) (q (q (q (q (w 0x1ec424683031cae 0x20743bf88330ece 0x21e402d8b570fea 0x36f40c6816507ba) (w 0x21e609882f28ddb 0x23472bc2470455 0x397637a8e5b83ee 0x99436e808d1965)) (q (w 0xba41154e5f992e 0x57c06a8077053a 0x172c72f811702ba 0x12ec11886bd0c5a) (w 0x255472e848d17c2 0x396c4674e5d9112 0x22244aa84251cba 0x397e06a8b1c9cbb))) (q (q (w 0x222472e8e5b0df9 0x172c3b24e5b92aa 0x882730c2651cbb 0x39960b08e639122) (w 0xbcc0da80d503ca 0x3984733c29b053a 0x3972734c05b0116 0x39a409886f51b06)) (q (w 0x20a2734ce5b12aa 0x39ae64b82651602 0x206c3f8860117f1 0x38414e82650efa) (w 0x574041808701aa 0x172c735811702be 0x8e415c86bd0c5a 0x2f8453984bb0462)))) (q (q (w 0x396c02d8e69091a 0x8141774e69884a 0x15ac736c20f1cd7 0xbbc1c7895a9cdf) (w 0x9547374e7183fa 0x39d61da882d1ce7 0x73c5ff4e779cd2 0x3b414e829f05d2)) (w 0x4c423a88cf1b06 0x2ffe4aa8e691cee 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(18,117660227911766),(28,1121530463943147702),(45,1425454),(51,133605092581515),(88,103375628089503363965288518),(92,14942159963120948363279),(98,116009685147786),(111,1085498367919120529),(125,130304678641818),(169,130857723052207),(172,36572035410388215885144078),(173,31133086873864435642056721),(190,684626314707345437),(217,1819509228529057826),(226,10846928735012546469894),(227,10847144912192706764806),(232,71939609680754869359984774),(233,11031450212346624032774),(237,130855441088611),(243,122060152815702),(244,163831125205002),(246,601696894284350887331099623488),(268,8782746403573205529156259024207886),(287,123616834470152191827386402),(301,117659421818895),(304,11289920815357093109778),(318,511805285337479959051515661745160391819330),(321,1360184397399375886),(323,15973564593),(324,9187564047073665368240),(352,297135834677153679077911314456),(382,7084252354570109820987),(420,14794739153262386675778),(431,157233317101590),(434,8781690634857973473415),(436,117661167575174),(437,126457260597382),(438,126458200121478),(446,133606300901577),(447,2072733),(453,181424519471114),(477,117660630597718),(478,9335151503314928599234),(479,2535581007851665233704727221649425),(483,1540294300318351379),(484,116010960470195),(485,1522279351851835410),(487,1121502422369616022),(493,1089988771796639890),(494,5111781296414861154410961975115808),(501,133605831155925),(503,138554908754131),(541,9187518998433074962585),(542,977399330331181209),(556,9335169526510806311126),(558,1117015867454570648),(560,106113610784913),(593,1139534415615557826),(594,8966189604093008986312),(615,23757471843),(617,16242229475),(629,133606300901530),(631,1049448126262599814),(633,4827785482278861670450123736801302),(640,13282160193960348811304),(641,297137347494842340577020018722),(642,2434166482744992868098160277864488),(650,9150666055327894225062),(667,133050571571313),(668,33853944789823832900304962),(669,200119438647372),(676,76473745654672369502593229),(678,455617245211614282398937907214),(687,9335174029561080512725),(692,1121528814205984944),(695,1121528814205739184),(697,13208395741161340067878),(700,7626953570371634206016490371997718),(715,13872496542212319518776),(718,2329486769183317684971020316140492199051217502396895060002),(719,13724936101522781667380),(724,1117027414004564156),(735,138554908754137),(736,139104932995265),(744,224308694499386),(751,30243101269526589175596356855149223968),(754,139104933011644),(756,71939609536631984769859759),(764,8892402621749917139120),(765,1860017436120989718),(766,1747451634491129890),(767,282280554242613596177530372114),(768,14942159955973048975366),(769,15089733908562725388294),(770,1842027226665910306),(771,1896113853172211750),(772,31435871654542306642878486),(773,3514655),(774,1292559484488859662),(775,4464580488031405129753),(776,3318025),(777,1769969632627982370),(778,3449113),(779,3514649),(780,3547417),(781,3186971),(782,163425615864559321056148537350),(783,3350811),(784,3416349),(785,124828527693181698831548430),(789,9150593972441799458873),(790,3547423),(791,1787984031137464354),(792,1805998429646946338),(793,14499591248083033849922),(794,219910647988282),(795,222109671243834),(796,25942769225122153478127861994331950864809295323162),(797,3186983),(799,3186987),(802,91583030719768198914506766),(803,71939314343690258917744775),(805,3481903),(807,3547439),(809,3186995),(811,1819518576525467666),(812,3055923),(813,2892087),(814,76473745654671270393479362),(815,131956831207521),(818,3547447),(819,9335147008512400974026),(820,3416379),(821,13872496542762075086873),(822,1427696060947824674),(823,136355885244595),(829,3547457),(830,3187043),(831,34458075653734221088358466),(832,3252579),(833,307039356319737415769300418588),(834,3285347),(835,14942313105852063088706),(836,15052993570294320398402),(837,3187019),(840,3383631),(842,3481935),(843,3514703),(845,3187027),(846,121509458231453),(847,3318099),(849,9187564044322335940742),(850,75264635295540715751743671),(852,16980541628),(854,3318105),(855,16175087821),(856,3318109),(857,124804368777350),(860,3514721),(861,80273610948643),(863,80273610948675),(864,80273610948709),(865,1035908187906162790),(868,3383655),(869,3449191),(870,116560246309013),(875,9335174031211019157688),(877,277330306866276256178634031138),(878,1089951383434608754),(880,3088753),(881,3481969),(882,133605092835482),(885,1008906933858443360),(886,2810231494671920696567220519902062344879743063),(887,1080944184179867760),(889,15973761226),(890,702641815480746012),(894,1116972981198831736),(895,657604719695413264),(896,526953045662433298),(897,1544791853705740358),(898,1071967774539333786),(899,1094477526137757862),(900,3416445),(901,1949921),(902,1080959577744744497),(906,16175186065),(921,1080966175620202523),(935,616566985868164856487181926553),(949,9335174027360312295618),(953,122408203798455938494070850),(962,1012721393541574235948188934158),(968,8191264205815952941210),(969,76473708765680674348269762),(970,157240296472590),(972,139104932995303),(1011,27112915043),(1050,133605160050886),(1051,8855301942176215605295),(1052,196819561537571),(1053,9150233644884560453681),(1054,1360113478899417105),(1055,3383583),(1056,2629919),(1057,176473763954710),(1058,76473745663655377353769117),(1059,1616818657659502606),(1060,9150621011627119288416),(1061,9150621011629736509529),(1062,19647258430254539801444366),(1063,9150666047626010296409),(1064,2941215),(1065,1292568830941724704),(1066,102816283074587),(1067,3449209),(1068,7896044221049846505558),(1069,1445722008624889912),(1070,36574286156377732283760672),(1071,1292599621294161976),(1072,133606233923782),(1073,16980385952),(1074,3383599),(1075,29319845722928920706416662),(1076,36574286124867380446691360),(1077,13872496542763753201752),(1078,2892063),(1079,194065949966350),(1080,3088695),(1081,240188176162094098593387642902),(1082,123709823836320),(1083,1139547611231617208),(1084,102816283967627),(1085,3481959),(1086,130857723052227),(1087,100617260548153),(1088,71334740879529738610688140),(1089,238046415110158),(1090,1071959527396786318),(1091,103366643630123),(1092,828762948495417479),(1093,103366643654795),(1094,103366643761179),(1095,11806425149669892284448),(1096,2482463),(1097,8855139778499468304443),(1098,828762948696744083),(1099,8191322754810400415879),(1100,123158188392481),(1101,8965991420966902775942),(1102,11437526296992653131814),(1103,1071986465095934091),(1104,129754184671371),(1105,166578159304718),(1106,13724936101522781741108),(1107,1139547061408899243),(1108,1288082823433101326),(1109,16980541611),(1110,995401079087431744),(1111,16980517096),(1112,15101296800),(1113,123709823656089),(1114,139103321989273),(1115,9187564043226314105007),(1116,1121523864993988761),(1117,1139547611231568050),(1118,1139543212849643722),(1119,2398346971950310670350),(1120,1013431975439237273),(1121,1139513522008596634),(1122,963850593868234838),(1123,29319845722916825407619104),(1124,3449143),(1125,8191327264457543041159),(1126,107214867226682),(1127,1134987379708313724),(1128,864771402066083904),(1129,1008886590141939808),(1130,837749804301860922),(1131,12953518240),(1132,139102986444960),(1133,1445681871819423758),(1134,107214867234971),(1135,14899970243),(1136,3383607),(1137,1612380482799722566),(1138,2629943),(1139,19647073926779507122053142),(1140,1544765462205054998),(1141,1292563883072208918),(1142,139103322226848),(1143,3449175),(1144,2810143),(1145,1292581477405999126),(1146,3383639),(1147,3088727),(1148,2547999),(1149,1292563332980850710),(1150,819735405792378934),(1151,2810191),(1152,106115489980576),(1153,8265010627719214137390),(1154,9150548936445525671993),(1155,1040432131183337622),(1156,139103053611202),(1157,9150593984536427307062),(1158,2892119),(1159,14315123807345938333762),(1160,15973753047),(1161,12617998475),(1162,103366643826865),(1163,106115422945458),(1164,1139516821147631770),(1165,29319845722916825407553568),(1166,67706745750898610778406958),(1167,999917878961684627),(1168,1071959527463968934),(1169,122060220686486),(1170,129755929600175),(1171,1085473625686343855),(1172,133606502359210),(1173,19647258394225192422604814),(1174,9298280537558256320614),(1175,1139547611231748312),(1176,2744607),(1177,9187528005075795230806),(1178,2941271),(1179,139104395731104),(1180,123708011634841),(1181,3247018808625516978190),(1182,1121502422705299632),(1183,1040432130981970062),(1184,1134992872366907451),(1185,8929061886975671803965),(1186,1139516821147631786),(1187,130857387450534),(1188,13208413754460270542886),(1189,2398328957551801188366),(1190,8191322725120096682118),(1191,7563885732483294199948),(1192,1771099121151471960078),(1193,1035930179346415643),(1194,842274297670213779),(1195,72846562277375322411778224),(1196,9150593984535890436142),(1197,15973564605),(1198,7626978365444732549724533231452185),(1199,113647919446372146884575288),(1200,11806208971939372072977),(1201,122059347935315),(1202,122056126128203),(1203,968389932053258440),(1204,13209463093723203682342),(1205,1071959527463968910),(1206,1855518784631537696),(1207,1400645325454360590),(1208,2028448957264014187361744988487686),(1209,247607957051741242705001398278),(1210,1693488165703065656),(1211,13872496542762679066649),(1212,132507124990001),(1213,19647258394225192691040270),(1214,1116976274834137143),(1215,8523395679932774531207),(1216,6491118845475226862268143154495502),(1217,13208332681418425950255),(1218,130857051578507),(1219,131956428505105),(1220,130857051480203),(1221,96718529974000387191210001),(1222,1139543212849643690),(1223,1860019085119848470),(1224,96723400612527874823880736),(1225,139104597450972),(1226,1116999922856960055),(1227,113647329078528383396937784),(1228,9335052415876587913410),(1229,999917328333758611),(1230,136355885498585),(1231,1292568831210217497),(1232,19647258430258388293386262),(1233,1139547611231699126),(1234,139100838338653),(1235,999920077649698963),(1236,130854568714382),(1237,1103514963975757970),(1238,132506990731465),(1239,132507124957233),(1240,131953878761530),(1241,14899765402),(1242,282280555681603766709285044242),(1243,13209008299979827855430),(1244,139103322226904),(1245,8006792248282808721548),(1246,1139544860908855483),(1247,136355885326525),(1248,1035911484024561697),(1249,9150449786876590481433),(1250,1094490721619607746),(1251,123709958037715),(1252,13208413754460270772294),(1253,136904298954967),(1254,8597196167026495209627),(1255,1013431426757615810),(1256,8929066404872709161106),(1257,999917328870465671),(1258,8191349782456284315798),(1259,105562780868672),(1260,131954281414720),(1261,9335137990867450216649),(1262,1013429227600052418),(1263,68010268676081000415510678),(1264,1121520016837673154),(1265,9298280542513307254996),(1266,123709890822338),(1267,13872496542762007986201),(1268,16980517053),(1269,8929021365024385925136),(1270,1914056233065988110),(1271,8486326530506415587462),(1272,684627416971264024),(1273,18438295717155610491568150),(1274,16980516913),(1275,7627097171416228316220263823319101),(1276,9150454358654328242328),(1277,1094477526070509718),(1278,1094477526070542490),(1279,106115422830746),(1280,131955757334545),(1281,139104060383445),(1282,1288077325875019790),(1283,1094496769738989718),(1284,139103120760986),(1285,133605831188693),(1286,12986944727638752886809),(1287,139104597319868),(1288,999917328870744214),(1289,819734300642893839),(1290,819750799357165583),(1291,11806208973589243494429),(1292,1080982122229792827),(1293,3247018815222586753046),(1294,1292586425544015904),(1295,122059885224090),(1296,1288077324331466777),(1297,1094498968359362743),(1298,1013431976714576017),(1299,134156727935186),(1300,2066283061724913516558),(1301,11806479192865420607517),(1302,1085498366912733360),(1303,36574286084320138514333728),(1304,1022428728394137754),(1305,1121528814340202672),(1306,1121528813870375088),(1307,1013429226861772953),(1308,72846562326914918312853680),(1309,1288061931168702486),(1310,63475173277808086433841299),(1311,702645114417455128),(1312,7379490350989369811084),(1313,139104194674893),(1314,68010268698601747331432608),(1315,139104395731089),(1316,106115422945456),(1317,130857051701387),(1318,139104060145821),(1319,1071967774539399338),(1320,102815746203675),(1321,102815746965565),(1322,1396214294534086678),(1323,1292563883072307222),(1324,2066283061724913549334),(1325,15052993577441682849858),(1326,3514711),(1327,1013431976445812881),(1328,1094477526070411403),(1329,3247018815222586720270),(1330,1121502422705299616),(1331,6493974576207536177288),(1332,3247018808625516986390),(1333,3247018808627060539418),(1334,194065949999126),(1335,8781695141208057626798),(1336,15906619595),(1337,37782510927659966457446429),(1338,999917878962176135),(1339,436896997308579865),(1340,139101174235281),(1341,138552827101243),(1342,1950088878576943126),(1343,69521425955105635693035714),(1344,1585386372356341792),(1345,36574286084320138514137113),(1346,1035943925054292115),(1347,1035929081647349934),(1348,869297544366366874),(1349,1288077325875019802),(1350,29319845722928921511723030),(1351,1974497),(1352,157232310468625),(1353,1139547611231781084),(1354,1892574),(1355,71939646596776410427867330),(1356,1121530463808970968),(1357,15101214925),(1358,136905573728345),(1359,122060556353741),(1360,1974494),(1361,1013431976379097248),(1362,9298276039463033012434),(1363,67103316034420703403098247),(1364,9335119975917305544858),(1365,9335115471767922434203),(1366,136905372827879),(1367,132507124990154),(1368,139104395927753),(1369,11437508310082001494038),(1370,1121530461929537689),(1371,8929224051753341321418),(1372,1117025214578606280),(1373,8818566106408933826770),(1374,999914579554689163),(1375,139104530301141),(1376,1396163716999209010),(1377,16175136973),(1378,1085498367918546993),(1379,2250768520160596983830),(1380,15101296856),(1381,101167352135815),(1382,116561857282242),(1383,2312358120432819174024336059219974),(1384,4464634531228745654297),(1385,1292599620488855608),(1386,188571210792974),(1387,1121523314298642585),(1388,333304857480085518),(1389,16175128798),(1390,297140974714950986839901093940),(1391,134156727894231),(1392,106114684526745),(1393,1013431976714248337),(1394,1013431976714281105),(1395,1013431975707648145),(1396,1445722007819452472),(1397,299615645461891771489036132384),(1398,596759038729228549665967243296),(1399,1013431976714281113),(1400,1139540462862344379),(1401,5132056291677862923232846442594336),(1402,106115422879904),(1403,133605830877331),(1404,136904298913997),(1405,3247018815222586753049),(1406,132504104689824),(1407,11806749441829015650333),(1408,16175186096),(1409,1612345848116297815),(1410,1139532765811146906),(1411,1121515618656944322),(1412,121510599155912),(1413,71938244396500788295458962),(1414,8892375605650314936494),(1415,4464503924086947323918),(1416,7626978369070845925781767211909152),(1417,849303339624973870246088081440),(1418,123709823844567),(1419,8523395679932774801543),(1420,133056008208589),(1421,7564079388915934544008),(1422,157240564908054),(1423,122060555247643),(1424,106115489857681),(1425,122060555313227),(1426,103366643630131),(1427,999917328870269063),(1428,9335169527061703000269),(1429,1540287703315832914),(1430,931039717331005828323848421448),(1431,5132066197919072488653884682371286),(1432,9335169527061367455961),(1433,11806353092076122865689),(1434,8892402627248079315142),(1435,1085473625686147217),(1436,1085498367919333575),(1437,1085498367650832529),(1438,9298276039463368556754),(1439,238054401114138),(1440,7261830577983853547571568783458310),(1441,103366643826845),(1442,133606502359229),(1443,1139516821147566234),(1444,133606636576970),(1445,1121515617918664857),(1446,869298093920854161),(1447,1067477921022230682),(1448,139104396042441),(1449,9150675058121249792105),(1450,15973507259),(1451,2810217875733432409341908318432969611589050400),(1452,1949911),(1453,1094492920508293259),(1454,122060556165259),(1455,113643491673817066601381971),(1456,8966153550553824026798),(1457,1121502421899804825),(1458,120960373448843),(1459,12618099930801560543254),(1460,16309346506),(1461,1071983720075436198),(1462,12618861024295111622678),(1463,76171514204273961841959128),(1464,132507124990097),(1465,139104396099729),(1466,12617998490),(1467,12953542810),(1468,9298280542512233480376),(1469,139104194625738),(1470,139104395952316),(1471,1139543211641413819),(1472,1121523865061171353),(1473,11806479192865622130720),(1474,1139540462862344349),(1475,16980345019),(1476,139103389196475),(1477,8929070911221921112234),(1478,1089974476467519658),(1479,133056746307754),(1480,1139543761531543739),(1481,1139516821147484305),(1482,842273746773524627),(1483,16175055023),(1484,16980344989),(1485,16980516969),(1486,76473708765680675019522236),(1487,9335174031209475358873),(1488,132506722082961),(1489,16980541660),(1490,1288059731944095769),(1491,130307027779789),(1492,9335174031209475530946),(1493,139104597450940),(1494,1094478076094898330),(1495,9335174031211086110920),(1496,133603213631627),(1497,8966117537701804040339),(1498,1121529913046376658),(1499,1094496768799236243),(1500,139104933011676),(1501,1139543211440177346),(1502,1094477525197996179),(1503,139104396099760),(1504,1094478076094660755),(1505,1042470036902331519248535846944),(1506,133055269281878),(1507,309521584070535900715876286496),(1508,9187568543526802768066),(1509,2066283061724913541134),(1510,1089988771796639923),(1511,76171514204269011489194167),(1512,13209463093723271061574),(1513,188591443184411093670880056900423488951039773706297376),(1514,1612413468148555814),(1515,846779546028163211),(1516,100065222729782),(1517,123157517049910),(1518,131956429209654),(1519,131953609941046),(1520,4612122915974116933661),(1521,100065222598710),(1522,9150404751430072582169),(1523,102816284008602),(1524,1094505566838538410),(1525,102266796220470),(1526,4464548965583463874585),(1527,1445681871819456526),(1528,15089733922307694616582),(1529,11806479223652350337056),(1530,117269494144196338226946082),(1531,8781672607813335302286),(1532,122105197422654854925770786),(1533,103366643761309),(1534,103366643802266),(1535,1544941102567041340902759120045188502038924255834910760992),(1536,133606166700245),(1537,16174669966),(1538,122060556288147),(1539,73450582312183234219262006),(1540,103366643761299),(1541,1855536378965327904),(1542,67707852753721205614714937),(1543,9335052415876453646490),(1544,91283197404676953634848785),(1545,16175186095),(1546,1040449725516693654),(1547,6899906535768877908119),(1548,873796744135131270),(1549,8966135548799832473746),(1550,8486502191235264069775),(1551,8486502191235264069766),(1552,8486502191231237513350),(1553,1896081971361939512),(1554,123154966913120),(1555,133605831139506),(1556,8966135551548611543186),(1557,1040432681274695830),(1558,64684099083895969310842941),(1559,11806208973588706598929),(1560,138552827920470),(1561,6862837375892594237487),(1562,1346631267655155746),(1563,11806461178467179749408),(1564,132504104689848),(1565,1049460773398061206),(1566,792357794553648545187936829472),(1567,8191322754260644618390),(1568,16175087818),(1569,134706416558269),(1570,1071983720074961031),(1571,34154552751084675411476494),(1572,599230082293228958457462407307),(1573,240188176162134633738611720209),(1574,1089992620221554834),(1575,8486511180284925698087),(1576,76473524208156399027896474),(1577,139102986543292),(1578,1121528814340243657),(1579,130857051988138),(1580,102264245985338),(1581,6715407572583371096198),(1582,123158188138560),(1583,6715317470896962609180),(1584,131954281029696),(1585,8486511180286066548775),(1586,102264245854266),(1587,3800425643782279733262),(1588,1540279456911474743),(1589,8264843975289668640829),(1590,131956429291584),(1591,8265006132916753858593),(1592,15101173914),(1593,138553498271803),(1594,138553499009120),(1595,123159664533590),(1596,309521583258879161472656015392),(1597,12987070831177165439005),(1598,16175087786),(1599,19647110851798349490888718),(1600,71938244450550581296488618),(1601,3209985700644520198158),(1602,131955757424726),(1603,8781523980780100255919),(1604,139104865894587),(1605,100954161410866409458188302),(1606,824256600088977543),(1607,16175169711),(1608,1135043461848514738),(1609,1085464278964977830),(1610,105562780737600),(1611,12550815898),(1612,999910180568653971),(1613,8781690634858845749382),(1614,1094505566838505638),(1615,1035945574924869696),(1616,1094505566905884838),(1617,1860043827621675046),(1618,8929070911221921038482),(1619,1139543759182545066),(1620,123157785739322),(1621,130853629116558),(1622,16980517039),(1623,139104194674875),(1624,16980394159),(1625,1071959527396688014),(1626,139104396050608),(1627,8302034750497766260896),(1628,73450730043779953600913542),(1629,16107307105),(1630,127558852591782),(1631,136354475409528),(1632,846779544618786955),(1633,1139547611231781052),(1634,16175136944),(1635,1094492917286953099),(1636,123155503054865),(1637,102816082608270),(1638,1071980969685639343),(1639,131956428898400),(1640,117657408643158),(1641,16107962512),(1642,67103352950441142543122578),(1643,8781690634856295686279),(1644,65288783413194361027068039),(1645,86445280471873255691780110),(1646,16175087791),(1647,9298280542513844240568),(1648,122060555919499),(1649,123709958062113),(1650,130307094601894),(1651,13577348635934797389872),(1652,1292661194280861752),(1653,1013431976446140561),(1654,139100771664029),(1655,1139516821147680944),(1656,914332989407846546),(1657,999920077649698973),(1658,133606166700233),(1659,8892398124748299206850),(1660,9187528014428355788994),(1661,1121502422638190768),(1662,1121502422369714342),(1663,9150422813659485626426),(1664,9150548930945954291766),(1665,132507124605104),(1666,71938244446040934288015515),(1667,1008923974476701785),(1668,1117015867252736089),(1669,9187478466036227449016),(1670,134704335896755),(1671,8597088058640507715724),(1672,70428415494743934782554306),(1673,8929233021562488823895),(1674,131951596675096),(1675,139101174431919),(1676,1071953480082833547),(1677,1089973376754573478),(1678,1818799),(1679,8302034744449780940953),(1680,1135030261869674529),(1681,15503966383),(1682,122056126210131),(1683,15100805277),(1684,68010268703093799133618329),(1685,102265051635847),(1686,1085498367650685073),(1687,9150454358654328373400),(1688,138548129792097),(1689,85771571437596),(1690,71938244396500787288752267),(1691,1612345848116207654),(1692,1071953480082636839),(1693,1002817873227291193748995940366),(1694,9187491980682326179997),(1695,126453501706337),(1696,1135033558256771143),(1697,5276061572045281165334),(1698,101167351849095),(1699,136349106503793),(1700,126458870505574),(1701,9298276032309361516649),(1702,1094507216576020711),(1703,819740354534367366),(1704,132502963740838),(1705,123709823729818),(1706,1121528811319943351),(1707,846779546229465235),(1708,968375087236792473),(1709,16175169712),(1710,9298276039463032807607),(1711,1139547061408899260),(1712,130304745889970),(1713,139104060448956),(1714,8302030247998388715677),(1715,133057014268018),(1716,106115422945455),(1717,138548129792113),(1718,13872496542763753201720),(1719,873801694353686703),(1720,1094496769738989703),(1721,15089733908563463725062),(1722,999920077112828061),(1723,1932092074401251350),(1724,122059885076619),(1725,12550750365),(1726,8781438402490166026375),(1727,1094478076094898346),(1728,896317493198766215),(1729,1094477526137757831),(1730,1139547061408858300),(1731,1139547058120122551),(1732,102815746203699),(1733,1139547609755197624),(1734,65288783485251954930679943),(1735,75263934283242612441890950),(1736,9298262511619103187123),(1737,124258371362986),(1738,968375087236792467),(1739,1022438075786420378),(1740,106394659649572349860872224),(1741,1135044011537268920),(1742,11437499272096421175318),(1743,103366643802259),(1744,139104395731128),(1745,1139547611231748280),(1746,139104396001450),(1747,1139544861982597307),(1748,117657945169943),(1749,963872585039691799),(1750,117659959230487),(1751,123154966257689),(1752,31131869213123432084062222),(1753,9150620988537844391975),(1754,133605092442262),(1755,183623408468015),(1756,1504258906229653551),(1757,1396163716999208998),(1758,71939351273209401372180577),(1759,1292580925502537766),(1760,133603280773303),(1761,886466022215685946016948150310),(1762,11806425149670160719904),(1763,1441187618913443865),(1764,133053792886848),(1765,968380582781444234),(1766,216198623187435542),(1767,133055940370528),(1768,138554707279968),(1769,1950106471165780006),(1770,2398328957002045374481),(1771,1008928918520389655),(1772,710615365946220198338247458848),(1773,869298093920878737),(1774,589316285113278448538756702378),(1775,138555110088899),(1776,1099011913835569335),(1777,8191327264458147258515),(1778,1288055334098911249),(1779,122408351372412926619615298),(1780,11806461196059701379097),(1781,123617277192009961460531234),(1782,139100771704989),(1783,11143175525098584399910),(1784,123315045737123898500644930),(1785,1040432681274515591),(1786,7896048721899956518998),(1787,133050571661328),(1788,737901123225225348589054918695),(1789,65288783485255803557019783),(1790,1071953480082636939),(1791,20771215915288153484462596383238602758),(1792,7895909093815544946774),(1793,157233317150746),(1794,3579439765654470797188003737521231648008716320),(1795,14351864157160289263626),(1796,1121530463808970936),(1797,1121530462734844057),(1798,963856087936098331),(1799,132507124736170),(1800,68010268581477917295583377),(1801,999916770792316961),(1802,123159664787542),(1803,1914055682974597134),(1804,1396207697397170198),(1805,1071953480082833423),(1806,15101075613),(1807,1292580925569687590),(1808,106114617417881),(1809,1008923971859169297),(1810,102816283861146),(1811,1008923973939765334),(1812,1085498367583789232),(1813,2028404386284037923464322595741730),(1814,136355548954721),(1815,133055268962363),(1816,16980517040),(1817,1139547611097522352),(1818,117657408774230),(1819,131955757809750),(1820,126456052375695),(1821,227051298832398),(1822,133055269781590),(1823,1013430876934217881),(1824,9335174027910940475545),(1825,123709823795354),(1826,1010195645752699359689353789506),(1827,122609908580438),(1828,139104395952245),(1829,1139547611231649980),(1830,102816082411559),(1831,9335016318900652875823),(1832,1139547611231740086),(1833,41875509387756222089768194289288036374),(1834,11437823529620257071126),(1835,1071952929991303310),(1836,1288077325875142688),(1837,188591443184404287525101422121414716046379008397942816),(1838,133051376967708),(1839,157240565882912),(1840,6899906540715941797916),(1841,1292558934397468686),(1842,1734183115005916004366),(1843,463045192032744552131226501134),(1845,130304745889946),(1846,15906332826),(1847,1085498364630794394),(1848,130854434324619),(1849,1085498364630614161),(1850,76171108128158526198480993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576197,get4 s2576197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x994734c08b1ccd 0x172c4174e7780b6 0x20cc72d8e771cf3 0x396e0b2818d17fe) (w 0x360c73bc1310025 0x20cc72d8e790fee 0x25540c6816517fe 0x39ee1328dc89cb7)) (q (w 0x39ec14e8e5f192d 0x109425d86bd0c5a 0x1f6c3ee8755091a 0x6340b286ed1cb6) (w 0x398464b46ed9b7a 0x175c2dd4e5b94e6 0x1adc33d88570646 0x37fa72fc2a30d7a))) (q (q (w 0x397c25d80850762 0x5740af80e501c2 0x1d341668e5b022e 0x29cc6ec87570ebe) (w 0x37826ecc4250546 0x164c2ca87d908e6 0x325c35b88570b76 0xf742468e7b0976)) (q (w 0x10941518dd90eaa 0x2e44b5879a9bb3 0x8c40f080770366 0xc9c0af85bd05fe) (w 0x19ec31688570646 0x207c3fc86bd0d6e 0x2b4c0af479b8f02 0x9542b6808509f6)))) (q (q (q (w 0xed4344882d0c06 0x12ec243848b0762 0x394c07280e10f36 0x1e043b48e75022e) (w 0x37643fc881f0fba 0x25c23cdc2a3084a 0x1360708397009a 0x5740af813f01ca)) (q (w 0x39e41328c97022e 0x107441f8621059a 0x29cc33886730846 0x1d9c515848d0606) (w 0x20743bf87db1066 0x1bb4151879b0fea 0x25ae0b28dbd031a 0x23d42c683c318d1))) (q (q (w 0x28bc40886710b26 0xbb417a8bc70646 0x2d411e897295a7 0x2a2c634832717e6) (w 0x1ec3058a5d0ce2 0x320c33188e100f2 0x202c5698259051a 0x1e607387e30eee)) (q (w 0x1f40da8ccb12b1 0x23845028dbb00ee 0xbd41918671107e 0x320a03dc3ff05da) (w 0x1ec03c423d80fe 0x204c40a823d04b2 0x1f443d3862b025a 0x1ee03e895080f3))))) (q (q (q (q (w 0x57a11ec6eb1c49 0x4b411e49599082 0x1c8c40a816500f2 0x2a2a11ec1a712d6) (w 0x19c441f88e11caa 0x1e9c31580e71456 0x2b4e40a87d10eba 0x2f1e40a86eb192d)) (q (w 0xa74076813111a5 0x11d45274dbd92aa 0x1bac6ffc1f31bb3 0x8f40c68ad3178e) (w 0x8f60b2896b102a 0xf2c091861f0d41 0xcf4204461f816a 0x7e402d496b8672))) (q (q (w 0x85c116805a9c4b 0x85e1188077036a 0x2b3e0d680b3159d 0x14e2712c08b1c49) (w 0xe562f08561072a 0x281229cc30d16e9 0xbd45ba45618c1a 0x395609685389ca7)) (q (w 0x396e0738a571515 0x1582182c66d0609 0x22fa2b0c23700fa 0x168c366466d80fa) (w 0x315a72fc5c70222 0x151c2974c5789a2 0x14ca73acb4b1cc3 0x2c73a85c70b06)))) (q (q (q (w 0x31c137847505d2 0x39ee35985329ceb 0x11d406382e91cea 0x39f61da88289ceb) (w 0x39fe11e81311ce9 0x3a062f084d90729 0x37fa741c35b1305 0x24b42e44e7f9cfe)) (q (w 0x3a1625d83b50836 0x1d8c0f5823900b5 0x8c417a828905d6 0xc9c19183470b46) (w 0x19c42c8858d1456 0x2a2c72d883f04b2 0x57c026813e9d0f 0x19cc41f862102ba))) (q (q (w 0x54211841d0ce2 0x12341818a731456 0x1db43d0875111fa 0x4bc743804d8f52) (w 0x3a1e08b813108e6 0x20fc3388a2b1cb9 0x4c4097804d1516 0x209a026c1171d0e)) (q (w 0x8e40df882d0ad2 0xbac0f5820500b6 0xc9c191823105ea 0x96446486711b76) (w 0x2a2c72d8627107e 0x39fc151804d0f66 0x395408b823d02ca 0x1af410b8a7c9cbb)))))) (q (q (q (q (q (w 0x85e20d84bb1236 0x1dc0458cb300b5 0x18a418e89ec94fb 0x22c0b08a291cff) (w 0xbbc0f281f900b6 0x2b741ca4e8785ea 0xec41d6841d072b 0x19c435a83250976)) (q (w 0x2b76312883f0e12 0x2b74744ca7d1409 0x3a1c4d08e8b854a 0x96407387570ebe) (w 0x164c7404e8d992e 0x106c211841d0b8e 0x1ad44b583250976 0x20fc38488ef0ce2))) (q (q (w 0x14b2740c6250c4e 0x7cc1778e8f841e 0x325c2e385831d23 0xc0c7408a05042e) (w 0x15c464b82591d1a 0x3a2210bc0e70b62 0x172c3b283031d02 0x35f210bc0e7042e)) (q (w 0x28d43b14d7d83f2 0x16c0df82390ec2 0xc940da82311afa 0x20fc46486710522) (w 0x9a437a8e890c4e 0x39c64b8e7104b2 0x12342e585dd0eca 0x69c72e8165042e)))) (q (q (q (w 0x58210bc23d1caa 0x161c01c4e899d02 0x2d2c1c6847f0b0a 0x29f474480d51cbe) (w 0x9a447e800b007a 0xc0c2468c971ce2 0x161e2e587af0ea2 0x397411e8165042e)) (q (w 0xc8a10bce55034e 0xa3447086711ca6 0x1eb2729c25901ce 0x394c749c3b50e2a) (w 0x69c10b82a3192e 0x85e72e8e5502ca 0xe342c18b4b0b8d 0xbbc107895b0a5a))) (q (q (w 0x29f46414e53992e 0x28a473f8a049d2b 0x3a1a73fc0e70116 0x90a74bc25901ce) (w 0xa4474283b5037e 0x189c41f88c90d6a 0x184c50288bf0ca2 0x39c3c0881f14fa)) (q (w 0x3a5c4d082ab054a 0x2540738c9704b2 0xbd45928e868487 0xaac15281b28ca3) (w 0x325c12c8e971342 0x2c960738781103e 0x2c92742c38d1695 0x121c24583b10d0e))))) (q (q (q (q (w 0x1da440f87f90486 0x3a1e12c8e94964b 0x69c59282a3192e 0x397410b87b302ca) (w 0x325a10bc23d1caa 0xf46c64e5d84ca 0x36441a783fb0026 0x363616389550b8e)) (q (w 0x3a5e0da80530441 0x3a663b28d830de9 0x113c005854706ad 0x363436e8b8f08ae) (w 0xb1c4aa826505d2 0x5742468e809d37 0xc0c74d829d01aa 0x69c09884751d32))) (q (q (w 0xb1c4aa8165022e 0x3a144ad4e998b96 0x1b746c682ef0016 0x325c0d38e7103e6) (w 0x25542e58e991cba 0x9541444e85858e 0x3b409888ce9d33 0x3a141638955053a)) (q (w 0x233c6f984d29d37 0xba409884750a66 0xb1c4aa8e9b04ca 0x7cc7304e9b9d0a) (w 0x2c5a5838d1cc3 0x39c40d388cf1b1a 0x25547428e9b192e 0x8f472a8217058e)))) (q (q (q (w 0x23bc54e8406842f 0x189c1518c9f0b06 0x57472d8be90a66 0xffc08b82e908ea) (w 0x394a54ec25901ce 0xa8c74a4d8d83e6 0x39c4468800b1b1a 0x2a7612c8269153a)) (q (w 0x1f5464f898300b5 0x133426886cb03f2 0x5742c88627149e 0x325c08b847508e6) (w 0x39c2e587d9153a 0x8f40b283ff0f3e 0x234254ec2170fba 0x360c742ce5d0262))) (q (q (w 0xb1c4aa85cb0fb2 0x8f410b87dd153a 0x19b611b866c842f 0xbcc11382591c31) (w 0x8c402d88c903f2 0x281445f866d0c4e 0x69c096807f0ca2 0x1f440b287231bae)) (q (w 0x25a2328c2170f4e 0x2fd40df835b0cfa 0x28ac51a82a5101a 0x8e43658671101e) (w 0x22fc313883f0462 0x1ddc405808b140a 0x34123bbc0e70606 0x26841518e53048e))))))) (q (q (q (q (q (q (w 0x1d7418187e504b2 0x7e42e588110fa2 0x3764179480b902a 0x1ddc02d81f91016) (w 0x6343ae80e70b96 0x8f40b287a70ca2 0x194610b88150fa2 0x20440988d8311a5)) (q (w 0x20542e586eb192e 0x8f41638955042e 0xcac11542178ca2 0x160c27a423d85de) (w 0x109425d432b9c12 0x12ec212872c8ca3 0x12346984969876e 0x25a64b48a9d9a66))) (q (q (w 0x2e0465d85071a7d 0x34ca5c0c4bb0836 0xa440df8b81091a 0x189c41f88c90d6a) (w 0x22c5f180e7140a 0x35a402d4b8184b2 0x34c41648b811a7f 0x2e0416489169703)) (q (w 0x2e060cc818f02ca 0x16a6ebc4251439 0x22c7128117047a 0x5945028a8b00ee) (w 0x25a435e862d17c6 0x6640c78b8102ca 0x29240ff89fe847b 0x37661db872a9703)))) (q (q (q (w 0x66469882650b96 0x1b7270cc217047a 0x245a712c8cf0b96 0x85c11e82c31c32) (w 0x34fe03e8d3e9c33 0x2482195c5070655 0xcac4c34e95848a 0x1c8c3c781bf101a)) (q (w 0x373c0da8e95036a 0x249c1718c928657 0xcac1484927849a 0x1fc50286271192) (w 0x1e9c0738723102a 0xfec2c4432b84b2 0x106c1e18111167a 0xd401584070812))) (q (q (w 0x134464d84f906b2 0x249c407498787fe 0x6d40df805b184a 0x20344c38dce924f) (w 0x23bc14881b5124e 0x1fc50286271192 0x39c39188150656 0x29f2195c2590f4e)) (q (w 0xa8c72d8c83022e 0xcae3d382590656 0x139c1c481e503b5 0x6fc1ad8db90442) (w 0x3864195891683b7 0x249e0b282170332 0xca44c3c1f305d5 0x6640b2832b124e))))) (q (q (q (q (w 0x2052194c2171c32 0x399c48e49278dd6 0x3b46de8d3f05e6 0x249c1618955053a) (w 0x66470c87230652 0x2dd210bc165042e 0x69c194c1470286 0x196c146491d842e)) (q (w 0x109415788728cb7 0x1f743d9883301ce 0x7e407d892490e7 0xc0c0458e88967b) (w 0x16c423484831d1a 0x2cf402d80e70b96 0x363269fc46908ce 0x9a473888d10016))) (q (q (w 0x172c2348d3f0fb2 0x8e44ab87ac9a7f 0x397c4bd83f30462 0x7940fc80d500b6) (w 0xf453e8e531d12 0x9a473888fd0016 0x1e7c3a887af0606 0x120c0b285cb1a7e)) (q (w 0x85c48e818d08d2 0x1f7412187b292af 0x11a4241816512ae 0x16a121c217123a) (w 0xf7416985df17a6 0x26842e58e8a8bbf 0x1d9c3d8830301ce 0x21cc2ef87f5103a)))) (q (q (q (w 0x634234824307ba 0x85c2418165123a 0x11a464b424384b2 0x90e10b82430bbf) (w 0x3a4a439c56b0e19 0x247423489579d0e 0x90c151821702ca 0x3642121c2170bbe)) (q (w 0xca410b491d87f2 0xfcc73084ae8653 0x90c48e82c70b8e 0x247610b832908ce) (w 0x39e441946ed8dda 0x1bb45e9c79b14fb 0x69c121826502ca 0x85c2ef891d0652))) (q (q (w 0xb0c2348b808487 0x8f610b8243047a 0x7940fc85610f1d 0x6340a182ef0e46) (w 0x8f43e88165028e 0x1ddc3c74147842e 0x69c3ae85cb1016 0x39c3e8881502ca)) (q (w 0x1e9a0a3c147047a 0x8f440a81470dd6 0x1e40c68722828f 0x1bac11e816515a6) (w 0x177c11e8815028e 0x249c1954079842e 0x51c18382ec828f 0x8f403c819908d2)))))) (q (q (q (q (q (w 0x268203cc165042e 0x116a0a3c2ad01ba 0x171c2e283f30702 0x8f60f58e56842f) (w 0x320a121c3b51059 0x2f9439a43298116 0x270c39c432b92fa 0x1e40d2456192fa)) (q (w 0x172c3a545df9caa 0x1e3e2e587468ddb 0xc8c405c2b717f1 0x24762ee8de7117e) (w 0x2d402780210c39 0x28840b08405080e 0x1af435a862d11ea 0x8f402d402181b6))) (q (q (w 0x58211ec0770116 0x2f9606d89c38116 0x2bb269fc78f0e95 0x269425d4d8d8a7a) (w 0x19e442b86b90b76 0xa8c4b049a58cea 0x36f611b867b0432 0x35826e7c53d1055)) (q (w 0x120c4344d61861e 0x38662f685f10b26 0x2e2a729c239101d 0x151403c4b8b840a) (w 0xd1c5a54e5f8bea 0xc3c6614e618b12 0x17c423482ec9ccf 0x2dd2745c30f1cf3)))) (q (q (q (w 0x9bc0978e8d861e 0x1e472f8e8b1cce 0xc3c7354e5f8bea 0x39ae2b58cba9ccf) (w 0x3a2e11b808112f5 0x2eac0ff85a70511 0x3a4e2fa830f05de 0x3a4c234830f16f9)) (q (w 0x312e17a8c4a9d27 0x3a5639682af0e2d 0x19bc74dc52108fd 0x4b42f782ed0be2) (w 0x33b4337c4a10622 0x3a7e72c87b09d3b 0x1eb454582af10bd 0x2a2a750c425076a))) (q (q (w 0xabc1918671107e 0x164c2f782f517be 0x3a8608b84691d42 0x9645ef82af0651) (w 0x20fc72c432985da 0x2f7c15783230ce2 0x38b4750832905ea 0x13ec12a856c8653)) (q (w 0xc8c33a88570b7a 0x396621285f5055e 0x16c751c53d0651 0xa444d68db29d4b) (w 0x39e42f882591212 0x22fa753c7b10fee 0x232475382f512f2 0x3a7c04580e70c4e))))) (q (q (q (q (w 0x396274fc5f50f62 0x10941578e1905ea 0x87456285b69c33 0x1adc0f2864f10ae) (w 0x164c25d82ef0d7a 0x17c42f6848308d2 0x1094045830f0bea 0x59475283291d3e)) (q (w 0x6c42804ac580b6 0x2cb42ba859f04fa 0xd2431986e90da6 0xf841ad83b5075a) (w 0x1ad463484070976 0x189c41f885711de 0x39c50283b1084a 0x1f2c04587db0f3e))) (q (q (w 0x174c0b28ac50fa6 0x14f473c41b180b6 0x19c419182f50693 0x96411c883f101e) (w 0x39c514894b140a 0x1f443d3862b0116 0x1e40b28e5f0362 0x3a6a0d8c05b0bea)) (q (w 0x17bc72585f11356 0x33b42508311025a 0x3b40f88c188a03 0x2d2c1ab80430222) (w 0xbbc069887d058e 0x119c234849d07f2 0x17d42f885ed1cf2 0xffc16389550a02)))) (q (q (q (w 0x17d41c7852e8c67 0x1514187863290fb 0x2b1648988d28c67 0x25542808633034d) (w 0x1e41ff81b1058e 0x399c6c24e598bea 0xc3c72fc2ed04ca 0xf46a2809c9ccf)) (q (w 0x35fc2d5834f0026 0x255410282110416 0x11a409885f10bde 0x2b2c73d45ab9cbe) (w 0x4c423a82e705ca 0x11a45c34e7b8bea 0x39641878e5f9cbe 0x1e62fa80790362))) (q (q (w 0x22fa0d8c12d034d 0xec41ca4e598606 0x12ec1f1827b072e 0x4f409f83250646) (w 0x1c2433886b50b96 0x57c312883f0c42 0x1d6c181848d0116 0x1ffc3fe87cf1012)) (q (w 0x6c40c684b50fbe 0x16c03c8165022e 0x17d4735413f8b62 0x69c09f85388363) (w 0xe561fd86cc84f7 0x17d41da8b711005 0x9ec73684b50ffa 0x1ff209fc079027e)))))))) (q (q (q (q (q (q (q (w 0x39cc401427b896a 0x20fc0af83b5022e 0x1d6c0458a2b0ce2 0xe5e2fa87cf1012) (w 0x14e63b183031059 0x1e45b8c4b519a1 0x2fe2739c07904f6 0x12d470a4e9b8d0e)) (q (w 0x38c1d689709d4f 0x57c0b081190236 0x19c42168431107e 0x1d6c0458a2b14e6) (w 0x1e944048807120a 0x1f7c3ff87750f9e 0x1d7c3a68e9a885b 0x9ec25a842c8863))) (q (q (w 0x59409f8ea7031a 0x19c209fc05b00f2 0x1f8474946238c46 0x17d45b9474d990a) (w 0x9ec25a874c96e7 0x188e31183269d27 0x35cc722c3ad1c89 0x1ae40af83b10976)) (q (w 0x3a9e3388679107e 0x14f4754c5f50ad5 0x188c756c2311d57 0x16c04583b51006) (w 0x122c24386889d5f 0x391672284ba9d63 0xec40718d731d62 0x20fc35c816102be)))) (q (q (q (w 0xbd419186710cf2 0x24143ad808b1d5e 0x1ff43e787a5100e 0x16c3ef87ff0eea) (w 0x3abe1d88eb081c7 0x63474984b501c5 0x1e40b2813f1ce6 0x34466c81d4827f)) (q (w 0x3c414f84490876 0x360c6fa4cd9858e 0x20245e28e5d1beb 0x1ff43a682c712aa) (w 0x39ce25a813f00f2 0x752749c0791c29 0x27ec648801509a2 0x396419280d51d4e))) (q (q (w 0x1234181805b0116 0x37d47344e5984ca 0x381451582a312aa 0x99472c82390466) (w 0xc0c24685cb100a 0x1dd43ff87df1012 0x39126fac05b100e 0x86430286bd0762)) (q (w 0xbfc31182a30576 0x87a10cc08b05ea 0x19c475388650046 0x22c10c8325117e) (w 0x8e475688028433 0x1f7c0b2821900b6 0x6343ad87750ffe 0x18147574e0580b6))))) (q (q (q (q (w 0xbd417f86230576 0x180c7584e458116 0xec4056811b0046 0x20fc432815f043e) (w 0x391419288bf0ce2 0x38147278e458116 0x3a4c0c6875b1bea 0x1dd43fe87cf100e)) (q (w 0x4fc0b287df0ffe 0x12d4739807900b6 0x4fe073866c80f3 0x1e9c39187bd05f6) (w 0xb5c4f64e05902a 0x17343de49ed8c52 0x304416b866c9cb3 0x18a42e6864b0e5e))) (q (q (w 0x304604580e7140a 0x3044739c5cd0f65 0x30461dd8e0518ca 0xb5c10e4e0582ca) (w 0x1c9a749c2370cda 0x3a4c39581db1ca2 0x173c365864b0d2a 0x39c50286270c52)) (q (w 0x2f8c753c08b0bea 0x3ab475387a69d5b 0x38141dd81651952 0x1392702c07900b6) (w 0x19c457f4847908e 0xc0c0b0883f1d02 0x1d4c073808b091a 0x129257fc79d0f92)))) (q (q (q (w 0x76c49688271c52 0x1b2c3258695105a 0x18a411882391062 0x22fc2e685cf0c4e) (w 0x17d4073808b140a 0x2bfc7398941094b 0x3ac42838d9895ff 0x6fc15186050f82)) (q (w 0x1dbc4a8894b036e 0x1f026ccc7bf0f6e 0xc746dd81bf146a 0xed43e18d990462) (w 0x232407383b105fe 0x281441f86b50c4e 0x107452d4d998116 0xa943028eb10976))) (q (q (w 0x366445f83230466 0xec441f86710d6a 0x1d4c04580e7140a 0x1e743b787b70f7e) (w 0xb5c16a8e7e9b33 0x1b2c2fa81da85ab 0x18a434a864b0c4e 0x2082753c08b140a)) (q (w 0x38cc4144ead9c62 0x8e47538ead1ca2 0x173c16a88bf0462 0x1eb2719c0e70116) (w 0x3a9e11882391c62 0x57c41f8671064a 0x1d4404582f9023a 0x59457f8d991c66)))))) (q (q (q (q (q (w 0x1292756c18d00b6 0x1ef43ae8e3305f2 0x16c0b28ead0f4e 0x1e41dd8e05031a) (w 0x1cb416a8c369c0b 0x20fc32586711d26 0x22c0738a050c52 0x3a4c5f187a69d27)) (q (w 0x16c1dd81651952 0x231a654ce0500f2 0x1c02749c425055e 0x16ec6348701816e) (w 0x189c119885711de 0xabc502894b1906 0x39c3e3808b084a 0x20cc3388c3c9d5b))) (q (q (w 0x22c50285cd107e 0x20aa759cead1282 0xc8c1578eb59c62 0x22fc33882310472) (w 0x22c50282d5107e 0x3ace0738ead1d66 0x320c563898f12d9 0x3acc31587bd0116)) (q (w 0x1814758496d81ce 0x12ec15d82b9158f 0x20fc33886b50646 0xbe408e83b102be) (w 0x1ec448587510116 0x1db43d087a70f3a 0x25b61dd896d0f52 0x5947028ca9031a)))) (q (q (q (w 0x1f52654c07900b6 0x1f42702ce5103b6 0x1f62759cca9192a 0x17342e787dd1c0a) (w 0x189c36585f50116 0x2a2c31486950c96 0x1f5a702c79f023a 0xd6c1da8b2d1c92)) (q (w 0x120c24386870daa 0x29ac25d839306e2 0x38143ed83dd084a 0x189c42b87cb0fa6) (w 0x474545883f0d6a 0x3acc0c6879f0eaa 0x59465487d10f6a 0xdc603c83bb00b6))) (q (q (w 0x1abc295834306ad 0x143454385410b06 0x168c1da87c30a0e 0x1f142fa85c90b8e) (w 0x1e463243dd8b96 0x74e0e981e89953 0x18b4110815f00a6 0x38435e81b50c9e)) (q (w 0x3a2425d829f01ca 0xc0c1ee841b020e 0x1dbc1638165091a 0xf7602d808b0f6e) (w 0x1934305878514b5 0x1074211808b043e 0x1a8c005828894b7 0x296c11882390f86))))) (q (q (q (q (w 0x21dc2d38d1b036a 0x17d420d85c90b8e 0x1edc3b782c700b6 0x3abc25d4a5b8f7e) (w 0x381630586b90f0a 0x87c17f81d90581 0x193433c8325064e 0x1f040da8d369d13)) (q (w 0x21dc27d85071a36 0x1f02759c2c70b92 0x382427d858917aa 0x2ebe2d08da3175e) (w 0x32d44c6850709a5 0x6d411081e5175e 0x3acc0838457053e 0x3a2411882390f86))) (q (q (w 0x296c702864d0d9e 0x3fc2fa83dd0f92 0xb1c2d8828502ca 0x1d4c3df87b70ede) (w 0x32a402d808b031a 0xf761b880790776 0x5942a682fb1a61 0x1cba5d7c08b058e)) (q (w 0x2ebe5d782370b9a 0x2f564a0808b0a99 0x20b4580c5f51601 0x2f5411882390b9a) (w 0xb1c0b28baf031a 0x392c6ec4baf80b6 0x22c2a685cf05ea 0x8c4755870c9953)))) (q (q (q (w 0x5940d384a11952 0xf745d7805b058e 0x12747304ca986e2 0x392c43b85a108ca) (w 0x15342e782f51286 0x2e8a4a1c2c70116 0x106c35a84bb0906 0x57c43b85a1107e)) (q (w 0x594730c7331052 0x22c2e78e31058e 0x6344a182310472 0x16c0b28baf1952) (w 0xf761ee837100f2 0x20425d7c31916f9 0x15342e782f5108a 0x59439181a7046e))) (q (q (w 0x38c440741a78fca 0xbe42a682310472 0x20540d3818d0eba 0x16c0b2808b0b9a) (w 0xf743de8371058e 0x17d46a641a780f2 0xb7c71d43dd8a7a 0x32a6192897b0ce2)) (q (w 0x12ea69dc62d1a75 0x3ac406a886f90de 0xaec0da8605053e 0xc9c10f82ff0546) (w 0xc744af4d4d864a 0x22c70286f90bea 0x1af237cc231084a 0x3ac469dc4bb1a76))))))) (q (q (q (q (q (q (w 0xc8c15c8bf90c0a 0x8e411987c30df2 0x381433c864d1a9a 0xec4632818d0ea6) (w 0x1edc3df84250116 0xeec0b287c70ede 0x27b416c815e9c77 0x59465489ed8116)) (q (w 0x38c43974eb38116 0x8c411b870d0b9a 0xdc40d38e3b1d66 0x32a2759c07900b6) (w 0x32d24f6c9ed0116 0x22c16c815f19d2 0xc743b38763084a 0x8e4118894105f2))) (q (q (w 0x20cc6e7856a996b 0x33a62fa882b0b9a 0x1ad415c8ac70975 0x57c33c883f0646) (w 0x1da41d8811d1c0a 0x10943fc881f0f02 0x373e7188762958f 0x1a6c34383390161)) (q (w 0x16da058cbf517f2 0xb8226dc4db09ae 0x2c40d581ad023a 0xec46e7848709b6) (w 0xc8c25d82b90726 0x215c47786710d6a 0x1894313883f0cd2 0x2c621282390462)))) (q (q (q (w 0x2c40af811d1b9d 0x33a42e685cf158e 0x8e41198cb50116 0x3acc0c689ed0462) (w 0xeec02d81651c76 0x2c60d3837100f2 0xb6410e88911521 0x1d740c6872305ae)) (q (w 0x32a4045816505f2 0x20520d3c08b02ca 0x8e440785cd1c62 0x2c43de81a70462) (w 0x21da058c07900b6 0x1f743ec81a7973e 0xdc416385cd0b9e 0x1e405887b50f9a))) (q (q (w 0xdc65cd87d685c3 0x122c24383b504fa 0x1f7442b86b50976 0x17342e78627107e) (w 0x6343aa811d02be 0x22c1d883b70e36 0x59417087db084a 0x1f2c3e983bb00b6)) (q (w 0x1e405887b50fa2 0x6d4151829e80f3 0x9f610f83270163 0x18a441f864b0ce2) (w 0x1e625a807885c3 0x8dc2a6c1790a99 0x2e2c6b0466980fa 0x23964728dba958f))))) (q (q (q (q (w 0x2b1a5c5c2551c61 0x31e2563c5f11c96 0x1bc04d4b9b8bba 0x31e60f882ee973f) (w 0x1bc0a74ca9861e 0xc8c447853899d3 0x38ee2fa8e909b9f 0x44c08583f70d99)) (q (w 0xfde1db86fe8217 0x1cb2366ce7f17c5 0x4fe0bc87b1027e 0x1872748c2af1905) (w 0x19c441f815f00a6 0x22fc19280e501c2 0x28a759c17912f6 0x175c4344eb7807a))) (q (q (w 0x36e275cc31d0bba 0x71c056861d00aa 0x1a44110815f02c2 0x1af435a864f0c5a) (w 0x2fd46f3863b0976 0x3aee045817917f2 0x3af615c859b145d 0x2fe42e58de715b9)) (q (w 0xa9440e877f1066 0x19c44b58323055e 0x22fc313883f11de 0x5e40738a050762) (w 0x14c4414add8116 0x18fc25d81e90d7a 0x2fe45fa8ebb1bce 0x226a441c08b02f2)))) (q (q (q (w 0x21ba75dc2ed1116 0x2fe44418de701ca 0x1532437c08b02f2 0x37dc397454d8116) (w 0x42608480a29107 0x5e419283031a65 0x12341818e809bef 0x5e438b871101ce)) (q (w 0x3afc11b8df69d7f 0x2b1a6fbc83f0ce2 0x57c6fb8d31061e 0x5e4045811708d2) (w 0x37dc5028be29d7f 0x25ea6fbc08b02f2 0x1b3604581790d9a 0x1b341188e6f0e19))) (q (q (w 0xbb4177825903ca 0x1eca760c05b0bea 0x5e445f80e7061e 0xc3c3974ec385ea) (w 0x3afc7608ec3046e 0x37de02d8df70116 0xbbc12c81e50d99 0xc0c69846cd85da)) (q (w 0x258417a8711158e 0x57c41f86710646 0x22c0bc811708d2 0x325c7438be29d7f) (w 0xa8c75f81790bea 0x3954668805b1bee 0x17d473a8dfe99a3 0xa942184df78262)))))) (q (q (q (q (q (w 0xc8c2468489090a 0x23bc3388e8112d6 0xec445f8627107e 0x22c0bc80e7140a) (w 0x161c233895a8863 0xbd421881790bea 0x2c943d9443196ea 0x2dd418781790bea)) (q (w 0x395402d8df70862 0x8142b4443199a2 0x9640df82eb104e 0x14e43d98c831b76) (w 0xbd41188ac7009a 0x19c41918327111e 0x57c313883f1192 0x5e42fa811708d2))) (q (q (w 0x17d44ab8c96809b 0x10c4151804d02f2 0x334472a805b0116 0xf8c1d8859c809b) (w 0x1ad409e83250976 0x20fc31087090ce2 0x22c0bc815f0c4a 0x23ea1f1c48d0606)) (q (w 0x180412c8161037a 0x46408d8c971c0e 0x6cc2fe83e3022e 0x20241cb82ab054a) (w 0x1dd43d2875b0e9a 0x334402687df0ffe 0x16c04581790b62 0x3a8c2f8404d9caa)))) (q (q (q (w 0x30dc09f41b380b6 0xbd40d9413f82f2 0x25a43388469027e 0x45c0af883f0d6a) (w 0x2f8c0bc805b0116 0x1d9c18188328367 0x5e42fa8b5715ba 0xca470c8e9e837b)) (q (w 0x5e402d81bd1d4a 0x39147528978837b 0x1ec425d8b571d42 0x1db43d087511216) (w 0x1ad40d981bd0f52 0x17d408b815f107e 0x395402d808b02f2 0x1be439641b3809a))) (q (q (w 0x8dc38687130e4a 0x25ac4c0813f1a66 0x20fc477864b0ce2 0x39c50286270c52) (w 0x4fe02d808b02f2 0x8dc3668e451895 0x1d4438b890b0f62 0x4fc3d4876d0f42)) (q (w 0xca209fc17900b6 0x1934752898112f2 0x1ec47028b570cf2 0x1db43d087511216) (w 0x6cc09f81bd0f52 0x16c04581790bea 0x10b209fc04d1caa 0x5e4026813f01c6))))) (q (q (q (q (w 0x3a22026ce5500b6 0x1bfc35d86c1046e 0xa408540e38dea 0x42e0768acb053e) (w 0x4c40af860b01c5 0x19a2071c179022e 0x4fe37a86ff0606 0xa142d880e318f1)) (q (w 0x233a0d9c05b0116 0x81c439413f827e 0x6cc17a854d041e 0x3a3402d85f5027e) (w 0x16c04580ff01c6 0x42c4aa85b1050a 0x1e472a804d058e 0x172c45e88ce81c7))) (q (q (w 0x288c11c86dd0dde 0x1b04359860b1d12 0x11d40af86f50d76 0x17d408b84730262) (w 0x2554142817901fe 0xd34257847e827f 0x6ce1a2834f0686 0x6cc0dece710025)) (q (w 0x42c09f89550bea 0x18cc163808b0b62 0x395402d807901c6 0x42c09f40e3809a) (w 0x4fe0bc85f517fe 0x1e6c3b38a2b1065 0x17d44b4813f0546 0x57c41f86b50ce2)))) (q (q (q (w 0xfda09fc179022e 0x4c40858e7b0b56 0xbd472f4329825e 0x4fc19482a30646) (w 0x45c0af883f0ce2 0x16c045817900f2 0x255408581bc827f 0x4fc0d980790bea)) (q (w 0x6ce72a804d01c6 0x25a435e8dbd1105 0x325c1328bd302f2 0x22c0bc85f50366) (w 0x134071813f00b6 0x381433c41b39caa 0x4fc73381b2837b 0x38e0268e5501c6))) (q (q (w 0x32a409fcbc51011 0x23140988e6904ca 0x5e416389550216 0x5e472282188367) (w 0x1d6c0d988071c9e 0x37d43ef87ff0eea 0x134071875b0366 0x5e402d80791caa)) (q (w 0x38e17a8212809b 0x6ce41685cd0f85 0x44c04d802d01f9 0x235207ecb4b0086) (w 0x86636e82138b9e 0x2d2a194c31919d1 0xb41058113074a 0xe5e01e809b0146))))))))) (q (q (q (q (q (q (q (q (w 0xa8c19382310145 0x5e4009803d072e 0xbec252439780de 0x2c46688cf11fa) (w 0x14342e443e382f2 0x10b65a583f786ae 0x11d42348079072d 0x45c0af883f0ce2)) (q (w 0x4ac09383e30116 0x1341dd81791822 0x184440439780b6 0x4c051809f0086) (w 0x83c10380d11d6e 0xf8e037814f0296 0xf8c24f80fd0d39 0x343c2e440fd80de))) (q (q (w 0x52c5a582070d3a 0x33c049894f0292 0x1bc07e8009001a 0x52c103810881fb) (w 0x6ca084c06f029e 0x42424d83b51d32 0x1bca07ec5f501fa 0x17d4084c3470686)) (q (w 0x10c61da81b287c7 0x1e4608839701f9 0x1341f1805b02f2 0x11c08a40fd86fe) (w 0x2d2c216835301a2 0x4560638894808f 0x10b402380d11bf5 0x52a023c2c71696)))) (q (q (q (w 0x44a0a5c49b01a2 0x2b5c1c28a870532 0x17242e385a706ae 0x314a1cbc2c71696) (w 0x8621f1c319095a 0x866005800f0022 0xf8c1cb88451a35 0xb82216c2c70632)) (q (w 0x49c0af801301da 0x12160bc81170256 0x1c62023c0471975 0x126e69884898b9a) (w 0x12960458485046e 0x16c17a86690935 0x127c03a814e895b 0x12b402d8047094a))) (q (q (w 0xbec3344047858e 0x4437f88d5119e 0xb1c023800b001e 0x351404c404780b6) (w 0x12140098231007a 0x1d6037812b024e 0x7fc6a2889f0125 0x10c051809b0416)) (q (w 0x1bc16385f506ae 0xed414481b28133 0x26424f814f040e 0xb1c2fa80750296) (w 0x1d6037805b0116 0x4446a85cd119d 0x11a04cc00b001e 0x10b2023c09900ea))))) (q (q (q (q (w 0x17d407e80470212 0x16a023c04d00f2 0x1d61dd817915fe 0x57c3058ea71d11) (w 0x1ea43b68751023a 0x1d40458d991c66 0xeec0bc805b01fe 0x1d602385b1009a)) (q (w 0x171c35185a31a35 0x17d4144844f0b92 0x172c3e240fd858e 0x1f0c11880fc8213) (w 0x1d4c18183b50a9a 0xb1c04c805b0f92 0x173407e882c8297 0x52c5ea83b50462))) (q (q (w 0xb1c0bc805b0132 0x8e475587c281fb 0x296c7028e890462 0x1edc3df87530116) (w 0x16c40bc80ff0ede 0x39820a5c05b050a 0x173c755823902f2 0x52c4a182310116)) (q (w 0x1d4163810b01fa 0x5e402d8079008e 0x1e72023c04d0776 0x30f203ac1791d5a) (w 0x1734338883305aa 0x5e40458a05107e 0xeec02d80751ce6 0x5e402d896d06fe)))) (q (q (q (w 0x3f64d2832680eb 0x193c316879504f9 0x177425d86bd0cf6 0x22c0bc8be11d66) (w 0x10940bc8eb88297 0x2fe42468d3a885b 0x8cc045817910de 0xa140a5842d1d7a)) (q (w 0x52e0bc83b1084a 0x19ec3278d4d0609 0x14f43e1430582f2 0x12ec24183b50be2) (w 0xae415d83050d7a 0x1dbc0bc82f501fa 0x1f2404587bf0f6e 0x3acc0de832481fb))) (q (q (w 0x22c1d8842501fa 0x1edc3df814b02f2 0x12845be40fd8ede 0x5e417a86f90ea6) (w 0x1f243df87b70ede 0x18020dec2390f86 0x394070829f1d2e 0x18b40af816101aa)) (q (w 0xf942db43058c9e 0xeb42b6868709f6 0xc1435e86fb0976 0x17d415182b917f2) (w 0x5e404583b1084a 0x215c4af442d8462 0x10b621683230cea 0x8c411c87c3037a)))))) (q (q (q (q (q (w 0x1f1c212814b01fa 0x17d43b787b70f7e 0x5e44f640fd82f2 0x3ad4419414b80b6) (w 0x16c11c82310b9a 0x6f602d80fd0296 0x113e1d683e50d05 0x1ad42dd88a50975)) (q (w 0x57c313883f10ae 0x18c437485cf05b2 0x12162128781103e 0xb642c9885f02bd) (w 0xc7424284a10bde 0xbd465a82f705f6 0x22c119842502f2 0x1fe4216882c85ef))) (q (q (w 0x5e42fa8781103e 0xc7611c8231084a 0xf94201835b1659 0xeb4758848f07c2) (w 0x1aac35e86fb0976 0x181435883050da6 0xa8c15c8bf90c26 0xec41198239084a)) (q (w 0x12ea182c1790116 0x19e435c8e05089e 0x10941828323145e 0xc160bc808b0762) (w 0x1fb21f2ce310ef5 0x38c440c442d9c62 0xc741f2842d060a 0x8c411c82f70b9a)))) (q (q (q (w 0x1d407e81bd0296 0x16c02683bb008e 0x1361878dc0808f 0x343401484ef0829) (w 0x35642e3829f0226 0x330a03ac2c71172 0x1d207ec5450632 0xe2a03ac0f10892)) (q (w 0xec46f8414b8722 0x25ec16f815e837b 0x12d402342e185c2 0xbde2fa8714808f) (w 0x141c27a851f0ad1 0x203c0da81bf101a 0x232411882390522 0x39fc3138813117e))) (q (q (w 0x17d40738a051d22 0xc160f282590116 0x98c40a85011d39 0xbbc18287a70dd6) (w 0x4b43fe805b05da 0x203451a862a860b 0x19c440781db0646 0x8e4365864b0d2a)) (q (w 0x189c314883f0462 0x1e9c0738a05117e 0xc1218ec08b0bea 0x3292182c047061a) (w 0x11a409781e51c96 0x203a1f2c981043a 0x105611882391d56 0xd2440743e587ca))))) (q (q (q (q (w 0x18ac748888f04b2 0x192c02d83e51026 0x281441f86710c52 0x1dda1a4c0470f4e) (w 0x2b4c40a83e58b96 0x16c04587a70692 0x32a21a4c0470eba 0x42c469842d8262)) (q (w 0xc0c40a82c712aa 0x42c562444f8eba 0x188c151810b92aa 0x357a242c80f0472) (w 0x358473c448f84ca 0x20542278485091e 0x2f1a227c75d0606 0x1c8c0af8b73022e))) (q (q (w 0x8e411b883f101e 0xa8c19186230ce2 0x1e41a4844f0216 0x42e02d808b008e) (w 0x18ac1f2830f1029 0x281441f86710646 0xd2617a808b0f4e 0x11d417282e7149d)) (q (w 0xd2418785f5178e 0x16c182875d0216 0xa42085c0470ffa 0x39543ae430592de) (w 0x42e023810b02d6 0xc721a4c5f51b85 0x58a16ac7a705aa 0xb6416b831f0c1a)))) (q (q (q (w 0x19c416d85fa863b 0x2a4a18fc321109a 0xa8c31588771c82 0x2efc40743218fca) (w 0xc8418f82310472 0x5ac3ae84a1063a 0x17d43d380e705aa 0x173440a85cf1022)) (q (w 0x14f472942d58116 0x128432585f1043a 0xbe40af875d0c52 0x205417a82d905ae) (w 0x22fa18ec08b0b9a 0x22c18e82e101aa 0xb862e68815082a 0xb840b5837f0eb9))) (q (q (w 0x1ef42e6881505aa 0x11c02d87fd0216 0x42e6c885c6808f 0x33642e38d911ab1) (w 0x11a16ac449058e 0x2a5c3a74047896a 0xc761d0809a85c3 0xc7e0c1818b0e21)) (q (w 0x3562190c3b50f85 0xb542e3810f072a 0xb560788449058e 0x34da1f2c5d50b75) (w 0x10942de4415837e 0xd6c273444f855e 0x123e33e8bf4890b 0x340a252c18314e5))))))) (q (q (q (q (q (q (w 0x317c3b344ad8bea 0x13d61da876289df 0x14b2280c207177d 0x162a2a6c5f50402) (w 0xb821e4c5890792 0x3184170c5070bea 0x161e3cc8c608ad3 0x76a2cecd770cc5)) (q (w 0x32ba0edc5f50116 0x263463045ab8bea 0x16ac3da45fb8bea 0x184e4d187d90b9e) (w 0x193c34a887b03b5 0x374a0edc6ab0d4e 0x3a0c43b86d10546 0x1f6c30984cd09a6))) (q (q (w 0x76c203841b084a 0x1f540df87d1193e 0x184e3cf80e707fe 0x184c311c4b50f9d) (w 0x1a5443d83488c27 0xa44182866103ca 0x26d21a4c0e7037e 0x108c20e8349016e)) (q (w 0x39c64f84070812 0x12d43e7808b03b6 0x1f4c30987dd0b96 0x1f543c387d10f96) (w 0x1c6a0edc0470f3e 0x17d41db856b04aa 0x76a309c54b0693 0x1f443e684b50ad2)))) (q (q (q (w 0xa0c0504569808e 0x13e46228029036a 0xedc38d85f503a2 0x7463c383ab06b2) (w 0xa0e17582590521 0x172c3da85ab0fb9 0x161c3ee46338b9e 0x15a426887d90b96)) (q (w 0x15a602381db0fa2 0xed41b8c3710b6d 0x215c47784050aea 0x10940b68a050c4e) (w 0x3a743e7875501ce 0x1f6c2e787b5096a 0x1f641ee8c608b0f 0x1e7c3c3808b0b0e))) (q (q (w 0xe9c0e843dd8fa2 0x23bc3258695080e 0x38ea0e8c6270c52 0x1e1c0458163022e) (w 0x1e7c3e780e709a2 0x1f3c26881d08b0f 0x12d42c341d1896a 0x1f3c073842503a2)) (q (w 0x17343ec87b5096a 0x1f6c1ee87dd0b96 0x1f4403c808b0ad2 0x76c023879f0f0e) (w 0xb84224874e83a3 0x1f64023863283b7 0x1f72170c4d3008e 0x173c2e587b51912))))) (q (q (q (q (w 0x255474243dd8fb2 0x1f742e687b51b06 0xb1c3e681a70ad3 0x1f5a0d3c1d1008e) (w 0x23441da838f117a 0x161e2fa80ed01d2 0x192c11081e50bf5 0x164c43583708bf7)) (q (w 0x1a9c20183c30b12 0xa7c0da85fb0dee 0x10943ea835b0b0e 0x21ec4db87d686e3) (w 0xd6c20386a7076a 0x38c43eb45878faa 0x193c10f8231076a 0xa7c0da84e70da2))) (q (q (w 0xdc4266858701aa 0x15a421287d506b6 0x15a623385f086e3 0x15362fa852b0a9a) (w 0x21ec4e483490fad 0x119c297434986b6 0x16ec2c988ab0bd6 0x153426683490dee)) (q (w 0x17d42e687dd0a8a 0xbca1a4c4250faa 0x37040f9895b08ea 0xa8c1a487b504ca) (w 0x1f6c3e885f506e2 0x74417081a70116 0x11c31180470f0e 0xb860b68754834f)))) (q (q (q (w 0x43c4aa83e301a5 0x1124078807506ae 0xd2656b82c70876 0x22641b8c2311b99) (w 0xa745d08a3901aa 0x168c2c18b4b036a 0x38240ed85c909ee 0x1f343c385f50a0e)) (q (w 0x11c0e882c7034e 0x1d41a482d483b7 0x30641c78b7a80eb 0x37cc2fa829f0536) (w 0x1f3456b8909058e 0xe5c1c68b7a85ab 0x1f342fa890905aa 0x37243ee42d595ae))) (q (q (w 0xd240ed8c608693 0x1d41b487d105aa 0x2b5c03c80470f9a 0x7440d382c71be6) (w 0xed430987d680eb 0x76e2e787b480f3 0xb5603a804707b9 0xd2626885450a99)) (q (w 0x35741b4c5cd0f69 0x1d40e883490fba 0x69c16a84d1008e 0x1d60b68752808f) (w 0x57a0d3c3151abd 0x5dc38841d1823a 0x66419942d582da 0xe5e2e688328693)))))) (q (q (q (q (q (w 0x340c19743dd8f8e 0x30cc3e143e384a6 0x15360cc8c248877 0x385a2c3c16d1475) (w 0x34c22fdc629037e 0x20c2309cc650b9a 0x1f22311c5cf0b9a 0x2c02084c6230212)) (q (w 0x28a311c04704a6 0x27c0308093004e 0x664199820d12b6 0x334a04fc0470bea) (w 0x20b204fc09f0c46 0x32ea319c5cd1ad6 0x11c04f866984a2 0x188c1288ccf0c46))) (q (q (w 0xcca023c047013e 0x334a04fc309031e 0x5a43ae418f84a2 0x87c44881628c47) (w 0x4a351c08b023a 0x1ac614e8acb01d2 0x1aee38c811d0e21 0x2c82360ce0d0f75)) (q (w 0x85c2f746cd860e 0x1d140c487d68da7 0x5e40b987388dd3 0x1bde0c98b208deb) (w 0x5dc0b982510e1d 0x5cc0b687308df3 0x17d41298bbe8dff 0x1c563608e028e27)))) (q (q (q (w 0x1d363e185cf1051 0x68a3a7c251065d 0xcc4197877784a2 0x12dc10a8047062a) (w 0x1e661ad88208f2b 0x22c3cdc3b51276 0x20842c98a26908b 0xf0c1ad89e71052)) (q (w 0x2bec53b88570b9e 0x20ac3e187330c4e 0x11c68a83b517ca 0x397c38984b7042a) (w 0x8540238d090546 0x1e541628315096e 0x17c42a588028e27 0x1ad425d8483076a))) (q (q (w 0x361c360815f107e 0x342418a87130116 0x8540238795058a 0xed44274713896e) (w 0x1bfc25a87128f2b 0x1c4e25b8215008e 0x1c4a426c4350f8d 0x50c2f8471386fe)) (q (w 0x1e6389807890bf 0x5f439881870e21 0x61e37b870e82fb 0x1c4e3a584351065) (w 0x1c82426c84d0e6d 0x21be1db84b50dee 0x82439cbe50e95 0x173439b876f0f6e))))) (q (q (q (q (w 0x4d435e862d10e6 0x4d637b872c8043 0x215c37b83e51a61 0x4d40c38be50c4e) (w 0x8425d82a3076e 0x85402382c510de 0x12d46844021896e 0x12d438a4135896e)) (q (w 0x12d47008808830f 0x1af4316818687cb 0x1cda38ac3e50976 0x18b443985cd17ca) (w 0x11c09a87150d7a 0x1cc2437c4b7042a 0x11c439848d17ca 0x1d9a439c4b7042a))) (q (q (w 0xbdc4164881891a 0x12342e6875285ef 0x12ec4b483b505ee 0x4d4010871510de) (w 0xb1425b8215008e 0x59437c83328043 0x85402380210df3 0x1f40b04021896e)) (q (w 0x64c1db84888e2b 0xcc40c98d310662 0x12343b1486f8042 0x220e25d83b5105a) (w 0x224639b85cf0e8d 0xcc4197886f0eed 0x12dc10a80470042 0x68c0968b808043)))) (q (q (q (w 0x1d3c25b8215008e 0x20223bbc3310042 0x39ba437c74b084e 0x25a409682530bea) (w 0x22561628cbb16e2 0x20b2440c8811065 0x16ec27d85d51676 0x189c42b88810b7a)) (q (w 0x1bdc1f283b510e6 0x17d409a84bb112a 0x8425b8215008e 0x1bde3bb82c50546) (w 0x1c8238ac0db0e29 0x45c70147779bca 0x1bdc35e862d16ee 0x85402386f90042))) (q (q (w 0x15ac4414021896e 0x109c64246f78bea 0x17d425a856b1a2a 0x1bdc25b8215008e) (w 0x1cc408e87368def 0x18b40c38e0317ca 0x85402386f70d7a 0x83c1038313096e)) (q (w 0x61e01083070042 0x11c0c383130dfd 0x8601084b7042a 0x12ea0c3c5cd0f8d) (w 0x1c3a37bc4b70f2a 0x1d0a439c17702e6 0xda43ee4883884e 0x227e03c8021112b)))))))) (q (q (q (q (q (q (w 0x2f92452c5cd0fb9 0x12d43e78427143a 0x85402386f50e72 0x80c0a748b9896e) (w 0x4b43e782ef0bbe 0x12343aa84b5061a 0x1f742fa84b70906 0x227c03c80211172)) (q (w 0x1e60c988d68043 0x245a2efc193166d 0x288a44fc2c504ca 0x2a140608bbd0a4a) (w 0x85c18a8e4a8a4b 0x8454a48b98b42 0x5cc42248cd8636 0x844668aa1084e))) (q (q (w 0x29340d148458636 0xcc419782510416 0x250e1838dc0922f 0x319a4a7c02d13f5) (w 0x94449e49578116 0xc2c162891692bf 0xc6c0108aa092d3 0xbb45828bcc92db)) (q (w 0x25be09684a119e6 0x1ad40248d0b0ded 0x3540ae883f013a 0x944035805d183e) (w 0x50c0d181331a56 0x120423c81170906 0x3d45534049896e 0x1241a1838f0026)))) (q (q (q (w 0x99c64283d311ae 0x307a024ca95150e 0x1ae14f8419006e 0x120c0ae886d0ded) (w 0x4ce2408479022e 0x11e237bc3eb1549 0x163429185af07f2 0x148c23c486d9922)) (q (w 0x118c34e83eb1303 0x104c60f8d2b06c6 0x21b414a8db50832 0xf4c2fb8ddf152a) (w 0x21145508048931b 0xc6c01080ff02e6 0x12dc4c64049842a 0x1244b68c85058a))) (q (q (w 0x211407f831b0042 0x21660c988588093 0x1b6189806d02a1 0x2d82230c19308c1) (w 0x250c024498d952a 0x21342e687128093 0x26d627685f6934b 0x26de41685cb1051)) (q (w 0x25b40248a35876a 0xd4c1c08b788093 0x28e61628bcf0a22 0x3062526c5cb1011) (w 0x2a1c099847b00ca 0x3545dc83d311be 0x1ad425d848301ea 0x85464289c3107e))))) (q (q (q (q (w 0x293e06a831b0042 0xf4c61385230265 0xc5428b85f094b7 0x3fc52d8c8494e7) (w 0xb1414a80d502e6 0x21140b980ff149e 0xc6c01085f712da 0x1aa2527c8cd0092)) (q (w 0x28643e146a9862a 0x10641bd84629433 0x24245cc4a5b8826 0x10646da837b1a56) (w 0x248c1e98c1f0826 0x124527831b0042 0x21144b688cd190a 0x2a4e1628794949f))) (q (q (w 0x106c25b88770f29 0x3fc52784b71526 0x2a1a3cac96d0092 0x293e10a80f304e2) (w 0xa740358a8504e1 0x85418d8021149e 0x15142d486a8949f 0x293c16285a9862a)) (q (w 0x241384a4f990a 0x9c668d81d5150e 0x25b40248845149d 0x20ba3cac8cd0f2a) (w 0x250c3ca48458b9e 0xc2c334893c919b 0x1243ca896d1912 0x17343a54049919a)))) (q (q (q (w 0x173412146698e6e 0x1244b68d148f2b 0x233616186d68093 0x16241a289091771) (w 0x1684466850b09d2 0x235a274c2c31b46 0xcd2466ccbb0332 0xb0c4664a4f84a2)) (q (w 0x1f1a024c96d0092 0x13a42fb4845908a 0x35e2274c2c31b42 0x872466cb5d189a) (w 0x11bc5c748a39146 0x1d14213880292db 0x1cdc21387ba9527 0x296c55d83ea952f))) (q (q (w 0x1caa553c3d31ae2 0x12d46b84abb8102 0x20de10a8836958b 0xeea563c55717d1) (w 0x154c714485990b2 0x191e2fa86469597 0x17a2569c0c31aad 0x3446645e98ab6)) (q (w 0x140e26b8502919b 0x384256ec1ad1c55 0x5d43364aff831a 0x2c060ba8dd48cdb) (w 0x25ba3c8c9b30f21 0x11bc177496f8622 0x2d5e2ac8d7c964b 0x307a466c8cd0211)))))) (q (q (q (w 0x2c9a553c3d3154e 0xafc1df4b2787a6 0x16f42b2859b0b32 0x173c3de42bf8b6e) (w 0x16de0248dd0877f 0x35045b8c08b1275 0x172c54a8b738e96 0x2a545a982be96eb)) (q (w 0x189c31488570dc6 0x1f411d80db02c2 0x1cac3be87471052 0x4fc5ba87f11062) (w 0x10ac69f42bf94fa 0x29f415f813f16a7 0x172c56d8b72857f 0xd6c4114b75857e))) (q (w 0x1d1c03e893b15b6 0x2d4c15f8b750e56 0x67c0ce8a7d027e 0x2a225a9c1650b6e) (w 0x250c3de4b75825a 0x1245a988150b9a 0x2dee215870e96f3 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696149510),(16,1004403328727646255),(18,117660227911766),(28,1121530463943147702),(35,123160269013145),(36,106115153797167),(38,139104529899703),(45,1425454),(51,133605092581515),(53,69521425950599285541626006),(54,8117436673482283974795),(58,837755299107913761),(60,106115221397649),(61,1771099121151471960081),(76,16913031354),(79,869297544232149145),(88,100615380738087),(92,14942159963120948363279),(98,116009685147786),(111,1085498367919120529),(113,1062946280492335165),(125,130304678641818),(126,139104933011613),(132,16913416378),(133,623997043402050974995499638963),(138,828762947153240211),(153,5030631860027602778604441228804118),(154,1117015313335722073),(159,138554707198038),(163,26296534923593984359268377),(165,22146539530),(169,130857723052207),(172,36572035410388215885144078),(173,31133086873864435642056721),(190,702645114417979425),(195,136351925117048),(199,131956429299889),(211,1139547061408899265),(216,1062972119418273889),(217,138554572750960),(222,15053106169082507141186),(226,10846928735012546469894),(227,10847144912192706764806),(232,1288061931168702478),(233,19949416039627408573284358),(237,105565599457344),(243,122060152815702),(244,163831125205002),(246,601696894284350887331099623488),(265,837749804301860979),(267,75264635291046463315312792),(268,16241942714),(286,130854434250767),(287,123616834470152191827386402),(289,138554572243041),(301,117659421818895),(304,11289920815357093109778),(312,8929260061856649109678),(317,123160268374102),(318,6491118844266153468700924303376398),(321,93698687838172068329078806),(323,15973564593),(324,9187564047073665368240),(351,41875712504042078365354214738654257184),(352,297135834677153679077911314456),(362,85771571437601),(368,864776896872185889),(379,1135029711375663216),(382,7084252354570109820987),(386,16624574905800796888285198),(398,8154384206473894936712),(399,702640713217089569),(400,131953878376506),(404,9335043381186522202257),(405,1116992773347090489),(420,869298093987930257),(431,157233317101590),(434,8781690634857973473415),(436,105565599539264),(437,126457260597382),(438,126458200121478),(440,797162975118229526),(446,133606300901577),(447,2072733),(453,181424519471114),(458,134702188167317),(459,138555109081147),(477,117660630597718),(478,9335151503314928599234),(479,123157785501792),(483,1540294300318351379),(484,1099011914909302966),(485,1522279351851835410),(487,1121502422369616022),(493,1089988771796639890),(494,138555109621880),(497,132507124637880),(498,9298163401634934923350),(501,133605831155925),(503,138554908754131),(507,75264524574548275565707448),(522,13208337187767973240879),(534,16980074635),(536,138554572750945),(541,8855274904080005603375),(542,977399330331181209),(551,113643491624268673533354039),(556,9335169526510806311126),(558,1117015867454570648),(560,12953297041),(578,1612345298024849446),(580,102264246083600),(583,107295856132375647535620130),(589,1135009370343219216),(593,1139534415615557826),(594,4612122915974116999197),(598,132506117972144),(615,23757471843),(617,16242229475),(621,206716307021912),(628,76473745663670770852094105),(629,133606300901530),(631,9150404801458388541468),(633,4827785482278861670450123736801302),(634,131951865110556),(640,139104396099773),(641,36271648864101102147403810),(642,2434166482744992868098160277864488),(650,9150666055327894225062),(658,601711100896761335347867213971),(667,133050571571313),(668,9298239962829606625341),(669,200119438647372),(676,76473745654672369502593229),(678,8265010628270916247648),(687,9335174029561080512725),(688,1116998270905163831),(692,1139540463063752892),(695,1121528814205739184),(697,13208395741161340067878),(700,7626953570371634206016490371997718),(707,1288082823701569558),(715,13872496542212319518776),(718,1400667318371532822),(719,13724936101522781667380),(724,139104865894593),(725,139103389343931),(731,9298249007417693495343),(735,138554908754137),(736,139104932995265),(744,224308694499386),(751,1085473625686122641),(754,139104933011644),(756,8523269561548874842287),(764,8892402621749917139120),(765,10588894999310626013198),(766,1747451634491129890),(767,282280554242613596177530372114),(768,14942159955973048975366),(769,15089733908562725388294),(770,1842027226665910306),(771,1896113853172211750),(772,31435871654542306642878486),(773,3514655),(774,1292559484488859662),(775,4464580488031405129753),(776,3318025),(777,138550948528225),(778,3449113),(779,3514649),(780,3547417),(781,3186971),(782,163425615864559321056148537350),(783,34457485285851971472023562),(784,3416349),(785,1008892084880678929),(789,9150593972441799458873),(790,3547423),(791,1787984031137464354),(792,1805998429646946338),(793,138554572406843),(794,219910647988282),(795,222109671243834),(796,25942769225122153478127861994331950864809295323162),(797,3186983),(799,3186987),(802,91583030719768198914506766),(803,8228076619823022727303),(805,3481903),(807,3547439),(808,12987052816778924843040),(809,3186995),(811,1819518576525467666),(812,3055923),(813,1589801458478759958),(814,76473745654671270393479362),(815,131956831207521),(818,3547447),(819,9335147008512400974026),(820,138550948593688),(821,13872496542762075086873),(822,292766964282212369),(823,1139547057717338269),(829,3547457),(830,3187043),(831,34458075653734221088358466),(832,3252579),(833,307039356319737415769300418588),(834,3285347),(835,14942313105852063088706),(836,15052993570294320398402),(837,3187019),(840,3383631),(842,3481935),(843,3514703),(845,3187027),(846,121509458231453),(847,3318099),(849,2176931999320914501654),(850,75264635295540715751743671),(852,16980541633),(854,3318105),(855,16175087821),(856,7158165463548002771082),(857,124804368777350),(860,3514721),(861,837755302261776400),(863,80273610948675),(864,963872585308356635),(865,1035908187906162790),(868,3383655),(869,3449191),(870,106115422748817),(873,626472924513693461712236642456),(875,9335174031211019157688),(877,277330306866276256178634031138),(878,1089951383434608754),(880,3088753),(881,3481969),(882,133605092835482),(884,8855301930079440609313),(885,1008906933858443360),(886,138548666589208),(887,1080944184179867760),(889,15973761226),(890,105563317608481),(891,9298276039463033053394),(892,869298092376858657),(894,1116972981198831736),(895,85772108308513),(896,526966790027632680),(897,1544791853705740358),(898,1071967774539333786),(899,1094477526137757862),(900,3416445),(901,1949921),(902,1080959577744744497),(905,9298275989428407902297),(906,10551929449170115698705),(921,1080966175620202523),(934,133057014612080),(935,106115490054289),(949,9335174027360312295618),(953,122408203798455938494070850),(955,86446091957475162175307802),(962,1012721393541574235948188934158),(967,133051108532248),(968,999910181373714586),(969,76473708765680674348269762),(970,138554572021819),(972,1080990361923018823),(973,594280735670675088026890346510),(1011,27112915043),(1029,1000285777286411089550051131417),(1050,133605160050886),(1051,1080969473349263407),(1052,196819561537571),(1053,9150233644884560453681),(1054,1360113478899417105),(1055,3383583),(1056,2629919),(1057,176473763954710),(1058,136355683713144),(1059,31435871654537908059422734),(1060,9150621011627119288416),(1061,9150621011629736509529),(1062,9150422813660022513722),(1063,9150666047626010296409),(1064,2941215),(1065,1292568830941724704),(1066,102816283074587),(1067,3449209),(1068,963872585375948886),(1069,1445722008624889912),(1070,36574286156377732283760672),(1071,9335115454173991379099),(1072,133606233923782),(1073,16980385952),(1074,3383599),(1075,29319845722928920706416662),(1076,36574286124867380446691360),(1077,13872496542763753201752),(1078,76171477315288313934528690),(1079,9298122867041077305433),(1080,3088695),(1081,83572548182049),(1082,123709823836320),(1083,1139547611231617208),(1084,102816283967627),(1085,3481959),(1086,129757338747019),(1087,100617260548153),(1088,9298275991627162722397),(1089,8486186877131357364311),(1090,1071959527396786318),(1091,103366643630123),(1092,828762948495417479),(1093,103366643654795),(1094,103366643761179),(1095,11806425149669892284448),(1096,133053390454808),(1097,8855139778499468304443),(1098,138551351525440),(1099,8191322754810400415879),(1100,123158188392481),(1101,8965991420966902775942),(1102,11437526296992653131814),(1103,1121529910831571127),(1104,129754184671371),(1105,1771099123350495248398),(1106,138551350526011),(1107,1139547061408899243),(1108,1288082823433101326),(1109,16980541611),(1110,995401079087431744),(1111,16980517096),(1112,15101296800),(1113,123709823656089),(1114,139103321989273),(1115,9187564043226314105007),(1116,626472924476799973565153083544),(1117,1139547611231568050),(1118,1139543212849643722),(1119,2398346971950310670350),(1120,1013431975439237273),(1121,1139513522008596634),(1122,963850593868234838),(1123,29319845722916825407619104),(1124,3449143),(1125,8191327264457543041159),(1126,1135040161904246923),(1127,1134987379708313724),(1128,864771402066083904),(1129,1008886590141939808),(1130,837749804301860922),(1131,12953518240),(1132,139102986444960),(1133,1445681871819423758),(1134,107214867234971),(1135,14899970243),(1136,3383607),(1137,1612380482799722566),(1138,1445703312900284454),(1139,19647073926779507122053142),(1140,1544765462205054998),(1141,1292563883072208918),(1142,139103322226848),(1143,3449175),(1144,2810143),(1145,1292581477405999126),(1146,3383639),(1147,3088727),(1148,2547999),(1149,1292563332980850710),(1150,819735405792378934),(1151,2810191),(1152,106115489980576),(1153,8265010627719214137390),(1154,9150548936445525671993),(1155,1040432131183337622),(1156,139103053611202),(1157,9150593984536427307062),(1158,2892119),(1159,14315123807345938333762),(1160,15973753047),(1161,12617998475),(1162,103366643826865),(1163,9335061413729054163096),(1164,1139516821147631770),(1165,29319845722916825407553568),(1166,239463847357006086736172618399443016044918849696612366),(1167,999917878961684627),(1168,1071959527463968934),(1169,122060220686486),(1170,129755929600175),(1171,1135030263682064480),(1172,133606502359210),(1173,19647258394225192422604814),(1174,9298280537558256320614),(1175,1139547611231748312),(1176,2744607),(1177,9187528005075795230806),(1178,2941271),(1179,139104395731104),(1180,123708011634841),(1181,3247018808625516978190),(1182,1121502422705299632),(1183,1040432130981970062),(1184,1134992872366907451),(1185,133603616317623),(1186,1139516821147631786),(1187,130857387450534),(1188,13208413754460270542886),(1189,2398328957551801188366),(1190,8191322725120096682118),(1191,8965959893569615552647),(1192,1771099121151471960078),(1193,1035930179346415643),(1194,842274297670213779),(1195,3800425643783286423577),(1196,176473763954702),(1197,15973564605),(1198,7626978365444732549724533231452185),(1199,1121502422705299601),(1200,11806208971939372072977),(1201,122059347935315),(1202,122056126128203),(1203,968389932053258440),(1204,76473745578086434610798744),(1205,188022327369750),(1206,1090000867028189339),(1207,9335142494467010289821),(1208,2028448957264014187361744988487686),(1209,247607957051741242705001398278),(1210,1693488165703065656),(1211,13872496542762679066649),(1212,132507124990001),(1213,19647258394225192691040270),(1214,1116976274834137143),(1215,8523395679932774531207),(1216,1076485120411271378),(1217,13208332681418425950255),(1218,130857051578507),(1219,12617998514),(1220,130857051480203),(1221,96718529974000387191210001),(1222,8966117521756805062830),(1223,1860019085119848470),(1224,96723400612527874823880736),(1225,139104597450972),(1226,1116999922856960055),(1227,113647329078528383396937784),(1228,9335052415876587913410),(1229,999917328333758611),(1230,136355885498585),(1231,1292568831210217497),(1232,19647258430258388293386262),(1233,1139547611231699126),(1234,9298276008121984622681),(1235,999920077649698963),(1236,130854568714382),(1237,1103514963975757970),(1238,132506990731465),(1239,132507124957233),(1240,131953878761530),(1241,14899765402),(1242,128108608602279),(1243,138554707411056),(1244,139103322226904),(1245,8006792248282808721548),(1246,1139544860908855483),(1247,136355885326525),(1248,1035911484024561697),(1249,157233317150742),(1250,1094490721619607746),(1251,123709958037715),(1252,13208413754460270772294),(1253,136904298954967),(1254,8597196167026495209627),(1255,1013431426757615810),(1256,8929066404872709161106),(1257,999917328870465671),(1258,8191349782456284315798),(1259,105562780868672),(1260,131954281414720),(1261,9335137990867450216649),(1262,1013429227600052418),(1263,68010268676081000415510678),(1264,1121520016837673154),(1265,9298280542513307254996),(1266,123709890822338),(1267,13872496542762007986201),(1268,16980517053),(1269,8929021365024385925136),(1270,292766414593712160),(1271,8486326530506415587462),(1272,684627416971264024),(1273,18438295717155610491568150),(1274,16980516913),(1275,7627097171416228316220263823319101),(1276,9150454358654328242328),(1277,1094477526070509718),(1278,1094477526070542490),(1279,106115422830746),(1280,131955757334545),(1281,139104060383445),(1282,1288077325875019790),(1283,1094496769738989718),(1284,139103120760986),(1285,133605831188693),(1286,12986944727638752886809),(1287,139104597319868),(1288,999917328870744214),(1289,819734300642893839),(1290,819750799357165583),(1291,11806208973589243494429),(1292,1080982122230399088),(1293,3247018815222586753046),(1294,1292586425544015904),(1295,122059885224090),(1296,1288077324331466777),(1297,1094498968359362743),(1298,1013431976714576017),(1299,134156727935186),(1300,2066283061724913516558),(1301,11806479192865420607517),(1302,1085498366912733360),(1303,36574286084320138514333728),(1304,1022428728394137754),(1305,1121528814340202672),(1306,138554707411041),(1307,1013429226861772953),(1308,76171514204273412018806967),(1309,1288061931168702486),(1310,63475173277808086433841299),(1311,702645114417455128),(1312,7379490350989369811084),(1313,139104194674893),(1314,68010268698601747331432608),(1315,139104395731089),(1316,106115422945456),(1317,130857051701387),(1318,138552827338838),(1319,106115221422225),(1320,102815746203675),(1321,102815746965565),(1322,1396214294534086678),(1323,1292563883072307222),(1324,2066283061724913549334),(1325,614085967522769794793001386134),(1326,3514711),(1327,1013431976445812881),(1328,1094477526070411403),(1329,3247018815222586720270),(1330,1121502422705299616),(1331,6493974576207536177288),(1332,3247018808625516986390),(1333,3247018808627060539418),(1334,194065949999126),(1335,8781695141208057626798),(1336,15906619595),(1337,1139542112599769281),(1338,999917878962176135),(1339,436896997308579865),(1340,139101174235281),(1341,138552827101243),(1342,138555110080632),(1343,69521425955105635693035714),(1344,1585386372356341792),(1345,36574286084320138514137113),(1346,1035943925054292115),(1347,1035929081647349934),(1348,869297544366366874),(1349,1288077325875019802),(1350,29319845722928921511723030),(1351,1974497),(1352,157232310468625),(1353,8855401009271242760281),(1354,1892574),(1355,7896044216647773003834),(1356,1121530463808970968),(1357,15101214925),(1358,1134992877668802653),(1359,122060556353741),(1360,1974494),(1361,1013431976379097248),(1362,9298276039463033012434),(1363,5030639292806511193128895627067542),(1364,9335119975917305544858),(1365,9335115471767922434203),(1366,136905372827879),(1367,132507124990154),(1368,139104395927753),(1369,11437508310082001494038),(1370,1121530461929537689),(1371,8929224051753341321418),(1372,1117025214578606280),(1373,1089950282311655439),(1374,999914579554689163),(1375,139104530301141),(1376,1396163716999209010),(1377,16175136973),(1378,133605160050823),(1379,133606166577322),(1380,15101296856),(1381,132506654941360),(1382,116561857282242),(1383,282270278373146871828672757766),(1384,4464634531228745654297),(1385,103366643605651),(1386,188571210792974),(1387,1121523314298642585),(1388,333304857480085518),(1389,16175128798),(1390,247607957310063223079140941863),(1391,134156727894231),(1392,106114684526745),(1393,1013431976714248337),(1394,1013431976714281105),(1395,1013431975707648145),(1396,1445722007819452472),(1397,299615645461891771489036132384),(1398,596759038729228549665967243296),(1399,1013431976714281113),(1400,1139540462862344379),(1401,5132056291677862923232846442594336),(1402,106115422879904),(1403,133605830877331),(1404,136904298913997),(1405,3247018815222586753049),(1406,132504104689824),(1407,8302034738949739716753),(1408,292764765258956817),(1409,1612345848116297815),(1410,1139532765811146906),(1411,1121515618656944322),(1412,121510599155912),(1413,71938244396500788295458962),(1414,8892375605650314936494),(1415,4464503924086947323918),(1416,7626978369070845925781767211909152),(1417,849303339624973870246088081440),(1418,123709823844567),(1419,8523395679932774801543),(1420,133056008208589),(1421,7564079388915934544008),(1422,157240564908054),(1423,122060555247643),(1424,106115489857681),(1425,122060555313227),(1426,995407130697097386),(1427,1094496769671291015),(1428,9335169527061703000269),(1429,1540287703315832914),(1430,931039717331005828323848421448),(1431,5132066197919072488653884682371286),(1432,9335169527061367455961),(1433,11806353092076122865689),(1434,8892402627248079315142),(1435,1085473625686147217),(1436,1085498367919333575),(1437,1085498367650832529),(1438,111063225196698),(1439,238054401114138),(1440,7261830577983853547571568783458310),(1441,103366643826845),(1442,133606502359229),(1443,1139516821147566234),(1444,133606636576970),(1445,1121515617918664857),(1446,869298093920854161),(1447,1067477921022230682),(1448,139104396042441),(1449,5111781311527909900381284811939887),(1450,15973507259),(1451,842269348726972551),(1452,1949911),(1453,1094492920508293259),(1454,122060556165259),(1455,113643491673817066601381971),(1456,8966153550553824026798),(1457,1121502421899804825),(1458,120960373448843),(1459,12618099930801560543254),(1460,16309346506),(1461,1071983720075436198),(1462,12618861024295111622678),(1463,76171514204273961841959128),(1464,3247018808626523668505),(1465,623991298642828192872552325152),(1466,106115422896285),(1467,12953542810),(1468,5111781306087743712115453525762095),(1469,5608458783280471924752),(1471,1139543211641413819),(1472,106115422945434),(1473,11806479192865622130720),(1474,1139540462862344349),(1475,16980345019),(1476,139103389196475),(1477,16980517009),(1478,1089974476467519658),(1479,133056746307754),(1480,1139543761531543739),(1481,1139516821147484305),(1482,842273746773524627),(1483,16175055023),(1484,16980344989),(1485,37783396393906147640672288),(1486,76473708765680675019522236),(1487,720662261774008456),(1489,16980541660),(1490,1288059731944095769),(1491,130307027779789),(1492,9335174031209475530946),(1493,139104597450940),(1494,1094478076094898330),(1495,139104395952285),(1496,133603213631627),(1497,8966117537701804040339),(1498,1121529913046376658),(1499,1094496768799236243),(1500,139104933011676),(1501,1139543211440177346),(1502,1094477525197996179),(1503,139104396099760),(1504,1094478076094660755),(1505,1042470036902331519248535846944),(1506,133055269281878),(1508,9187568543526802768066),(1509,2066283061724913541134),(1512,13209463093723271061574),(1515,846779546028163211),(1516,100065222729782),(1517,123157517049910),(1518,131956429209654),(1519,131953609941046),(1522,1288077325338148889),(1523,102816284008602),(1525,102266796220470),(1526,4464548965583463874585),(1527,1445681871819456526),(1528,15089733922307694616582),(1529,11806479223652350337056),(1530,117269494144196338226946082),(1531,8781672607813335302286),(1532,122105197422654854925770786),(1533,103366643761309),(1534,103366643802266),(1536,133606166700245),(1537,16174669966),(1538,122060556288147),(1539,73450582312183234219262006),(1540,103366643761299),(1541,1855536378965327904),(1542,67707852753721205614714937),(1543,9335052415876453646490),(1545,16175186095),(1546,1040449725516693654),(1547,6899906535768877908119),(1548,873796744135131270),(1549,8966135548799832473746),(1550,8486502191235264069775),(1551,8486502191235264069766),(1552,8486502191231237513350),(1553,1896081971361939512),(1554,123154966913120),(1555,133605831139506),(1556,8966135551548611543186),(1557,1040432681274695830),(1558,64684099083895969310842941),(1559,11806208973588706598929),(1560,138552827920470),(1562,1346631267655155746),(1563,11806461178467179749408),(1564,132504104689848),(1565,1049460773398061206),(1567,8191322754260644618390),(1568,16175087818),(1569,134706416558269),(1570,1071983720074961031),(1571,34154552751084675411476494),(1572,599230082293228958457462407307),(1574,1089992620221554834),(1575,8486511180284925698087),(1576,76473524208156399027896474),(1578,1121528814340243657),(1579,1094505566838562986),(1580,102264245985338),(1581,6715407572583371096198),(1582,123158188138560),(1584,131954281029696),(1585,8486511180286066548775),(1586,102264245854266),(1587,3800425643782279733262),(1588,1540279456911474743),(1589,8264843975289668640829),(1590,131956429291584),(1591,8265006132916753858593),(1592,15101173914),(1593,138553498271803),(1594,138553499009120),(1595,123159664533590),(1597,12987070831177165439005),(1598,16175087786),(1599,19647110851798349490888718),(1600,71938244450550581296488618),(1601,3209985700644520198158),(1603,8781523980780100255919),(1604,139104865894587),(1605,100954161410866409458188302),(1606,824256600088977543),(1607,16175169711),(1608,1135043461848514738),(1609,1085464278964977830),(1610,105562780737600),(1611,12550815898),(1612,999910180568653971),(1613,8781690634858845749382),(1614,1094505566838505638),(1615,1035945574924869696),(1616,1094505566905884838),(1617,1860043827621675046),(1619,1139543759182545066),(1620,139100771532939),(1621,130853629116558),(1622,16980517039),(1623,139104194674875),(1624,16980394159),(1625,1071959527396688014),(1627,8302034750497766260896),(1628,73450730043779953600913542),(1629,16107307105),(1630,127558852591782),(1631,136354475409528),(1632,846779544618786955),(1633,1139547611231781052),(1634,16175136944),(1635,1094492917286953099),(1636,123155503054865),(1637,102816082608270),(1638,1071980969685639343),(1639,131956428898400),(1641,16107962512),(1642,67103352950441142543122578),(1643,8781690634856295686279),(1645,86445280471873255691780110),(1646,16175087791),(1647,9298280542513844240568),(1648,122060555919499),(1649,123709958062113),(1650,130307094601894),(1651,13577348635934797389872),(1653,1013431976446140561),(1654,139100771664029),(1655,1139516821147680944),(1656,914332989407846546),(1657,999920077649698973),(1658,133606166700233),(1659,8892398124748299206850),(1660,9187528014428355788994),(1661,1121502422638190768),(1662,1121502422369714342),(1663,9150422813659485626426),(1664,9150548930945954291766),(1666,71938244446040934288015515),(1667,1008923974476701785),(1668,1117015867252736089),(1672,70428415494743934782554306),(1673,8929233021562488823895),(1674,131951596675096),(1675,139101174431919),(1676,1071953480082833547),(1677,1089973376754573478),(1678,1818799),(1679,8302034744449780940953),(1680,1135030261869674529),(1681,15503966383),(1682,122056126210131),(1683,15100805277),(1684,68010268703093799133618329),(1685,102265051635847),(1686,1085498367650685073),(1687,9150454358654328373400),(1688,138548129792097),(1689,85771571437596),(1690,71938244396500787288752267),(1692,1071953480082636839),(1694,9187491980682326179997),(1695,138554706690072),(1696,1135033558256771143),(1697,5276061572045281165334),(1698,101167351849095),(1699,136349106503793),(1700,126458870505574),(1701,9298276032309361516649),(1703,819740354534367366),(1704,132502963740838),(1705,123709823729818),(1706,1121528811319943351),(1709,16175169712),(1710,9298276039463032807607),(1711,1139547061408899260),(1713,139104060448956),(1714,8302030247998388715677),(1715,133057014268018),(1716,106115422945455),(1717,138548129792113),(1718,13872496542763753201720),(1719,873801694353686703),(1721,15089733908563463725062),(1722,999920077112828061),(1724,122059885076619),(1725,12550750365),(1727,1094478076094898346),(1728,896317493198766215),(1729,1094477526137757831),(1730,1139547061408858300),(1732,102815746203699),(1733,1139547609755197624),(1734,626470506440229363530265460768),(1735,75263934283242612441890950),(1736,9298262511619103187123),(1737,124258371362986),(1738,968375087236792467),(1739,1022438075786420378),(1741,1135044011537268920),(1742,11437499272096421175318),(1743,103366643802259),(1744,139104395731128),(1745,1139547611231748280),(1746,139104396001450),(1747,1139544861982597307),(1748,117657945169943),(1749,963872585039691799),(1750,117659959230487),(1751,123154966257689),(1752,31131869213123432084062222),(1753,9150620988537844391975),(1754,133605092442262),(1755,183623408468015),(1756,1504258906229653551),(1757,1396163716999208998),(1759,1292580925502537766),(1760,133603280773303),(1762,11806425149670160719904),(1763,1441187618913443865),(1765,968380582781444234),(1766,216198623187435542),(1767,792357796324418850233786949664),(1768,138554707279968),(1771,10588976087196683132960),(1772,133050571571297),(1773,869298093920878737),(1774,589316285113278448538756702378),(1775,138555110088899),(1776,1099011913835569335),(1777,8191327264458147258515),(1778,1288055334098911249),(1779,122408351372412926619615298),(1780,11806461196059701379097),(1781,123617277192009961460531234),(1782,139100771704989),(1783,11143175525098584399910),(1788,737901123225225348589054918695),(1790,1071953480082636939),(1793,157233317150746),(1795,14351864157160289263626),(1797,1121530462734844057),(1799,132507124736170),(1801,999916770792316961),(1802,123159664787542),(1805,1071953480082833423),(1806,15101075613),(1807,1292580925569687590),(1808,106114617417881),(1809,1008923971859169297),(1810,1135040156803350662),(1811,1008923973939765334),(1814,136355548954721),(1815,133055268962363),(1816,16980517040),(1818,117657408774230),(1819,131955757809750),(1820,126456052375695),(1821,124259780747418),(1822,133055269781590),(1823,1013430876934217881),(1825,123709823795354),(1827,122609908580438),(1828,139104395952245),(1829,1139547611231649980),(1830,102816082411559),(1832,1139547611231740086),(1834,1532061),(1835,1071952929991303310),(1836,123157785583712),(1837,3209985700644520198170),(1838,133603213631642),(1841,1292558934397468686),(1842,1734183115005916004366),(1845,1071986465498595425),(1846,15906332826),(1849,138550679396406),(1851,873801142450143366),(1854,133057014022241),(1857,13208332681419566800943),(1861,2398346971401226027025),(1862,16980074650),(1863,130857051857066),(1865,299610809352780439751368302624),(1866,9150404794861318774800),(1868,9187564047073665368209),(1869,16617053857906804223007045228454862882),(1876,132506990665904),(1877,139104395976880),(1879,15052993577442286780445),(1885,73449401725068866489630854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x250c5bec35b0f81 0x23bc2038d410b9a 0x155c04581610c4e 0x250c6d54ba18bee) (w 0x2f1e06d874b0b9a 0x1734419842b0e95 0x2f1c5d0894319fe 0x5945a98b79033a)) (q (w 0x17344a187ba96f3 0x2d4e5a98b791012 0x68a5bcc4951739 0x45c5a3496f92de) (w 0x18b410e815f03ca 0x14d42b286e70c9e 0x8c44078d851092 0x25bc1618cef1872))) (q (q (w 0x594024872300fa 0x1d024b7cb530616 0x25bc0cc8d0912ae 0x1ff40b28a95101a) (w 0x12440883bf0092 0x2d4c1858b7892df 0x173c38c4b7992de 0x10125d0c72b173b)) (q (w 0x1f1c3e187c116be 0x20a25afc5cf19fe 0x215c4778b5f0772 0x1f406d81610c4e) (w 0x2a5471e8ba11122 0x67c0ce8b79034e 0x69e5a9816512de 0x1d024b7ca951019)))) (q (q (q (w 0x15343fe8d091276 0x25bc407808b06b6 0x59402487fd1542 0x2c3c35d8afa8a9b) (w 0x11e41338cf092df 0x1aea5afc59108f6 0x10ac57d896f00fa 0x11e42918b5e8d77)) (q (w 0x20924b7c3c3092a 0x25bc35d840906b6 0x36c4e1862711de 0x25be1dc87448d77) (w 0x250c71b86bb0e1e 0x67c0ce8aa1152a 0x69c2fb854d032e 0x333a0d3cb5302ca))) (q (q (w 0x1240d385b70b82 0x173c4b487bc8a9b 0x20442db854d0332 0x26322a6c049034e) (w 0x36c51d46bb858a 0x205435d8e5892d3 0x1240d3854d042a 0x1aec27488b88d77)) (q (w 0x13a60d382c50a9a 0x4240d38d551471 0x2cbc578454d952a 0x17dc1858495141e) (w 0x9c40d384e90a9a 0x2a5410a81a7058a 0x322c3198c588a9b 0x1a942c284810712))))) (q (q (q (q (w 0x3e40058d2b18e2 0x6d467e829f04ce 0x2a840cb82c512a2 0x5843148695113e) (w 0x22c0b28939178e 0x1616274819f034e 0x1734397823b1059 0x161461846a58876)) (q (w 0x227c0cf8aa10d4a 0x2a540d384e90a9a 0x1a961a285888b0b 0x17ac2a1851713c2) (w 0x17dc43b85a1097e 0x69c162854d0b0a 0x33fc3dd41a789d2 0x15360b7871089d3))) (q (q (w 0x172c2c2c1670ed1 0x4b435dc2bf147e 0x69c19981ff13fe 0x22e60b38762913f) (w 0x1b3444f83090d75 0x5bc15f46bb834e 0x1aec36687470e56 0xc1c19842bf834e)) (q (w 0x69c15f82c30d77 0x227e1848bfa857f 0x4224c6c1671475 0x124c68f42bf857e) (w 0xafa5a9cae31473 0x153215fc1a715fa 0x4222a6ca3f02ce 0x81c53242bf857e)))) (q (q (q (w 0xb140d38a3f866a 0xefc40842bf857e 0x12464488ed16f3 0x29925e3c1a7057e) (w 0x69c15f8bc7062a 0x2f1e0ff8d7e857f 0x26c25e6c5cd1ad5 0xccc5e382510c66)) (q (w 0x18ce55082bf034e 0x18ca4d8c96b0fbd 0xfac2644bc7840e 0x27241e184cd154a) (w 0x1bc447a86c90806 0x1f0427e835b0b7a 0x1eec3de87c719fe 0x13244dd8a40979f))) (q (q (w 0x2f3c5e685cd102a 0xb0c1518049041a 0x69c5e38335060e 0x6cc15f8a950c66) (w 0xafe5508633060e 0x18ce40782511849 0x18ca4ddcd471055 0x69c024833311da)) (q (w 0x24dc15f8315057e 0x21aa0d3c1a7057e 0x4a15fcce70dc2 0x10943de463384c6) (w 0x2d5464046e18f76 0x16a476c55903f2 0x2d560d38a419a3a 0x2f1e3a289690ec5)))))) (q (q (q (q (q (w 0x72c2ad89470bd1 0x2f4e03f893a979f 0xb5616a86230e45 0x1d82311c5590a59) (w 0x20043e0874312d2 0x200c5e387c297ab 0x20542128808978f 0x2406189890097c3)) (q (w 0x35aa45cc8b90e89 0x20b229bc5370b96 0x172c4194be38b96 0x67c29b89b697d3) (w 0x1d7229bc0491ba2 0x14dc46b4bfb82ce 0x11bc1c68a4497ff 0x82c5bb85310686))) (q (q (w 0x134c1968dd103fe 0xcb65ff804916aa 0x16c196853715e9 0xee4393432d9286) (w 0xcb668e832c8a6f 0x4222dbc5b700b5 0x67c62c4a45865a 0x16c02487bd0f86)) (q (w 0xcb468e88d70b9a 0x30460cf8d6a97ff 0x235c02d8049102a 0x2ffe5ff882d1a3a) (w 0x21b454d829513bd 0x21b66ef87bd07a6 0xf4c54d89dd14fd 0x17dc2e6886c93bf)))) (q (q (q (w 0x16c0248b5517fe 0xcb61968a451a3a 0x20546088aa313bd 0x377c024832d105a) (w 0x2d545228d1d00b6 0xc4c122832e865b 0xcb654a832c90db 0x1d92522c3d308f1)) (q (w 0xcb2551c74702ce 0x250c644832d9542 0x1bbc1da88d29287 0x16a62d4832c96ab) (w 0x2d7e1e9849516bd 0xf4c03580f1122d 0x160c5af406b834e 0x2a1c0358197141e))) (q (q (w 0x250c02d81a7065a 0x354553406b8b52 0x16e437d862d02c2 0x212404586a90b26) (w 0x2d7a48bc80f1026 0x245c0cb849514e6 0x12403582a30586 0x17dc4a1805b034e)) (q (w 0x1ae0b2832d0b52 0xf4c24a898116bd 0xcb418a806a9303 0x36ba507c8d700d7) (w 0x245e48b874104a2 0x260602d8981034d 0x245c4c084a9098d 0xa8c2fb80490666))))) (q (q (q (q (w 0x16a40358a0f0586 0xcb44a1805b034e 0x1d02035c32d062a 0x173c3e041a7876a) (w 0x16a62e787c2865b 0x20ac4018425101d 0x250e2e787c6922f 0x21142128e2f0dc1)) (q (w 0x664632484596f2 0x1b843e349819b56 0x2a8468e806a8dc3 0x98c6ca406b952a) (w 0xf4c1c78132941f 0x8ac5858cc694e7 0x2346fe4b5f80ce 0x304603780a297ff))) (q (q (w 0x3cc2c683f514b5 0x30c61eb8bb304ce 0x2baa619c0f3123d 0x1bbc4f88aeb857a) (w 0x27ea61cc6c311a2 0x149407c4c3d83aa 0x28d42fb8559187a 0x3ec5c745258862)) (q (w 0x3ee098838f03fa 0x28d613180f313dd 0x312e02d80fb1871 0x312c21a878f0e25) (w 0x1bd4292806b146a 0x30e23c7c06b1a3a 0x2ec44f84c4b9762 0x30c402d8c4b086a)))) (q (q (q (w 0x1e3c2fb86f50ab2 0x1e3e292806b096e 0x2a9c1c780d50265 0x2d641e98c311872) (w 0x1494084806b096e 0x1ac37a878f00b6 0x4ce3c789a51a3a 0x3892292c1d51729)) (q (w 0x3a429240fb81f6 0x347409980fb0a4b 0x175c2ea891a81f7 0x2ec43598d5c8f1f) (w 0x3ec2fb85590a4a 0x269608480fb8266 0xafc2ed85d91235 0xafe2e6878f0f82))) (q (q (w 0x8e415f87950f91 0x3ec035805b112a 0x1ac07d889502f2 0xafe07d81b31a3a) (w 0x10941dd80f1140d 0x3ec4d282bf0836 0x21e207dc06b0266 0xbd44bd413383ee)) (q (w 0xafe17982ed03ca 0xbb22eccca901f5 0x14842f545db8c66 0x28bc241859308fa) (w 0x1d123c7c2bd17da 0x245c17a878f0a4a 0x98c51a85db05e6 0x12dc2ec86ef0022))))))) (q (q (q (q (q (q (w 0xed403587d701f6 0x149609786ee81f7 0xed407d85d98262 0x1ac1da87d702f2) (w 0xf0c2418a8c81f7 0xeea3c7c48108fa 0x1e5620d84250826 0xc94338883f1c05)) (q (w 0x3c4539889090f3 0x23d4595491b81aa 0xf0c24184bb0d6a 0x120423e83bb122e) (w 0x173c414838f0dca 0x3ec3e1806b096e 0x3a6a4d2c3b51042 0x21e425d83ad090e))) (q (q (w 0xbe440c87ed0ef6 0x22c0af883f0d6a 0x246c50c8c1e90f3 0xec415c8879122e) (w 0x20fc33883231bd2 0x1d8c17c808b02be 0x12dc4d281170256 0x1f0c03587d700b6)) (q (w 0x17da095c0fb076a 0x164424088798a46 0x173c414826707b2 0x17c248dc6ef0f86) (w 0x21fc51749a58a3a 0x16343b1859305f2 0x1e542e78829024e 0x246c06380c10192)))) (q (q (q (w 0x1ac3eb812b0dde 0x5e41da80fb0f86 0x3ee03583b50fae 0x1564095c1fb1495) (w 0x3ee68e80fa8f2b 0x21fe0fc826305e5 0x11ea170c17905c1 0x5e43ea491b8942)) (q (w 0x292e0bc88d0946b 0x2ffa539c0430135 0x3ec7164a8d8ab2 0x14cc1a1801281f7) (w 0x3692553c87f03f2 0x150464748a7914e 0x2ffe1008da4972b 0x2df25ebcbd70bb5))) (q (q (w 0x1d525becd410b9a 0x1642618c7dd091a 0x11e2064c0c70192 0x3ea61cc3c30906) (w 0x6243874c4b9542 0x173c3ec418b8316 0x60438d4c538f6a 0x36d20c0c31f0eaa)) (q (w 0x594431431f81e6 0x7cc2a38b8e98bf 0xef61a883bc98cb 0x312600681311891) (w 0xd061a28341081d 0xe6e1aa839b156d 0x236a610c0f31841 0x269a63cc88f0472))))) (q (q (q (q (w 0x8e42b249a787aa 0x323e1c78478990b 0x1e4c4ee83d31535 0xee44104ca58872) (w 0x8240504cb58e4e 0x4460d40a18136 0x432104c347068a 0x8045c74c1b81a6)) (q (w 0x33462b0879e998f 0x3366018802d082d 0x339e0ba816b0e21 0x21ce4398daf0e81) (w 0x1ce2674c2431029 0x1cc2681c75502ce 0xed43744d0b82e2 0x34361da87bc8dd3))) (q (q (w 0x1f32687c2b509e5 0x3644214d1f82e2 0x6143914d379b8e 0x17da0c2c18b0e82) (w 0xa1c516418b808e 0x38b44094d3b8732 0xacc0dd828e9a9b 0x355e1da88149aab)) (q (w 0x342a6acc1950991 0xed44094d0b82d6 0x35ae2aa8d2c9ac3 0x1d726b8c363112d) (w 0x35de17087d102d6 0x5726bec24f0459 0x93c5654d8791d6 0x36562fa80de9597)))) (q (q (q (w 0x2ae2465c0f51195 0x14f46ca4d998a7a 0x5946ed88729b2b 0x36f621f84a29b5f) (w 0xc9a449c8930fad 0x342c6814dc38656 0x342e22184c89a07 0x37263b4816b0fb9)) (q (w 0x374e3a282ad0f59 0x375639381bf0e2d 0x22a26edcde319a9 0x34343e14de39262) (w 0x4a409280129a1b 0x37a606c89c28253 0x32026f8c1f70025 0x37ce191823105ea))) (q (q (w 0xfb61f683f314fd 0x34726fac08b0439 0x5d45484df78966 0x20840df87ac9bf7) (w 0x34ee2a88d3a9bfb 0x37d261acc351bdd 0x23ac4e14dff8472 0xc9a700c0d911d7)) (q (w 0x1a0436c4df39be6 0x1e9a29dc4cf0a76 0x6fc700468182f2 0x36415a88ea8db3) (w 0x2eb40318d7e9c0b 0x38364208dc49c13 0x4a708c2f5117d 0xb41174e1781e6)))))) (q (q (q (q (q (w 0x386613182990026 0x1a92712c22b00b5 0x1c0c20146a5868e 0x360601b8d808e07) (w 0x2aba714c1bf0609 0x23c42044aaf8a82 0x38be1ad84089c57 0x38ce4008c830f55)) (q (w 0x373246ec8dd1365 0x36c44004e37837e 0x1f43904e418f4a 0x393e03f81609c8b) (w 0x2a62729c3b51021 0x90445f4a9987de 0x10cc3444e5f80fe 0xebc1c5442f885e))) (q (q (w 0x71c000835d0756 0x18142fe868f0c76 0x18a40ec82790d2a 0x2f946e688bf1296) (w 0xd7611c808b01b6 0x24fc70c80611249 0xa6c68d81ff0416 0x72c2ad8c2b0bd2)) (q (w 0x4744ac8c2e8867 0x39862598d0a985f 0x30820a8c21102a1 0x18340b04211896a) (w 0x25c2610c07d0c1b 0x25ca1f3c3e7014e 0x2b4029802303b2 0x5840af821f043a)))) (q (q (q (w 0x25c613c862d0c9e 0x180a519c5531465 0x874056802300a6 0x21944e1815f043e) (w 0x28ca029c08b107e 0x307a10ecaad0416 0x140a542c009150a 0x25c4192450383c6)) (q (w 0x5724b8c67b064e 0x29e06b8103014e 0x9f2058c0b1043d 0x1d9206bc67b0c9e) (w 0x5dc0b6872b08c2 0x204213ec1790fb2 0x125c0b2827d098e 0x399e551827d1022))) (q (q (w 0x131a734c3af0d0d 0x23043f98e6f93ca 0x399c13e881102ca 0x34a669484c684fb) (w 0x279a69ac00d1a69 0x20fc42b86711322 0x2c424c8c2bd0c4e 0x189c41f88570ce2)) (q (w 0x399e1c68b069623 0x17c2738caa11051 0xd5c2a18cc7998e 0x242425a8479079a) (w 0x19641304e758fe6 0xc0c6e2459f8b3e 0x20f611d883c8cb3 0x19c435a891d1419))))) (q (q (q (q (w 0x2f9406d83b1107e 0x8404587470dea 0x206c3cb80470092 0x2476408877d0fe2) (w 0x1dc1ad893f1045 0x18b447a8161080e 0x1d9273cc6bd0d6a 0x39e473dcc7b1af6)) (q (w 0x20443a38d1301b6 0x7e473d4e7f83f2 0x2d9273dc5d30212 0x26ac36e85ad07f2) (w 0xb1c2e3888912aa 0x201420d8425105e 0x134c09545ad896a 0x22244aa8c2b0dba))) (q (q (w 0x28ac3ec4b658bea 0x1d945b282a30586 0x39e433d80d51af6 0x39fc2d68e7b0d7a) (w 0x42425a81f9100a 0x32222d6c4b70ba6 0x8c46a14c2b858e 0x17a449f82f50fb2)) (q (w 0x4c426982ef168e 0x2d9436e80d50256 0x1fcc615888912aa 0x1a1a095c1f90bea) (w 0xec4506848b090e 0x1d1c68980db1cf2 0x18dc40287650256 0x1fc440d84b519da)))) (q (q (q (w 0xb4c2d68831096e 0x11a4746412b83f2 0x1f644f5809e8917 0x5e40bb87470eca) (w 0x2044095817302da 0x72c269409f8962 0x7bc2a282270c46 0x4ae04f81090bea)) (q (w 0x151414382070ad1 0x42409585698bea 0x394c414409f813e 0x91c4eb412b8962) (w 0x17a610680a28b5b 0x32ea31bc08f1929 0xbca4aac2470492 0xa744ebc2630182))) (q (q (w 0x4bc43f49eb84c6 0x30ae486840696cb 0x316a64ac0210fa1 0x4a475d4c5b840e) (w 0x32ee71581628253 0x97e12f811d1cb5 0x2722f4c2070bd1 0xc3c1774d438056)) (q (w 0x33461958cd09cf3 0x1f8273dc17117c9 0x12545644e7f8682 0x102459183aa9d03) (w 0x189c31488ef0d2a 0x1972591ca0501ce 0x285c3ae465d8a7a 0x1f42742c7d10f7a)))))))) (q (q (q (q (q (q (q (w 0x321a0bec17d030a 0x239a0c2c5550492 0x34da473c0d902e2 0x36c2024d3782e2) (w 0x7bc72b4e878856 0x315e2fa8c569caf 0xc8c42a81711441 0x21560b8867b0c5a)) (q (w 0x3a262fa81ef1d1d 0x1cfa5a6c3091699 0x5b40b387fd1272 0x1b3442c875b004a) (w 0x12c4709485982ca 0x1ff2709c8590f9e 0x21643e78e1302f2 0x2b841298a0090b3))) (q (q (w 0x216439081750f9e 0x28040b4875a9403 0x1cfa500c8590e42 0x21643908a0102de) (w 0x12449c87fc90b3 0xeec0128e210f1a 0x9540514a01825a 0x57a570c3b51006)) (q (w 0x12c457f485390a6 0x4b40124e138fc2 0x189c41f8bc29d1f 0xe6453983569787) (w 0x33c46281f100d2 0x1bc0a4814f01a2 0x2804012830d0fc2 0x1bc0a44069831a)))) (q (q (q (w 0xf40c68b9e81a3 0x634068406980d2 0x2b82068c025061a 0x33044624a01807a) (w 0x344067806f1402 0x1ff418680691d1e 0x1a6012818d1c26 0xab42e484550e7d)) (q (w 0x91464040d18546 0x116a462c1eb060e 0x83c5a24a01808e 0x315c2d18cf894e7) (w 0x155c0f9803914de 0x1f8401284d1152a 0x1c841e08e4695c3 0x367c0f58b0b048e))) (q (q (w 0x2b842ad8d2317fa 0xf0601287e114e6 0x2fba539c19d008d 0x2b8611c888f0116) (w 0x11a2d5c4d10b55 0x2e7e39f8b458962 0x216464882591796 0x1e3404585ab09a2)) (q (w 0x941e087a5152a 0x16ac15a8b9e8b57 0x2a541e088070f4a 0x83c10588ec8783) (w 0xf040fc89290b57 0x38e411343c1804a 0x12c463b4b9f8456 0x239e11c88e697df))))) (q (q (q (q (w 0x223c33888651bdd 0x2d2c43b4c578472 0x1aee0cf86ba9903 0x315e300864318ad) (w 0x39040af811b1c0d 0x1e9442c87df0eea 0x182c034875b0bfa 0xaac152864d0e7e)) (q (w 0x8e463c821f055a 0x21643ba87ff0f9e 0x1e343d281bf09ba 0x1aee35d8c769983) (w 0x38d412d80251982 0x20041e08bc484b7 0x6747114bc584b6 0x2e340f2860d1b5a))) (q (q (w 0x2f14404830b0662 0x21643908e450476 0x200401283c10f1a 0x1aee01286bb04b6) (w 0x1cfc6d682ad1295 0x9ba5e2c7a510b2 0x96c0f34c778196 0x11c0458bc483cf)) (q (w 0x79c12dc4b10f1a 0x1e3435d87cf0472 0xc6c0458cc083cf 0x2a5235dce350f1a) (w 0x96e3c6823904b6 0x128c52fc45314bd 0x96c40044a395c6 0x664366425b8d76)))) (q (q (q (w 0x23aa5e2ce350d77 0x6fc5e28cc19b5a 0x1e9442c83c11002 0x1f3c0f382a30f1a) (w 0x2e325e2c02504b6 0x1f3c1858bc503e6 0x2e3212dc02504b6 0x2f160ff820b1986)) (q (w 0x33e60ce81991c4d 0x87c324860705d5 0x1b34118872100fa 0x181e3c68cf90666) (w 0xf0640083c1027d 0x9415186070f49 0x181e01281f303ce 0x181c1e0c1bf0781))) (q (q (w 0x181e12d878d0f4a 0x96c3c683c10f49 0xf066d6828e84b7 0x2164303825b1981) (w 0x79c151878d0f4a 0x181c18380248c0f 0x2bc00e8c568c0f 0x86c145828f00a2)) (q (w 0x2194470825b18f2 0x1f3c11c888f0ce2 0x1e340f382a30c0e 0x1e9442c87df0eea) (w 0x37ca00ec02505a6 0x2492028c1f90ab2 0x34720f3c543071a 0x12c4251425b97de)))))) (q (q (q (q (q (w 0x164c29a89f68947 0x7612d801c8c0f 0x1b6a12dc1f91b49 0x216c51541e183c2) (w 0x16c442c87cf120a 0x24960c88d288db7 0x21724fbcca70049 0x15ac2b3823109f6)) (q (w 0x940f989f690bb 0x45c3bb49f7827e 0x67470a477790b2 0x2bf46d082cf0332) (w 0x7440185c1004a 0x26f4236858c8b83 0x154442c885c95fb 0x330c2c98807120a))) (q (q (w 0x200c187854b1756 0x1f3c01289f7003a 0x1a1432a45c18b82 0x138c0578261099e) (w 0x19560df828b051e 0x134451386af1389 0x80463e4bef8a12 0x20040df84e3099a)) (q (w 0x1b2427d87e117de 0x202442c8a2b0ce2 0x2fbe186875b0f9e 0x171c39f84550315) (w 0x2fbc1518905055a 0x17044fb87a50f9e 0x854012801d1006 0x16e42cd86548317)))) (q (q (q (w 0x2fbe42b88c90d96 0x62e01283070315 0x106c22a8c7b0ff9 0x241415685c70e7e) (w 0x170440487a510b2 0x9245cf4c578f9e 0x16c0fc801d1006 0x3a22660c0250316)) (q (w 0x27dc6608d2309a2 0x200c2a8818b00b6 0x1b6c3ad418b803a 0x24cc4038307061a) (w 0x1704404801d004a 0x33060c5859309f6 0x17042d783530a25 0x144e66084dd0316))) (q (q (w 0x144c2d182070511 0x27dc00e88030fc2 0x7440185510316 0x144e1698bee8317) (w 0x189c1108777110d 0x20040df85130c92 0x1e34539807d15b6 0x1f840cc81850e42)) (q (w 0x20244fb85710f4a 0x13ec00e88030b82 0xb3c15180250316 0x201c0c58333065e) (w 0x1a44c58720830b 0x1b6c37d875b0cf6 0x20243d288590b72 0x1a63e784fb0b82))))) (q (q (q (q (w 0x2fbc40084d118f9 0x48a289c5710cea 0x584146804f0166 0x1bec316866502ba) (w 0x2fd430d85d70b72 0xc8c5f98dc31456 0x7c2cd8ace8247 0xa3414785b9009e)) (q (w 0x238442b815d02c2 0x48c3388675107e 0x1f7c3ba87ff1b5a 0x15c416987a510b2) (w 0x942e0880913ee 0x24143e7880709f6 0xc8c0f985128247 0x216409180690bae))) (q (q (w 0x20244fb82d30f4a 0x9400e88030b82 0x24143e7880709f6 0x16c2aa8c8680d3) (w 0x1f840c280690247 0x62c012801d1006 0x19ec5fa8326830b 0x195413086d10ca6)) (q (w 0x6fc147828b015e 0x19c42668ca2815f 0xc0419181f318fa 0x123c267451390b2) (w 0x21ec33884e3064e 0x144c057866111c2 0xb4c42c87750ffe 0xe346ba40af837e)))) (q (q (q (w 0x11c3ad8a2d0a27 0x171c7058c571696 0x200c2a880250fc2 0x138c36786b9003a) (w 0x6fc10a8039099a 0xa8c156873f0636 0x13ec0c28933015e 0x27dc2b885c11012)) (q (w 0x943d2801d1006 0x1f842d182888b37 0x19941e0461b8aa2 0xcbc36882a30592) (w 0x166c26687cf09c6 0x13ec4fb861b0072 0x1e940df88030316 0x48c00e81851266))) (q (q (w 0x9400e88030fc2 0x193c61a40398316 0x2bc36882ab054a 0x1dd43ff84cd09c6) (w 0x1f3c63e81bf05a6 0x9243c681ff04a6 0x27dc2b887a51266 0x13ec01285c11012)) (q (w 0x7440180390462 0x200c1298068815f 0x1a60578039003a 0xe4034824900b5) (w 0x200a01cc01d1006 0x2c32034c01d0492 0x200a057c80109a2 0x200a091c01d04a6))))))) (q (q (q (q (q (q (w 0xe44fb801d015e 0x391449540af80d2 0x95448a82f5030b 0x1f3c118880310b2) (w 0x48c012801d037e 0x1a43c687a5015e 0x61642c8184804b 0x3442e48a810ff9)) (q (w 0x227414588070546 0x192432688c90d72 0x614722821f0bba 0x6fc012825904aa) (w 0x1e3409187cf015e 0x1e9442c823100d2 0x7440185c11012 0x331440140258072))) (q (q (w 0x760128039003a 0x1f52012c9e50989 0x108c34440399392 0x1bc44ae4069883a) (w 0x7fc19940af8ce2 0x13242fc84c681a3 0x6162e7879c8247 0x77c00b827f12e5)) (q (w 0x41419380a70206 0x10fc652418b82c2 0x11e4678847a83bf 0x30ec6da89e284ff) (w 0x1f5c5a680468517 0x5e439487630e8a 0x203c0bb816d02e6 0xf060b58a168557)))) (q (q (q (w 0x3024211c1310ddd 0x166e0e487ef17ae 0x2f5c2cd81f70a49 0x149618781c90fde) (w 0x57c03b85591351 0xa8c5158671107e 0x45c172816b053a 0xc1c3eb8525105a)) (q (w 0x26da2cdc30d0ec6 0x1494100859b13fa 0x7243f78bd68a4b 0x14960e485d90a4a) (w 0x81c113459b853e 0x14942fcc5590b83 0x1745eb461b83ee 0x1c3f78559045e))) (q (q (w 0x186e29281f70c36 0x1fbc03585f51189 0x2a421e7c525079e 0xc9c338883f111a) (w 0xa8c11385c10462 0x2214047872902ea 0x98c377859b0a4a 0x7e41e787d70c36)) (q (w 0xf3e29282a10ab2 0x24ea0c5c18b0645 0x210c19145258856 0x7ac2fc82ea8b37) (w 0xa6c1e78297052a 0xa5c0e48422852f 0xa5e1e789d705e6 0x1ca43eb8175117d))))) (q (q (q (q (w 0x1dc0468231048a 0x156411782271c32 0x1fbc17a82970532 0x386214bc3cf01aa) (w 0x108e14c822f00ba 0xa5c17582ef0ab2 0xa5e0fc83cf0fde 0xf3e07980f50ddd)) (q (w 0x17e63e382af0f69 0x186e3ed816b0ecd 0x86a32ac6f50fa1 0xb1451f421b8472) (w 0x7ac1838ddc8cc3 0x1a262fa8d69048a 0x101c20483df0795 0x1dd624a81088db7))) (q (q (w 0x25ea3bbc0e70811 0xc923c6c8a305b2 0x8e44f647a592b2 0x57c16b8e0c9087) (w 0x105a442c2390f1a 0x104088488781aa 0x22761da8b78911b 0x31fa482cbbb0641)) (q (w 0x5c45e54915855a 0x25c0874933855a 0x79445140978222 0xafc1758117021f) (w 0x49609281489147 0x45c17a8e0d02bd 0x52611c82bf1146 0xafe22684530f25)))) (q (q (q (w 0x21a2226cb6713cd 0x15f456848a38b26 0x15c1c5495d8aee 0x36dc1d78ae10d1e) (w 0x236c4b0405780a6 0x15a46dc23700fa 0x8e419386710d22 0x39c7158a0480af)) (q (w 0xeb433f84e092e7 0x1cba33fc87b0762 0x262e11882370146 0x3e24ebc1751cbd) (w 0x249a4fbc4411c16 0x42a493c05b0092 0x366c28883530702 0x924649410b84ca))) (q (q (w 0x994219810a945b 0x7dc14a8a2d001e 0x156466641f78532 0x10346c78a008867) (w 0x11c25a80f8881b 0x10cc13184b114e7 0x98c00983430d66 0x12545508b549503)) (q (w 0x2a462e588df0ff6 0x4c1328a810dba 0xa6466546dd84c6 0x2a0614a86dd1a8a) (w 0x20343fe8c670e81 0x82c42f81a295a3 0xc3c5c08cef11ae 0x2c362698cae90bf)))))) (q (q (q (q (q (w 0x9941c08cbd1b36 0xa542fa80350532 0x142c5864b4d8dba 0x2d342e385c91b22) (w 0xd4c14a85f504ca 0x2d3641b8df4961b 0x2dc61ad817316e1 0x1d1c40287971a26)) (q (w 0x19525c0c8231022 0x1bd43a08bcb82e2 0x5944398a4f17af 0xd5c20d855e949f) (w 0x20540458a4315a2 0x20844ab880297df 0x157c20d83b50e8a 0x2fbc1218a4306ae))) (q (q (w 0x2dcc4044bef8bea 0x2fba5b9c81510de 0x16c2e58b730cba 0x2c34540800b1702) (w 0xa5407684b1149e 0x99436e80f509a6 0x2dce4848b868cbb 0x207c3c0835d0e95)) (q (w 0xd742e5891c86bb 0x8414289b7027e 0x141c02d8b731ba2 0x293c32e84dd197a) (w 0x9945408b0d0962 0x3b40058299052a 0x8636e803501ea 0xa542fb85570215)))) (q (q (q (w 0x4fe0108aa10042 0x17aa14cc4270e1d 0x11ec23e89ab0a32 0xbbc293848086bb) (w 0x362c10b85e707b6 0x178c4b6435d86ba 0x2cbc2f74519842e 0xb9417485190be2)) (q (w 0x9942fb813f06ba 0x3d4076829504c6 0x26e209fc6dd0042 0x42c58c800b13c2) (w 0x8407a8265152a 0x2a8436e8295027e 0x2d2c07c40218042 0xc0c336413f960e))) (q (q (w 0x1f5441387610e4e 0x146612a809c86bb 0x7da2f1ca93101d 0x16c01081311952) (w 0x102e2058abc83ef 0x27da2f3c9130041 0x14e419245bf8b7e 0x8e43ee45398fae)) (q (w 0x12c457145eb905a 0x10342058c488cbb 0x4fc1f983810732 0x1c62185c70b8a) (w 0x29cc5ae413f801e 0x8542f3813f000e 0x994131802103ee 0xfbc721440b852a))))) (q (q (q (q (w 0x102c00385bf0b8e 0x840fb8215027e 0xb941328263052a 0x179c1728ca90bce) (w 0x24c46db40218042 0x31ac3e8413f9386 0x4c4736887c83ef 0x9942db41f183e2)) (q (w 0xb1464442958d12 0x94442f43ef84ca 0x1a2402383ef1492 0x7e43114295852a) (w 0xa54183898687df 0x102e2fa8b58852b 0x36bc68b82a31145 0x345c161840b1a12))) (q (q (w 0x10362f685f10906 0x10322dbc4650b11 0xd0c299440d862a 0x151420645bf868e) (w 0x10342a58e2c881b 0x3aa42068e2c8bcf 0xe5c206c2450bce 0x235a1cbc2950f8e)) (q (w 0x179e37f81650586 0xcbc107856b0861 0x91414a840d0bea 0x5cc1ad88668c47) (w 0x1f043dd87371b56 0x27c2668c908d13 0x1b241ad85cf09ce 0x1c9a36ec4bb0d6a)))) (q (q (q (w 0x2f5406d84611c9e 0x1af431686dd0e86 0x24042f346dd8976 0x7bc11345e782ca) (w 0x1b7242fc5f50f77 0x6d431182930586 0x179c122842510be 0xa542068397096a)) (q (w 0xe5e20684b514f6 0x1b8434482c30c45 0xe5e14a84b5072e 0xe5c311c1cb0f75) (w 0x217a1cbc2450bea 0x11fa344c1cb048a 0x1841c38547138a 0x2440228d351142))) (q (q (w 0x24c464540458bea 0x1d1236ec3b5178e 0x1b741da83a71276 0x1174022846107ca) (w 0x1dc24185e7026a 0x2e5428784d3068e 0x7bc11381c906da 0x1a2425a82450bea)) (q (w 0x11614a840d072e 0x66410788a10121 0x1141618335065e 0x17d40f782270392) (w 0x83c7354045848a 0xb0c19a832f0332 0xf6a09ac2450bea 0x68c648806d07e2))))))))) (q (q (q (q (q (q (q (q (w 0x83c19783330526 0x34d4030847f0362 0x17d4007800d1a32 0x4d425a8483048a) (w 0x3394735406d881a 0x17d403680910392 0x1b61cb8045048a 0x4d429983890db9)) (q (w 0xe5c1f284b5008a 0x1dc14a840d0bce 0x89c0e58b9508c2 0x11612285f503de) (w 0x17340af81651205 0x9ea09ac6d10c5a 0x47409a894906b6 0x204c3ae880d101e))) (q (q (w 0x72c5ca80450f7a 0x17d40f78227036a 0x1dc1228215052a 0x7bc115806d08c2) (w 0x322a022c2450bea 0x178a036c3e5076a 0x1b425d8135876a 0x256c04883890332)) (q (w 0x1a5425688a1096a 0x21b441f86b50c52 0x179c1078647066a 0x26a403b82c51a2e) (w 0x24f410082270396 0x1b602282450bea 0x17d44d4807703a1 0x58425a89808363)))) (q (q (q (w 0x1dc12283350362 0x34ca0d8c5f51352 0x1b0406d87310332 0x6c40af8161096a) (w 0x26a403b8245066a 0x24f42f3886d0bea 0x1b41228295058a 0x345c6394045808a)) (q (w 0x1143de82c500db 0x1b43de41b1852a 0x31ca036c045052a 0xe5e3de836d862a) (w 0x341a1d3c045052a 0x189c42b85bd0816 0x1ef44b4827a87cb 0x17341bf881484f7))) (q (q (w 0x21241f2827b0eba 0x5943a088130f7a 0xe9c31182450666 0x203c03682a30586) (w 0xa5402282450bea 0x3aac40a406d8362 0x1143de806d0b9a 0x209a022c295048a)) (q (w 0xcba036c7c10b9a 0xb14667825106da 0x17d41f182950f7a 0x11402d8049058a) (w 0x17c42338b688363 0x173440a83150a8a 0x1ef46848ad116f2 0x1d740b384b504f7))))) (q (q (q (q (w 0x3092161c08b0e82 0x16c02382c308c2 0x16c0d88049101e 0x9ea161c295008a) (w 0xa5402d81b10116 0x6c625a8045008e 0x59c59b83130eb9 0x1d04161816510e6)) (q (w 0x1240d88045008e 0x140a0d8c04500b6 0x3114655427b86ea 0xa560e5855b1936) (w 0x109c161c0dd080d 0xdd64f085c886db 0x1ee38c8dab00f5 0x1c4439887150eb5))) (q (q (w 0x65c18b8a64874f 0x1ee21d807a87c7 0xe9a1f2c31512bd 0x87c326860b03a2) (w 0xb140858a86874f 0x102e1628d688217 0xa7a206c4b100d5 0xb1467e845d8042)) (q (w 0xdc01a89fa8a07 0x14ce017894e8a1f 0x4c35983451445 0x2232311cad30bcf) (w 0x223a323c2c71696 0xb9c682464d90b6 0x1b0624e8b288d13 0x25c236ec08b0291)))) (q (q (q (w 0x117414d47158116 0x1eee47a8b6688bb 0x2c8a42dc4430981 0x2c1c465485f86b6) (w 0x13f42b9486786ae 0x3824311457390d6 0x1c8457d870e8c47 0xf641e980f88e43)) (q (w 0x1dbc3db861c81f3 0xb640278017026e 0x58405381050206 0x19ec31686190646) (w 0x5c450d84050d56 0x246c6bb413781b6 0x21f658f83aa90d7 0x1a9c316869502be))) (q (q (w 0x2d0a446c4030d56 0x5a438d48a18622 0x30ca451cce70eaa 0x12d452248d7896a) (w 0x244e2d085889207 0x269a48ec5571941 0x3fc5e54931896a 0x257e0f98c7c929f)) (q (w 0x8424b4c16712d1 0x154470742118012 0xe6e1cf839a92db 0x2aba4c0c3511ae1) (w 0x5c448a49a78aa2 0x16ae2d583ee922b 0x29fa46dc17511b5 0xd0468849a98682)))))) (q (q (q (q (q (w 0x26de2ac8aa69357 0x32da1f6c35307d9 0x5ac61749c58966 0x78626b81e093ef) (w 0x2f12211c2e90845 0x115415f4a1b840e 0x29160078b5e857f 0x277a323c34b0c8d)) (q (w 0x111414549df8966 0xe9e2a683a68517 0x293e0fc85590455 0xef2532c5b11895) (w 0xd3c1f643bd869a 0x29160068a4487db 0x2a120efc44103bd 0x3b43234a7381e6))) (q (q (w 0xa2e2fa828a8c8f 0x1e9253dc4431589 0x2b123d2c07d046e 0x1c042dd4a7f8892) (w 0x13c5024701880a 0x1fc4b94a818c3a 0x2a42cf4a8586b6 0x40c146827707d2)) (q (w 0x10ac06e82b50cd6 0x1bc435586650c32 0x2c4c20240a991ea 0xc2c57e82ec84ef) (w 0x167e212886887d3 0x34a09bc42b026d 0x39c71741418282 0x2a4e18785ee950f)))) (q (q (q (w 0xbfc027801f159d 0x28145458dbb1582 0x19ec31686650646 0x2a9e1188e1a85ff) (w 0x1aa557c2b510d1 0x9c2035c40d0362 0x21dc68d8d17136a 0xb1425984410b92)) (q (w 0x82c661440d80d6 0xb1418a8d1b065e 0x1aa281c06b0a06 0x67c5e649b58cc2) (w 0x26d40cf8c59136a 0x12c454a49b58366 0x2b4e67d806a95a3 0x26d4035840b0215))) (q (q (w 0xc5449e410b95a2 0x24f6035810b0817 0xb1436b8d1704e1 0x82c6b1427180d6) (w 0x42c49e82710616 0x17dc27685c884e3 0x82c2f884bd097e 0xb1422e86610616)) (q (w 0x9c6138810b00d6 0x67c03d808b074d 0x1ac1f1893902ca 0x16c085840d0462) (w 0x1ac0da866104e2 0xb1468b810b0a06 0x42c205810b00d6 0x11468e407b80d6))))) (q (q (q (q (w 0x3092085c07b008b 0x16c024880f07ca 0x42e03d806b0216 0x205403586eb19f9) (w 0x42c03d805b0092 0x42c03d892684e3 0xb140b28a3e874f 0x2b4c72c43e380d6)) (q (w 0x3541f18dcd0462 0x9c40da83a7053a 0xb1402d8049102a 0x114085807b00d6) (w 0x6c4550404580f6 0xd6c09f4049808a 0x114547804880d7 0x1b245be84e0808b))) (q (q (w 0x1ee07a8e168093 0x42e37f8bfb0e81 0x6c639b82bd0f8d 0x1642138c1ef173d) (w 0x2922162c3d704d2 0x9cc567418f831e 0xf5e0238872874f 0x20aa1f1c5f90f39)) (q (w 0xf963d687d7055e 0x16ba205cae1101d 0x24041eb440d87ea 0x2a321ebc16508c2) (w 0xc0c3e444bd848e 0x268225fc9410ea6 0x313424044ed855e 0x1674148450388fa)))) (q (q (q (w 0x17e607387aa8b3b 0x19863f989e11139 0xffc3308b191139 0x11141c68e748cc3) (w 0x152236bc7f3160e 0x1fcc2a88bbb093a 0x198441446eb8212 0x42436b86eb1c7a)) (q (w 0x150c24e8cc68cc3 0x2de236bc109071a 0x42436b89e1120a 0x198633085cf0f72) (w 0x1d32375c37f0211 0xed41db8ba11716 0x24162588b790212 0x1302493c57d0809))) (q (q (w 0x227448286610eea 0x31543b546618e9a 0x86433085510a7a 0x24ba330c1090dae) (w 0xd441a586611776 0x2fac3d946d78a1a 0x2060408a408e9b 0x15441a9834b1d31)) (q (w 0x168c69d8356913b 0x2df438149058cc2 0x11400e470380da 0x1a9448443bb8776) (w 0x24f633089398b42 0x2752374c6e90975 0x1794330494187a6 0x1ef44b4875c8bcb))))))) (q (q (q (q (q (q (w 0x19e441f86b90976 0xeec228841b0ce2 0x318474249b5888a 0x114415189b50646) (w 0x5942f4817c936b 0x1ce4463874082fb 0xc6418a817d136a 0x106c22b84510706)) (q (w 0xbd449e8aa10906 0x1d12463c5e50546 0xebc29d41a7834e 0xd6c11c84e10aca) (w 0x203c4068d1d00b6 0x1b2437186b9141a 0xc8c33886770cf2 0x24bc27d85d30ae2))) (q (q (w 0xed4456453b8cc2 0x69c29d89b58fae 0x174c550848302fa 0xe1428582a305ea) (w 0x12542f283150632 0x24bc49e837d0776 0x26d20bec661118e 0x1e6433f453b8ba6)) (q (w 0xed440c87ed1042 0x203233fc4bb083a 0x1b2435c867f1606 0xc8c33886770cf2) (w 0x13ec24185710a76 0x13341dd8495125e 0x1c8a29dc6611346 0x6043ae87d102fe)))) (q (q (q (w 0x14ec0b285e902ff 0x12541be817d058e 0x142c15182f51542 0xc5418c892f070a) (w 0x1794330893d118e 0x368c1c0887682fb 0x5f6330893d02fa 0x6343a585cd152d)) (q (w 0x59450684bb19a6 0x1e437441818776 0x1e621384b719a6 0x1ad447a80db080d) (w 0x12dc21384af00f2 0xd4c1a88aa10906 0x142c1be83bb16fa 0x1e60be86690cc2))) (q (q (w 0x1a6c36d80b51515 0x1b441d7862d121e 0x39a436284cf09c2 0x19842b887bf0f86) (w 0xc66204874d06de 0x1384368862d1319 0x1da473486c5099e 0xc642e6881f105a)) (q (w 0x15c44d884070842 0x3740b2836f0cc2 0x164218cc3bb0e9a 0xa34379825908d6) (w 0x181402d82a70ab2 0x133c0dd81bf0d8e 0x138427284cd09aa 0x1a9c332887b1072))))) (q (q (q (q (w 0x1d3406e83190d56 0xeec55086610ae2 0x270a18cc17d092e 0x16c355846b8c5a) (w 0x4f43aa453b9a3a 0x185408082b704f2 0x1894313803b0c42 0x2ac0d089c3012a)) (q (w 0x184434f86db016a 0x70436286c70c0a 0x139426a84cf0372 0x19842b8883909c2) (w 0x1140b2866906de 0x1224397403b8812 0xec23586d0812b 0x2df403684fb0a76))) (q (q (w 0x594285837d0776 0x347402d83810992 0x132418c80db0cc2 0x19a403c8c75092e) (w 0x1b41c084fb0906 0x142c1be83bb16fa 0x1c6201dc17d0cc2 0x2d340af83b905be)) (q (w 0x19ec327862d0a72 0x1e604588370da2 0x102420383df086d 0x1ab408880d50a76) (w 0x133c57b86c501a6 0x59403c84e1099a 0x12dc24b84c914be 0xd4c55085710b62)))) (q (q (q (w 0xe141c084fb06de 0xdf41dd8b7d00da 0x11401d80ff0a16 0x19840be8d1d00b6) (w 0x4c1c7853080f3 0x28c076820b03fe 0x334c0c6806f0226 0xd2c27084cd15ee)) (q (w 0x40625c84068157 0x60408980d502c2 0x1b3c3168a5d0d72 0xeec04580ab0da2) (w 0x16c03c84af18ea 0xd4455084831a3a 0xe141c084fb06a6 0xdf41dd8b7d00da))) (q (q (w 0xec330850b02fa 0x1e64b184088077 0x2d413987bf0bfd 0xa4420481ab05be) (w 0x199452e822102c6 0x1b3c0ee864f0c5a 0x182427288470da2 0x2ae07381bf0116)) (q (w 0x2d640f85cd0f7d 0xec3a680ab1481 0xdf403683bb16fa 0x19842b884fb0a16) (w 0x1384036403b82fa 0x20d2055c4cd09a2 0x21845be83bb088a 0x2d6a088c66106b2)))))) (q (q (q (q (q (w 0x90c63a413d871e 0x6042e683208303 0x5f4550818198ea 0xd4401d83750343) (w 0x27940d0403b8696 0xeea0e0c17d0132 0x90e1ac8b7d106a 0x1f7433484bf1a6d)) (q (w 0xee43978ceb14be 0x1da455081b3023a 0x68422885cd092e 0x210a18cc17d0382) (w 0x1f74334805b02f6 0x1d3402282c71a3a 0x68424b87690632 0x1734550817d0366))) (q (q (w 0x25020e0c1c10076 0x28140b083bb01aa 0x1d341638daa8633 0x22c52043539b6a) (w 0x45c06a835286df 0x19840af81610632 0x2794249803b06de 0x5f40e081a10132)) (q (w 0x1ed46758c588633 0xc6441f86711456 0x27843e48aa10366 0xa8c24b87530926) (w 0x2640d089e50076 0x278467181c102fa 0x5f404c81a10926 0x1c6444e83208077)))) (q (q (q (w 0xec2588c75076e 0x6866158a0c82fb 0x28041ab839f02a5 0x119c25a85f507e6) (w 0xec25887b902fa 0x171c2c186f28383 0x36ac3a682c7053a 0xeec2fa80d501ce)) (q (w 0xc8218cc661096a 0x1ee40be85c7120a 0x70401d84b118ea 0x7bc1438b9e86a7) (w 0x12c42fa8047058e 0x19a454b81a086df 0x2d241b741a18776 0x17d424183530342))) (q (q (w 0x1d4c0b68661096a 0x31d43dc817d0d3a 0x119c0e083190962 0x2d245be417d8076) (w 0xeec2fa846702fa 0x5f6330803b096a 0x6862a2895b1985 0x24e43de86d70641)) (q (w 0x5f6330817d092a 0xec23385f50341 0x227441641a18cc2 0x173422d8d31076a) (w 0x12d42588c7502fa 0x7061f9803b0342 0x13ec69080491815 0xdbc5a585c5093e))))) (q (q (q (q (w 0xeec241841b0382 0x5f42e68099096a 0x13342588c7508ce 0x1984513806d0b6e) (w 0x7060d0803b08ca 0x21bc02481731815 0x170c1b784fb0cd2 0x133403681c10b8e)) (q (w 0xeec24185b7144e 0x5f42e68661096a 0x12c463a846708ca 0x2182024c1a10076) (w 0xd645be869d0a16 0x23d42c384070ed2 0x12ec35e86b50c5a 0x19a443780db02e6))) (q (q (w 0x198425a83bb0906 0x31d40be85cd0132 0x5f60d0803b0962 0x68404c850d1209) (w 0xdbc2e484310092 0x31d423385f51692 0x19840d0803b0962 0x241421841c182fa)) (q (w 0x1240be81c108ae 0x68404c84b118ea 0x25b4669403b8076 0xe341d280730406) (w 0x2d2c22a803b0a8e 0x2ac35740498132 0x1c82055c4fb0a22 0x131c1d2816500e6)))) (q (q (q (w 0x45c1c684b10772 0xf0c0d9854718e2 0xffc4f0841b1536 0x2b0c01d80990092) (w 0x1a9c43d8b7d0156 0x2a6c1e1806d1656 0x198404c841b13c2 0x19844f0838d16d2)) (q (w 0x300c0d940738132 0x5cc49d83b500ee 0x2df463a86690836 0xffc039845b1802) (w 0x16a0bec6610092 0x3004036817d16e2 0x106c0398c7508b6 0x198402483ff0cd2))) (q (q (w 0x6cc44e849a8093 0x31d4039c3b7076a 0x126024845102fb 0x1241dd8e671205) (w 0x12604c803b0cc2 0x306406086b30b21 0x29d41c7841308f6 0x68625a890307a6)) (q (w 0x10602081410225 0x25463a889d0861 0xec1d580810982 0x102040c3890092) (w 0x10632380ed058e 0xec02484c102f9 0x2df428581108227 0x26402481a10776)))))))) (q (q (q (q (q (q (w 0xd5a088c6610076 0x26443c8bb50226 0x31d2089c38d0cc2 0x23bc20184270982) (w 0x6841dd80810d26 0x4441e1803b0092 0x198408983d106ae 0x506334838d0132)) (q (w 0xa7c03684fb11c5 0x1241638ad70b92 0x704073874c8383 0x23bc365840901aa) (w 0x4440a080810d26 0x44c1e183d106ae 0x26402481a10776 0x2061c686610076))) (q (q (w 0x44604084b102f9 0x297406d8427080d 0x138416386cf0cd2 0x1b412184fb04d6) (w 0x16342e385c3017a 0x168c1fe84cd09a2 0x31d40888357176a 0xe3404084b108e2)) (q (w 0x26402481a10776 0xd5a040c6610076 0x21ec28383d10156 0x45c35381b308fe) (w 0x36c53b8407076a 0x6841dd84270102 0x198401d80990092 0x10c2055c66918ea)))) (q (q (q (w 0x2ae63a80ab0a1a 0x2f63a985cd0ed1 0x170c29f85a306ad 0xed40d985510ace) (w 0x1cc02480990cc2 0x1245648c750156 0x2da412140738076 0x12403980810157)) (q (w 0x12405540738cc2 0x1982055c0810cc2 0x602088c08116d2 0x81429585510982) (w 0x44e01d80810092 0x50604580e71975 0x11e42c080490b8d 0x5f6330803b0102))) (q (q (w 0x1d340f7814100b5 0xeec089817d058e 0x198404c80490342 0x11f408b80ab00e6) (w 0xec04084790786 0xeec52e87768227 0x2ac04c80490342 0xec04084790786)) (q (w 0x1cc163874d0cc2 0x15641438b0a8303 0x6043678e8300b6 0xeec0be82c70e9a) (w 0x1cc04c80490342 0x4440368c0508fa 0x198401d8081099a 0x1040a0874c8303))))) (q (q (q (q (w 0x14c402d854706ae 0xeec08981811b26 0x1cc04c80490342 0x11f408b8c050156) (w 0x20423c83d10786 0x26400986610076 0x10601d8081180a 0x1d3406a82c7053d)) (q (w 0x75404581411976 0x6841dd8d9300b6 0x1cc33080990092 0x11e41e181170156) (w 0x10403180070222 0x44e040803b08fa 0x16c2ac82870451 0xb1c3a681d70282))) (q (q (w 0x6841dd811302fa 0x1cc33080990092 0x11e41e181170156 0x17403180070222) (w 0x20401d847d0082 0x2c2c08a8b9e8083 0x160423f81ef050e 0x1bcc268836f0b8e)) (q (w 0x1042fa84b1008e 0x264024808100e6 0xec5dc803b0cc2 0xd6c2fc403b8cc2) (w 0x12ea020c4050806 0xdcc31c4049837a 0x1ce6c18c3c80c7 0x106c2128ac50775)))) (q (q (q (w 0x2ae2588d1c8103 0x492088c4b116a5 0xf45334113819e 0x2b9c4e24115811e) (w 0xd6c0738608824b 0x5f621589568283 0x17d403b808b1c49 0x1d640b587cc8303)) (q (w 0x2be21580ae837b 0x706022831713f1 0x58a0eac16b0ec5 0x12545c3422991f2) (w 0x8341018d7e8487 0xc8c03184ba8407 0x188433886b5064a 0x18e17c8625107e))) (q (q (w 0xbe600484b51971 0x156402881f90b7d 0xd4e06882ee8633 0x2d621b7c4d10191) (w 0x396c3d343758aa6 0x22b40ef84c08703 0x1f4425a87cd0fba 0xe963608bba870b)) (q (w 0xfce03b8e4d0f69 0x367400f804f0c39 0x22a40ae80a7051e 0x1bec31686190cca) (w 0x1f742ca8c7b0b76 0x10d43b887cb115e 0xff606c84b7129e 0x22a41478d9d07e5)))))) (q (q (q (q (q (w 0xfce06c862d0cca 0x16f427d83fd18c1 0xfcc1fec6bd0df6 0x33443cf87db086a) (w 0x22bc63043f38e72 0xff621a83fc8863 0x20c1bbc37707cd 0x414081828f003e)) (q (w 0x186433288a902ba 0x12ec1c983fd0c5a 0x10d43b887cb0fa6 0x7e06c84b7129e) (w 0x25dc2cb80b90cad 0x215c45480a7051a 0x1adc31686190cca 0xfcc02d801f0d7a))) (q (q (w 0x1dc43e5894f01b2 0x1f6c39c8435096e 0x234200fccd10f3e 0x327a05cc0eb01de) (w 0xed41d587d716a2 0x1f6c2a88e9887cf 0x1a4435a865118c2 0x1f341db871b07ce)) (q (w 0x155c64e43e787fe 0x18fc00181e887e7 0x31ba1fec5fd0bfe 0x12d459344378462) (w 0x36e41c489a688a3 0xedc38d808f00b6 0x57c314869518c2 0x11443ea87cf00ee)))) (q (q (q (w 0x115e017803107e6 0x1a41c58ad51655 0x2fc409083ad0d1e 0x25cc3cf89fb0f6a) (w 0x1a63b887cb0fa6 0x1ad40b084010975 0xeac34c86910c5a 0x120423d83890906)) (q (w 0x2d5c38d445b8786 0x1ce41db803b008e 0x12dc21284270fb6 0x1ce431b804688cb) (w 0x1a422d84651276 0x1dc25b8457022e 0x1f543e7802d002a 0xc41f98451193e))) (q (q (w 0x14cc66d4069805e 0x173434c87b50c5a 0x11ec1c488ad0756 0x11443e780770902) (w 0x22b222bc7d10962 0x1ed4446845b8b9a 0x12c44b9879f13f6 0x125c69544658fa2)) (q (w 0xe243cf847913f6 0x115c08b8ad914d6 0xb403b84650786 0x12c422887cf005e) (w 0x19f45e844658fa2 0x27941c3890f09f6 0xe2423c839106e6 0x45c3138ad90d96))))) (q (q (q (q (w 0x10041ef845702c2 0x1f342b880770786 0x1f3c01387cb0fa6 0x106c3e884b10faa) (w 0x114464f806908ca 0xdce017803107e6 0x27ec3da845b1591 0x106c1b989730f3e)) (q (w 0x327c03487d108ca 0x11443e7802d00ee 0x1a6017803107e6 0x279468184531835) (w 0x5943e68491092e 0x1a5443e816286e7 0x101c35586a70c5a 0x12c41b984c6870f))) (q (q (w 0x11643ee440182ca 0x1f442e6803b18c2 0x39c3cf89fb0f6a 0x327c3e7841b070e) (w 0x5142a285f0870f 0x109459583c308f6 0x51407e87da828b 0x1e7c1e1877681fb)) (q (w 0x11443e7853319e6 0x1f3c07e87dd06d2 0x327c6bb87d10faa 0x23c0238387021a) (w 0x10045eb81651132 0x9c01883f308a2 0x1dc004802d005e 0x35d444a40fd80d2)))) (q (q (q (w 0x31841c484790cce 0x3f435386950756 0x11c64f8d770fa2 0x10045eb8899011e) (w 0xc41f9845100d2 0x24016802f004e 0x1541d340fd80ee 0xf0c0b18dbb0b3a)) (q (w 0x1e7c24080e7037e 0xe243da8533025a 0x199434a83ab0b9a 0x1dc35586a70c5a) (w 0x1f3c00a87cb0ae2 0x27ec1b4414588a2 0x4021c3c4a10fba 0x5141c3879f01ce))) (q (w 0x11c07e84a10fba 0x2f5c0478c9f00b6 0x10043e888991aee 0x1f5422887cf00d2) (w 0xbc013803107e6 0x13c009005a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14647012050793696149510),(14,14362787926),(15,74960485185570016083058752),(16,1121499123834839191),(18,8302034751047253639328),(19,1094480272164970560),(28,886434588447054839993682411584),(29,2039994),(32,12618608874393092939858),(34,1581239),(35,123160269013145),(36,1010265462141132823407404531744),(38,139104529899703),(40,96721223748140275230769184),(41,124836680609126723541549088),(43,279795607515602180632679301152),(45,1425454),(49,390660774542806199975480254115423709274138),(51,133605092581515),(53,3800421133036833472534),(54,138553901662310),(57,73450729886136926427529366),(58,837755299107913761),(60,103371348841231314441519126),(61,968380584794710154),(64,8965955363578688839769),(74,138550948528144),(75,65288783350142316842197135),(76,16913031354),(79,1089993717652512882),(80,87970662170760),(83,86448526675474819022266387),(84,6957173539756478022558477596229657),(85,1843375),(87,1020135438932980290398430953497),(88,91280651564806763794784270),(90,16912957541),(92,7932964726946336424000),(94,138550948626460),(98,116009685147786),(100,133605830647955),(104,106115489947808),(107,1072111387911702669827462397966),(111,1085498367919120529),(113,1062946280492335165),(124,1094490718129545350),(125,74962256289212361784475745),(132,16913416378),(133,123155772538913),(135,6309002671831451385870),(136,1013416579524927633),(137,56826413324833400894414988),(138,53199193144131744341041287),(145,72846562295392468492222624),(146,68010268676072201369395345),(148,8965991421517195616390),(149,133057014915186),(153,102816284008587),(154,8855446079355061280857),(155,56219515116004346255835161),(158,133605092466827),(159,333304858486767638),(160,3837386685925720252463),(163,26296534923593984359268377),(164,56523849616816649693036558),(165,22146539530),(168,8744747586220979339412),(169,130857723052207),(172,36572035410388215885144078),(173,31133086873864435642056721),(190,4464575984431240839193),(191,1008911880117420065),(192,122607359049743),(194,102266796138550),(195,136351925117048),(197,29233222134314316329596799643072931738253458063370),(199,1080987068824772792),(208,1094495670227361986),(211,131956428963864),(216,9150422813657874776121),(217,138554572750960),(222,107215269888033),(224,9335169500118231785624),(226,10846928735012546469894),(227,10847144912192706764806),(232,1288061931168702478),(233,19949416039627408573284358),(234,1080949679992610849),(237,105565599457344),(239,1139534415347245250),(240,33853797224871843798065186),(243,139101979762863),(244,163831125205002),(246,601696894284350887331099623488),(248,14966808715),(251,8265006121920630620221),(257,133603213631629),(260,133603750527158),(264,126458267099283),(265,837749804301860979),(267,75264635291046463315312792),(268,16241942714),(269,11142342363015744405542),(270,16712081639),(276,170975803129870),(286,130854434250767),(287,123616834470152191827386402),(289,16980385979),(301,1139543212044017839),(303,34759827313132582266470429),(304,11289920815357093109778),(312,1071983167366627503),(315,42041297796418856933272514776873041942),(317,4427691511730084937762),(318,133055806062625),(319,8191345276106266869906),(321,93698687838172068329078806),(323,15973564593),(324,9187564047073665368240),(325,623997044250614726930057085078),(330,1040455773099319471),(331,1080966727188471920),(332,5608458770086332391440),(341,8855446084305212538913),(351,9335142496116479115417),(352,297135834677153679077911314456),(353,12617969311017995788313),(354,1094498968694907027),(362,123155772473377),(368,105563586043937),(379,1135029711375663216),(380,1094501167717859475),(382,7084252354570109820987),(383,71946777681974904421364665488796549149),(386,16624574905800796888285198),(396,11806758476516061282336),(398,8154384206473894936712),(399,1094492919233200275),(400,131953878376506),(404,9335043381186522202257),(405,1116992773347090489),(406,126456320385126),(416,122060287959235),(420,869298093987930257),(425,869298094726185114),(430,623991300118711864744724520982),(431,157233317101590),(434,8781690634857973473415),(436,105565599539264),(437,126457260597382),(438,12618009843414642122777),(439,133606166192275),(440,797162975118229526),(441,557139817914180176488557969441),(442,16175128791),(443,16617236399591422518548664261655207942),(446,133606300901577),(447,2072733),(448,554652147266809534891753209882),(450,968379481323208768),(453,181424519471114),(458,134702188167317),(459,1008912432088170592),(461,1090001416851472589),(466,9335169527061702975682),(467,282270278373169389826809610246),(477,14362820694),(478,139104597319885),(479,123157785501792),(480,1441187618846343197),(483,1540294300318351379),(484,1099011914909302966),(485,1522279351851835410),(487,8855405529915917942896),(491,1008928925030785057),(493,1089988771796639890),(494,138555109621880),(497,9150449853955188408377),(498,9150666030035837517881),(499,344400983943117753924484113265179482128398),(500,9335151513209727836338),(501,133605831155925),(502,1035949974918717653),(503,129757540212911),(505,133606166544550),(507,75264524574548275565707448),(510,282280554242613596177731747874),(517,594278922244948578102856204320),(518,138555110105305),(522,13208337187767973240879),(529,589318098501998861084173492375),(534,16980074635),(535,123314123386405014953541657),(536,1139538261959254080),(537,124258371461295),(539,8265006113125275410465),(541,8855274904080005603375),(542,977399330331181209),(550,7627032798534148470356282938957846),(551,113643491624268673533354039),(552,133605092352135),(556,9335169526510806311126),(558,1121499123901980838),(560,12953297041),(578,1612345298024849446),(581,139103188000955),(583,107295856132375647535620130),(593,1139534413803233425),(594,4612122915974116999197),(598,132506117972144),(606,11745239179),(607,1135009371148263485),(615,23757471843),(617,16242229475),(621,206716307021912),(628,9150548933144977547322),(629,133606300901530),(630,36572404390318332344270870),(631,9150404801458388541468),(633,4827785482278861670450123736801302),(634,131951865110556),(640,139104396099773),(641,8929224048454000656530),(642,2434166482744992868098160277864488),(647,1094484123408851079),(649,999920077314154653),(650,9150666055327894225062),(652,1085447234319909000),(658,4464503917490347384846),(667,126453501796454),(676,76473745654672369502593229),(678,85772108693537),(687,9335174029561080512725),(688,1116998270905163831),(692,16980369585),(695,1121528814205739184),(697,931039112868091517959456620582),(700,7626953570371634206016490371997718),(706,1134992876326101017),(707,1288082823701569558),(717,2398346976348357214230),(718,26297162157928486757777430),(719,36574286124867380379582496),(724,131953878524016),(725,15168135343),(726,864788446979170368),(731,1099011914909606109),(736,1071960626908446886),(744,224308694499386),(748,1080966725309087856),(749,58639839069354975732777094),(751,1085473625686122641),(753,8855446079355061403737),(755,8965959893568273334406),(757,9298239982621621100591),(765,10588894999310626013198),(766,1747451634491129890),(767,282280554242613596177530372114),(768,14942159955973048975366),(769,15089733908562725388294),(770,1842027226665910306),(771,7627097208897392872371151748735037),(773,3514655),(774,1771099123350495215630),(775,4464580488031405129753),(777,138550948528225),(778,3449113),(779,3514649),(780,3547417),(781,1116998271174115361),(782,163425615864559321056148537350),(783,34457485285851971472023562),(785,8965964399369407094918),(789,9150593972441799458873),(790,3547423),(791,1787984031137464354),(792,1805998429646946338),(793,7158178974346951868550),(794,219910647988282),(797,3186983),(799,3186987),(802,91583030719768198914506766),(805,3481903),(806,299616552525263421529146122272),(807,3547439),(808,12987052816778924843040),(809,3186995),(810,1008911879848329249),(811,1819518576525467666),(812,96718677764131256539545629),(813,1589801458478759958),(814,123709823328401),(815,131956831207521),(818,3547447),(820,138550948593688),(821,13872496542762075086873),(822,292766964282212369),(823,1139547057717338269),(829,3547457),(832,1008906376451637281),(833,307039356319737415769300418588),(834,3285347),(835,14942313105852063088706),(836,71938244455054180923859099),(837,3187019),(840,3383631),(842,3481935),(843,3514703),(845,3187027),(846,121509458231453),(847,3318099),(849,2176931999320914501654),(850,16376553667),(852,16980541633),(855,16175087821),(856,7158165463548002771082),(857,124804368777350),(860,3514721),(861,106115422691473),(863,80273610948675),(865,1035908187906162790),(868,3383655),(869,3449191),(870,106115422748817),(873,626472924513693461712236642456),(876,3800281511003024523289),(877,103375628089502813068115986),(878,6899883986427813683232),(880,9150593984536695742522),(881,3481969),(882,133605092835482),(885,16241868957),(886,138548666589208),(887,1080944184179867760),(889,15973761226),(890,105563317608481),(891,9298276039463033053394),(892,869298092376858657),(894,1116972981198831736),(895,85772108308513),(896,62480652685583583982852178554145538070),(897,623991299897116723389880000594),(898,1071967774539333786),(899,1094477526137757862),(900,3416445),(901,1949921),(902,1080959577744744497),(905,9298275989428407902297),(906,1072086299601892661888882589728),(921,1080966175620202523),(934,138550948839478),(935,106115490054289),(949,9335174027360312295618),(953,122408203798455938494070850),(954,133056008265914),(962,1012721393541574235948188934158),(966,19647221500737045271937038),(967,549706433878633453079281008662),(968,999910181373714586),(969,76473708765680674348269762),(970,15168037003),(972,1080990361923018823),(973,594280735670675088026890346510),(978,2398346971400554889233),(989,15237537589268316872726),(1011,27112915043),(1029,1000285777286411089550051131417),(1050,133605160050886),(1051,1080969473349263407),(1053,9150233644884560453681),(1054,1360149213027319825),(1055,3383583),(1056,2629919),(1057,508942495980576800),(1058,9150675054829426393177),(1060,9150621011627119288416),(1061,9150621011629736509529),(1062,9150422813660022513722),(1063,9150666047626010296409),(1064,2941215),(1065,2398328957551801221134),(1066,130873119857255742324539417),(1067,3449209),(1068,14362001441),(1069,1013431976714756249),(1070,596759038729228565059130032160),(1071,67103500019922945465122830),(1073,16980385952),(1074,3383599),(1075,616561242880162815798276448391),(1076,36574286124867380446691360),(1077,76472823231884896062619681),(1078,106115221545117),(1079,9298122867041077305433),(1080,3088695),(1081,123155504037921),(1082,123709823836320),(1083,1139547611231617208),(1085,3481959),(1087,842273747377537171),(1088,9298275991627162722397),(1089,8486186877131357364311),(1090,34154552746581075112968206),(1091,999917878962077719),(1092,828762948495417479),(1093,103366643654795),(1095,11806425149669892284448),(1096,133053390454808),(1097,8855301932278463569979),(1099,8191322754810400415879),(1100,123158188392481),(1101,8965991420966902775942),(1103,106115422830749),(1104,139100771729565),(1105,105563586428961),(1106,138551350526011),(1107,1139547061408899298),(1108,1288082823433101326),(1109,16980541611),(1110,995401079087431744),(1111,16980517096),(1112,15101296800),(1113,123709823656089),(1114,139103321989273),(1115,9187564043226314105007),(1116,1080949682677350433),(1117,1139547611231568050),(1118,1139543212849643722),(1119,2398346971950310670350),(1120,1013431975439237273),(1121,1139513522008596634),(1122,1071963376895615151),(1124,3449143),(1125,8191327264457543311495),(1126,1135040161904246923),(1127,1134987379708313724),(1128,864771402066083904),(1129,1008886590141939808),(1130,837749804301860922),(1131,118761685704851),(1132,139102986444960),(1133,292764765259087889),(1134,122058878435484),(1135,14899970243),(1136,3383607),(1138,1445703312900284454),(1139,4169256924873861939225),(1140,1544765462205054998),(1141,2066283060076048810006),(1142,103366643810479),(1143,3449175),(1144,2810143),(1145,1292581477405999126),(1146,3383639),(1147,3088727),(1149,1292563332980850710),(1150,819735405792378934),(1151,2810191),(1152,106114617442461),(1153,133605428486346),(1155,1040432131183337622),(1156,139103053611202),(1157,9150593984536427307062),(1158,2892119),(1159,14315123807345938333762),(1160,15973753047),(1161,1139547611231699154),(1162,292764215570276366),(1163,9150666047630171045977),(1164,1139516821147631770),(1165,1139532765609566362),(1166,133606233923750),(1167,999917878961684627),(1168,1071959527463968934),(1169,122060220686486),(1170,1013431974969450649),(1171,12618090908758831423510),(1172,133606502359210),(1173,19647258394225192422604814),(1174,9298280537558256320614),(1176,120960708993171),(1177,292764215704494094),(1178,2941271),(1179,139104395731104),(1181,3247018808625516978190),(1183,1040432130981970062),(1185,136351925076083),(1186,1139516821147631786),(1187,130857387450534),(1188,13208413754460270542886),(1189,2398328957551801188366),(1190,8191322725120096682118),(1192,1771099121151471960078),(1193,1035930179346415643),(1194,11879702625),(1195,3800425643783286423577),(1196,176473763954702),(1197,15973564605),(1198,4464630027627306311705),(1199,16175087803),(1200,11806208971939372072977),(1202,122056126128203),(1203,968389932053258440),(1204,1288077326143430681),(1205,188022327369750),(1206,16174915754),(1207,131951596077073),(1208,8782530966338704686193726175051790),(1209,3210102802481504583694),(1210,1693488165703065656),(1211,13872496542762679066649),(1212,132507124990001),(1213,19647258394225192691040270),(1214,1116976274834137143),(1215,8523395679932774531207),(1216,999917328266371207),(1217,13208332681418425950255),(1218,130857051578507),(1219,12617998514),(1220,130857051480203),(1221,623970141998317142078227095599),(1223,1860019085119848470),(1224,710654055225011278907630157849),(1225,139104597450972),(1226,1116999922856960055),(1227,113647329078528383396937784),(1228,9335052415876587913410),(1229,999917328333758611),(1230,136355885498585),(1231,1292568831210217497),(1232,19647258430258388293386262),(1234,1139535515060101308),(1236,8486502191785355919560),(1237,8597218688323234226386),(1238,132506990731465),(1239,132507124957233),(1240,188030850195478),(1241,14899765402),(1243,68311208714765065155330182),(1244,139103322226904),(1245,136355549151352),(1246,1139544860908855483),(1247,136355885326525),(1248,1035911484024561697),(1249,157233317150742),(1250,1013428127350145184),(1251,123709958037715),(1252,13208413754460270772294),(1253,136904298954967),(1254,8597196167026495209627),(1255,1013431426757615810),(1256,8929066404872709161106),(1257,999917328870465671),(1258,8191349782456284315798),(1259,508942496047480849),(1260,131954281414720),(1261,9335137990867450216649),(1262,1013429227600052418),(1263,8966153571446625468610),(1264,1121520016837673154),(1265,9298280542513307254996),(1266,123709890822338),(1267,13872496542762007986201),(1268,16980517053),(1269,842274297670353043),(1270,292766414593712160),(1271,8486326530506415587462),(1272,684627416971264024),(1273,18438295717155610491568150),(1274,16980516913),(1275,2398342468350481932302),(1276,9150454358654328242328),(1277,1094477526070509718),(1278,1094477526070542490),(1279,106115422830746),(1280,67708074123674889355853998),(1281,139104060383445),(1282,1288077325875019790),(1283,1094496769738989718),(1284,139103120760986),(1285,133605831188693),(1286,12986944727638752886809),(1287,968376736571383955),(1288,999917328870744214),(1289,819734300642893839),(1290,819750799357165583),(1291,11806208973589243494429),(1292,1080982122230399088),(1293,1139547607473242289),(1294,1292586425544015904),(1295,122059885224090),(1296,1288077324331466777),(1297,1094498968359362743),(1298,1013431976714576017),(1299,134156727935186),(1300,2066283061724913516558),(1301,11806479192865420607517),(1302,132502896591014),(1303,36574286084320138514333728),(1304,1022428728394137754),(1305,136905372786864),(1306,1035933474257379361),(1307,1013429226861772953),(1308,8302034753795629777049),(1309,1288061931168702486),(1310,63475173277808086433841299),(1312,1818670),(1313,139104194674893),(1314,8966189594743468843147),(1315,139104395731089),(1316,106115422945456),(1317,7084207325725359611937),(1318,138552827338838),(1319,102816149790862),(1320,102815746203675),(1321,102815746965565),(1322,1396214294534086678),(1323,1292563883072307222),(1324,2066283061724913549334),(1325,614085967522769794793001386134),(1326,3514711),(1327,1013431975439179921),(1328,1094477526070411403),(1329,3247018815222586720270),(1330,8486502173637977514081),(1332,3247018808625516986390),(1333,3247018808627060539418),(1334,194065949999126),(1335,8781695141208057626798),(1336,15906619595),(1337,8486502191233452327059),(1338,999917878962176135),(1339,436896997308579865),(1340,139101174235281),(1341,1094498418938814599),(1342,138555110080632),(1343,1121529912307687559),(1344,389297484450790414671770274324876718391302),(1345,36574286084320138514137113),(1346,3800421137435416854545),(1347,1540287703248683063),(1348,869297544366366874),(1349,1288077325875019802),(1351,1974497),(1352,8191232650927989112947),(1353,139104597278907),(1354,1892574),(1356,76171514204273961841918163),(1357,15101214925),(1358,1134992877668802653),(1359,122060556353741),(1360,1974494),(1361,1089956881932107809),(1362,9298276039463033012434),(1363,1071952929722081295),(1364,9335119975917305544858),(1365,9335115471767922434203),(1366,136905372827879),(1367,299616551934913580619228512281),(1368,139104395927753),(1369,11437508310082001494038),(1370,1121530461929537689),(1371,8929224051753341321418),(1372,1117025214578606280),(1373,1089950282311655439),(1374,999914579554689163),(1375,139104530301141),(1376,1396163716999209010),(1378,133605160050823),(1379,133606166577322),(1380,15101296856),(1381,1085494517279613073),(1382,116561857282242),(1383,282270278373146871828672757766),(1384,1892577),(1388,333304857480085518),(1389,16175128798),(1390,247607957310063223079140941863),(1391,134156727894231),(1392,4169256925423617785888),(1393,1013431976714248337),(1394,1013431976714281105),(1395,1013431975707648145),(1396,1445722007819452472),(1397,299615645461891771488432029721),(1398,596759038729228549665967243296),(1399,1013431976714281113),(1400,1139540462862344379),(1401,5132056291677862923232846442594336),(1402,106115422879904),(1403,133605830877331),(1404,136904298913997),(1407,8302034738949739716753),(1408,292764765258956817),(1410,1139532765811146906),(1411,1121515618656944322),(1412,121510599155912),(1415,4464503924086947323918),(1416,710654055225011279457386168352),(1417,849303339624973870246088081440),(1418,123709823844567),(1419,8523395679932774801543),(1420,133056008208589),(1421,7564079388915934544008),(1422,157240564908054),(1424,106115489857681),(1426,995407130697097386),(1428,9335169527061703000269),(1429,1540287703315832914),(1430,931039717331005828323848421448),(1432,9335169527061367455961),(1433,11806353092076122865689),(1434,8892402627248079315142),(1435,1085473625686147217),(1436,1085498367919333575),(1437,1085498367650832529),(1438,111063225196698),(1439,238054401114138),(1440,7261830577983853547571568783458310),(1442,14966702233),(1443,1139516821147566234),(1445,1121515617918664857),(1447,1067477921022230682),(1450,1080987065670254726),(1452,1949911),(1454,122060556165259),(1456,8966153550553824026798),(1457,1121502421899804825),(1458,102816619552915),(1460,16309346506),(1461,1071983720075436198),(1462,12618861024295111622678),(1463,76171514204273961841959128),(1464,3800466176732373049369),(1466,106115422896285),(1467,12953542810),(1469,5608458783280471924752),(1470,1135033562417520711),(1471,1139543211641413819),(1473,11806479192865622130720),(1474,1139540462862344349),(1475,16980345019),(1476,139103389196475),(1477,16980517009),(1478,1089974476467519658),(1479,133056746307754),(1480,1139543761531543739),(1481,1139516821147484305),(1482,1974447),(1483,16175055023),(1484,16980344989),(1485,37783396393906147640672288),(1486,102264246001680),(1487,8781686107067412504746),(1489,16980541660),(1490,1288059731944095769),(1491,130307027779789),(1492,9335174031209475530946),(1493,139104597450940),(1494,1094478076094898330),(1495,139104395952285),(1496,133603213631627),(1497,8966117537701804040339),(1498,1121529913046376658),(1499,1094496768799236243),(1500,139104933011676),(1501,1139543211440177346),(1502,1094477525197996179),(1503,139104396099760),(1504,1094478076094660755),(1505,86744892178370621763682336),(1508,9187568543526802768066),(1511,1040432681274704047),(1513,3247018808625516978193),(1515,123158188458017),(1516,100065222729782),(1517,123157517049910),(1518,131956429209654),(1519,131953609941046),(1520,9298167937122211668057),(1521,138554572169328),(1522,1288077325338148889),(1523,102816284008602),(1524,138555109081203),(1525,102266796220470),(1526,4464548965583463874585),(1528,15089733922307694616582),(1529,11806479223652350337056),(1531,8781672607813335302286),(1532,122105197422654854925770786),(1534,103366643802266),(1535,139104396001469),(1536,133606166700245),(1537,16174669966),(1538,122060556288147),(1539,73450582312183234219262006),(1542,67707852753721205614714937),(1543,9335052415876453646490),(1544,792721505884709000),(1545,16175186095),(1546,1040449725516693654),(1547,6899906535768877908119),(1548,873796744135131270),(1549,534854175943384603354314457224),(1550,8486502191235264069775),(1551,8486502191235264069766),(1552,1771099123350495215633),(1553,1896081971361939512),(1554,123154966913120),(1555,133605831139506),(1556,8966135551548611543186),(1558,64684099083895969310842941),(1560,9298023790046486437952),(1563,11806461178467179749408),(1564,122059347435603),(1565,1049460773398061206),(1567,8191322754260644618390),(1568,16175087818),(1571,34154552751084675411476494),(1573,9150621010532305518689),(1575,8486511180284925698087),(1576,76473524208156399027896474),(1577,133053793386560),(1578,1121528814340243657),(1580,102264245985338),(1581,6973689011213069041798),(1582,123158188138560),(1583,16980385825),(1584,131954281029696),(1585,8486511180286066548775),(1586,133054665932987),(1587,3800425643782279733262),(1588,1540279456911474743),(1590,131956429291584),(1592,15101173914),(1594,138553499009120),(1595,133055068422323),(1596,34154552733070276633559054),(1597,12987070831177165439005),(1600,76473745663660875314561177),(1601,3209985700644520198158),(1602,13577312604388730609711),(1603,8781523980780100255919),(1604,139104865894587),(1605,100954161410866409458188302),(1606,824256600088977543),(1607,122060556353675),(1608,1135043461848514738),(1609,1085464278964977830),(1610,8265145753304180457519),(1611,12550815898),(1612,999910180568653971),(1613,8781690634858845749382),(1615,1035945574924869696),(1619,1139543759182545066),(1621,130853629116558),(1622,16980517039),(1623,139104194674875),(1624,16980394159),(1625,1071959527396688014),(1626,131956831551590),(1629,3210102802479558344718),(1630,127558852591782),(1631,136354475409528),(1633,1139547611231781052),(1636,123155503054865),(1637,102816082608270),(1640,1116998272919207993),(1641,16107962512),(1642,67103352950441142543122578),(1643,8781690634856295686279),(1644,999917878961627271),(1646,16175087791),(1647,9298280542513844240568),(1648,122060555919499),(1649,123709958062113),(1652,138554573062268),(1653,1013431976446140561),(1654,139100771664029),(1655,1139516821147680944),(1657,999920077649698973),(1658,133606166700233),(1659,8892398124748299206850),(1663,9150422813659485626426),(1664,9150548930945954291766),(1665,105563586494497),(1666,71938244446040934288015515),(1667,1008923974476701785),(1668,1117015867252736089),(1669,1013431976378761369),(1670,131956429242426),(1671,4827785482278861670450123669446678),(1673,8929233021562488823895),(1674,131951596675096),(1678,1818799),(1679,107215268880409),(1680,1135030261869674529),(1682,122056126210131),(1683,15100805277),(1685,102265051635847),(1686,1085498367650685073),(1687,9150454358654328373400),(1688,138548129792097),(1691,292766964819116057),(1692,1071953480082636839),(1694,9187491980682326179997),(1695,138554706690072),(1696,1135033558256771143),(1697,7342596854594942369927),(1699,136349106503793),(1700,126458870505574),(1701,9298276032309361516649),(1702,136355549806712),(1703,819740354534367366),(1704,132502963740838),(1705,123709823729818),(1706,11437526317883373985814),(1707,138553498501233),(1708,1013431976445845649),(1709,16175169712),(1710,9298276039463032807607),(1711,1139547061408899260),(1712,136354475212913),(1714,8302030247998388715677),(1715,133057014268018),(1716,106115422945455),(1717,132506721837201),(1718,13872496542763753201720),(1719,873801694353686703),(1721,15089733908563463725062),(1722,999920077112828061),(1723,123158188490785),(1724,122059885076619),(1725,12550750365),(1726,8892402596457726746766),(1727,1094478076094898346),(1728,109413756493959),(1729,1094477526137757831),(1730,1139547061408858300),(1731,2066283055127843782678),(1732,102815746203699),(1734,626470506440229363530265460768),(1738,1139543211842592913),(1739,1022438075786420378),(1740,1139547061341700296),(1744,139104395731128),(1746,139104396001450),(1747,1139544861982597307),(1748,117657945169943),(1749,963872585039691799),(1750,117659959230487),(1752,31131869213123432084062222),(1753,9150620988537844391975),(1754,133605092442262),(1755,183623408468015),(1756,1504258906229653551),(1757,1396163716999208998),(1758,9335065932723790733506),(1759,1292580925502537766),(1760,133603280773303),(1762,11806425149670160719904),(1763,1441187618913443865),(1764,1135012669683630113),(1765,968380582781444234),(1766,216198623187435542),(1767,792357796324418850233786949664),(1769,8855256894083166642233),(1770,8486322008206566809616),(1771,10588976087196683132960),(1772,133050571571297),(1773,67103352950441142543343768),(1775,138555110088899),(1776,1099011913835569335),(1777,1508759205174255630),(1778,1288055334098911249),(1779,122408351372412926619615298),(1780,1288059733152104473),(1781,123617277192009961460531234),(1782,139100771704989),(1784,7158178969948368552070),(1787,15101255855),(1788,737901123225225348589054918695),(1789,157234525061137),(1790,8855473083357954695207),(1791,1360149214235320362),(1792,2066283060076048810009),(1793,157233317150746),(1794,4464359789658290520089),(1796,1094478076094898315),(1800,6973162020228416323598),(1806,15101075613),(1807,1292580925569687590),(1808,106114617417881),(1812,31131869222130632009891854),(1814,136355548954721),(1816,16980517040),(1817,569517102317698549896393785358),(1819,3800277003555106455574),(1821,124259780747418),(1823,1013430876934217881),(1825,123709823795354),(1828,139104395952245),(1829,1139547611231649980),(1831,157232310435857),(1832,1139547611231740086),(1833,133055940280433),(1834,1532061),(1835,130853628944526),(1836,123157785583712),(1837,3209985700644520198170),(1838,133603213631642),(1840,123709487841433),(1841,1292558934397468686),(1842,1734183115005916004366),(1847,1013431975372406944),(1848,133055806062704),(1849,138550679396406),(1851,873801142450143366),(1852,139100771664026),(1853,1288077326546231321),(1854,133057014022241),(1855,122060287795286),(1856,16980386008),(1857,13208332681419566800943),(1859,1540297598853333017),(1860,124259780763823),(1861,2398346971401226027025),(1862,16980074650),(1865,299610809352780439751368302624),(1866,9150404794861318774800),(1868,9187564047073665368209),(1876,132506990665904),(1879,15052993577442286780445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc602e812711a1 0xda4034c89b17cd 0x3f601387cd0126 0x1204030891b0fba) (w 0x87a080c0270062 0x193c02d81bf086e 0x2f5c355808d0086 0x39c4b984091132)) (q (w 0xea02cc05900ee 0x1643cf8c4b14c2 0x13741ff8027193e 0x33843c884970fa2) (w 0xf0c1ec88d100c2 0xc601380310202 0x16608e814b15b1 0xdcc021c04313c9))) (q (q (w 0x1a3c02c88a31aee 0x38407287390c06 0x47465d80d501b6 0x1d543b887cb0f9a) (w 0x38652f89e480b3 0x25cc4518d771a06 0x1643da89fd0f3e 0x120423e83c3193e)) (q (w 0x34025805f00c2 0x13741ff87cd00ee 0xb841f3404b8062 0x1f7445684991212) (w 0x1204241838901fa 0x12c46883d908f6 0xc401387cd00ee 0x22b432887da8097)))) (q (q (q (w 0x30142e6803b0906 0x2b6441f83890d6a 0x43202cc7b503a2 0x2a6c51b84c30086) (w 0x1640b28d771a06 0x1f3403b8c9f0122 0x23443aa84dd07fe 0xf6409780bb0182)) (q (w 0x12c08b805d11a2 0x2292018c0270062 0x4bc12787b51c62 0x2344049809118c2) (w 0x9c25887d100ba 0x93c71887dc8087 0x3184023871b0b9a 0x47453b8739076e))) (q (q (w 0x137464f84b10fa2 0x13ec218404b87fe 0x189c26786cb09c2 0x174431a87850d0a) (w 0x327c3b887cb0fba 0x1a202cc3ff09ba 0x1ce438d8047011a 0x20fc35a8a0d076e)) (q (w 0x17e3e880270f9a 0x2ee5028e5d0f3d 0x2ec02c848d00bd 0x35dc021804b0f6a) (w 0x1f442b880770eaa 0x4a2018c0310962 0x9c3e687b5061a 0x17341bf87dc8087))))) (q (q (q (q (w 0x2292018c0310086 0x88c3da89290a8a 0x164464d809304d2 0x13444c488d107b2) (w 0xffc01887d50aae 0xdbc6da4031804e 0x262461388d10186 0x1f3c013855709a2)) (q (w 0x30460e40438062 0x12d4013805d11a2 0x10c01887cf07a6 0x10d437a88688087) (w 0x17343ed8cd1070a 0x16343da803b0b26 0x3064034831f0e72 0x120c04988d10172))) (q (q (w 0x36d4372847b00c2 0x1f3c25a83d30086 0x9e01387cd0062 0xc6379851f0e09) (w 0x320443b89e1042d 0xa2c5ac40438b42 0x57c40080d5022e 0x66c3a18e7b1386)) (q (w 0x19c441f83b90e4e 0x12c426481650cb2 0x27840458761104e 0x125c24a84910fd6) (w 0x12e3f589e50926 0x17842a8853518a9 0x164c19186730e12 0x5942e485c30546)))) (q (q (q (w 0x12c41084c90a1a 0x209c3b089e10606 0x125424b849313ca 0x12e24187eb0962) (w 0x1666008cf506ad 0x25c202ec1951a4d 0x1d8202fc23700fa 0x100a049c8270606)) (q (w 0x5c43a440b9884a 0xc8c11880e28177 0x2ba444740e3864e 0x2a0a07ec2bd0856) (w 0x12cc67141019a0e 0x35dc681810d8886 0x297c0124129808a 0xd641b640258962))) (q (q (w 0xbd417784be828b 0x85e37b8a748297 0xc8a111c1cd0a29 0xa2e35e867b0bae) (w 0x2032170c24b19a5 0x914527431f9106 0x1d04307881286e7 0x65409243858f4e)) (q (w 0x195c34f83ca824b 0x12d45504387816e 0xf9e25488b08797 0x31ea200c0c716ed) (w 0x10041374431884a 0x2a544114401808a 0x232414881bf086f 0x1ebc06c8ba50c4e)))))) (q (q (q (q (q (w 0xad452b4453808a 0x201222bc0d9174a 0x5a46f2445b8796 0x17dc2a88d6688cb) (w 0xff2235c6bb168a 0xa44147823504e6 0x206c3be89511cca 0x8d60b086271192)) (q (w 0x208c54a84b11ca5 0x1ebc06c8235037e 0x1e5c3a382d3008a 0x2a8a11ac82908d6) (w 0x100411a83fd96ea 0x8d63cb808b08d6 0x116a23fc3090bbd 0x18b45f244899a26))) (q (q (w 0x12ec1e586bd100a 0x12345bf88308933 0x204424484990906 0x11ac1fe82350e8e) (w 0x2cda244c7970802 0x1d94244819f060e 0x208a23fc23508fe 0x6fc6ad856d19ee)) (q (w 0x3646108e650462 0xc1c17581e50aa2 0x100402287af0f2e 0x1fcc11a846b0e8e) (w 0x16641c3448d8922 0x116c42f8436870f 0x1143d784b1091a 0x100423583fd046a)))) (q (q (q (w 0x1e5c23f8abb0e56 0x2dd42448764846b 0x1a8a11ac2350802 0x67c395823b01b2) (w 0x37621fec0450f5e 0x4241da8829148e 0x23047374401846a 0x28e445944378962)) (q (w 0x11ae0ce84b108b7 0x218c084447f8fe6 0x122611a84011022 0xff441e8add08a5) (w 0x1143d7881b0fe2 0x18a4325811d0e56 0x1d94258827d03a2 0x39c40cf8abb032e))) (q (q (w 0x12c423f87470912 0x1f143cb84011022 0x2bcc4c94235846a 0x120c5cd88310a7a) (w 0x175c5d5883087fb 0x21a45f6859305ea 0x10d41da882907fa 0x1f643a38189057a)) (q (w 0xdc451943fd846a 0xd642838cbd036a 0x22c5b8893b1046 0x2d64402842701b6) (w 0x1e5c1da88290aa2 0x1d1c11a87d90312 0x20420c4c3fd105e 0x27721b8c189151e))))) (q (q (q (q (w 0xd6408b888718e2 0x270c02b815f100a 0x1fc43be808b1cf6 0x19c441f84b10fe6) (w 0x1e5c1b88829111e 0x1d1c0c4881102e2 0x201202bc2350fb2 0x337c06d84951396)) (q (w 0x20a40da82391b9a 0x12c454a8aa108ba 0xa8c0b887970076 0xaf441781891022) (w 0x1d1c02b82ad0f5e 0x2c6202bc2350fb2 0x13040c4ca370886 0xdc625880570fe6))) (q (q (w 0x8c056811b03a5 0x22fc4bd87a51256 0xdc424a88310606 0x1cac03e823713ee) (w 0x10dc492819b0eca 0x1e5c3f987f10efa 0x9f402b82350fb2 0x74e72980238962)) (q (w 0x369411881e50c19 0x109420342359c62 0x11c550427d86b6 0x74c41480570046) (w 0x15e2808d5e8047 0x78c1bc85b50a09 0xcc0168cca83a7 0x78e15a828e8067)))) (q (q (q (w 0x8a161c42b0585 0xdc62e68831195a 0x4aa1bcc2c70539 0x7e4095c7c506e2) (w 0x3aa473e43718046 0x27c5c68207041e 0xdc425888110046 0x13c30f409f8256)) (q (w 0x27e04f85f68257 0x29920a8c3fb02a1 0x27a1b8c1c90396 0x1b6a011c0230ab2) (w 0x2ac44dc409f8d42 0x72c124822687fb 0x16b411344018ab6 0x10043eb81cb0ab6))) (q (q (w 0x89a200c04503f2 0x1842ad81cb050e 0x114e02288d1127e 0x114c00682470121) (w 0x156c0e5893f044e 0xfcc629445383de 0x1144838453006a 0x7b201ac4010396)) (q (w 0x72c022822719ae 0x82c49441ed8ab6 0xd426881ed03fe 0x1143c3840118a6) (w 0x7b61248bce806b 0x11407a80f311a1 0x114e540815c8803 0x117639e843f13bd))))))) (q (q (q (q (q (q (w 0x117439e87931a7d 0x11762208439087e 0x117622e84b31529 0x17c223fc5511221) (w 0x11fc4b744898622 0x12a4262448d8e1e 0x126e22e84c08933 0x1cf433484950341)) (q (w 0x1a225cc89108ba 0x7e46bc85591a0a 0x3714192805b0462 0x340c0ae883f0ce2) (w 0xf4c503849701aa 0x1174259873d158a 0x12e439c847f0e8a 0x4cc4f8447f9a7e))) (q (q (w 0x130e5628bb304ca 0x16c2618ddb17cd 0xd6406a8389027e 0x20d41e98a070dca) (w 0x117408b84b91a06 0x11fc69f84970966 0xc0c24b873088ff 0x125439c874b08fe)) (q (w 0x33aa23fc4b30936 0x123423f845d0966 0x2ac4501845e88bb 0xfcc011445f8a7a) (w 0x5e43a043f386b2 0x1236613802288ff 0x1d0423f86f90e71 0x126c18486688937)))) (q (q (q (w 0x12e61858d6e8937 0x1cb2261c07f0e2d 0x96472d44d580fe 0x7ac5fe82eb022e) (w 0x1143d181650546 0x7419783330972 0x7ae122830b008a 0x12e61a383430865)) (q (w 0x139602281f3194d 0x22ac0ff85a11a5d 0x27e20ffc30b008a 0xc2c02283331436) (w 0x392c1058d2e8a0b 0x141e185804515e2 0x144645a84e5092a 0xe042cf8e5b0f61))) (q (q (w 0x1cb40bb88128a3f 0x16ec4388ac08a57 0x5dc21287170a67 0x39c03e82288a73) (w 0x14e43d387231582 0x9642c9851f0a56 0x45c24182eb0bda 0x34415182c90416)) (q (w 0xccc1a986cd11b2 0x1444185801d0662 0x8a60f5804500b6 0x396c3168a1502bd) (w 0x10942dd86fb0663 0x9644c3451f8702 0x7ac185801d0a3e 0x8a40cc81650a22))))) (q (q (q (q (w 0x320a28fc0450546 0x167c3d3872300fa 0x81412c8af10906 0x147c08b8b471232) (w 0x7ac02d8511003a 0xa8c114819902ca 0xcc435e451f808a 0x27fc08b83810ca2)) (q (w 0xfa4455848304b2 0x7428f8593137a 0x7ac022851109ca 0xa8c114819902ca) (w 0x20f456d882a8663 0xbac6dd81e51b66 0x18a412c88c90c96 0x1f40b08a290c4e))) (q (q (w 0xcc43d8872d01ce 0xc2c00e82a30592 0x11402d8511008e 0x8a40cc816503d6) (w 0x7ac6d0818e83d7 0x50c0d1418f8a22 0x144467782510a0e 0x63c0ff89ff0a0a)) (q (w 0x1684354414389ca 0x13940c78143059e 0x1144fc4143808a 0x7944648282831f) (w 0x6fc0b08e650c4e 0x203c27e838483d7 0x7fe4098c4f101a 0x87a114c3b50f31)))) (q (q (q (w 0x23240db8dbb03ba 0x6de314864b0c4e 0x36b40eec0d908b9 0x209c11d8db08507) (w 0x390a03ec07d105a 0x67c3884331892a 0xe162c880228703 0xfa6258849511bd)) (q (w 0xf0c266857f0709 0x8ec0b78c2089cb 0x12cc22089a88a0b 0x2792283c3450696) (w 0x22ec011451186fa 0x7760ee8da88a3f 0x89c04682491375 0x23ec727408d845e))) (q (q (w 0x27f40eb808c845f 0x20aa003c559000e 0x894649808f1076 0xbc527408d8462) (w 0x39c6da880683af 0x23403b802d117e 0x27f43d881d7044a 0xbbc10382ef05ea)) (q (w 0xb4186861a805b 0xbbc18382ef0fb6 0x1fdc17980071136 0xb60e48cca800f) (w 0x20ac016808f1a8d 0x1c13781c9145a 0x329c53e402d8012 0xb437e8263000e)))))) (q (q (q (q (q (w 0xbcc00384d30f2a 0xb62ac8cb2800f 0x186c4038dbf1409 0x30643d88c77182a) (w 0x24a40da802f0396 0x83c1868061044e 0x1fdc183895b040e 0x96417780070ab2)) (q (w 0xb403b81f905e6 0x2365de8022800f 0x920ebc2f90045 0x128c452402588aa) (w 0x35dc68188a30f9a 0x340c3e68024844b 0x98e0b28d771146 0x98c0b587590049))) (q (q (w 0x5946bb88a31a06 0x5940de8110804b 0x6f66bb8d031146 0x98e0448d731d5d) (w 0xbe60138c0318c1 0x12c464a805b0fa2 0xedc72b871a8a57 0x1ce402385f5004e)) (q (w 0x1f3c25887d1084e 0x8d46184539896a 0x1ad43ea84bb09a2 0x1ce441f87d716e2) (w 0x11c04589c3076a 0x39c29c82f900b6 0x12c43e8852b0f3e 0x8d625a87cf037a)))) (q (q (q (w 0x321c02180470595 0x2a4c2f6820b0a9e 0x50c1a385f5061e 0x1ce2021c4b1096a) (w 0xf5c37f42f988fe 0x92c5b1452b896e 0x89611287b48a73 0x14ee0ba81710e1d)) (q (w 0x6ac0d681a90609 0xe601c87d6835b 0x14fe3e189c90f81 0x8a2a3c2491aa1) (w 0xf4c011454f9252 0x15fe2c5802287a7 0x8a2c4c5890045 0x163c011458b8b1a))) (q (q (w 0x134626880228b1b 0x8a2c7c89b0045 0x160401145838b06 0x9be2b8826e8b03) (w 0x8a2c8c5a10045 0xf4401145958b4a 0xf6e2b883da87a3 0x8a1ecc3d90045)) (q (w 0x15c4136426584ca 0x165e2d1802284db 0x8a134c2690045 0x1b94011426784ce) (w 0x134e2b884d28b33 0x278a2d0c5711339 0x288c01145a38ae2 0x16b655280228b4b))))) (q (q (q (q (w 0x8a2dfca610045 0x282c01145c593f6 0x178655f80228bbf 0x8a2f2c57116dd) (w 0x2ea401145e9906a 0x18262b88ab68bf3 0x8a307c5711721 0x2edc011461196c2)) (q (w 0x187e2b88b188c37 0x2cc2310c5710f25 0x15c459446258ae2 0xfae1f580228c6f) (w 0x8a31cc5711791 0x314401146479852 0x19662b889d08caf 0x8a330cc070045))) (q (q (w 0x15c464446679782 0x19f664880228ce7 0x8a33fcd5d0045 0x2b7c011468f958a) (w 0x1a8e2b88d5e8d3f 0x8a354cd830045 0x1c1c01146ad9afe 0x1b0666180228d77)) (q (w 0x3612362cddf0045 0x378401146d78ae2 0x19e03380228dcb 0x8a374cdc10045) (w 0x36d401144eb89d6 0x1bde2b88b8e8deb 0x8a1bec37d0045 0x394401146f990ee)))) (q (q (q (w 0x1c1e2b88cde8e0b 0x2e32384cac70045 0xf2401147218ae2 0x1cae5b480228793) (w 0x4223a3ca270045 0x277c01141098ae2 0x1dde2b888cc8ecb 0x229a3becaf70045)) (q (w 0x15c41cd47858ae2 0x1e1e52280228737 0x31923c9c5711089 0x32401147978ae2) (w 0x1ebe48180228193 0x8a3e2ce090045 0x824011404d809a 0x1f662b88a988413))) (q (q (w 0x8a3f8c9fd0045 0x1a9401147f39226 0x1dd62b887748d4b 0x8a402c91d0045) (w 0x16dc0114811975a 0x179e2f380228b6f 0x8a40dce5d0045 0x15c415f46238c46)) (q (w 0x208e53f8022857f 0x8a07cc0f90045 0x15c4653450f8a1e 0x20be5da80229053) (w 0x8a281c5710a05 0x68401148319772 0x1bae2b886ea8343 0x8a040c0810045)))))))) (q (q (q (q (q (q (q (w 0xb14011413d827a 0x1ce0398022858b 0x862101c2030045 0xdbc01142198ae2) (w 0x16602c802286df 0x15a013c0270045 0x29ec01140578ae2 0x6262b88188906b)) (q (w 0x8a034c0690045 0x281c01148399762 0x21162b88c769077 0xe9210bc2170045) (w 0x114401143a58ae2 0x1446288802288a3 0x8a11ac2350045 0x3a5438d40238086))) (q (q (w 0x3860708ae28087 0x20522b8c8930f85 0x37c417747138e26 0xedc40a48478cce) (w 0x21c647d816290c3 0x159243bc19d03b9 0x172c3d9427b84f6 0x21f65dd8bde90f3)) (q (w 0x1e8c6de87a7093a 0x77c5ee488390f2 0x172c3d987a3074a 0x172c0f387b2910f) (w 0x221e3d18887160e 0x2c1c446c4b50c1d 0x2a52448c8790f46 0x188443c4893896a)))) (q (q (q (w 0x22443d1843f0872 0x1ecc2d089bc8873 0x2eec3d645a18b96 0x1e8c21e873515d6) (w 0x18863cf87b10836 0x1ecc310863717bd 0x16843cf81830b96 0x224c3d584390f4e)) (q (w 0x220c443805b1122 0x61221cc1850ea2 0x11622d0c4390286 0x152222cc4b70872) (w 0x1eb422c8bbb0aa2 0x11661da84830f46 0x18222a4c7a310f9 0x18861aa838d093a))) (q (q (w 0x152231bc4390a92 0x1cd20f3c18503ce 0x79c02d804717ca 0x12ec35e862d0c6e) (w 0x106c2d0879f0306 0x12dc21c801d0ea2 0x128c38b418388b2 0x1e8c0c48dac83cf)) (q (w 0x116621c81830f4e 0x9dc1e18b1d1c85 0x1e7c668817b1322 0x125400e81850286) (w 0xe6c51b87350f62 0x1d4420d87a30c4a 0x60c3d384b1092a 0x27820bdc4590872))))) (q (q (q (q (w 0x1e9c258817b0c42 0x21e421c87a30306 0x1bac1cd848882f7 0x12a43d1844113c2) (w 0x172c3d984b102f6 0xf6c06582f08307 0x77c6798521160a 0x1894188812d1aea)) (q (w 0x60c25884a90dd6 0x172c3d9817b0f46 0x1d440b687a68307 0x5a4088871684ef) (w 0x9dc3d181670e6a 0x1e7a088c75102ca 0x11843cf42778d02 0x1e8c57f81110d02))) (q (q (w 0x24943d342f18222 0x1c5c3d1811102ee 0x59448042f185e2 0x11c13b81110737) (w 0x12c4178427785e2 0x594458427784ee 0x44608882f1892e 0x1cd408881730f4d)) (q (w 0x33440c5411184ee 0x33445c142778f3e 0x24ea21cc1110f3e 0x16222cc01d0222) (w 0xd6c1e187ab1536 0x1e8c00e8459161e 0x1eba22cc1830836 0x11644ee8489871a)))) (q (q (q (w 0x1ec439a81830f46 0x1fc02e8717092e 0x1eaa22cc05d0e2e 0x87600e835b043a) (w 0x12cc22084970981 0x64422c84c08a93 0x1ecc25484b11a4e 0xc62254c03b17d6)) (q (w 0x2c0441f87830ce2 0x125c58a8dad1c9e 0x12a4088845919a2 0x65c3cf805d0e2e) (w 0x35d20cbcd270322 0xeac1c484970962 0x393c31486950952 0x130c2a4821d1b5a))) (q (q (w 0x64402e87170222 0x1eb20cbc1971a4e 0x17438b81970772 0x64c1848352832f) (w 0x8761be85668327 0xd4e2cf83b70085 0xd4c3e8862b10b9 0x87400e8551197e)) (q (w 0x81c0bf85ed0b26 0x15442b5825504a6 0x1284241854b050a 0x361a0bfc909092a) (w 0x1e2c0de81bf132a 0x2e5c08b87eb126e 0x3542318375020e 0x12d44ea83410b32)))))) (q (q (q (q (q (w 0x1254250854b0bc2 0xd0c1a2834b093a 0xc3c135410782fe 0xd141a38bab0b1a) (w 0x6f42cf421d8022 0x164c1048143132a 0x1f94083801d043a 0x128424a817f0fee)) (q (w 0x17c2083c2850906 0x41e2a5810713d2 0x1daa0bfc5530a01 0x127435282070ade) (w 0x41c41885910d82 0x257c01d41078a96 0x152c556810709a6 0x9ae2698784843b))) (q (q (w 0x103a1a5c107043a 0x5fc1a54353896a 0x41e083821d0d46 0x30420bfcb391669) (w 0x3bc469421d84aa 0xd2e2e7875284ab 0xefa1bac49505a9 0xd2c0b28b9302da)) (q (w 0x12546bb81651726 0xcc4435434b86ea 0x34c05f838486eb 0x2f7a05fc3fb072a) (w 0x1e8c48483d313b6 0x32406186f481a7 0xdf632380c9891a 0xedc3d685190e2d)))) (q (q (q (w 0x2aac50f4395876a 0x27742d68493174e 0x12341e984b50882 0x29c42f8445987d6) (w 0x11ec24682e50f5e 0xb961e984b506fa 0xb943d98a6d18f5 0x33cc23d8751022e)) (q (w 0x12d420c80d50222 0x11643d3841b07a6 0xb963d1837d0bd2 0x2c1c3478d7911f9) (w 0xf4c25a87a3143e 0x9a61be848d04d2 0x26c04e82510349 0x1dc20c802b0986))) (q (q (w 0x4440ae815f01aa 0x106c25d86b5107e 0x19841d0868f1046 0x45c0968131095e) (w 0x12d408885ad04d2 0x120c25b837d07a6 0x2cfc4ea409d8bbe 0x27425d849d0d7a)) (q (w 0x1a3c20d84590f4e 0x1e8c08881310cc2 0x120c1be83d3096a 0x1e9c25a80d2813b) (w 0x177c13485ad092a 0x45c04e40d387a6 0xe741ca409d81a6 0xfac22c83570f4e))))) (q (q (q (q (w 0x114434783630056 0x11ec17281310cc2 0x1e8c1be809d0f5e 0x1eca04ec3d3096a) (w 0x1eb435a8bbb18f6 0x1e0c4e183b5107e 0x106c08880d50066 0xf4c25a8cf30ea2)) (q (w 0x1e8c24489dd0f4e 0x22c56c40d38d1e 0x10641ac8ccb0f06 0x1ebc1c4811101a6) (w 0x274c228847b022e 0x1d32069c4b507a6 0xe341da87ad1776 0x1e9c34787af0f46))) (q (q (w 0x34c004827f032e 0x2b32069c4b507a6 0x20ec2c5837b07ea 0x23f406080c70832) (w 0x1ebc23d806501a6 0x1961e984b50f46 0x1e8c03289cf17b9 0x275424e874c81a7)) (q (w 0x12d408b815d01aa 0x12ec35e862d07a6 0x4443d189cf0f4e 0x9a603284830836) (w 0x128459d84390f65 0x28ec1db87510e2e 0x354583843d0222 0x9a427586f5143e)))) (q (q (q (w 0x19ec1e984b50f3a 0x1e9c25d86bd0c5a 0x106c08887a3139e 0x34c2a880650906) (w 0x1c5c59d827684d3 0x5741db8161009e 0x2c1c21e80d50e6a 0x11bc1cc84eb0dea)) (q (w 0x19ec3d0876d0f52 0x12ec35e86190c5a 0x4443d189cf0f4e 0x154403284830836) (w 0x35f43c1427781a6 0x11444e987170116 0x45c35983b702be 0x9dc2cc861b157a))) (q (q (w 0x12d4069855104d2 0x1af4316809d07a6 0x1e8c4e787a70976 0x194241841b0222) (w 0x12544578bdc81a7 0x35e43ce85cd0f66 0x1a3c03280c111fa 0x27426889ab1076)) (q (w 0x9a61e984b501a6 0x2240428603085d 0x1ad41d584bb075a 0x9de314883f0d2a) (w 0x28ec3a884a10e99 0x270c3c180690f3a 0x1e843b687a904ee 0xd6403284830222))))))) (q (q (q (q (q (q (w 0x2941c485e901aa 0x27435980eb0e6a 0x1e8c1348599071e 0x34c34784b51076) (w 0x1e0c034874c813b 0x2743d38495027e 0x9a42cc8389071e 0x1a3c03287a30222)) (q (w 0x20ec06a85e906b2 0x2f62032c4b501a6 0x79c680406981c2 0x9f420383b9189e) (w 0x1ec447786cb1292 0x270c3a6803b0c4e 0x1eac1ad87a30222 0x1e8c034409d803a))) (q (q (w 0x2746d68bdb00d3 0x15442ac87ad0f06 0xd5a04ec5f50aae 0x1abc29e85e102fe) (w 0x27b43c140d389a2 0x8c412b824f0f3e 0x1d341db8e310e2e 0x1e7408883b50f5a)) (q (w 0x8c45df8e7282ff 0x1c5c261879f13ee 0x1e8c21b80e1033a 0x12c40328dad013a) (w 0x2763ce81970ea2 0x12c404e80690f59 0x1946d6817f0f4e 0x172c43e87b280d3)))) (q (q (q (w 0x2760c187a70f46 0x1e446f684b51401 0x172c096838d0f66 0xd440c1817b030a) (w 0xd204ec09d06aa 0xa64391417b992a 0x12fc17e87dc82ff 0x12c424b8cf28307)) (q (w 0x95e24b84ca83cf 0x128a134c3090665 0x292c469427787d2 0x101447b85bc8533) (w 0xbf60bc87d685cb 0x1ed21bdcbe11065 0x1cba0c1c183097e 0xe563a5882d0a0a))) (q (q (w 0x15fa1ccc1730e6d 0xd64278859d04b2 0x2c1c66a439d836a 0x78e06e81e28743) (w 0x4121f5c62b1581 0xdde1c9810306ee 0x26c221cc59312ed 0x1cea22cc7df01ce)) (q (w 0x5e40b987cb1c42 0x28cc167886c88c7 0x12261428e21049a 0x26c2246c30d11d9) (w 0x371c33888f5096a 0x38c43fc449d81b2 0x12343db849d05f6 0x1f2c1db871d049e))))) (q (q (q (q (w 0xedc38e42fb8912 0x12d43ef448d849e 0xcf419c8973093b 0x1a74093814c8953) (w 0x63456586bf019e 0x8b438e81fb039a 0x12a403b807f0302 0x118c2a98337091a)) (q (w 0x1fd20c0c2fb0e76 0x19ec1278c371466 0x25ac03f86ab0e3a 0x12d43ef80e712e6) (w 0x12243e5818105ea 0x1f8c19e833908c6 0x28ec52787b68303 0x1aac38e862d049e))) (q (q (w 0x25cc4b5807700fe 0x127419e833901ce 0x1f8c0c0875702da 0x36dc6f1873a8303) (w 0x6043c480470116 0x12c419d83390fc6 0x7ee2e687b68303 0x8b615789f5064d)) (q (w 0x23b20c0c1811541 0xc9c3e542fb860e 0x13ec2b68231049a 0x23d433d86f10b7a) (w 0xce421284030d56 0x34b438e4463867a 0xeac270807f09f6 0x26c4353869510f6)))) (q (q (q (w 0xcfc19d833901ce 0x12260c087e90fbe 0x1edc246c5cd0ff1 0x1dc27d8ccb115e) (w 0xeac27384e1036a 0xce4353869510f6 0x122224ec33f0676 0x12262a88b590aa2)) (q (w 0x1a5c19d83391b6d 0xcfc27384a98d9e 0x12243c481bf0672 0x36da0c0c1810fd2) (w 0x260a244c6cf0d2e 0x1f8a25fc33f0672 0xcdc01281791a7a 0x12fa012c1650f96))) (q (q (w 0xce42ab87e90912 0xed43f144bf8676 0x50a278c4950987 0x12fc2fb450196b2) (w 0x1f8c0b9813e8a0b 0x2d14258873b1b5a 0x14143c4833b0672 0x130a282c2850f12)) (q (w 0x12fc0c087ed1222 0x2e225fc7890a0a 0x116205cc33d0672 0xec3fa89c9126a) (w 0x6043f6833f0672 0x12544ee81a08a0b 0xf4c1da87e31536 0x173c2e687f90a0a)))))) (q (q (q (q (q (w 0x1fb43f483370f6e 0x37dc25f45058302 0x15261da87ec8a33 0x6043f685190985) (w 0x146452e84588a33 0x1a4c47784588a97 0xcec66580770756 0x6d428c8505097e)) (q (w 0xcfc2a586cf09ce 0x130a22cc7e90672 0x156c0c087ed0e16 0x12320c0c459097e) (w 0x73c5b583570b2a 0x169464787b70d7e 0x12c419b87471536 0x1e84268877d0aae))) (q (q (w 0xe3437944598302 0x1afc0e78b6b06ae 0x13443be8557066e 0x354a0e7c1810f42) (w 0xf440e7838f130a 0x1166268855708b2 0x1fe40e7883903f5 0x1e8422c84950922)) (q (w 0x12244e441cf8302 0x1fa419f833b0672 0x12a43c441fb8f12 0xa8c35d44598156) (w 0x1f2c33b888f0076 0x1a540c087a1008a 0x11419d80251b6e 0x116427381b50962)))) (q (q (q (w 0xcfc3f483390f12 0x73c05581fb0fea 0xff2012c1810f42 0x2a843f641cf8962) (w 0x962588025067f 0xf2c1fec7ed0986 0x122655083fc88b3 0x54e2fa854102a5)) (q (w 0x2d1439d80db027d 0x123619d83390f12 0x1afa254c4d1116d 0xb1c1bc888904ce) (w 0x26c421380d50e76 0x1fa41c7849d0806 0xcf419c84a902a6 0x1f2c0bc8489091a))) (q (q (w 0x1f8c0c087a1008a 0x11643ef83fd004a 0xb1e2aa846282a7 0xa8c0f6849d0fd1) (w 0x2e40bc83fd058e 0x943f184590fbe 0x6043d080450f96 0x7b46db878883db)) (q (w 0xce405c86a70d2a 0x1f8c22c87df0676 0x54c3fa4025804a 0x16ac3db4025804a) (w 0x9426980250b9e 0x12d424687de8173 0x1e8402287cb02f2 0x2e40a9c7e30302))))) (q (q (q (q (w 0xcc5b286be8173 0x1edc09f87890f2a 0xcec19c80d50b9e 0x1e8402287cb02f2) (w 0x9426987e30302 0x1edc12d854883db 0x942e587f90b9e 0x35c11c87ec84b7)) (q (w 0x36dc34c8aa101af 0xce412d87890116 0x1143e581790676 0x134c3f181810f42) (w 0x2e60f680b9004a 0x18b41938aa702c1 0x35f438e41ed8cf6 0xed41db80770fda))) (q (q (w 0x96e19d83390756 0x19ec56c8a510649 0x89c34c80770462 0x72c0fc825b1996) (w 0x1f2c0bc833b0672 0x2e42ab87e3008a 0x1e8401285cf0f6e 0x35406b425b8302)) (q (w 0x4fc0458adb0d32 0x96c3c481531b6e 0xce43f181790172 0x1e8402287cb0676) (w 0x35e56880b98302 0x77c2af88670d7d 0x7ec27887f516ba 0x35c10883370aba)))) (q (q (q (w 0x1fe405c84b30c1e 0x1edc0c087a10b96 0x12cc19f80250b9e 0x2a3c05c41538172) (w 0x1fd44f084c08303 0x12c40fd861f09e2 0x9419b85cb0ff2 0x1fb40a980d70172)) (q (w 0x9605c80ab0302 0x12e44db812f0025 0xefa05cc1c90f2a 0x12d468e40d7876a) (w 0x16ac05580d682a7 0x1f420c0c4dd09a6 0x27a0fdc8150286 0x664048409f8c06))) (q (q (w 0x83c1c781cd0666 0x153c38482270456 0x11c12281ef173e 0x24602284b1059e) (w 0xd340e6c4b30249 0xfd425585f28457 0xb1e14b87c284b7 0xa7c192842314a5)) (q (w 0x20fc15186710536 0x1dc118815f10a6 0xd40fc8ccb044e 0x15640e58947042a) (w 0x89c10583ee806b 0x82e05c855903f2 0xcb42e78181058d 0x2e7403f8ad88537))))))))) (q (q (q (q (q (q (q (q (w 0x15ac1dd824f06b6 0x22f429e838902a6 0x82c084832d0536 0x151a105c55909a6) (w 0x12c406b41cb8396 0x72c2e782c7152a 0x37e201ac20b006a 0xaec2fe863b0c7e)) (q (w 0x37fc447821f0572 0x22c3df876f0472 0x26b448485f08417 0x14f44bc832505ea) (w 0x192c338820b0f86 0x22c0af8629107e 0x76c08489430432 0x11414285cf0076))) (q (q (w 0x155c26e803500b6 0x259c28484f68417 0x29d41b3897f018a 0xd844f28712859f) (w 0xf5460a835301d6 0x106c3fd812f1262 0x189c2bb8c22866f 0x45c2c2815f02b2)) (q (w 0xad42498c710a26 0x172c0848be90e26 0x2be46ab41598dda 0x137425a8159125a) (w 0x16e20acc4fb0b96 0xce642b88c91566 0x5840b282570b09 0x1c4c15a83390c4e)))) (q (q (q (w 0x5641ab850b17d2 0x16c37684fb0116 0x35401980ef09ee 0x25fc1e680c50f66) (w 0x233c53a8367162e 0x155c3fd8109096a 0x422062c5cb0836 0x1962018c52f0062)) (q (w 0xc20acc13103fa 0x3140fe8131071e 0x355a018c5570212 0x17941b08be313ca) (w 0x24c41ea833706a6 0x172c3fd81090062 0x31c46ab40318836 0x1fec1e680c586ae))) (q (q (w 0x5cc40a43378b96 0xe547328ceb0673 0x239c3ee865903ca 0x233c07786ed0116) (w 0x172c3d98109096a 0x161219dc0d517c6 0xe2440a813f03ce 0x120437683b506b2)) (q (w 0xcec1ea80eb06a6 0x2f8c20d84b501aa 0x134c2d5805b037e 0x1ecc01888270212) (w 0x12d4209433d8b96 0xd8c062433f8836 0x106c3fd84b5082e 0x172c19f83cd17c6))))) (q (q (q (q (w 0xcf419f83d5119e 0xf460d40c58b96 0x11943a581650e5e 0xcf63b48ba502be) (w 0xe8c20b8cd91a85 0x8c411d85310e5e 0x192c110821f03ca 0x12d41aa833d0c52)) (q (w 0x209c0df84d30836 0xd5a11dc5cb0062 0x104c20b83cd06c6 0x106c3fd84b50476) (w 0x16c2e5808b17c6 0x42401884d30b56 0x5942628d208477 0x11bc208835915b2))) (q (q (w 0x12d411d838908ee 0x4bc09681170836 0x134c2d5805b0116 0x8ee2e581090062) (w 0x13ec6a582a30b91 0x161436584e311d6 0x21c437686270af6 0x8ec06a80ef02c6)) (q (w 0x4b409788cf0116 0x16c0df80c5022e 0x106c0848be30b56 0x1ecc018882709a6) (w 0x1962062c3cb0b96 0x340ac423b8262 0x14c2062c109018a 0x7f41c782ef041e)))) (q (q (q (w 0xd5c1c6879682b3 0x233c4658a75079a 0x172c3fd84b502b2 0x235c084803109a6) (w 0x214a0acc41b018a 0x22c15186af0bd6 0xf3402d8d8106ae 0x232c53a8035082e)) (q (w 0x1da4467816b01ea 0x56408b812d0262 0x31402288d70fba 0x12d420d803109a6) (w 0xc62e587fb0212 0x1f742f580b11b9d 0x192c3388aa1008a 0x22c0af8629107e))) (q (q (w 0x5ac07a803500b6 0x4bc0988769119e 0x42425a8117025a 0xd62e580450fba) (w 0xaf4179802117d1 0x3c446786ed03fa 0x172c02287dd01ea 0x4241518a0f006a)) (q (w 0x24ac55085ea8163 0x1143ee84b50296 0x2c414f81f3036a 0x42401a85cb0546) (w 0x2c608481f31af6 0x29cc1ea80f31829 0xd5c4c082d0818b 0x566022838d10ce)))))) (q (q (q (q (q (w 0xcfe1e683ed08f5 0x1bda1a6ce550211 0xd8608482ef041e 0x2b841d1caa117c5) (w 0x1143ee836103ca 0x149c5ac43ed8b96 0xd404580b107da 0x262c4bd43ef896a)) (q (w 0x259c0d281e90706 0x106444b864313ba 0x46c1ac8601082e 0x57c4e18db7015a) (w 0x834338883f0d22 0xfbc177814b0646 0x3d41f68389071a 0x1fec25a85cf002a))) (q (q (w 0x1143ee81090f02 0xd343b480b1006a 0x2c601285cb0116 0xd8208dc0c5119d) (w 0x2c408d81fd071e 0x85401a8109096a 0x110c12b40b18b96 0x5c40bc874b102a)) (q (w 0x1f7405881650252 0x1702058c5cb008a 0x2cf41c788cf0392 0x15640fc887f17fa) (w 0x42401a80b100b6 0x267c6f440358b96 0x275449840b182e2 0xbcc32c80c3108a)))) (q (q (q (w 0xe3401a8109096a 0x20541da83a28237 0x12d453a89dd0297 0x233c2e5838d0ff6) (w 0x42408d812f08ee 0x19aa08dc5cb071e 0xd36313857710ae 0x46c4cd80350475)) (q (w 0x24ca11dc4b50212 0x2c604580b11b12 0x2c43ee83070e41 0x105c376803300b6) (w 0xf341ab83631302 0x1fec11d88cf14ea 0x266c2e580350f66 0xce25a81090236))) (q (q (w 0x1da45d2834d08ad 0x4242e58117025a 0x1bb45f486590477 0x1fec019843d160e) (w 0x172c01a87b30062 0x12d4084811b1336 0x8ec42d874a8067 0x11f46ab89cb17d2)) (q (w 0xc44b6839f17c6 0x1bdc2e580350f66 0xce01984b50236 0x21a425d85770cb5) (w 0x46e15a80d902e6 0x105c376823b0675 0xf341ab83631302 0x1ecc01884b514ea))))) (q (q (q (q (w 0x4c0fc805b006a 0x4240fe85cb0ff6 0x27746ab423b8066 0x12d44cd87fb0476) (w 0x209c0df855117c6 0x7e402d8b590aae 0xd43d981090066 0x34840f5423b8b96)) (q (w 0x4b417389cd0116 0x168c61d80d50676 0x2c1c53a83cd06ae 0x209c0df823b17d2) (w 0x1ecc5ac85510aae 0x4c0fc805b006a 0x172c3fd84b51336 0x8ee019810903fa))) (q (q (w 0xed43ee8a251029 0xe5437685850dba 0x16c0f280d501de 0x12d44cd801303f2) (w 0xcc08481fd0ff6 0x209a19dcbe30b96 0xcec4bf833d0bf6 0x79401a87b30116)) (q (w 0x266c00981f900b6 0x4240fe87fb096a 0x172c11d83550066 0x4b4174846d1542) (w 0x266c0098a75022e 0xcc08481fd0ff6 0x12d423e85cb096a 0xd4419b8be28677)))) (q (q (q (w 0x266c0098a7508da 0x4240fe85cb0ff6 0x8ec19d84b50066 0x1abc3ec84d2866f) (w 0x266c0098a75066e 0x7f42e587fb096a 0xcde11d80330212 0x12d419b86390295)) (q (w 0x2f8a0a5c5cb0ff6 0x137426986af0ae6 0x355a19bc6cb10ae 0x2a844888be30b96) (w 0xcdc19dc8270aae 0x8ec2e584b50062 0xc6324814b17d2 0xc40a5c1bf0675))) (q (q (w 0x7e402d80350f66 0x42401985cb096a 0xd40a587b28063 0x172c25a81f900b6) (w 0x8820a5c1090066 0x794018814b0116 0xcc08481f900b6 0xc429389108063)) (q (w 0x172c39788610066 0x209c21e82ce8297 0x8846f481bf0e96 0x22c3fd864f0c5a) (w 0x6fc27c88268477 0x225c3a542cf836a 0xd641678e6501b2 0x2f8c11d86990756))))))) (q (q (q (q (q (q (w 0xd43d984b5076a 0xe341c481fd03ca 0x16c04585270a52 0xc4084803303f2) (w 0x9bc544423b8b96 0x5e469087dd025a 0x172c08484b70476 0x1f7211dc009006a)) (q (w 0xcde0b885851c3a 0x399409f8359059d 0x1bb41418337059f 0x52c11d881501c2) (w 0xd43d987fb096a 0x149c294838903ca 0xcc0fc805b0116 0x52e2e580310212))) (q (q (w 0x205211dc08b059d 0x8ec167c173066e 0x372c4ea423b81b2 0x24c41ea823b0e96) (w 0x1fec25a814b119e 0x7f40f280350f66 0xe2408481f900b6 0xcc2938529071a)) (q (w 0x16a018c5cb0062 0xd60a980338116 0x28644b81a50141 0x1bda08dc4350235) (w 0x1bda0a5c543071a 0x30fc37b41539552 0x20a42a2807b1b02 0x7cc0988031096a)))) (q (q (q (w 0x69623785f080f7 0xa446dd804f074d 0x18b43328a8b140a 0x17d4490423b804a) (w 0x1ce40b7871a866f 0x347c39e433b8a76 0xd36268867c867b 0x1cba19cc4b10671)) (q (w 0x5cc0b78815024a 0x2772092c7fb0b0a 0xd461e981a11536 0x134440289750afd) (w 0xa341478259036a 0x9c21aac8c910ae 0x1de21b0c5f512aa 0xd8e0d481af090a))) (q (q (w 0xd8625b8361008d 0x304a18fc31f1001 0xedc0bf43838bea 0xe7e2588cd2872b) (w 0x12c41c1c383008d 0xefc069439f873e 0x4740ad880d18ea 0x36c3f287bd0eba)) (q (w 0x17d41db8cd30776 0xe7c01d8d0905aa 0x12c466484b50962 0x3924596415b873e) (w 0xed41dd872d04fa 0x1a1c36a803b0762 0x12ec2418a9d090e 0xeb442b88ef0d6a))))) (q (q (q (q (w 0x189c41f8cd30762 0x1c9438880db12d2 0x1c8c0bf870f0e32 0x12c416a839f02b6) (w 0x56e01284b50776 0x8f20bfc1990a71 0x12d448f423d8bea 0xb21d1c0eb0892)) (q (w 0x2a2c1d3c077022e 0x11d438443ed940a 0x7cc01d43ef952a 0x151423786f687eb) (w 0x203a1fecb8703e6 0x104624184950ca2 0x16a409881fd182d 0x9fc24a880e8847))) (q (q (w 0x6cc50c80fb027a 0x12d421188390076 0x3ce07983cf01ea 0xaf42b887330b35) (w 0x5c401d882b027a 0x45c2cd44238fae 0x1aec2df82f50546 0xf3c06a84230f8a)) (q (w 0x1d1402287d702e2 0x7f40a9442381e2 0x16a4098838f16ba 0x2a54079415397c6) (w 0xf3c25a81530846 0x27bc1e989d281e7 0x12d413282970b8a 0xa7a1e7c0f31126)))) (q (q (q (w 0xdc1c6843d05a2 0x284420c8c1f1332 0xec0d98a191076 0x12d43f78893079e) (w 0x2b621e7c0f3008a 0x33cc08b83890252 0x2424607899906b2 0x4a63f78a110832)) (q (w 0x54c3f781590c65 0x5661e785a9096a 0xf340ac83fd08f9 0x2f8c2d480350252) (w 0x4a61e784b501e6 0x232c4c0844505a1 0x4a402287ef1212 0x18cc5f180f3053e))) (q (q (w 0x16a425a81530fde 0x1ec73c4129879e 0x18cc094829303e6 0x12d40a98be30fde) (w 0x28203dc3cf0b52 0x88439481e50296 0x77c0ea864511b6 0xa401b802f082e)) (q (w 0xd402287d70fde 0x228414b805b096a 0xa8c15081b517c6 0xf3c2d4807b053a) (w 0x4bc062402981e6 0x54c14b80290026 0x12d43f783cf0b52 0xbe14081e08053)))))) (q (q (q (q (q (w 0x18ca03dc24b0fad 0x1e6453b40a183e2 0x3ce09785a8818b 0x304004821513dd) (w 0x37ec3944129818e 0x20fc0e880771cae 0xa7415183c10ce2 0x52e02287d70ab2)) (q (w 0x45c0a5812900b5 0x4bc3e180c70182 0x1143eb81d50ec6 0x3040eb40c7824e) (w 0x214044809e8253 0x2a2c31388ef0f32 0x294094880301ce 0x31c3d681170ef6))) (q (q (w 0x203a04fc02501e6 0x104413e885f0962 0x75c401414b81ce 0x6cc01d882b0296) (w 0x189c41f88ef0d6a 0x30408b809f02be 0x31c3d68821025e 0x12c4070409f81e6)) (q (w 0x5a44078729018f 0x3863b188b902da 0xdbc0938011013e 0x21a204fc12f0b52) (w 0x20ac40782b502e6 0x120c20d8445139e 0x203c427886881e7 0x4fc02d80ab1056)))) (q (q (q (w 0x1d1441582b50906 0x5cc24b880e8297 0xec0a5415381c2 0x3cc207835902a6) (w 0x162c2c983f906ae 0x35407580c30e8a 0xe2450f80110dea 0xf6404f847b0902)) (q (w 0x27c48d81b28297 0x375c51d415987b2 0x203c0ac876301c2 0x27c23d84830022) (w 0x39c41587c307b2 0x6ca0a5c14b1006 0xf6404f814b0662 0x3ea0a5c03b0f5a))) (q (q (w 0x147c24a880f09a2 0x1df423d80090366 0xf640a58267013e 0x163c51883848297) (w 0x12040a580110012 0x52e006809f07b2 0x56604f83f50119 0x5640e8c9bf1b2d)) (q (w 0xe1404686670b16 0x3400880090b1e 0x2d12046c3d9013e 0x20ac15a87451962) (w 0x160c3d685330f5a 0x20ac401825904ce 0x12c425a803b122e 0x2340d985930296))))) (q (q (q (q (w 0x1d1471083e482b3 0x19ac2dd876300b6 0x21ec37885871d06 0x1aac35388f50c5a) (w 0x20ac14280e704fa 0x1ac43a241d5899a 0x3400882a3057a 0x17c20f0c0450fae)) (q (w 0x167c17a8483169e 0x1f5c0bc81e1145e 0x20840ea87ad008a 0x164c0ac838509a2) (w 0x203c40183d9013e 0x245c41581b30f86 0x12c425a808d0076 0x16cc27041598296))) (q (q (w 0x1a9c332887b1582 0x39c0ea827d0d56 0x133441087990f5a 0x16243a3825904ce) (w 0x20ac48b81590b16 0x203c04687c30076 0x52c25a84b11006 0x50c5f1408d87b2)) (q (w 0xf9413684b5011a 0x16ea0a5c285011a 0x29743788c690aea 0x52c560866311c2) (w 0x964046882b122e 0x52e25a88030962 0x1d1445483a906d9 0x16a20acca5d0c16)))) (q (q (q (w 0x8c403b805b149e 0x5e41938c831386 0x39c258880f011a 0x238433886630c16) (w 0x75625a88031582 0x5fc39481771c9d 0x7543eb8159168a 0x203c56086630c16)) (q (w 0x12d440180e70962 0x5e40f3880e82b3 0x149c2fb41d581c2 0x786065809f0902) (w 0x24cc118832f0fad 0x5643a2860d0546 0x2d14155808b1b5a 0x176c3d684b10296))) (q (q (w 0x9640048011001a 0x27c02d82ef03ca 0x52e04f82ef03c2 0x306425a8c15183d) (w 0x32c004800d0022 0x345fe814a801b 0x3604f82ed013e 0x34046830f17c5)) (q (w 0x23604685a9001b 0x281204fc1bf03c5 0x104a065cc371082 0x943b9414b81d6) (w 0x16012800482b3 0x180a0f0c0250c01 0x9434141f1804a 0xa06012890e84db)))))))) (q (q (q (q (q (q (w 0x35ca149c02517e1 0x946f34297804a 0xaae012861c853f 0x25c2168c025159d) (w 0x94217432f804a 0x14e012805286df 0xbfa0c5c0250315 0x9438a42ff804a)) (q (w 0x12601280488753 0x74a031c02500c5 0x9402f41d3804a 0xf06012845280bf) (w 0xdda131c02504c5 0x4b43f84025804a 0xf3604686ee86ef 0xf342ec806713fd))) (q (q (w 0xf3e2ec86f4879b 0x66458d831d0f5d 0x10f440783b70e52 0x1a3c22887ef106a) (w 0x12d41e984190056 0x17bc2ca8a5a8057 0x20b4241830b0bf2 0x1fbc25b8c7b0976)) (q (w 0x1a3c20d83d3096a 0x1d94407431d879a 0x2e9441f86b5063a 0x10641b3802b0e8a) (w 0x1eb425a87ef1422 0xae1e683d3008a 0xc7621f89e506a1 0xd9e1e6868f0fde)))) (q (q (q (w 0x17e42f784391055 0x12ec41684830616 0x1ad41b3880f18f6 0x1d14313883f10ae) (w 0xac06a80ef02ba 0x1d8c34780e10836 0xf3402287ad0fde 0x2952015c12d022e)) (q (w 0x164c35e858b0cca 0x54c15a80f30976 0xe843a2880f1056 0x3bc2418b09139e) (w 0x11ec50f841b01aa 0xf4c34784810dea 0x1eb41e680090056 0x2625a87ef008a))) (q (q (w 0x62c454804f02b9 0x1af433d862d0c32 0x1eb43a284bb12fa 0x3d407784830742) (w 0x1bd423d8a1f01aa 0x12d43f7877b1032 0x1a3c20d808d07a6 0x4ec25d402b82f2)) (q (w 0x20fc30a86b50206 0x36469b8ba50c4e 0xa82070c179055a 0x2662079c26501ea) (w 0xf94252882d071a 0x1d144c08823087a 0x45c096876301c2 0x243eb87ef0056))))) (q (q (q (q (w 0x1eb4347841b101e 0x12d41e989d301e6 0x91c2ac87868057 0xd4c1ac813f00b6) (w 0x3dc1db843d0e52 0x19c1c487f103aa 0x1bbc2408a1f01aa 0x203c01585d9079e)) (q (w 0x243eb84b50fde 0x211a015c08d07a6 0x18402d87f118b6 0xd64377813f00ce) (w 0xe244e783530d1e 0x12d43f7848108f6 0x79c3b1816b011a 0x243eb83d30056))) (q (q (w 0x176418e868e8013 0x35401587ef0012 0x2418e883a8013 0x2625a87ef0056) (w 0x20ea015c0451929 0x1140bd4061896a 0x3862ac8e5680cf 0x266a079c4d703a5)) (q (w 0x15641384103896a 0x54e2138b708277 0xcfa0bdc55b0445 0xed417b418b896a) (w 0x205469884b1102a 0x18b41f641d38962 0x75607384070d56 0x5e469083d70fb9)))) (q (q (q (w 0xf4c23d41e7902a 0x9c615a80248447 0x2c6a150c2c506f9 0x342c3a542c5807a) (w 0x4960b284b3024a 0x34840bc84610fb9 0x49440a81770e5e 0x8040968810824b)) (q (w 0x1140de820186ee 0x20b40e98aa085ef 0x1143ee82650dba 0x81c344431d8f92) (w 0x15640fc82eb17ce 0x9943fd831d00b6 0x188c14e431d8f92 0xc7219fc2650d52))) (q (q (w 0x15e217bc2f705a6 0x39ec39b431d855e 0xd6c4a9815e86a7 0x349425d43678756) (w 0x19e447a86b9080a 0x6c1e043a18ce2 0x297408280a7080e 0x2b0433186170c16)) (q (w 0x5c155401b81b2 0x5e0278105014e 0x1ed203dc24f00f5 0x5e43ee40a782f2) (w 0xd0c109872a8557 0x3da109c1f30026 0x3de49183410886 0x1acc1c282e91365)))))) (q (q (q (q (w 0xba62fa8013068a 0xba400985f51521 0x3ec1f487e485d3 0x8242e687fb0fe6) (w 0x86446a83450d66 0x1acc2fa82e91882 0x1bcc10980130686 0x3ee35980130686)) (q (w 0x8261ad84271275 0x26207bc4b501ed 0x128446e421387d2 0x1e6416142e991be) (w 0x36452c43418e8a 0x2abc39b43c1856a 0x38421e6c7c7109a 0x3ac12a43cf81aa))) (q (q (w 0x64e096819284ab 0x1bfc1fac46110e5 0x103e16986ea87f3 0x1d021fcc4b707f1) (w 0x5bc38f441388ba 0x1ebc4d2837c882f 0x103c63a83170942 0x1ef218bc04505a6)) (q (w 0xfe40b2831704d2 0x2c00880f684d3 0x9440228269039a 0x155c2688a6e81ef) (w 0x59c3ac89e484d3 0x3dc1fc84130216 0x12d421f8cea862f 0xc5c25a8a24881f)))) (q (w 0x3de07b810b081e 0x105c0b284a71389 0x21cc2a683f90826 0x3dc43984c701ee) (w 0x7bc165096a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1787947744971800582),(3,1116995523670392952),(4,1080982120619196528),(6,131953945895024),(11,3189387694263515032369334541522557368159879183),(13,14623272666887563845214524553954557977),(14,14362787926),(15,74960485185570016083058752),(16,1121499123834839191),(17,626472924513706977458853953650),(18,3122240456195116056904715727660354541403062278),(19,105562713768000),(20,131955825238128),(21,1008928924358934575),(22,102816082509966),(23,289711822990003856170797113378),(24,16913195123),(25,1425423),(26,1761295),(28,886437612163876186140134916160),(29,2039994),(32,12618608874393092939858),(33,9150449851753615007760),(34,1581239),(35,123160269013145),(36,123323420671525002857349152),(37,75264118786715991558070319),(38,139100771770482),(40,96721223748140275230769184),(41,15238852603523117629472),(43,1139547061341765747),(44,1040450824625995890),(45,1425454),(46,15100780689),(47,130869909614858166656565265),(48,118761685434482),(49,47688082829932397421023843468236267546),(50,118209714733110),(51,1040454674191671360),(52,837769593899892759),(53,3800421133036833472534),(54,138553901662310),(57,69520134538887693346193522),(58,837755299107913761),(60,103371348841231314441519126),(61,797233351043711040),(62,5111761500856887597461936594403345),(64,6862796847897752903769),(70,16107331696),(72,9150657039879751802994),(73,9298194926832661831741),(74,138550948528144),(75,65288783350142316842197135),(76,16913031354),(78,119309226369078),(79,93696215596118192817561625),(80,8228121658018789482630),(83,864793389546553377),(84,6957173539756478022558477596229657),(85,1843375),(87,1020135438932980290398430953497),(88,6899847931241844563993),(90,16912957541),(92,1017916332405285031),(93,1116976278525190177),(94,138550948626460),(95,1103506163989913714),(98,72544035183608147294240793),(99,123708078497937),(100,124259243548786),(101,36573216069578322816008206),(104,106115489947808),(105,9335137999664616849522),(107,123157785501809),(111,1085498367919120529),(112,11745239182),(113,96722773198062031714320416),(121,4132543599405718667321),(123,118210453241889),(124,950343094393421938),(125,94018043199622),(126,299615645498780756036223762457),(128,4543789635498434097596882393235481),(129,118211057508499),(131,16980516919),(132,16912957555),(133,123155772538913),(134,123709487783969),(135,6309002671831451385870),(136,12214255649),(137,56826413324833400894414988),(138,53199193144131744341041287),(141,4464630033127347511321),(145,72846562295392468492222624),(146,138552894521377),(148,1035946122198278258),(149,34457485285851971472023567),(153,102816284008587),(154,8855446079355061280857),(155,56219515116004346255835161),(157,126456052449455),(158,118208037216370),(159,333304858486767638),(160,3837386685925720252463),(161,139102583791803),(162,12618469216075332902937),(163,26296534923593984359268377),(164,56523849616816649693036558),(165,8191327264458147045523),(168,74055451198996003905839258),(169,463924093771964441),(172,14942407690241203429452),(173,122608030023824),(189,9150666051479267565703),(190,4464575984431240839193),(191,1121502421832638609),(192,96214985875559),(193,1135012671697158205),(194,102266796138550),(195,136351925117048),(196,1013429226190348403),(197,126458267345050),(199,1116998823077740696),(201,106115422724241),(203,123707273224246),(208,990910679707304050),(210,1139540461721452699),(211,131956428963864),(214,247723820377620494),(216,9150422813657874776121),(217,138554572750960),(219,10588822941716588077070),(222,12886179873),(224,9335169500118231785624),(226,10846928735012546469894),(227,10847144912192706764806),(229,132506654793903),(230,1013428126678753425),(231,139104395993289),(232,74962440743135703331070106),(233,16913260668),(234,56523738823774312923062304),(235,1035946121862733938),(237,105565599457344),(238,123705259122711),(239,1139534415347245250),(240,1823976541990764550),(241,11437526309087280939033),(243,1135030266365968417),(244,163831125205002),(245,465521975853646970280332148750),(246,1072128011564514447572909424662),(248,1841990940500246534),(251,8265006121920630620221),(253,8265105218154795892800),(255,5030631862445970836595770831593519),(256,102816619405426),(257,102816619274354),(260,3800466176178926067726),(261,8523233532197535481882),(264,126458267099283),(265,15101092026),(267,623996741539576004203577925746),(268,13087752307),(269,11142342363015744405542),(270,1085455481663791240),(273,999920077984972914),(274,864793393506025505),(276,1080990360916385863),(277,1013428127416950929),(278,96723400707105666021908512),(279,2029367048982287794193),(282,1004408280489803840),(285,8782565635006407006921444038983686),(286,122608097042447),(287,123616834470152191827386402),(289,16980385979),(298,8265109703064537874528),(299,123709554950301),(301,9335115470120399896733),(303,34759827313132582266470429),(304,11289920815357093109778),(305,30226724577569488010174479),(306,102816619585650),(307,100617327632498),(308,1044962119358201970),(309,1139547061341700211),(310,37480390175749196260900892),(311,100067571810419),(312,25577627984503713000079161318581366893230698872838),(315,139103321661585),(317,7464223873909382567510261274902562),(318,12618117938603604238358),(319,8191345276106266869906),(320,1747451636638908488),(321,1013409981917487127),(323,15973564593),(324,9187564047073665368240),(325,13023964330318157512736),(329,1842004685469474822),(330,1040455773099319471),(331,1841990941238583302),(332,8265006116423945207841),(333,8855473085561743728755),(335,14942425704640249831496),(336,1017931725500735602),(341,1135012667535925281),(351,9335065930523223466099),(352,297135834677153679077911314456),(353,12618117929805699014681),(354,61964938354003734032400519),(355,1080964527627829306),(359,138546786869273),(360,34456525915544701768908806),(362,123155772473377),(368,1080987068824690863),(370,36573843362474465589395478),(372,139103120679098),(376,15100780577),(379,1135009922716500082),(380,1008911879848075288),(381,106115422879919),(382,1080969471202172961),(383,8782565635006665274859172003053597),(386,16624574905800796888285198),(396,11806758476516061282336),(398,7626953570371634206016490975977494),(399,8486511197880870289497),(400,131953878376506),(404,9335043381186522202257),(405,1116992773347090489),(406,126456320385126),(407,1072086299564922611997169942542),(408,139103322128538),(411,1004405533053411494),(412,1135029709965631513),(413,105563317993505),(414,107215269855265),(415,846779546632380530),(416,846823530906563873359207784503),(420,869298093987930257),(421,1139532212229529633),(422,1135043461042815090),(424,1013430876867412082),(425,86445058975836382423367727),(426,127247965455200005283831830),(430,623991300118711864744724520982),(431,157233317101590),(432,1035950522056777825),(433,196828017123363),(434,8781690634857973473415),(435,6775032978842226678361597319315470),(436,105565599539264),(437,126457260597382),(438,12618009843414642122777),(439,15052993577442018426905),(440,8191178623677325320289),(441,106115422871694),(442,9335052415875916447777),(443,842273747042017394),(444,1121496924475826326),(445,9298276029016866521177),(446,1017931725769457778),(447,2072733),(448,8301904116418535981072),(449,132506185359513),(450,124258908258418),(451,4612231018311381049395),(453,181424519471114),(458,8264825971336586928215),(459,1008912432088170592),(460,837753100084658209),(461,106114617417761),(462,4949479931739378680936744920473622),(463,14966530192),(464,794824606286236820655181135894),(465,136903627317395),(466,9335169526510336360563),(467,102816081469455),(468,130869909614858717284810784),(477,14362820694),(478,139104597319885),(479,123157785501792),(480,4464359791307155259417),(483,1540294300318351379),(484,1099002566376079474),(485,1974487),(486,5030498141343689653481935330533408),(487,6973549339143292846094),(488,14295916658),(489,14430134386),(491,1008928925030785057),(492,14161174642),(493,963886882650996851),(494,138555109621880),(497,9150449853955188408377),(498,9150666030035837517881),(499,139103321718941),(500,16980385987),(501,6288161063098433647891450694131762),(502,10552379879505288159264),(503,127005002784882),(505,127004734013511),(506,1008912429940408353),(507,75264524574548275565707448),(510,139100771541107),(512,968374535333167168),(517,594278922244948578102856204320),(518,138555110105305),(519,1013428127148810385),(520,871586261070430856250487660576),(521,118207701319704),(522,13208337187767973240879),(534,16980074635),(536,106390084357094681826557981),(537,124258371461295),(539,123708078555289),(541,8855274904080005603375),(542,977399330331181209),(550,7627032798534148470356282938957846),(551,113643491624268673533354039),(552,118207097659506),(555,4464359791306953932825),(557,8302034738952155693209),(558,123709487775768),(559,9335169526510336524440),(560,12953297041),(565,123708078825625),(575,1008889883777048600),(581,139103188000955),(583,107295856132375647535620130),(588,9335065933273478987933),(589,76170591646347709831716888),(593,1139534413803233425),(594,4612122915974116999197),(598,132506117972144),(606,11745239179),(615,23757471843),(616,15504007282),(617,15436898419),(618,136349106503695),(621,206716307021912),(626,97863179329587),(628,9150548933144977547322),(629,128107534303346),(630,36572404390318332344270870),(631,9150404801458388541468),(633,4827785482278861670450123736801302),(634,131951865110556),(640,139104194404539),(641,8191318250108308570227),(643,1121522766153703619),(647,896319142465953906),(648,8597196169775274279026),(649,999920077314154653),(650,9150666055327894225062),(655,1139547609016713330),(658,4464503917490347384846),(661,1004408829977042977),(667,126453501796454),(671,886437612163849164542370693178),(675,16174669990),(678,85772108693537),(679,129757875617906),(687,9335174029561080512725),(688,1116998270905163831),(692,16980369585),(703,134155586650226),(704,134705409843314),(709,134154512908402),(712,139104933027954),(714,139104664330354),(715,136905641074802),(716,118211057238130),(717,2398346976348357214230),(719,36574286124867380379582496),(722,1017928977057505394),(724,131953878524016),(725,15168135343),(726,9298276030116244635762),(731,1099002568859426930),(744,224308694499386),(753,8855446079355061403737),(755,6899906522572792053874),(756,118761685827698),(757,9298239982621621100591),(764,9335174016915689980018),(766,1747451634491129890),(767,282280554242613596177530372114),(770,1842027226665910306),(771,7627097208897392872371151748735037),(772,8191345278307035332723),(774,1771099123350495215630),(776,8486344548204064129138),(777,138550948528225),(780,3547417),(786,9335169523761758806131),(789,9150593972441799458873),(790,3547423),(791,1787984031137464354),(792,1805998429646946338),(793,7158178974346951868550),(794,219910647988282),(797,3186983),(799,3186987),(805,3481903),(806,299616552525263421529146122272),(807,3547439),(808,12987052816778924843040),(809,3186995),(810,1008911879848329249),(811,76472749363838310507823218),(812,6899902032168378056819),(814,123709823328401),(815,131956831207521),(816,68311208710241123220471862),(818,3547447),(820,138550948593688),(821,13872496542762075086873),(822,292766964282212369),(823,1139547057717338269),(825,139104865443955),(829,3547457),(830,1135043460707270770),(831,9298276030114566692978),(834,3285347),(837,3187019),(839,118761685311602),(840,3383631),(842,3481935),(845,3187027),(846,121509458231453),(847,134155586953330),(852,842274297670066290),(854,846779546565165170),(856,7158165463548002771082),(857,124804368777350),(864,1139547610761625714),(865,1035908187906162790),(866,138555109695602),(868,3383655),(869,3449191),(870,106115422748817),(873,626472924513693461712236642456),(875,1139547061005811827),(876,3800281511003024523289),(877,103375628089502813068115986),(878,6899883986427813683232),(880,9150593984536695742522),(881,3481969),(882,1098993770350174322),(884,103366643867762),(885,12483534963),(886,138548666589208),(889,15973761226),(890,118207835979890),(891,129755929460851),(892,1139547609419415666),(894,1116972981198831736),(896,62480652685583583982852178554145538070),(897,623991299897116723389880000594),(898,1139547610426032242),(899,9298280541413661147251),(902,1080959577744744497),(912,846779546498056307),(921,1080966175620202523),(931,134155922456690),(934,138550948839478),(935,106115490054289),(946,8486515702033475453042),(954,123709890707571),(955,1135029166250483827),(958,124257096065138),(962,1139547061341667443),(966,19647221500737045271937038),(967,549706433878633453079281008662),(969,9150593984536695955545),(970,15168037003),(972,1080990361923018823),(973,594280735670675088026890346510),(978,2398346971400554889233),(983,120960709116018),(989,15237537589268316872726),(1011,27112915043),(1016,842273747041992818),(1026,127558852329586),(1029,1000285777286411089550051131417),(1032,846779546565034098),(1037,102816619380850),(1041,1121514514984001650),(1044,1139513522277138547),(1047,1121520566325100658),(1048,139104932823154),(1050,1013428123927109746),(1051,1080969473349263407),(1052,102816619257970),(1054,1360149213027319825),(1055,3383583),(1057,508942495980576800),(1058,116010692010099),(1060,9150621011627119288416),(1061,9150621011629736509529),(1064,2941215),(1065,2398328957551801221134),(1066,130873119857255742324539417),(1067,3449209),(1068,14362001441),(1071,67103500019922945465122830),(1073,16980385952),(1074,3383599),(1075,616561242880162815798276448391),(1076,36574286124867380446691360),(1079,9298122867041077305433),(1080,2029367048981885141006),(1081,123155504037921),(1082,123709823836320),(1083,1013416029835419671),(1085,3481959),(1088,9298275991627162722397),(1090,34154552746581075112968206),(1093,103366643654795),(1094,1139528916983570547),(1095,11806425149669892284448),(1097,1892567),(1100,123158188392481),(1103,106115422830749),(1105,105563586428961),(1106,138551350526011),(1108,1288082823433101326),(1112,15101296800),(1118,1139543212849643722),(1119,2398346971950310670350),(1121,1139513522008596634),(1122,1071963376895615151),(1124,3449143),(1128,864771402066083904),(1129,1008886590141939808),(1130,837749804301860922),(1136,3383607),(1138,1445703312900284454),(1140,1544765462205054998),(1141,2066283060076048810006),(1143,3449175),(1144,2810143),(1145,1292581477405999126),(1146,3383639),(1151,2810191),(1156,139103053611202),(1157,9150593984536427307062),(1158,2892119),(1160,15973753047),(1162,292764215570276366),(1163,9150666047630171045977),(1165,1139532765609566362),(1169,122060220686486),(1170,1013431974969450649),(1171,12618090908758831423510),(1173,19647258394225192422604814),(1181,3247018808625516978190),(1185,136351925076083),(1186,1139516821147631786),(1189,2398328957551801188366),(1190,8191322725120096682118),(1192,1771099121151471960078),(1193,1035930179346415643),(1195,3800425643783286423577),(1196,176473763954702),(1197,15973564605),(1198,4464630027627306311705),(1199,16175087803),(1200,11806208971939372072977),(1202,122056126128203),(1206,16174915754),(1209,3210102802481504583694),(1213,19647258394225192691040270),(1216,999917328266371207),(1217,13208332681418425950255),(1223,1860019085119848470),(1224,710654055225011278907630157849),(1225,139104597450972),(1227,113647329078528383396937784),(1228,9335052415876587913410),(1232,19647258430258388293386262),(1237,8597218688323234226386),(1239,132507124957233),(1241,14899765402),(1248,1035911484024561697),(1249,157233317150742),(1251,123709958037715),(1255,1013431426757615810),(1258,8191349782456284315798),(1259,508942496047480849),(1260,131954281414720),(1261,9335137990867450216649),(1262,1013429227600052418),(1264,1121520016837673154),(1267,13872496542762007986201),(1269,842274297670353043),(1270,292766414593712160),(1272,684627416971264024),(1273,18438295717155610491568150),(1274,16980516913),(1279,106115422830746),(1282,1288077325875019790),(1284,139103120760986),(1286,12986944727638752886809),(1288,999917328870744214),(1289,819734300642893839),(1291,11806208973589243494429),(1294,1292586425544015904),(1295,122059885224090),(1296,1288077324331466777),(1300,2066283061724913516558),(1301,11806479192865420607517),(1306,1035933474257379361),(1310,63475173277808086433841299),(1312,1818670),(1313,139104194674893),(1315,139104395731089),(1316,106115422945456),(1318,138552827338838),(1319,102816149790862),(1324,2066283061724913549334),(1326,3514711),(1327,1013431975439179921),(1329,3247018815222586720270),(1330,8486502173637977514081),(1332,3247018808625516986390),(1333,3247018808627060539418),(1337,8486502191233452327059),(1338,999917878962176135),(1340,139101174235281),(1346,3800421137435416854545),(1347,1540287703248683063),(1349,1288077325875019802),(1354,1892574),(1357,15101214925),(1359,122060556353741),(1360,1974494),(1370,1121530461929537689),(1372,1117025214578606280),(1380,15101296856),(1382,116561857282242),(1388,333304857480085518),(1389,16175128798),(1392,4169256925423617785888),(1393,1013431976714248337),(1394,1013431976714281105),(1395,1013431975707648145),(1398,596759038729228549665967243296),(1399,1013431976714281113),(1402,106115422879904),(1407,8302034738949739716753),(1408,292764765258956817),(1411,1121515618656944322),(1416,710654055225011279457386168352),(1417,849303339624973870246088081440),(1424,106115489857681),(1426,995407130697097386),(1429,1540287703315832914),(1433,11806353092076122865689),(1435,1085473625686147217),(1440,7261830577983853547571568783458310),(1442,14966702233),(1445,1121515617918664857),(1450,1080987065670254726),(1462,12618861024295111622678),(1466,106115422896285),(1467,12953542810),(1469,5608458783280471924752),(1470,1135033562417520711),(1471,1139543211641413819),(1474,1139540462862344349),(1475,16980345019),(1476,139103389196475),(1477,16980517009),(1482,1974447),(1483,16175055023),(1484,16980344989),(1485,37783396393906147640672288),(1487,8781686107067412504746),(1489,16980541660),(1495,139104395952285),(1501,1139543211440177346),(1505,86744892178370621763682336),(1513,3247018808625516978193),(1515,123158188458017),(1517,123157517049910),(1518,131956429209654),(1519,131953609941046),(1521,138554572169328),(1522,1288077325338148889),(1524,138555109081203),(1526,4464548965583463874585),(1529,11806479223652350337056),(1531,8781672607813335302286),(1532,122105197422654854925770786),(1534,103366643802266),(1535,139104396001469),(1542,67707852753721205614714937),(1543,9335052415876453646490),(1551,8486502191235264069766),(1554,123154966913120),(1558,64684099083895969310842941),(1563,11806461178467179749408),(1564,122059347435603),(1571,34154552751084675411476494),(1575,8486511180284925698087),(1580,102264245985338),(1582,123158188138560),(1583,16980385825),(1584,131954281029696),(1585,8486511180286066548775),(1587,3800425643782279733262),(1590,131956429291584),(1594,138553499009120),(1596,34154552733070276633559054),(1597,12987070831177165439005),(1602,13577312604388730609711),(1605,100954161410866409458188302),(1606,824256600088977543),(1611,12550815898),(1612,999910180568653971),(1615,1035945574924869696),(1621,130853629116558),(1623,139104194674875),(1624,16980394159),(1626,131956831551590),(1640,1116998272919207993),(1641,16107962512),(1642,67103352950441142543122578),(1644,999917878961627271),(1646,16175087791),(1652,138554573062268),(1653,1013431976446140561),(1654,139100771664029),(1663,9150422813659485626426),(1664,9150548930945954291766),(1665,105563586494497),(1668,1117015867252736089),(1669,1013431976378761369),(1670,131956429242426),(1671,4827785482278861670450123669446678),(1674,131951596675096),(1678,1818799),(1683,15100805277),(1685,102265051635847),(1692,1071953480082636839),(1694,9187491980682326179997),(1696,1135033558256771143),(1700,126458870505574),(1701,9298276032309361516649),(1702,136355549806712),(1703,819740354534367366),(1705,123709823729818),(1706,11437526317883373985814),(1708,1013431976445845649),(1712,136354475212913),(1714,8302030247998388715677),(1716,106115422945455),(1717,132506721837201),(1718,13872496542763753201720),(1723,123158188490785),(1724,122059885076619),(1731,2066283055127843782678),(1734,626470506440229363530265460768),(1738,1139543211842592913),(1740,1139547061341700296),(1746,139104396001450),(1747,1139544861982597307),(1749,963872585039691799),(1750,117659959230487),(1753,9150620988537844391975),(1755,183623408468015),(1756,1504258906229653551),(1757,1396163716999208998),(1762,11806425149670160719904),(1764,1135012669683630113),(1766,216198623187435542),(1767,792357796324418850233786949664),(1769,8855256894083166642233),(1770,8486322008206566809616),(1780,1288059733152104473),(1781,123617277192009961460531234),(1782,139100771704989),(1790,8855473083357954695207),(1792,2066283060076048810009),(1793,157233317150746),(1794,4464359789658290520089),(1806,15101075613),(1807,1292580925569687590),(1808,106114617417881),(1812,31131869222130632009891854),(1814,136355548954721),(1816,16980517040),(1817,569517102317698549896393785358),(1819,3800277003555106455574),(1821,124259780747418),(1823,1013430876934217881),(1825,123709823795354),(1831,157232310435857),(1834,1532061),(1836,123157785583712),(1837,3209985700644520198170),(1840,123709487841433),(1841,1292558934397468686),(1842,1734183115005916004366),(1851,873801142450143366),(1853,1288077326546231321),(1855,122060287795286),(1856,16980386008),(1857,13208332681419566800943),(1859,1540297598853333017),(1860,124259780763823),(1861,2398346971401226027025),(1862,16980074650),(1865,299610809352780439751368302624),(1866,9150404794861318774800),(1868,9187564047073665368209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576197 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3da18bc5cb0ed1 0xd221fcc1651cc2 0xdf207bc0f70626 0x94407b43498dd6) (w 0x9460b28b2081ef 0x2f21cbc3f9072e 0x3dc1cb816d062a 0x3de128830704a2)) (q (w 0x594199831305a9 0x334c12980f707f2 0x18207bc3f901ee 0x8ac19d4251887a) (w 0x1a3c005844313ba 0x10f2115c0f7037a 0x8ac5eb8899058a 0x2c07b81650f5e))) (q (q (w 0x2f5a115c4510d1e 0x8ac6b2869d088e 0x2c07b81bd0d1e 0x35dc4c0869c8457) (w 0x2c07b84b517ae 0x94c4e784c884a7 0x94e0058165096a 0xb16129816510e9)) (q (w 0x35dc115812d0dd5 0x53a115c2c501ee 0x1c4051822b040e 0x94c0058165087a) (w 0x2f5c44c803d1aee 0x26a038c0f7058a 0xf4038806f19b2 0xb145eb8d771132)))) (q (q (q (w 0xf607b8165096a 0x1ef2038ca351019 0x73419d409b814e 0xdd409240a39a06) (w 0x35dc25a83d5024e 0xaac40a40a781ee 0x248c5088356824b 0x5ac3a9414f896a)) (q (w 0x8ae17e880e840f 0x28a05dc0bb0fb5 0x3dc5eb80a3867a 0x3ae07581d684a7) (w 0x6820ebc24f00b5 0xffc0de8e7f092e 0x94c22180f7096a 0x173c10381da8343))) (q (q (w 0x4f414c42078dd6 0x68404d85cd014e 0xf407b8207037a 0x44c4458298814f) (w 0xf40b2806f061a 0x22646bb8bd7014e 0x28c086803d81ee 0xd2201ec03d01ee)) (q (w 0x1a341c5406f8d66 0x1ad463d4005800a 0x1d0425a81348147 0x2e1c01d40a78aba) (w 0x169c74c839481ef 0x342439f85f50e7a 0x29c2f18741096a 0x29e3a084b510de))))) (q (q (q (q (w 0x1cf4484850d0269 0x21bc0538ba30b86 0x106c25a8d090e82 0x12d401d8d08814f) (w 0x8c10286ac821b 0x8e2db830f0bda 0x1bb2089c52b05f1 0x1d02053c0a70ba6)) (q (w 0x256c37441138226 0x17d40d0cc9708ea 0x434053820584ca 0x1c3c74c8134840f) (w 0x1d0439e85f5076e 0x171c2cb84b51a12 0x29c103841b0596 0xc7a09ac4b51a12))) (q (q (w 0x178c0f5895f09a2 0xc1c02d83b50116 0x1cf42fa8135118a 0x1cd46d681130e82) (w 0x12d4053810d040e 0x44e1fe8e8c814f 0x28464b812f1ced 0x44e089810c8143)) (q (w 0x44c09ac5cb03a5 0x2f5c1fa810a8227 0x8e2c88022840f 0x109c00e82050775) (w 0x81608980a7096a 0x166a011c0231061 0x45c09682a303ee 0x2843e88c970d52)))) (q (q (q (w 0x74c3f2804504ca 0x16c41f83ec83ef 0xab451580b10ce2 0x22c0f5831e84a7) (w 0x27fc183805b07de 0x7cc12987d1118a 0x7dc3d38e550eba 0x1f942fa802303a6)) (q (w 0x8143fe80a701b6 0x12d46848113021a 0x9642724023840e 0x29e0df8e830522) (w 0x16a011c4b10045 0x2ff4316810d9386 0x2fb425d82f50d7a 0x2022089c48308d2))) (q (q (w 0x12d41dd85cb0ce6 0xed402b882a83ef 0x45c00340578bea 0x1e5f28a2100b6) (w 0x172c0e980571025 0xe4c09c826c80af 0xf142ba810110d2 0x1efc1d8820b026e)) (q (w 0xaf42e785cb077e 0x26445898b6c840b 0xaf42e581d30226 0x167c3dd86b4840f) (w 0x8c103420b941a 0x215c477844c840f 0x1445f2805a84a7 0x189c33a82070fca)))))) (q (q (q (q (q (w 0x14601182bd04a6 0x8c0338057040a 0xd6c4794057896a 0x8163e38825000e) (w 0x9f410584831625 0xefc0ed832d0362 0x74a103c5cf0046 0x81410385cb0ce6)) (q (w 0x173c022802300ae 0x36aa02bc5cb03a6 0x173c0e980570ce6 0x15e25a81f70b96) (w 0x232447789270519 0x1c0a1862719a2 0x36b400e87c70f62 0x98c51442078b9e))) (q (q (w 0x46c15a801b0782 0x6143b787bf12ba 0x1f4208dc5cf077e 0x50c028801f803e) (w 0x172c0e982070236 0x8c02b801d1b5a 0xe641df4051896a 0x172c2e783390286)) (q (w 0x14625a805117ae 0x12ea02bc5f51b19 0x96400d4025804a 0x15140fa854e8037) (w 0x7d615e80568237 0x279c2c983c30dc9 0x215435586fb1d0e 0x38b2103c2bd04ca)))) (q (q (q (w 0x1fdc2fa820b81a6 0xed46ca882a84a7 0x8240a984d500b6 0x12d44038253104a) (w 0x74a131c05104a7 0x98e3e382630b9a 0x8f445f880b1665 0x7e4408805b05ea)) (q (w 0xa7c3968377025a 0x12ec1d883b71102 0x1c41f86710d6a 0x1143ed877f103a) (w 0x74c25a880701b6 0x144011826304a6 0x4042ea8bec847b 0x12943ad812d185a))) (q (q (w 0xed440181f503a6 0x1441dd82650046 0x12d402287cf057a 0x4e409541f5847a) (w 0x18b4510816105b2 0x40443486fb07c2 0xf0c3a385930b76 0x40606d82bd026e)) (q (w 0x19e01184b500ce 0x1ccc20384a11625 0x36c15e8799018a 0x15c03380c5876a) (w 0x14411e81f5057a 0xdfc11a40678046 0x19e028804500ce 0x2e6c5f685d70b3d))))) (q (q (q (q (w 0x74c1b4812b857a 0x8f4022802300ce 0x4b4016406783ea 0xac11a802700b6) (w 0x1140288067040e 0xd5a015c1f5047a 0x290c2ca88d306ca 0x134408d87470efa)) (q (w 0x1d72033c7e50bea 0x2c4c08e811b8942 0x12d43fe840714d2 0xd6c033880c8273) (w 0x31d409b83c30272 0x8c06d82070f7a 0xaf425a87fd00a2 0x11401587d11026))) (q (q (w 0x23a2015c04517ae 0xd64545836d05ba 0x13441aa8d0f0c4e 0x19e15a80dd0bea) (w 0x1bc4332898f0519 0x134427941398df6 0x12ec00c827083eb 0x199435a8105051e)) (q (w 0x1aac47a81210c32 0x7d200cc36d14d6 0x23a41b641058bea 0x41433e835904b2) (w 0x37615a80dd09a2 0x1d3408080570189 0x7402880230656 0x7d601587b1096a)))) (q (q (q (w 0x1c5c1da8a470f59 0x1d340fa879f076e 0x2e2c41541f58056 0xedc1da81d30e5a) (w 0x312103c7c70b9a 0x74c02b84b50202 0xcac10380230256 0xac25a801d00a2)) (q (w 0xed4523882a818b 0x17340e983b70e5a 0x512080c7db0f8e 0xad403381050152) (w 0x2a413e87c080cf 0x1e643bd8018828b 0x136c08383b5056a 0xad403381450272))) (q (q (w 0x186400b40198ba6 0x29ac49d84310d56 0xd6431386b706da 0x173415a810506aa) (w 0x186435a8024802f 0x1aac47a80850112 0x2df41b68a6b1276 0x2d42e6876f002e)) (q (w 0x40415a801903a6 0x36b400e8023018a 0x7d40158051096a 0x16c1878bfc802f) (w 0x26445108e7b022e 0x8c089812b03a6 0x1ec425a8dad003a 0x13444af8bde8033))))))) (q (q (q (q (q (q (w 0xed403d8a4e804b 0x255c38b807700b6 0x943d583b70412 0x7400b80510032) (w 0x6601184b50056 0x174c03387f70415 0x1dfc00d40258bea 0x74c06e834d094a)) (q (w 0x281200dc2d3004a 0xd045e183ed0066 0x4ac0e980a900ae 0x8c195801b040a) (w 0x12d46d6801d00a2 0x6400b82d30056 0x14401180248037 0xac25a8dad003a))) (q (q (w 0x6d41f940258032 0x2324477829106da 0xd3400382590c4e 0x144011802501ba) (w 0xac25a8dad003a 0xdb2003c019002e 0x174c0a180a9193e 0xb402d402585a6)) (q (w 0x8d43ea812d12ae 0x23240f14027804e 0xfb41138627036a 0xb62fa81f9049a) (w 0x1ad45ba84310ec1 0x54c719883f04b2 0xce00e808b17ca 0xdcc01680770f35)))) (q (q (q (w 0xad4013803300b6 0x12d400e802503a6 0x8c00d8007040a 0x12d46d6801d00a2) (w 0x6400b82d30056 0x20141e1839c800f 0x203a00bc1050e8e 0x13ec00b8849020e)) (q (w 0x4e433585bd0b26 0x204c15a87bd18ea 0x661f6810c802f 0x78c16184df1019) (w 0x232447783550b7a 0x5a00dc2b510ae 0x204c00d86270032 0x8c6d680070f4e))) (q (q (w 0x12d4015801d00a2 0x31d200bc173000f 0x42c43981c10326 0x1c00b816517ae) (w 0x5e47882c2800f 0x1c3a003c4b1000d 0xed41db87451716 0x1c2588741000e)) (q (w 0x23bc18e84048037 0x1bb2012c8571192 0x38c2013c0070036 0x18b43a289c303ae) (w 0xedc355870f076a 0x34c68a402b84fa 0x17d4015c02b0e86 0x1d2425a873f0e7a))))) (q (q (q (q (w 0xb600384b10e82 0x1b9406081d113d5 0xa7407c89f10b4a 0x99400386a9067e) (w 0x243413e40339072 0xd345cd87430976 0x19a413280330546 0x1d24011802d03a6)) (q (w 0x11fc3a084b50e7e 0xb601380070962 0x62015c73d0055 0x74c3348b9b143a) (w 0xb439a8cd10056 0x1d2401185f5004e 0x11fc3a084b50e7e 0x9e00387390962))) (q (q (w 0x19a2015c0070dd9 0x36b401582a30066 0x19a2016c007096a 0xb425287310402) (w 0x36b400d81d30056 0x8c2588741004e 0x9e0038739096a 0x1cc41db81930e1d)) (q (w 0x6441f86b50862 0x11439a87490cd2 0x126c085402b8e96 0x12c43a08dad0056) (w 0x9c02284b50e7e 0x1d6a003c0070036 0x1a00dc2a3094a 0x122c07b40278076)))) (q (q (q (w 0xb601380070057 0x4d2019c3a700b5 0x2f94019402d805a 0xce06d8a2102c2) (w 0x1c28f84731035 0x12d400e83bb04ca 0x1aa4096801a80a3 0x14417b80a1192e)) (q (w 0x1f8401184b10ffa 0x12d400e83bb04ca 0x6e01684b50f9e 0x682028c3d1105d) (w 0xb42fa802704ca 0x164418786d2804f 0x1d4202bc007096a 0xcc72a883f0146))) (q (q (w 0xc6402d40678046 0x8d433882ad0162 0x7cc0198e55107e 0x15c0e980670067) (w 0x9c258803b0596 0x15e01680070036 0xec02b80330f4d 0xb400d80270962)) (q (w 0x6d4147401b800e 0xac0e9403383da 0x92409d402b8b96 0x6c2588bd680af) (w 0x1c0a1803a8037 0x6c09a807b896a 0x7cc1f78e3a810b 0x214050c03b09a2)))))) (q (q (q (q (q (w 0xa8c52c4085800e 0xbac14382591492 0xc1c0f9811708ea 0xec2fa8b7700ce) (w 0x11400e8dad000e 0x6c03d81d3096a 0xec0ea805a80cf 0x1e9c406895706b6)) (q (w 0x1c011808500ce 0x12d400d8045003a 0x91409d40678962 0x6c1eb810a80f7) (w 0x1ea00dc4b100ce 0xac01d4067808a 0xb405080068057 0x1aac3168018805b))) (q (q (w 0x36b403dc4070076 0x1d0c1ad80270e6a 0x1c01182f9005a 0x9e00d84b50e7e) (w 0xb43a1835b00f5 0x11439a852b1b5a 0x1c0118741004e 0x12c425a801b0e7e)) (q (w 0x19c43158318800f 0x1e4a00dc3ed107e 0x12d42e5837b0ce6 0x19cc06b82c68047) (w 0x173c00380470396 0xc82013c5cb03a6 0x76c0128675045a 0x19cc2e781851286)))) (q (q (q (w 0x612016c5cb03a6 0x74c01680e70ce6 0x9433a402d8b96 0x1e9c3de831901ce) (w 0xb440987d10c56 0x8c0038047004e 0x8e01581f70b9e 0x173c0e98ded0135)) (q (w 0x8c012cd770b96 0x1a011c007008e 0x422013ccd30706 0x2e45cf402b9c62) (w 0x93c2fa81f9066e 0x8c269824f0056 0x9e0138007008e 0x1c02385ab0535))) (q (q (w 0xed4006402b89a6 0x7e421984750cb2 0x134c00380470642 0x3601180270056) (w 0x1f443de801b0f4d 0x12d4015801d001a 0x9c0118007008e 0x11c2d5803b0b9e)) (q (w 0x3601184d3000e 0x340038025008d 0x6ac0d48220801b 0x36258800c8037) (w 0x1c0cc84ad166d 0x34003839f049a 0x2f7412f8d0c8047 0xcd41518a79062e))))) (q (q (q (q (w 0x1c1cf824b0332 0x12d40068045003a 0x9e7108006804b 0x9c01282e105f5) (w 0xb52011c00d0046 0x3962012c0071c42 0x29e40f3831702da 0x941258af51c42)) (q (w 0x34003802302ca 0x360038b450962 0x8e2fa86650065 0x1b12012c2470275) (w 0x17d46b488c50592 0x12d40a1800d000e 0xe140618096804f 0x32c405f840d0026))) (q (q (w 0xd0c23880e1059a 0x33741e4879502f6 0x17d426886f3052a 0xe7c023800d096a) (w 0x16ba015c03b000e 0x14b423a846702a2 0xa541e48e891962 0x17d426886f303de)) (q (w 0x1c023800d096a 0xd9a015c03b0056 0x38c338883f0d22 0x17c4358820d0546) (w 0x1acc1c4846704ce 0xd1c2978077011e 0x32c42a280e1097a 0xe7c0de823503de)))) (q (q (q (w 0x1c023800d0bea 0xdfc01584b50776 0xc8c08b8958805b 0x16bc1fd82a3019a) (w 0x99c074858b0d62 0x1dc047801307b2 0x8d40c180e1097a 0x1c023839f037a)) (q (w 0xce006802d0d8a 0x1ee016861318e9 0x99c07481271479 0x12f408a801307b2) (w 0xcc03d818d048e 0xb43628007008e 0x39c034402d801a 0xc8c12080428067))) (q (q (w 0x15a409d4043864a 0xac0168007008e 0x1aac13e806c80d3 0x11c0c382af0046) (w 0x74c25a83bb000e 0x34019874d06d2 0xb401584b50776 0x26a011c06903a6)) (q (w 0x1a40e980230b9a 0x11a011c06918ea 0x8a015c00700ae 0x342f340238076) (w 0x15e097881a805b 0x9940998c8d005a 0xb60038047001a 0x11c00684d10b55)))))))) (q (q (q (q (q (q (q (w 0x1a034c023000e 0x8c016806906c2 0x203c0128c2480f7 0x11c034807b0056) (w 0x8e011802d000e 0xcd2012ce1f1409 0xe7c12581990122 0x1c023800d0bea)) (q (w 0x38840ad400d8046 0x1c023800d02fe 0x9c011400d8046 0x1e0068007008e) (w 0x3626781f10d8d 0x3474003c4b1000d 0x9e0038ada8047 0x33fa015c0071529))) (q (q (w 0x6541f3402d924a 0x135c26c8564808f 0x1ee161873880d3 0x1814042c36f0091) (w 0x16a047c3ad056e 0x1c2fb40918046 0x26e1d284c0812f 0x125452180590981)) (q (w 0x28600384d10aae 0x28e3e386510f79 0x1dea054c6f50775 0x1b12058c1a90436) (w 0x1d1205ac00705d2 0x16c11c870d04ee 0x33fc0d88b108173 0x2e5c02d40bf86a6)))) (q (q (q (w 0xc84015826a8183 0x30e08483bf0b9e 0x3662062c00715c9 0x60402d40cd839e) (w 0x13f42e781b10c9a 0x17bc2c9832d0b52 0x316206bc1090eea 0xbd406b80dd8946)) (q (w 0x16a42e782190212 0x19d442b899681af 0x38600384fd0646 0x35c07080dd0361) (w 0x42410c80cd0b52 0x250c2e7832d0eea 0x30e0ed80c30056 0xbd42f886070bdd))) (q (q (w 0x376116806481af 0x1c198891b0eb9 0x3a624a811a81c3 0x8e46dc83a90d31) (w 0x1dbc3df8d1d00b6 0x210c52040f7800e 0x1c07a8a6481f3 0x1ef44ed83208203)) (q (w 0x26cc1e98331181e 0x41600387c9022e 0x1dbc3a982970ba1 0x41e0038a65002a) (w 0xe2459588ff1b6d 0x128448d847d0786 0xd6c08b8425020e 0x16c3e081050776))))) (q (q (q (q (w 0x41e00387c9172a 0x1c646db805f0d31 0x11f405f819b0712 0x41c3de849510c6) (w 0x1efc08b8b9500b6 0xeec1ad87c90ede 0x1f0406187c7020a 0x3da05fc0070056)) (q (w 0x1ef424a847d0712 0x45c05f87c3076a 0x4141dd87c10f92 0x2fe003802b0186) (w 0x39c21283a10459 0x2eec56440f7800e 0x3dc3de84951412 0x1e741dd87c71366))) (q (q (w 0x246c3a940f7800e 0xb9437d83c305fe 0x1c0738425089e 0x297c5428718820f) (w 0x282409b86570e6e 0x41c3de83310786 0xf8c07b87c309fa 0x4141dd80bf0f3a)) (q (w 0xac3e387c90f82 0x1c08b89b30186 0x3de2508bae817f 0x40437a41058ece) (w 0x25ec0ab83a0820f 0x27d40038117064a 0x299404081070776 0x16c16f82d9022e)))) (q (q (q (w 0x2ffa085c007172a 0x14f44c985f10b02 0x41408580e101d2 0x872082c11d022e) (w 0x2fb401f874b031a 0x2d0201fc4830d3a 0x13fc34a887b1b72 0xe2459587030d4e)) (q (w 0xfc23d847d0786 0x254363863d099e 0xedc14981e116fa 0x41c00a80810776) (w 0x48408b89b314ca 0x209c14282d9023e 0x1c08e87690f02 0x16c745872e807f))) (q (q (w 0x205424b8b97018a 0x4144198769007e 0x1c16f82d9023a 0x16c0558d60807f) (w 0x712062c82b1086 0xc8c6dc84e70576 0x133c33d869510f6 0x1b1c31e86ab0d4e)) (q (w 0x1e6414981e11656 0x4841da877b1042 0x11f41e18389023e 0xeec27a84a11236) (w 0x29940838081002a 0x1c142811d022e 0x1c07c8820820b 0x203c06d80b88217)))))) (q (q (q (q (q (w 0x16c42189ed00d6 0xeec1c4810b0046 0x38407483d308fa 0x47408b80c5020a) (w 0x20b2062c00705b2 0xfc06280e181f2 0x1c05f80c30056 0x35407380a8807f)) (q (w 0x1d44062c9a10153 0xabc06240f989de 0x3582062c8330e9a 0x275c396810584ee) (w 0x1ec40a380e70e92 0x30dc5ef410b9056 0x109402086ab0cf6 0x13b40cb87a6821b))) (q (q (w 0xeec085810d0066 0x246c07b82230786 0xfc07c80c50942 0x2fc08e82dd05b2) (w 0x1c061802b022e 0x2fe4ed8ab8807f 0x3162ac81c91955 0x20343a184a30e4d)) (q (w 0x42e0038aa081f3 0x43600383711955 0x2fa089c9f30b35 0xd4205fc0070a7a) (w 0x96c0a74115892a 0xbd413f838d0a3a 0x4a461b89091332 0xdf437a80611422)))) (q (q (q (w 0x1c17483d300ca 0x2fe1e980be8237 0x1ef424a81cd04fd 0x1c1dc8719076a) (w 0xf4c10880bf0f86 0x8c4087411f816a 0x14f42a88e310a5e 0x16c0458ad90712)) (q (w 0x47c1dd835b172a 0x1a1431a410f8f82 0x189c365853f099e 0x22c048412182be) (w 0xd6c0878121024f 0x1f1c3e0811f0776 0x1e3416b8324821f 0x20fc33889f5023f))) (q (q (w 0x22c5ca805b02be 0xfc0878b9500b6 0x16a090c02b0186 0x4a601480231086) (w 0x1c41588851481 0x100c05c89168257 0xe2423c83c31d0e 0x47c20887991916)) (q (w 0x4ac011805b1086 0x189c47781290776 0x1ad433886290d2a 0x49c003815f107e) (w 0xfc0158121021e 0xe2456c410f8186 0x106434e83590f5e 0x41c0808d2b1422))))) (q (q (q (q (w 0x41e00383d314ca 0x16c28889af13d9 0x41c40a8b9706a2 0x47e00385510f92) (w 0x2043288c391655 0x1cba040c00714ca 0x1d2c4f680c7046e 0x20545cb80af00b6)) (q (w 0xd6c56c83890102 0x23bc35a811f0776 0x1f240af8627107e 0x2be0038551104e) (w 0x1c057808b0181 0x43c3e4883301c2 0xfc061802b016a 0x18c3b340af800e))) (q (q (w 0x120c24a84a10c56 0xeec073885f0226 0x30c01f815f017e 0xac412877f103a) (w 0x1c05787b10f8e 0x135406f805a80c7 0x14f42a880630116 0x9f406687a680c7)) (q (w 0x23bc11680330f56 0x19c406e83bb0c4e 0x30601580c3107e 0xcc06ec0bf0775) (w 0x574061802b01bf 0x2bc01f80630182 0x3540898d0c80c7 0x353415780c18236)))) (q (q (q (w 0x1940af883f0ce2 0x43e08a8d4c81c3 0xba408a86710181 0x3060038065055e) (w 0x307c4cc803717ed 0x57406a8a110832 0x156408780c1107e 0x38403b808b00b6)) (q (w 0xba41e9837d022a 0x41474a4037800e 0x1ec408983b90ac2 0x18c05787c71056) (w 0x9f432f40c1807e 0x1e9c315811281c3 0x2b8c02141058f7a 0x1eac3d6873501ae))) (q (q (w 0x9d411f4043800e 0xc9c3df87c30ba2 0xabc61b81131cb6 0x41424a89910086) (w 0x19c41b180c101c2 0x215c47786cb0dc6 0x5743138629107e 0xac01b83bb0066)) (q (w 0x18c06180af007e 0x1af433d8a16806f 0x120c24f84bb017a 0x10f440a838d0f5e) (w 0x1d2c030841b0886 0x35407380d90776 0x1fec3d982af0226 0x2bc01b87c91066))))))) (q (q (q (q (q (q (w 0x16a01bc0c3007e 0x10641b5808b018a 0x1c03b83d31422 0x3d41c788d4807f) (w 0x10e37a85990422 0xeac02d80770219 0x1a9c1c486951b72 0x18e003827d0f1e)) (q (w 0x2be00383710a8d 0x1ad41d583890101 0x18a441f88ef0d2a 0x2fe419240818c4e) (w 0x28c1d885dd053e 0x1efc33886b517e6 0x174c63a87c70ede 0xeac4b28b2a8147))) (q (q (w 0x16c051869111ea 0x15440318157015e 0x31d437083b50f86 0xeec5be87c10f8e) (w 0x1c2e981170086 0xebc0ac87e680c7 0x23bc36584070a7e 0x1e2051c7bf0c4e)) (q (w 0x1ac313838911de 0x1f04011805b1386 0x45c02183bb16fa 0x1203cc0070ba6) (w 0x161d5839100aa 0x1a6402f80c70129 0x394055805b000a 0x1e405681571b56)))) (q (q (q (w 0x10c1dd8b7d00c6 0x1efc05a85d3022e 0xfc08340438ede 0xfe3e380b50202) (w 0x3c40c181b10b35 0x2a6c4ea849701aa 0xf4c01f8c7506a2 0xdc02180b50ba6)) (q (w 0xfe003802b0186 0x43202ac08102bd 0x1dc045805b0ab2 0x1f043e38c7500aa) (w 0x1b6a02ac3bb16fa 0x1a2c34d838b0006 0x23bc56c83910502 0x6ca031c15d0c4e))) (q (q (w 0x22c02d8b970146 0x29a4214841f00c6 0x174c5be87bf02ba 0x1e9438c4079800e) (w 0x10dc492819b0306 0x174c055805b000e 0xeec02a80791b56 0xac3e38043007e)) (q (w 0x30c05a80370ba6 0x10e0728004807f 0xfe01b85cd007d 0x15607780eb00dd) (w 0x19a41e685d717d9 0x174c3de84af00aa 0x156241879d0f8e 0x393c29f8d6b0e31))))) (q (q (q (q (w 0x4fc41f86c900b6 0x17a461b83590ce2 0x15424b89cf0306 0x3541c4838f0316) (w 0x16641118a1f099a 0xf4c1be86f509d6 0x30c01b85d30056 0xfc3ce87c70f72)) (q (w 0x3a4a02ac007022e 0x1b845cd88690bae 0x1be1dd87c70f7a 0xf0c09b8aef0cd1) (w 0x1e600384971c86 0x70c36d82970d41 0x1aac4708dbb16fa 0x30dc08c82ff0ce2))) (q (q (w 0x1bc03c81830ea6 0x45c02a83bb01ce 0x1dbc06180370ba6 0x1e7401587c10f8e) (w 0x4a02ac03f07c6 0x16ec052841b0d1e 0x6ec42b813d0bfe 0x189c0c183010bae)) (q (w 0x5742cd8d8714b2 0x1efc3dc80370ba6 0x1e743e087c70ede 0xfc061805507c6) (w 0x127c3a940798056 0x1ef41c684a50f5e 0x1cdc20d8443087a 0x1e406a80d900c2)))) (q (q (q (w 0x1e743dc80370186 0x1c0203cc03f07c6 0x6ec42b88ef005a 0x166c6c386270306) (w 0x1bc0738a8b1cb6 0xf8c02a80790776 0x1ee43e387c10f3a 0xac01f80370ba6)) (q (w 0xb601b85cd000e 0x1d5201bc42515d9 0xfe3da811d01ee 0x57c1dd8c9f0101) (w 0x2e5402d808b017e 0xfc01587d50fb6 0xb43da85cd0fba 0x9f406e40558186))) (q (q (w 0x37c0ae862711de 0x17343ee803f00aa 0xac3ea87db0f6a 0x318401687d10186) (w 0x229201fc02d0fa2 0xb401587b5019a 0x10ac5e94055807e 0x6440ca87390e36)) (q (w 0x1be08e88b10eaa 0x1ce406d842b14d1 0x1bc1dc871b04ee 0x125408a83bb193e) (w 0x1d92037c7b50f9a 0x1e600383d31422 0x1ed4061806f1149 0x1f5c01f802b0fb6)))))) (q (q (q (q (q (w 0x2e62016c02d00aa 0x31d40de816b01d2 0x25201fc02d02f2 0x19a202ac16510c6) (w 0x6f402a8c5f15fe 0x5d40b8803f0426 0x49201fc007005a 0x8943da85cd06fe)) (q (w 0x89202ac02d007e 0x154016803f05e2 0x193c00d832e805b 0x17e44d585c2807f) (w 0x15600383d30b22 0x2a7a037c00719d5 0x165c55a4081800e 0x135403f8b7a8147))) (q (q (w 0x2ae0b48316814b 0x59c38c805d0ea5 0x1ee4235873702de 0xb7416f830480bb) (w 0xf442c80e702aa 0x58c16d8e62815f 0x12845c240b590e2 0x360d7800c8183)) (q (w 0x197a061c1170151 0x30c16e808b1c52 0x38a2062c5cf05be 0x30c062880d0116) (w 0x30e2e782dd05be 0x147421e80c10e95 0xf4c34e87af0102 0x2046958c1e8103)))) (q (q (q (w 0xdf41e980611422 0x36401580450152 0x39c1dd80d51246 0x2062e685cf000e) (w 0x2d2054c3b51bf9 0x16c05480c18116 0x20c12e800c8153 0x2d414884e3010e)) (q (w 0x20344078c4f1092 0x232436580a90b9e 0x30c040815d0c4e 0xac011805b008a) (w 0x360228bdd0076 0xca2033c02b00cd 0x37544a9806d0942 0x19c02d80af1c52))) (q (q (w 0x39c0b2802b02ee 0x114088803d10b2 0xb740068155022e 0x38a402d408185be) (w 0xb7c040880d0046 0x39c015815505ba 0x34088803d10b2 0xdfc3b04081808a)) (q (w 0x302036c02b00da 0x39c0b6806d037e 0x114088803d10b2 0x34033805b0102) (w 0x1b462780c080db 0x39c040806700b6 0x3401e88590222 0x1bd2006c02b008a))))) (q (q (q (q (w 0x42c0064067822e 0xa3c13982d0801b 0x13c0df80870522 0x18b4332815d02c2) (w 0x1b60068d0c809f 0xec26987850211 0x7944b682508103 0x57c314864b0442)) (q (w 0x2e5c02d81bf0116 0xeec39b808100ce 0x1ee406a80e701b2 0x1143ce802b0f82) (w 0x19e003800d00da 0x1b2041cd390475 0xc1304087972a 0x18fc329829103d2))) (q (q (w 0xacc31385fd1192 0x23ac4e18e650552 0x21c02d81bf0116 0x1dbc3df80670102) (w 0x1143ce802b0f82 0x1b4006803b0f8e 0x2cc13985fe80cf 0xd7c6aa8291051e)) (q (w 0x9f4355862d0cca 0x39c375805b037e 0xf442c80750736 0x1f043b787bf00ce) (w 0x1ef4022879d0056 0x36006803b0f8e 0x77443b8d0b0775 0x1143ce800d01ce)))) (q (q (q (w 0x31c39b4067800e 0x6fc6e68e050876 0x1f1c033802300b6 0x1ee43e0879d0076) (w 0x8e006802b008a 0x84c01980790775 0x34015804501aa 0x16c03e80948067)) (q (w 0x1d9408a8d1d081e 0x173c01985cd0056 0x1c00682130046 0x1b670e800c80cf) (w 0x217c458807f0701 0x4744a980bd01d2 0x1b400684b70056 0x67422d406d800e))) (q (q (w 0x1d6003800d0426 0xd6c42f80a514d1 0x1254431819f196a 0xb0c334407d800e) (w 0x1d403e83dd16fa 0x1b40ae862711de 0xec01580670776 0x3401185cf0066)) (q (w 0x106c037871680cf 0xd6c53480758772 0x1943a883bb023a 0x19c3d587ad032e) (w 0xcc006802b008a 0x26a011c0230b9e 0x3408487750432 0x19e003803b0046))))))))) (q (q (q (q (q (q (q (q (w 0x1dc044824d0105 0x101c49d805b0d56 0x1cdc274835b12ae 0xeec01d802b0f82) (w 0x125422f84c080b7 0x5c0ae4077800e 0x1d341dd805b00da 0x1dc1ee8b7d0cd2)) (q (w 0xcc23583cb0776 0x1544006802b008a 0x5e033803b0046 0xd1c1a188bd0131) (w 0x5e0118551002e 0x218c2e682cf0cd1 0x594006846b00ba 0x360068213002e))) (q (q (w 0x5e00383d50295 0x8e3558665013d 0x11f2019c0070831 0x1c240405b800e) (w 0x19e003847880bb 0x287a036c0071299 0x1c53a407d800e 0x2060038ae680ff)) (q (w 0x2662041c0070c11 0x1c66a4087800e 0x2560038d788113 0x326204cc007138d) (w 0x1c69e409b800e 0x2960038776813f 0x246a054c00714c9 0x1c4c040af800e)))) (q (q (q (w 0x2d60038a728167 0x219a05ec0071249 0x1c28140c1800e 0x31600382168187) (w 0xdd2066c0070245 0x1c6ac40d7800e 0x37e003851281bb 0x332003c0070931)) (q (w 0x85430840cd8462 0x2d610a80b481c3 0x9a2039c21500e5 0x85405c40e5842a) (w 0x3a601e88588173 0xca07ac10b19a5 0xa3c4c1835901aa 0x3de0df88e10d92))) (q (q (w 0x1e0b280070379 0x33203dcc9f00f5 0x20468140cd8fd6 0x1c22a89e10676) (w 0x1c22a833c8103 0x65404f40078102 0x2d2c05183f68103 0x40620e80f28147)) (q (w 0x3722082c53504f5 0x41e0b287fb013e 0x5341f880cf07b5 0xb2057c4a1015e) (w 0x212006c03b001a 0x2a4469402d875a 0x216169800c8077 0x32054c5010019))))) (q (q (q (q (w 0x227c00640cf8cde 0x4360f9800c8213 0x32087c1fd0019 0x4bc00641138262) (w 0x46e096800c8233 0x3208ec3090019 0xbb4006411f85de 0x48e188800c8243)) (q (w 0x7a2093c2f30019 0x9940064129810a 0x4b6185800c8257 0x32097c3070019) (w 0xc3c006413185c6 0x4d6173800c8267 0x18d209bc5a50019 0x2142e84139810a))) (q (q (w 0x386070800c8277 0x3209ecb890019 0x2e1c006413f96ee 0x51e330800c828b) (w 0x320a5c6730019 0x19fc006414d99da 0x25604a800c829f 0x320a8cb7f0019)) (q (w 0x369c006409b8136 0x55e374800c82ab 0x320acc9450019 0x1b34006415b964a) (w 0x58664b800c82bb 0x320b1c7f10019 0x204400641678e42 0x5be657800c82d3)))) (q (q (q (w 0x32010c0210019 0x196400641739036 0x5ee04285fe82eb 0x320bfc95f0019) (w 0x1b7400641498292 0x60e287800c8303 0x320c2c8290019 0x1cc00641878486)) (q (w 0x62e101800c80e7 0x320c6c8390019 0x13400641438286 0x646354800c809b) (w 0x320c9c1eb0019 0x37c006419b911a 0x676319800c81bf 0x320cfc1fb0019))) (q (q (w 0x40c00641a186ee 0x15e02b800c8207 0x320d7c2f70019 0xcfc00640098012) (w 0x6ce461800c8363 0x3200cc0190019 0x214027400d885a 0xa840628012809f)) (q (w 0x2a1c412408587a6 0x74020890b084a 0xee01d86fc8083 0x31624883d11c85) (w 0x1d443d983030649 0x15fa0ddc79f032e 0xcea0e0c1310b5e 0x11040304047808e)))))) (q (q (q (q (q (w 0x1f6a0e1c0d51b5a 0x44c361407b80f6 0x197445141138232 0x6ce0d9834b1a06) (w 0x1eb43eb8c371055 0x7261f587a6838b 0x920e5c8e50645 0x26404141cd855e)) (q (w 0x35da033c38900ce 0x2cc07d40838366 0x39c00c40998186 0x23bc02081c88167) (w 0x1e7a020c01d1192 0x19d43138dc50166 0x102a020c01d0082 0x264668801f076a))) (q (q (w 0xf0c48480410206 0x25c293805d00b6 0x4c40918083021e 0x10604881e505ea) (w 0x25ca00fcc47003d 0x2ce045879f193e 0x7a061c01d0302 0x30c01a81030132)) (q (w 0x149c2be805b1212 0x20c08780970082 0x79417a81310246 0x149c02d401f8122) (w 0x7e00f8495012e 0x219400e80350441 0x1f5c1f286710396 0x7c3d68dfd038a)))) (q (q (q (w 0xbd409881230106 0x1b5a00fc1e50122 0x484137809b0a42 0x7200fc13f003e) (w 0xabc0a040418166 0x1ecc41387dd1a96 0x2fa452685cb17c6 0x4fc048805b8062)) (q (w 0x9dc62e401f803e 0x6fc70087390107 0x334204cc0910f3e 0x1f544ec80990106) (w 0xee407c4083827e 0x31e40df83b50133 0x24411c8915055e 0x24ac17a81668137))) (q (q (w 0x24411c809b1b66 0x244041801f0116 0x2f7c74087a68107 0x5d2041c083013a) (w 0x20e00f8083011a 0x20c06b8845024d 0x24402d801f027e 0x4cc08f401f827e)) (q (w 0x39c71b405b821a 0x172c3d985eb104e 0x24402d8031149a 0x48c057405b827e) (w 0x1c6bb8bd70107 0x492003c03d02ca 0x16c2e58007020e 0x1e085813f003e))))) (q (q (q (q (w 0x102200fc0a70811 0x23bc148857d1a82 0x6fc54586271192 0x293441387b301ce) (w 0x45c04885cb0062 0x66453c405b800e 0x22f42378150811b 0x1bc425409b8aa2)) (q (w 0x115c2bb866b0836 0x23629b808d0e86 0x794053c26f02b1 0x11b42f840af8442) (w 0x2c1c0b3807f0a36 0x36ca03fc12d0286 0x1d8404b807f011a 0x2bc6fe81bf0226))) (q (q (w 0x18a442b864b0136 0xd409e815f0c4e 0x45c26980910286 0x69203fc1190236) (w 0x369429e88bd026a 0x9bc0c0408d8aa2 0x46404888210faa 0x1c02d808d00fe)) (q (w 0x15ec741407f89a6 0x24403f81bf10e2 0x2a2c31386cb01ce 0x2440458007022e) (w 0x8840f28184812f 0x18a4325807f037e 0x25c00e803502be 0x16c00381170122)))) (q (q (q (w 0x236269808c80ff 0x2f6a04bc119014d 0x79441e871700de 0x57c314864b012e) (w 0x27408b8143006a 0x9bc0a440978122 0x1e7c04580910f5a 0x2343d68119012e)) (q (w 0x1c048805b00fe 0x6ac0588770800f 0x1e015800680b7 0x104a03fc9f51295) (w 0x4094408d876a 0x17f431d863f038e 0x252c30681d90572 0x31c39640019b9a))) (q (q (w 0x26e067814c812f 0x276003804518d9 0x157c060800d00d9 0x66c0a48b070042) (w 0x24405a80350052 0xc4003802b013a 0x3a02006c0310296 0xc4006802183be)) (q (w 0x5140ad86f6801b 0x33a408681330a8a 0xc60c380298b96 0xa8c1e3800510a5) (w 0x1c1c34c86ab002a 0x22c0c083a9033a 0x207c3ee85eb1a82 0x2f8c52680a50f02))))))) (q (q (q (q (q (q (w 0xc404880450b96 0x16015800d000e 0x2b2200ac0671b71 0x18b45f28739057e) (w 0x1f543e780150d32 0x125400380450122 0x14d43128ac88063 0x13f401f86e7190a)) (q (w 0x8e440388010ffe 0x406d8098806b 0x12dc3bc8817104a 0x6048808b0472) (w 0x1a4401f86df00d1 0xd400080150d32 0x8e424a82850116 0x3401580310122))) (q (q (w 0x60148007000a 0x18b401f8be50171 0x200c41080150d32 0x440c808b0fae) (w 0x2440038045092a 0x6014800d0056 0x3f439780c70dd9 0x29343ee8d4b0772)) (q (w 0x2442e58be317d2 0x3401480050002 0x60158007008a 0x8cc0478deb0645) (w 0x19c435a8005805a 0x60858000800f 0x364e188f104f9 0x56056835b0085)))) (q (q (q (w 0x20a014c41b01b9 0x35dc32a80318236 0xd601e81650286 0x1f7418b84610e5d) (w 0x67c0b68177006a 0xd62e58001007a 0x1cba01fcc5f0001 0x1d2c0638d270156)) (q (w 0x172c01a803f059e 0x34201ac00102ca 0x1d22021c109023a 0xc45eb4067812e) (w 0xf40b2803f1aee 0x62412b40318002 0x5942e581250dda 0xc6c01883170002))) (q (q (w 0x401a817102d6 0xc61ad801e8003 0x42c882cb0da5 0x438280550266) (w 0xfe000804c806b 0xd2026c2cb0df1 0xef44f04035807e 0x164401f804d006a)) (q (w 0x14c09d40358002 0x16c04882390002 0x31b4447867110ca 0xd466885d30122) (w 0xfe000800917ae 0x22c3d68dfd0049 0x2f5c66881ff076a 0x155c268816e809b))))) (q (q (q (q (w 0x24401f801d009a 0x2fa01fc0350002 0x1f52026c8930002 0x14e3e8873902a6) (w 0x34a02dc08b00fd 0x14a034c5510002 0x746d6806900b6 0x2445eb803f009a)) (q (w 0x28201fc03519a2 0x1b643ea404d8002 0x8401f40538f3e 0x14e02987388043) (w 0x8e402dc08b1295 0x1eb46fe81cc80d3 0x14c034808b1056 0x11c0de406d99a2))) (q (q (w 0x11c03b806c808f 0x134010801d1b5a 0x8601a8091007e 0x214c0f2811702c5) (w 0x8e4000808b15c2 0x22c1e7403f8122 0xfc15180730362 0xfe00080910472)) (q (w 0x1d1440182091041 0xfc004808b101e 0x40488bd718da 0x57c08b8172807f) (w 0x136048808b0002 0x42c0158115007d 0x1f3a036c0210002 0x327c3ed808b0a4a)))) (q (q (q (w 0x5f441040738e72 0x52441587451006 0x244000812b0116 0x11c036807300ef) (w 0x84085802b007e 0x1a2010c091006a 0x20fc00340359b5a 0x20b43d68a051296)) (q (w 0x203c3a288190ef6 0x36b400e80350116 0x1b8c082854e806b 0x18a40d481e504f2) (w 0x270c6e6860d117e 0x8e426e80010116 0xd46e9803f8122 0x36b4010809118da))) (q (q (w 0x16c40858bd71126 0x2f5c01a8c6c808f 0x641aa8626806b 0x1b6000879f0fb6) (w 0x334401a84d102fd 0x224c0108091008e 0x142c56640358002 0x24402880e50de6)) (q (w 0x11e00084d10aae 0x8e441583550f59 0x22c4e1894b0c4e 0x14603680010122) (w 0x125c06f80590995 0x1660008165037a 0x334402c802700a1 0x746d68035008e)))))) (q (q (q (q (q (w 0x318c63c40359126 0x24401a80530116 0x11e000800917ae 0x1660008c5d0011) (w 0x1b60488c631b99 0x35403083b51819 0x24411c800100da 0x11c02c80010012)) (q (w 0xb2023cbd7006a 0xa9c41f86b50c0a 0x22c02988a90562 0x1f443cf87390fba) (w 0xb65eb87710fa6 0x1d0c40b8005104d 0x252c4758c4f037e 0x20fc35a86710116))) (q (q (w 0x143d940599386 0x1643d487a70e6a 0x192c33886b50036 0x252c4e18629107e) (w 0x8c414440058116 0x42c02340598aa2 0x160028090808f 0x24415680310e85)) (q (w 0x1b636588ef1192 0x1e9c39a81530f55 0x2444e1862700da 0x11c00e8dad000a) (w 0x840488bd7005a 0xc0944005806a 0x18bc148864102f6 0x6fc3138e651192)))) (q (q (q (w 0xac414182a71bd2 0x1ce404587d500a6 0x43b887d30f3e 0x28ac3a840038122) (w 0x332016c7b3032e 0x37542a88093032a 0xb44758dfd037e 0x252c41f86710646)) (q (w 0x22c4e180691602 0xa0c0328dac805b 0x840008091005a 0xb601a80050006) (w 0xab4036845d0e7d 0x112c2488ac8808f 0x6ec11c87ad00b2 0x189c41f8671008e))) (q (q (w 0x70c19580911386 0xb4010832b0002 0xe00280350006 0x1ce43ea802300f5) (w 0x297401484068047 0x6fc1ad828f0cc6 0x334405d80231382 0x44419d8dad013e)) (q (w 0x59401e80e9037a 0x24401a80050006 0x23440c180328007 0x2d40c683d30802) (w 0x24400082090f9e 0x1f4439c808b0faa 0x2f5c001802b0122 0x1cc43af8006800b))))) (q (q (q (q (w 0xbd40b4811b0eba 0x19c45158323064e 0x18a4325801b107e 0x244000808b009a) (w 0x24400080e0800f 0x6c15180068037 0x140158001035e 0x16010800317ae)) (q (w 0x40c6840100f1 0x58408b8062800f 0x10244ab83b307be 0x1c3e78c9f01b6) (w 0x1f5439c87d30256 0x4002810b0fae 0x22c026862711de 0x1e001802b0122))) (q (q (w 0x24394808100ed 0xa8c44789611b9e 0x13441f86710036 0xac00380010122) (w 0xc002810b0042 0x354c29481c0800f 0x46c24b8169018a 0x27c00181a10042)) (q (w 0x140b28001037a 0x4b40c74003800e 0x55428b869e800b 0x1d22003c1430152) (w 0x3dc3788d6d1c02 0xa8c3a74021837e 0x352400385930042 0x1a1426780050346)))) (q (q (q (w 0x24404d83d30272 0x42c004812d0ba6 0x2a42ab814300aa 0x1145ee80030002) (w 0x50a002c0030216 0x140008003022a 0x166429180c8800b 0x18434780891a9e)) (q (w 0x41e98003008a 0x22c0978192800f 0x234048800301b2 0x42c004802b1a92) (w 0x42c0228bdd0002 0x8a41b640218006 0x8e5f2862711de 0x1b2c01180311019))) (q (q (w 0x2f9431388c911de 0xc022801d0122 0x8243d34023834e 0x8c04587350f56) (w 0x36b400e80910216 0xac00180450042 0x1d9421f80068043 0x8401580011222)) (q (w 0x8e0378536800f 0x8a014c8210836 0x298c1e18a9b13c2 0x22c08588210052) (w 0xc404840238122 0x23bc36580230053 0x2445f286271192 0x23bc36580288047)))))))) (q (q (q (q (q (q (w 0x8c31387431192 0x36b400e80210032 0xc0158045000e 0x1eb403a89568047) (w 0x42c01187350f56 0x1c00e80210122 0x860158003008a 0x19ac74383870519)) (q (w 0x209c412842b056a 0x8e47788c910ae 0x10842b1839101e5 0x255c20a8dcd11d6) (w 0x1b2c01181bf00d6 0x404880190c4e 0x36b4010801d000a 0xac0018045000e))) (q (q (w 0x101c2da8414800b 0x13c01286ab0da2 0x1d0c04581bf06b6 0x404880050e92) (w 0x1140038dad003a 0x16010802b0006 0x1cd43d58d0118cd 0x7401080050116)) (q (w 0x114048802b000e 0x5742a640058006 0xc00281650086 0x4cc2a286c08007) (w 0xed412a40058002 0x1840048095000f 0x4001844907a6 0x203c11c89508033)))) (q (q (q (w 0x863e88c4f0116 0x208450288511305 0x123a011c08b0f32 0x944a884cf054a) (w 0x1dec6fe88190046 0x841da87d70116 0x7407380910002 0x2f7401580190043)) (q (w 0x15c07680128033 0xc0958379031a 0x25400940238002 0x208c1e983a30053) (w 0x7a016c0010006 0x189c35586d11192 0x1f5464f8a05009e 0x39c00080910116))) (q (q (w 0x8c08580188063 0xc00380608033 0x1e00083d3012a 0x260c368862d1c05) (w 0x1334077803306b2 0x21c08b80850026 0x10f4223838d00fa 0x3ac04a8d49000e)) (q (w 0xc00083d30012 0x8401580910032 0x1f52003cbdd0056 0x16ea004c7db001a) (w 0x32c227805b005e 0xec441282af084a 0x189c42b808b035a 0x101a009c0e71386))))) (q (q (q (q (w 0xd6c20a88eb0202 0x1b2c1d68013037e 0x2444e1862711de 0x244004801d01ce) (w 0xf2c00e80e70aba 0x260158019000e 0x243158c4f11d5 0xf2c00e809101ce)) (q (w 0x260158019000e 0xaec15c86310271 0x42e9853d006e 0x4e3d4876d0aa2) (w 0x2e6c25d828b0b3d 0x1a4400a815e8043 0xbe35e86b50c5a 0xae401786050091))) (q (q (w 0x4c3d980210576 0x242c3d5808b001a 0x1ea43cf87a70f62 0xf2c00e80090eda) (w 0x1c00c802b0122 0x19c41918c6c800f 0x2441f804c8013 0x644151815705ea)) (q (w 0x63402b810b0076 0x40158019000e 0x6e418082c0800f 0x2444a888bf1296) (w 0x1e7a004c00301fe 0xac016801d0062 0x12c71f835c801b 0xc06384550122)))) (q (q (q (w 0x24441b8dcc8027 0x660038003018e 0xa8c0f2896d0145 0x6404580251cca) (w 0x2440738013037e 0x1c001802b0002 0x1a6400a87a48027 0x17c1818009002b)) (q (w 0x1c5c5098751046e 0x1ea43d981970f56 0x24400680130eda 0xc063802b0b62) (w 0xb400e8007000a 0x260c38006800b 0x3600180c713b1 0xf92009c007004e))) (q (q (w 0x39c02882af007e 0x6d428a4019800a 0x1d4411c83031256 0x1ecc0cb87ad0116) (w 0x7401380130032 0x24426885571126 0x2400280070002 0xaa405b817a8027)) (q (w 0x2814012822f036e 0x74020871b01ce 0x22c00683cb018e 0x1dc400380030002) (w 0x6fc00287db0fa6 0x2443cf80130faa 0xf4c00b8028801b 0xc00088350886)))))) (q (q (w 0x254411b8066802f 0x22c1ae81bf039a 0x3fc07380bd018e 0x19b200cc0910006) (w 0x31c38b805f002a 0x1eac04587510606 0x1db43d487b3032e 0x7400180910032)) (w 0x24009800d002e 0x2c005000e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1589363),(1,1589400),(2,106665514287136),(3,123158323003424),(4,139101241606176),(13,126456857821367),(15,7261949482789720653145746348302358),(17,16711696567),(21,231),(28,886437612163876186140134916160),(38,157243183390752),(46,14094516378),(48,118761685434482),(56,1035951072483262497),(72,46),(94,123708078530713),(113,96722773198062031714320416),(116,704545),(122,1835152),(133,241),(134,171),(136,12214255649),(155,124258908299378),(163,8338748052324194598966),(167,1135043460707311730),(171,12617965682),(174,12953321617),(197,12282077298),(208,100616723734642),(222,12886179873),(277,1080987068757049377),(450,124258908258418),(500,16980385987),(565,123708078825625),(643,1121522766153703619),(726,9298276030116244635762),(869,3449191),(1055,3383583),(1080,2029367048981885141006),(1124,3449143),(1143,3449175),(1450,1080987065670254726),(1575,8486511180284925698087),(1582,123158188138560),(1615,1035945574924869696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2576197 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x327c22180f100c1 0x83c07187db0072 0x13340c5810d02ae 0x19c400d82a3029e) (w 0x134313883f0d96 0xac000810b0006 0x1c00280090046 0x23bc365801e800b)) (q (w 0x26085822a800f 0x1a006c00518ba 0xd6c10f86491192 0x8e404880e90116) (w 0x313c08880e901ce 0xac038800d02f2 0x140048091000a 0x408681a0800f))) (q (q (w 0x1c05e80028003 0x600281bd0002 0xc000819902b9 0x11ac001400581ea) (w 0xd1c000c001000a 0x1600580008007 0x2003c3450001 0x3c0004009869e)) (q (w 0x3600880008017 0x2d52007c3430001 0x36002800b001a 0x9643f080e710e1) (w 0x172c2d683850a0e 0x1741f481170ff6 0xc00380010056 0x51c0df800f0012)))) (q (w 0xfa43fd85cb026e 0x22c006802b0fd6 0x1c00580050006 0x8580910002) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h39 h40 h59 h61 h79 h84 h86 h90 h95 h103 h109 h117 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576197 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4118,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u86 (R u82 Z1107 82) 86),Z2174,Z3325⟩,⟨(R u39 Z310 39),(R u18 Z1306 18),(R (R u109 Z2328 109) u125 125),Z3633⟩,⟨Z586,Z1513,Z2670,Z3870⟩,⟨Z792,(R u98 Z1839 98),Z2946,Z4015⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4154,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1155 u31 31) u55 55),Z2227,Z3452⟩,⟨(R Z404 u104 104),(R (R Z1393 u95 95) u123 123),(R u109 Z2365 109),Z3706⟩,⟨(R u15 Z632 15),(R (R Z1628 u31 31) u64 64),(R u117 Z2736 117),Z3907⟩,⟨(R Z824 u79 79),(R u98 Z1949 98),Z2992,Z4036⟩⟩,⟨⟨Z176,Z1202,Z2255,Z3521⟩,⟨(R u65 Z443 65),Z1418,(R (R Z2482 u104 104) u128 128),Z3769⟩,⟨Z698,(R u98 (R u65 Z1689 65) 98),(R u117 (R u86 Z2783 86) 117),Z3931⟩,⟨Z936,(R u40 Z2031 40),Z3112,Z4059⟩⟩,⟨⟨(R u65 Z233 65),Z1260,Z2274,Z3577⟩,⟨(R u15 Z525 15),(R Z1468 u31 31),(R (R Z2615 u55 55) u59 59),Z3828⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1780,(R u40 Z2875 40),Z3955⟩,⟨(R u18 Z983 18),(R u34 Z2122 34),(R Z3203 u64 64),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u86 (R u82 Z1114 82) 86),(R (R Z2196 u47 47) u59 59),Z3335⟩,⟨(R u39 (R u15 Z318 15) 39),Z1355,Z2343,Z3641⟩,⟨Z605,Z1529,Z2679,Z3874⟩,⟨Z796,Z1852,(R (R Z2959 u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4162,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1178,Z2231,Z3464⟩,⟨(R u1 Z414 1),Z1398,Z2371,Z3722⟩,⟨Z652,Z1644,(R u117 Z2745 117),Z3914⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 (R u39 Z1965 39) 40),(R (R Z3013 u90 90) u114 114),Z4042⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u86 Z1212 86),Z2259,Z3539⟩,⟨(R u65 Z450 65),Z1439,(R (R Z2486 u104 104) u128 128),Z3784⟩,⟨Z718,(R u34 (R Z1729 u2 2) 34),Z2793,Z3938⟩,⟨Z960,(R Z2085 u45 45),(R (R Z3122 u123 123) u128 128),Z4064⟩⟩,⟨⟨Z244,Z1280,(R u109 Z2306 109),Z3591⟩,⟨Z541,Z1490,Z2621,Z3847⟩,⟨(R u15 Z779 15),(R Z1794 u103 103),(R Z2907 u128 128),Z3960⟩,⟨(R (R Z1048 u22 22) u53 53),(R u34 Z2137 34),Z3223,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4138,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u86 (R u82 Z1121 82) 86),Z2218,Z3357⟩,⟨(R (R Z348 u79 79) u103 103),(R (R Z1367 u31 31) u59 59),(R u109 Z2356 109),Z3680⟩,⟨Z615,Z1536,(R (R Z2696 u84 84) u114 114),Z3896⟩,⟨Z816,(R u40 (R u34 Z1906 34) 40),(R (R Z2964 u123 123) u125 125),Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4166,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,Z2240,Z3489⟩,⟨(R u1 Z421 1),Z1402,(R u127 (R u109 Z2411 109) 127),Z3747⟩,⟨(R u109 Z664 109),(R (R Z1655 u95 95) u128 128),(R (R u117 Z2751 117) u125 125),Z3918⟩,⟨(R u18 Z891 18),(R u40 (R u39 Z2016 39) 40),Z3071,Z4048⟩⟩,⟨⟨(R u1 Z206 1),(R u86 Z1222 86),Z2266,Z3546⟩,⟨Z498,(R (R Z1446 u84 84) u90 90),(R u117 Z2525 117),Z3792⟩,⟨Z722,(R u98 Z1735 98),(R u127 (R u117 Z2834 117) 127),Z3944⟩,⟨(R (R Z964 u81 81) u84 84),(R u109 Z2096 109),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4070⟩⟩,⟨⟨Z288,(R (R Z1286 u81 81) u90 90),(R u109 Z2313 109),Z3614⟩,⟨Z548,(R Z1498 u125 125),Z2636,Z3858⟩,⟨(R u15 Z783 15),(R u40 (R u34 Z1800 34) 40),Z2912,Z3987⟩,⟨(R u86 Z1057 86),(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4145,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1150 u31 31),(R Z2222 u123 123),Z3439⟩,⟨Z400,Z1381,(R u109 Z2361 109),Z3688⟩,⟨(R u15 Z619 15),(R u86 Z1546 86),(R u117 Z2729 117),Z3902⟩,⟨Z820,(R u98 Z1936 98),Z2977,Z4032⟩⟩,⟨⟨Z139,Z1191,Z2250,Z3496⟩,⟨Z429,Z1407,(R u40 Z2453 40),Z3762⟩,⟨Z681,(R u34 (R u1 Z1663 1) 34),(R (R Z2776 u22 22) u53 53),Z3925⟩,⟨Z924,(R u40 (R u39 Z2021 39) 40),(R (R Z3093 u59 59) u64 64),Z4052⟩⟩,⟨⟨(R u65 Z221 65),Z1235,Z2270,Z3561⟩,⟨(R u15 Z518 15),(R u61 Z1457 61),(R u34 (R u18 Z2560 18) 34),Z3813⟩,⟨(R (R u15 Z745 15) u31 31),Z1746,(R u127 (R u117 Z2847 117) 127),Z3948⟩,⟨(R u18 Z972 18),(R u109 Z2109 109),(R u61 Z3185 61),Z4076⟩⟩,⟨⟨(R u15 Z302 15),(R u18 Z1299 18),(R (R u109 Z2323 109) u125 125),Z3618⟩,⟨(R Z560 u79 79),Z1503,(R Z2646 u123 123),Z3863⟩,⟨(R u15 Z787 15),(R u34 Z1813 34),Z2922,Z4005⟩,⟨(R u117 Z1064 117),(R u98 Z2160 98),Z3317,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4120,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u86 (R u82 Z1108 82) 86),(R (R Z2191 u47 47) u59 59),Z3327⟩,⟨(R u15 Z314 15),(R u18 Z1308 18),Z2329,Z3635⟩,⟨Z588,Z1516,Z2671,Z3871⟩,⟨Z793,(R u98 Z1840 98),Z2947,Z4017⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1167,Z2228,Z3460⟩,⟨(R Z405 u104 104),Z1394,Z2367,Z3716⟩,⟨(R Z643 u45 45),(R (R Z1629 u31 31) u64 64),(R u117 Z2738 117),Z3909⟩,⟨(R Z825 u79 79),(R u98 Z1950 98),Z2994,Z4037⟩⟩,⟨⟨Z185,(R Z1205 u22 22),Z2256,Z3524⟩,⟨(R u65 Z446 65),Z1426,(R Z2483 u104 104),Z3771⟩,⟨Z701,(R u98 (R u65 Z1692 65) 98),(R u117 Z2787 117),Z3934⟩,⟨Z937,Z2064,(R (R Z3118 u123 123) u128 128),Z4061⟩⟩,⟨⟨(R u65 Z237 65),Z1273,Z2275,Z3578⟩,⟨(R u15 Z529 15),Z1478,(R (R Z2616 u55 55) u59 59),Z3829⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1781,(R u40 Z2878 40),Z3957⟩,⟨(R u18 Z985 18),(R u34 Z2132 34),Z3220,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4133,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u86 (R u82 Z1115 82) 86),Z2200,Z3337⟩,⟨(R u39 (R u15 Z320 15) 39),(R (R Z1363 u31 31) u59 59),Z2344,Z3661⟩,⟨Z612,Z1530,Z2681,Z3875⟩,⟨Z797,(R (R Z1877 u45 45) u53 53),(R (R Z2960 u123 123) u125 125),Z4021⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4163,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1179 u95 95),Z2233,Z3465⟩,⟨(R u1 Z415 1),Z1399,Z2374,Z3724⟩,⟨(R u109 Z653 109),Z1646,(R (R u117 Z2747 117) u125 125),Z3915⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3015 u90 90) u114 114),Z4044⟩⟩,⟨⟨Z194,Z1216,Z2261,Z3540⟩,⟨(R u65 Z452 65),(R (R Z1441 u84 84) u90 90),(R (R Z2487 u104 104) u128 128),Z3787⟩,⟨Z719,(R u98 Z1730 98),(R u86 Z2794 86),Z3939⟩,⟨Z961,(R Z2089 u45 45),(R u63 (R u61 Z3125 61) 63),Z4065⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1282 u81 81) u90 90),(R u109 Z2307 109),Z3596⟩,⟨Z542,(R (R Z1495 u95 95) u125 125),Z2623,Z3848⟩,⟨(R u15 Z780 15),(R Z1795 u103 103),(R (R Z2909 u104 104) u128 128),Z3981⟩,⟨(R u86 Z1051 86),(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128),Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4139,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u86 Z1126 86),(R Z2219 u123 123),Z3403⟩,⟨(R (R Z352 u79 79) u103 103),Z1369,(R u109 Z2357 109),Z3683⟩,⟨Z616,(R u86 Z1540 86),(R (R Z2697 u84 84) u114 114),Z3898⟩,⟨Z817,(R u40 (R u34 Z1916 34) 40),Z2965,Z4028⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4167,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,Z2241,Z3491⟩,⟨(R u1 Z423 1),Z1403,(R u127 Z2414 127),Z3756⟩,⟨(R Z665 u79 79),(R (R Z1656 u95 95) u128 128),(R (R u117 Z2752 117) u125 125),Z3922⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u40 (R u39 Z2017 39) 40),Z3086,Z4049⟩⟩,⟨⟨(R u1 Z211 1),(R u86 Z1223 86),Z2267,Z3553⟩,⟨(R (R Z510 u66 66) u90 90),Z1447,(R (R Z2538 u81 81) u114 114),Z3794⟩,⟨Z723,(R u98 Z1736 98),(R u127 Z2837 127),Z3945⟩,⟨(R (R Z965 u81 81) u84 84),(R u109 Z2102 109),Z3177,Z4071⟩⟩,⟨⟨(R u86 Z289 86),(R u18 Z1290 18),(R u109 Z2315 109),Z3615⟩,⟨Z554,(R (R Z1499 u95 95) u125 125),(R Z2641 u123 123),Z3860⟩,⟨(R u15 Z784 15),(R u40 (R u34 Z1810 34) 40),(R u61 Z2917 61),Z3990⟩,⟨(R u117 (R u86 Z1058 86) 117),(R u98 Z2154 98),(R Z3228 u125 125),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4147,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1151 u31 31) u55 55),Z2223,Z3441⟩,⟨(R Z401 u104 104),(R (R Z1389 u95 95) u123 123),(R u109 Z2362 109),Z3697⟩,⟨(R u15 Z620 15),Z1606,(R u117 Z2730 117),Z3903⟩,⟨Z821,(R u98 Z1937 98),Z2978,Z4033⟩⟩,⟨⟨(R Z164 u2 2),Z1192,Z2252,Z3498⟩,⟨(R u65 Z437 65),Z1412,(R (R Z2458 u47 47) u64 64),Z3763⟩,⟨Z690,(R u34 (R u1 Z1666 1) 34),(R (R Z2778 u22 22) u53 53),Z3926⟩,⟨Z926,(R u40 Z2025 40),(R (R Z3094 u59 59) u64 64),Z4054⟩⟩,⟨⟨(R u65 Z226 65),Z1236,Z2271,Z3572⟩,⟨(R u15 Z519 15),(R u61 Z1465 61),(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨(R (R u15 Z746 15) u47 47),(R u39 Z1763 39),(R u127 Z2850 127),Z3950⟩,⟨(R u18 Z974 18),Z2114,(R u61 Z3186 61),Z4077⟩⟩,⟨⟨(R u15 Z305 15),(R u18 Z1302 18),(R (R u109 Z2325 109) u125 125),Z3619⟩,⟨(R Z561 u79 79),Z1504,Z2647,Z3864⟩,⟨Z789,(R u98 Z1827 98),(R u61 Z2930 61),Z4009⟩,⟨(R u117 Z1065 117),(R u98 Z2163 98),Z3318,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4121,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u86 (R u82 Z1109 82) 86),(R (R Z2193 u47 47) u59 59),Z3328⟩,⟨(R u39 (R u15 Z315 15) 39),Z1341,Z2341,Z3637⟩,⟨Z590,(R Z1525 u22 22),Z2673,Z3872⟩,⟨Z794,(R u98 Z1841 98),Z2948,Z4018⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1176 u95 95),Z2229,Z3462⟩,⟨Z406,Z1395,Z2369,Z3719⟩,⟨Z650,(R (R Z1630 u31 31) u64 64),(R u117 Z2739 117),Z3910⟩,⟨(R Z826 u79 79),(R Z1955 u104 104),Z2997,Z4039⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u86 Z1210 86),Z2257,Z3536⟩,⟨(R u65 Z447 65),Z1427,(R Z2484 u128 128),Z3773⟩,⟨Z703,(R u98 (R u65 Z1694 65) 98),(R u117 (R u86 Z2788 86) 117),Z3936⟩,⟨Z938,Z2067,(R (R Z3119 u123 123) u128 128),Z4062⟩⟩,⟨⟨(R u65 Z238 65),Z1274,(R u109 Z2303 109),Z3579⟩,⟨(R u15 Z530 15),Z1479,(R (R Z2619 u55 55) u59 59),Z3830⟩,⟨Z777,Z1782,(R (R Z2881 u55 55) u64 64),Z3958⟩,⟨Z1023,(R u34 Z2134 34),Z3221,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4135,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u86 (R u82 Z1119 82) 86),Z2203,Z3339⟩,⟨Z329,(R (R Z1364 u31 31) u59 59),Z2345,Z3665⟩,⟨Z613,(R u86 Z1534 86),Z2690,Z3881⟩,⟨Z814,(R u117 (R u109 Z1886 109) 117),(R (R Z2961 u123 123) u125 125),Z4023⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4164,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1180 u95 95),Z2235,Z3467⟩,⟨(R u1 Z417 1),Z1400,Z2375,Z3730⟩,⟨(R u109 Z654 109),Z1649,(R (R u117 Z2748 117) u125 125),Z3916⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u39 Z2013 39) 40),(R (R Z3016 u90 90) u114 114),Z4046⟩⟩,⟨⟨(R u1 Z195 1),Z1217,Z2262,Z3542⟩,⟨Z455,(R (R Z1442 u84 84) u90 90),Z2488,Z3789⟩,⟨Z720,(R u98 Z1731 98),(R u86 Z2795 86),Z3941⟩,⟨Z962,(R u109 Z2091 109),(R u63 (R u61 Z3128 61) 63),Z4066⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z1283 u81 81) u90 90),(R u109 Z2309 109),Z3602⟩,⟨Z546,(R (R Z1496 u95 95) u125 125),Z2627,Z3849⟩,⟨(R u15 Z781 15),(R Z1798 u103 103),(R (R Z2910 u104 104) u128 128),Z3983⟩,⟨(R u86 Z1052 86),(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128),Z4095⟩⟩⟩,⟨⟨⟨⟨Z88,Z4140,Z88,Z88⟩,Z1129,(R Z2220 u123 123),Z3434⟩,⟨Z353,Z1370,(R u109 Z2358 109),Z3684⟩,⟨Z617,(R u86 Z1541 86),(R (R Z2699 u84 84) u114 114),Z3900⟩,⟨Z818,(R u40 (R u34 Z1917 34) 40),Z2966,Z4030⟩⟩,⟨⟨(R u65 Z129 65),Z1189,Z2242,Z3493⟩,⟨(R u1 Z424 1),Z1404,(R u127 (R u109 Z2420 109) 127),Z3758⟩,⟨Z671,(R (R Z1657 u95 95) u128 128),Z2753,Z3923⟩,⟨Z917,(R u40 (R u39 Z2019 39) 40),Z3091,Z4050⟩⟩,⟨⟨(R u1 Z212 1),(R u86 Z1224 86),Z2268,Z3559⟩,⟨Z512,(R u61 Z1454 61),(R u34 (R u18 Z2551 18) 34),Z3799⟩,⟨(R u15 Z726 15),(R u98 Z1739 98),(R u127 Z2841 127),Z3946⟩,⟨(R (R Z966 u81 81) u84 84),(R u109 Z2103 109),(R u61 Z3183 61),Z4073⟩⟩,⟨⟨(R u86 Z293 86),(R u18 Z1293 18),(R u109 Z2317 109),Z3616⟩,⟨Z558,Z1500,(R Z2642 u123 123),Z3861⟩,⟨(R u15 Z785 15),(R u40 (R u34 Z1811 34) 40),(R u61 Z2918 61),Z3995⟩,⟨(R u117 (R u86 Z1059 86) 117),(R u98 Z2157 98),(R u127 Z3260 127),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4149,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1153 u31 31) u55 55),Z2224,Z3445⟩,⟨(R Z402 u104 104),(R (R Z1390 u95 95) u123 123),(R u109 Z2363 109),Z3703⟩,⟨(R u15 Z621 15),Z1617,(R u117 Z2732 117),Z3904⟩,⟨Z822,(R u98 Z1938 98),Z2989,Z4034⟩⟩,⟨⟨Z172,Z1199,Z2253,Z3505⟩,⟨(R u65 Z440 65),Z1413,Z2465,Z3764⟩,⟨Z694,(R u34 (R u1 Z1668 1) 34),(R u117 Z2781 117),Z3927⟩,⟨Z934,(R u40 Z2028 40),(R (R Z3096 u59 59) u64 64),Z4056⟩⟩,⟨⟨(R u65 Z231 65),Z1247,Z2272,Z3574⟩,⟨Z522,(R u61 Z1466 61),Z2594,Z3823⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u39 Z1764 39),Z2859,Z3952⟩,⟨(R u18 Z981 18),Z2117,(R u61 Z3187 61),Z4078⟩⟩,⟨⟨(R u15 Z308 15),(R u18 Z1303 18),(R (R u109 Z2326 109) u125 125),Z3620⟩,⟨(R Z564 u79 79),Z1510,Z2652,Z3866⟩,⟨Z790,(R u98 Z1828 98),(R u61 Z2931 61),Z4011⟩,⟨(R u117 Z1069 117),Z2166,Z3321,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u86 (R u82 Z1113 82) 86),(R (R Z2195 u47 47) u59 59),Z3333⟩,⟨(R u15 Z317 15),Z1344,Z2342,Z3639⟩,⟨Z598,(R u86 Z1528 86),Z2678,Z3873⟩,⟨Z795,(R Z1850 u104 104),Z2958,Z4019⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4157,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1177 u95 95),Z2230,Z3463⟩,⟨(R u1 Z411 1),Z1397,Z2370,Z3721⟩,⟨(R u109 Z651 109),(R (R Z1631 u31 31) u64 64),(R u117 Z2742 117),Z3912⟩,⟨(R Z827 u79 79),(R u40 (R u39 Z1959 39) 40),Z3003,Z4041⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u86 Z1211 86),Z2258,Z3538⟩,⟨(R u65 Z449 65),Z1430,(R (R Z2485 u104 104) u128 128),Z3774⟩,⟨Z713,(R u98 (R u65 Z1695 65) 98),(R u117 (R u86 Z2789 86) 117),Z3937⟩,⟨Z941,Z2080,(R (R Z3120 u123 123) u128 128),Z4063⟩⟩,⟨⟨(R u65 Z239 65),Z1277,(R u109 Z2304 109),Z3582⟩,⟨(R u15 Z531 15),Z1481,(R (R Z2620 u55 55) u59 59),Z3832⟩,⟨(R u15 Z778 15),Z1792,(R (R Z2906 u104 104) u128 128),Z3959⟩,⟨Z1037,(R u34 Z2135 34),Z3222,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4137,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u86 (R u82 Z1120 82) 86),(R Z2217 u123 123),Z3341⟩,⟨Z332,(R (R Z1366 u31 31) u59 59),(R Z2354 u45 45),Z3670⟩,⟨Z614,(R u86 Z1535 86),(R (R Z2695 u84 84) u114 114),Z3895⟩,⟨Z815,(R u117 (R u109 Z1898 109) 117),(R Z2963 u125 125),Z4025⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4165,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1181 u95 95),Z2236,Z3488⟩,⟨(R u1 Z420 1),Z1401,Z2381,Z3745⟩,⟨(R u109 Z663 109),(R (R Z1654 u95 95) u128 128),(R (R u117 Z2750 117) u125 125),Z3917⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u39 Z2014 39) 40),(R (R Z3017 u90 90) u114 114),Z4047⟩⟩,⟨⟨(R u1 Z205 1),Z1218,Z2265,Z3543⟩,⟨Z486,(R (R Z1444 u84 84) u90 90),(R Z2513 u53 53),Z3791⟩,⟨Z721,(R u98 Z1732 98),(R u86 Z2799 86),Z3943⟩,⟨Z963,Z2093,(R u63 (R u61 Z3137 61) 63),Z4068⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z1285 u81 81) u90 90),(R u109 Z2311 109),Z3613⟩,⟨Z547,(R (R Z1497 u95 95) u125 125),Z2630,Z3854⟩,⟨(R u15 Z782 15),Z1799,(R (R Z2911 u104 104) u128 128),Z3985⟩,⟨(R u117 (R u86 Z1053 86) 117),(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4141,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1135,(R Z2221 u123 123),Z3437⟩,⟨Z384,Z1375,(R u109 Z2359 109),Z3686⟩,⟨Z618,Z1542,(R u117 Z2727 117),Z3901⟩,⟨Z819,(R u40 (R u34 Z1918 34) 40),Z2968,Z4031⟩⟩,⟨⟨(R u65 Z130 65),Z1190,Z2249,Z3495⟩,⟨(R u1 Z426 1),Z1406,Z2435,Z3760⟩,⟨Z677,Z1659,Z2767,Z3924⟩,⟨Z922,(R u40 (R u39 Z2020 39) 40),(R (R Z3092 u59 59) u64 64),Z4051⟩⟩,⟨⟨(R u1 Z213 1),Z1228,Z2269,Z3560⟩,⟨(R u15 Z513 15),(R u61 Z1456 61),(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨(R u15 Z735 15),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u127 (R u117 Z2843 117) 127),Z3947⟩,⟨(R (R Z967 u81 81) u84 84),Z2106,(R u61 Z3184 61),Z4075⟩⟩,⟨⟨Z300,(R u18 Z1297 18),(R u109 Z2320 109),Z3617⟩,⟨(R Z559 u79 79),Z1501,(R Z2645 u123 123),Z3862⟩,⟨(R u15 Z786 15),(R u40 (R u34 Z1812 34) 40),(R u61 Z2919 61),Z3999⟩,⟨Z1063,(R u98 Z2158 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4151,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1154 u31 31) u55 55),Z2226,Z3449⟩,⟨(R Z403 u104 104),(R (R Z1392 u95 95) u123 123),(R u109 Z2364 109),Z3704⟩,⟨(R u15 Z630 15),Z1620,(R u117 Z2733 117),Z3905⟩,⟨Z823,(R u98 Z1948 98),Z2990,Z4035⟩⟩,⟨⟨Z174,Z1200,Z2254,Z3517⟩,⟨(R u65 Z441 65),Z1414,Z2474,Z3765⟩,⟨Z695,(R u34 (R u1 Z1669 1) 34),(R u117 Z2782 117),Z3929⟩,⟨Z935,(R u40 Z2030 40),Z3111,Z4057⟩⟩,⟨⟨(R u65 Z232 65),Z1248,Z2273,Z3575⟩,⟨(R u15 Z524 15),(R u61 Z1467 61),Z2604,Z3826⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u39 Z1765 39),(R u40 Z2871 40),Z3953⟩,⟨(R u18 Z982 18),(R u34 Z2119 34),Z3196,Z4081⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u18 Z1305 18),(R (R u109 Z2327 109) u125 125),Z3632⟩,⟨Z565,Z1512,Z2656,Z3868⟩,⟨Z791,(R u98 Z1829 98),Z2932,Z4013⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2170,Z3324,Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
