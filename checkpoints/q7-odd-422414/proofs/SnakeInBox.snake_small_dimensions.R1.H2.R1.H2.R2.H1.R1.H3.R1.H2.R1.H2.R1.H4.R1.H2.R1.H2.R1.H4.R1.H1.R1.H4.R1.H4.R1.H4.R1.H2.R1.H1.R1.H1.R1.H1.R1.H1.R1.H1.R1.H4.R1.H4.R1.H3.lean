import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2577748 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1892455) (lf 1753174) (lf 141838208024582)) (node (lf 129205167055019) (lf 1675407238955417684) (lf 129205167055019) (lf 129205167055019)) (node (lf 136901614297241) (lf 3424567) (lf 136901614297241) (lf 136901614297241)) (node (lf 7583948873) (lf 83572547584016) (lf 7583948873) (lf 7583948873))) (node (node (lf 47832447000599) (lf 1630362445917470794) (lf 133055269191766) (lf 47832447000599)) (node (lf 131403519221927) (lf 68727329366109) (lf 131403519221927) (lf 131403519221927)) (node (lf 35738222026781) (lf 3457359) (lf 35738222026781) (lf 35738222026781)) (node (lf 12617996332616565440534) (lf 113259898847256) (lf 12617996332616565440534) (lf 12617996332616565440534))) (node (node (lf 6107127827) (lf 16175194347) (lf 136355548954736) (lf 6107127827)) (node (lf 63225878470707) (lf 1949918) (lf 63225878470707) (lf 63225878470707)) (node (lf 1581121) (lf 3260771) (lf 1581121) (lf 1581121)) (node (lf 12765570287955624935450) (lf 126454307012636) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 237585) (lf 132507124990128) (lf 237585) (lf 237585)) (node (lf 1396146674501828630) (lf 3383707) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 860233) (lf 3252619) (lf 860233) (lf 860233)) (node (lf 778331) (lf 113262180548666) (lf 778331) (lf 778331)))) (node (node (node (lf 5033517067) (lf 1612345298024710182) (lf 1966192) (lf 5033517067)) (node (lf 128655344124075) (lf 16980582645) (lf 128655344124075) (lf 128655344124075)) (node (lf 136902151184537) (lf 3522875) (lf 136902151184537) (lf 136902151184537)) (node (lf 50033618231379) (lf 113259361976336) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 118209782161559) (lf 131407546245291) (lf 133055537627226) (lf 118209782161559)) (node (lf 1071953480082833550) (lf 14020102025498824769596) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 68723839311901) (lf 3359063) (lf 68723839311901) (lf 68723839311901)) (node (lf 66526426882133) (lf 128653061865496) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 12483526811) (lf 16040943847) (lf 12483526811) (lf 12483526811)) (node (lf 16308986035) (lf 8658034801) (lf 16308986035) (lf 16308986035)) (node (lf 106115557171377) (lf 3457383) (lf 106115557171377) (lf 106115557171377)) (node (lf 14899962010) (lf 136349911810076) (lf 14899962010) (lf 14899962010))) (node (node (lf 532497) (lf 1666395641519816786) (lf 532497) (lf 532497)) (node (lf 101167352135830) (lf 3522847) (lf 101167352135830) (lf 101167352135830)) (node (lf 58829979607051) (lf 3187075) (lf 58829979607051) (lf 58829979607051)) (node (lf 1827035) (lf 136351925076026) (lf 1827035) (lf 1827035)))) (node (node (node (lf 5301723147) (lf 15571148966) (lf 119860592590926) (lf 5301723147)) (node (lf 1433647) (lf 13872528070710125199416) (lf 1433647) (lf 1433647)) (node (lf 1414163272302936090) (lf 3522881) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 6241853525) (lf 136349106503696) (lf 6241853525) (lf 6241853525))) (node (node (lf 3825410071) (lf 1941613) (lf 133056342933606) (lf 3825410071)) (node (lf 62126769446953) (lf 139104127525053) (lf 62126769446953) (lf 62126769446953)) (node (lf 139101174472891) (lf 3359067) (lf 139101174472891) (lf 139101174472891)) (node (lf 16711885015) (lf 138548666662936) (lf 16711885015) (lf 16711885015))) (node (node (lf 121506572230805) (lf 16040911023) (lf 121506572230805) (lf 121506572230805)) (node (lf 1466517) (lf 3187075) (lf 1466517) (lf 1466517)) (node (lf 12953518256) (lf 3342701) (lf 12953518256) (lf 12953518256)) (node (lf 68725718605853) (lf 1490998) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 56628540203047) (lf 16376553650) (lf 56628540203047) (lf 56628540203047)) (node (lf 66524279136281) (lf 3326245) (lf 66524279136281) (lf 66524279136281)) (node (lf 1695823) (lf 3441021) (lf 1695823) (lf 1695823)) (node (lf 14967070927) (lf 117660629778496) (lf 14967070927) (lf 14967070927)))) (node (node (node (lf 10537345173) (lf 136905372803303) (lf 138552290541646) (lf 10537345173)) (node (lf 1360113478899384334) (lf 136905574121656) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 103366643826858) (lf 3293509) (lf 103366643826858) (lf 103366643826858)) (node (lf 48934106587159) (lf 100065759117336) (lf 48934106587159) (lf 48934106587159))) (node (node (lf 1269787) (lf 13429788193594314162220) (lf 133056611369066) (lf 1269787)) (node (lf 132504104607889) (lf 139104060407996) (lf 132504104607889) (lf 132504104607889)) (node (lf 12953559197) (lf 3539291) (lf 12953559197) (lf 12953559197)) (node (lf 136354006220952) (lf 1277980) (lf 136354006220952) (lf 136354006220952))) (node (node (lf 188431) (lf 13577380161132188991536) (lf 188431) (lf 188431)) (node (lf 2007229) (lf 3449251) (lf 2007229) (lf 2007229)) (node (lf 56630687948871) (lf 3482023) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980353181) (lf 136351656640566) (lf 16980353181) (lf 16980353181))) (node (node (lf 15436529831) (lf 68727597867123) (lf 15436529831) (lf 15436529831)) (node (lf 12416639129) (lf 3506479) (lf 12416639129) (lf 12416639129)) (node (lf 14899863694) (lf 3441023) (lf 14899863694) (lf 14899863694)) (node (lf 1802456) (lf 133053792796736) (lf 1802456) (lf 1802456))))) (node (node (node (node (lf 2617368583) (lf 1612345848116297798) (lf 1785946) (lf 2617368583)) (node (lf 12483674283) (lf 139104933028083) (lf 12483674283) (lf 12483674283)) (node (lf 12953526425) (lf 3506487) (lf 12953526425) (lf 12953526425)) (node (lf 7583948817) (lf 85771570872336) (lf 7583948817) (lf 7583948817))) (node (node (lf 5838659603) (lf 1630362445917470762) (lf 136353804124246) (lf 5838659603)) (node (lf 96218744414351) (lf 68727329366077) (lf 96218744414351) (lf 96218744414351)) (node (lf 68723839311931) (lf 3490127) (lf 68723839311931) (lf 68723839311931)) (node (lf 14899937495) (lf 117657945423896) (lf 14899937495) (lf 14899937495))) (node (node (lf 6107127819) (lf 16175194343) (lf 138554572243056) (lf 6107127819)) (node (lf 1378164161762451474) (lf 8658067577) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 4362575929) (lf 3309923) (lf 4362575929) (lf 4362575929)) (node (lf 12765570287405265141786) (lf 128653330300956) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 532509) (lf 1990771) (lf 532509) (lf 532509)) (node (lf 1396146674501730326) (lf 3408159) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 50033081294923) (lf 3375481) (lf 50033081294923) (lf 50033081294923)) (node (lf 6376054863) (lf 117660227125306) (lf 6376054863) (lf 6376054863)))) (node (node (node (lf 1171471) (lf 15973810407) (lf 1982578) (lf 1171471)) (node (lf 7315234859) (lf 138555110105330) (lf 7315234859) (lf 7315234859)) (node (lf 1531963) (lf 3277117) (lf 1531963) (lf 1531963)) (node (lf 63227757764691) (lf 119856431841296) (lf 63227757764691) (lf 63227757764691))) (node (node (lf 12215058583) (lf 15973843179) (lf 136354072559706) (lf 12215058583)) (node (lf 1450033) (lf 14020102025498287898684) (lf 1450033) (lf 1450033)) (node (lf 11658900734477227884572) (lf 3424599) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 48934106603545) (lf 131951596797976) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 14631010459) (lf 16040943823) (lf 14631010459) (lf 14631010459)) (node (lf 133603213631667) (lf 8658034753) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115490054320) (lf 3506535) (lf 106115490054320) (lf 106115490054320)) (node (lf 1810525) (lf 138548935098396) (lf 1810525) (lf 1810525))) (node (node (lf 19596148776) (lf 1666395641519685682) (lf 19596148776) (lf 19596148776)) (node (lf 101167352037526) (lf 3178789) (lf 101167352037526) (lf 101167352037526)) (node (lf 6241755211) (lf 3375485) (lf 6241755211) (lf 6241755211)) (node (lf 1827031) (lf 138550948364346) (lf 1827031) (lf 1827031)))) (node (node (node (lf 5301723143) (lf 15973802150) (lf 128656685744206) (lf 5301723143)) (node (lf 25841409253391) (lf 13872528070710125068344) (lf 25841409253391) (lf 25841409253391)) (node (lf 1414162721943142426) (lf 3547567) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7852466261) (lf 138548129792016) (lf 7852466261) (lf 7852466261))) (node (node (lf 5972893719) (lf 68727060930667) (lf 136354877866086) (lf 5972893719)) (node (lf 106114751783057) (lf 139104597410012) (lf 106114751783057) (lf 106114751783057)) (node (lf 12685107357) (lf 3391835) (lf 12685107357) (lf 12685107357)) (node (lf 14564384921) (lf 100066027552796) (lf 14564384921) (lf 14564384921))) (node (node (lf 990895282651873428) (lf 16040714415) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2007219) (lf 3293443) (lf 2007219) (lf 2007219)) (node (lf 178126521466952) (lf 3285391) (lf 178126521466952) (lf 178126521466952)) (node (lf 12839492372788570325020) (lf 117659958689846) (lf 12839492372788570325020) (lf 12839492372788570325020))) (node (node (lf 127005875364007) (lf 16376553650) (lf 127005875364007) (lf 127005875364007)) (node (lf 66524816023593) (lf 3408175) (lf 66524816023593) (lf 66524816023593)) (node (lf 43435743043599) (lf 3359103) (lf 43435743043599) (lf 43435743043599)) (node (lf 14967087321) (lf 119859653066816) (lf 14967087321) (lf 14967087321)))) (node (node (node (lf 1237015) (lf 16108036326) (lf 119861129461846) (lf 1237015)) (node (lf 1360112928808026126) (lf 136905573990584) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 103366643826842) (lf 3342661) (lf 103366643826842) (lf 103366643826842)) (node (lf 12617996333166656897094) (lf 102264782405656) (lf 12617996333166656897094) (lf 12617996333166656897094))) (node (node (lf 3959660571) (lf 139104396091627) (lf 136355146301546) (lf 3959660571)) (node (lf 131953275027600) (lf 1056863) (lf 131953275027600) (lf 131953275027600)) (node (lf 16980123837) (lf 3178845) (lf 16980123837) (lf 16980123837)) (node (lf 51133398278219) (lf 113260167282716) (lf 51133398278219) (lf 51133398278219))) (node (node (lf 1812127759) (lf 132507192107185) (lf 1812127759) (lf 1812127759)) (node (lf 2007189) (lf 3482023) (lf 2007189) (lf 2007189)) (node (lf 47834057990151) (lf 3391859) (lf 47834057990151) (lf 47834057990151)) (node (lf 1826911) (lf 138550679928886) (lf 1826911) (lf 1826911))) (node (node (lf 7046832169) (lf 66528306159701) (lf 7046832169) (lf 7046832169)) (node (lf 16711622839) (lf 3522863) (lf 16711622839) (lf 16711622839)) (node (lf 15973605518) (lf 3473791) (lf 15973605518) (lf 15973605518)) (node (lf 63229100089443) (lf 136352327729216) (lf 63229100089443) (lf 63229100089443))))) (node (node (node (node (lf 4764852231) (lf 1612345848116297766) (lf 1884262) (lf 4764852231)) (node (lf 15704899755) (lf 16712114419) (lf 15704899755) (lf 15704899755)) (node (lf 16711688377) (lf 3522871) (lf 16711688377) (lf 16711688377)) (node (lf 1513252360850833424) (lf 102264245534736) (lf 1513252360850833424) (lf 1513252360850833424))) (node (node (lf 5838659591) (lf 1630362445917274154) (lf 138552827412566) (lf 5838659591)) (node (lf 792729753094504590) (lf 14020102025498824900700) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 68723570860077) (lf 3178833) (lf 68723570860077) (lf 68723570860077)) (node (lf 14899929238) (lf 119856968712216) (lf 14899929238) (lf 14899929238))) (node (node (lf 6107389979) (lf 16175194319) (lf 136355683172466) (lf 6107389979)) (node (lf 12550856883) (lf 8658067569) (lf 12550856883) (lf 12550856883)) (node (lf 4362543153) (lf 3342691) (lf 4362543153) (lf 4362543153)) (node (lf 14899970267) (lf 131951865233436) (lf 14899970267) (lf 14899970267))) (node (node (lf 204817) (lf 64329148424243) (lf 204817) (lf 204817)) (node (lf 1396146124410372118) (lf 3440927) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 58829979639883) (lf 3424633) (lf 58829979639883) (lf 58829979639883)) (node (lf 778327) (lf 119859250413626) (lf 778327) (lf 778327)))) (node (node (node (lf 3154255887) (lf 130857454854310) (lf 2031736) (lf 3154255887)) (node (lf 7315267629) (lf 66528306077753) (lf 7315267629) (lf 7315267629)) (node (lf 1414163272303001642) (lf 3350935) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 63228026216531) (lf 126453501706256) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 14362542231) (lf 15839617194) (lf 138553095848026) (lf 14362542231)) (node (lf 62126769446959) (lf 139104664527069) (lf 62126769446959) (lf 62126769446959)) (node (lf 12953559227) (lf 3473751) (lf 12953559227) (lf 12953559227)) (node (lf 66526426882121) (lf 133051108442136) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 14631256219) (lf 16040943791) (lf 14631256219) (lf 14631256219)) (node (lf 1515699) (lf 8657969217) (lf 1515699) (lf 1515699)) (node (lf 12953551032) (lf 3391851) (lf 12953551032) (lf 12953551032)) (node (lf 68725718605909) (lf 1425454) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1368103) (lf 1666395090623021106) (lf 1368103) (lf 1368103)) (node (lf 1515577) (lf 3260709) (lf 1515577) (lf 1515577)) (node (lf 7315497035) (lf 3391869) (lf 7315497035) (lf 7315497035)) (node (lf 1827023) (lf 1572928) (lf 1827023) (lf 1827023)))) (node (node (node (lf 5301985295) (lf 1908841) (lf 131955220676686) (lf 5301985295)) (node (lf 1360113478899417126) (lf 13872528070709319761976) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 103916399583387) (lf 3178821) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852499029) (lf 85772107743256) (lf 7852499029) (lf 7852499029))) (node (node (lf 5973155865) (lf 68727060930637) (lf 138553901154406) (lf 5973155865)) (node (lf 132504104607919) (lf 139104597409980) (lf 132504104607919) (lf 132504104607919)) (node (lf 16980091067) (lf 3440987) (lf 16980091067) (lf 16980091067)) (node (lf 136903762043033) (lf 102265050841116) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 221207) (lf 1974385) (lf 221207) (lf 221207)) (node (lf 1548473) (lf 3326211) (lf 1548473) (lf 1548473)) (node (lf 47834058006599) (lf 3375473) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353243) (lf 119858981978166) (lf 16980353243) (lf 16980353243))) (node (node (lf 12215238823) (lf 1990834) (lf 12215238823) (lf 12215238823)) (node (lf 66524816023577) (lf 3440943) (lf 66524816023577) (lf 66524816023577)) (node (lf 12322848423038629232654) (lf 3383707) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1818844) (lf 126456722931776) (lf 1818844) (lf 1818844)))) (node (node (node (lf 3691192343) (lf 16644964585) (lf 128657222615126) (lf 3691192343)) (node (lf 97318524510375) (lf 136904768684216) (lf 97318524510375) (lf 97318524510375)) (node (lf 102816283967642) (lf 3162439) (lf 102816283967642) (lf 102816283967642)) (node (lf 12617996333166656897046) (lf 105563317338136) (lf 12617996333166656897046) (lf 12617996333166656897046))) (node (node (lf 6107144219) (lf 16108069098) (lf 138554169589866) (lf 6107144219)) (node (lf 1466419) (lf 25636634718) (lf 1466419) (lf 1466419)) (node (lf 139101174472861) (lf 3318163) (lf 139101174472861) (lf 139101174472861)) (node (lf 12765570287955625001034) (lf 117658213859356) (lf 12765570287955625001034) (lf 12765570287955625001034))) (node (node (lf 1288081172219478030) (lf 132507057856689) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 1098981675520901268) (lf 3514795) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 12027736546106405347334) (lf 3424627) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 6376087639) (lf 105565599039546) (lf 6376087639) (lf 6376087639))) (node (node (lf 1400875) (lf 68727329415253) (lf 1400875) (lf 1400875)) (node (lf 106115288719513) (lf 3162419) (lf 106115288719513) (lf 106115288719513)) (node (lf 130856783569038) (lf 3506559) (lf 130856783569038) (lf 130856783569038)) (node (lf 194620672491619) (lf 138551351017536) (lf 194620672491619) (lf 194620672491619))))) (node (node (node (node (lf 1812062219) (lf 1612345848116068390) (lf 1917034) (lf 1812062219)) (node (lf 15704998059) (lf 16980549875) (lf 15704998059) (lf 15704998059)) (node (lf 16711622809) (lf 3391803) (lf 16711622809) (lf 16711622809)) (node (lf 1513271052548505616) (lf 1179664) (lf 1513271052548505616) (lf 1513271052548505616))) (node (node (lf 5838921751) (lf 1630361895557480490) (lf 131956025983066) (lf 5838921751)) (node (lf 1071953480082866318) (lf 14020102025498824900668) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 68723570860061) (lf 3244369) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777753) (lf 126454038577176) (lf 1777753) (lf 1777753))) (node (node (lf 120409073885339) (lf 16175194287) (lf 138555109113976) (lf 120409073885339)) (node (lf 16308953267) (lf 8658067521) (lf 16308953267) (lf 16308953267)) (node (lf 11806492703664571351088) (lf 3424615) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 122060556427418) (lf 133051376877596) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 532505) (lf 63228563054643) (lf 532505) (lf 532505)) (node (lf 101167352135846) (lf 3490079) (lf 101167352135846) (lf 101167352135846)) (node (lf 50033081278475) (lf 3449251) (lf 50033081278475) (lf 50033081278475)) (node (lf 778319) (lf 133053390143546) (lf 778319) (lf 778319)))) (node (node (node (lf 5301739535) (lf 130857454854310) (lf 2064508) (lf 5301739535)) (node (lf 7315365933) (lf 13872528070710125199448) (lf 7315365933) (lf 7315365933)) (node (lf 1414163272303001626) (lf 3375425) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 50033618214931) (lf 133050571571216) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 14362787991) (lf 15973834922) (lf 128658296356966) (lf 14362787991)) (node (lf 62126769446957) (lf 139104664527037) (lf 62126769446957) (lf 62126769446957)) (node (lf 106115557187741) (lf 3490135) (lf 106115557187741) (lf 106115557187741)) (node (lf 66526426882073) (lf 136349643374616) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 1286173) (lf 16040911055) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 3162371) (lf 1548467) (lf 1548467)) (node (lf 12953551024) (lf 3457387) (lf 12953551024) (lf 12953551024)) (node (lf 68725718605901) (lf 105565330604086) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 56628540153895) (lf 1999091) (lf 56628540153895) (lf 56628540153895)) (node (lf 66524816023607) (lf 3309861) (lf 66524816023607) (lf 66524816023607)) (node (lf 761933) (lf 3416479) (lf 761933) (lf 761933)) (node (lf 14967070935) (lf 113262583201856) (lf 14967070935) (lf 14967070935)))) (node (node (node (lf 113811198713999) (lf 66528037642343) (lf 136353267253326) (lf 113811198713999)) (node (lf 1360113478899417102) (lf 136905574121688) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 102816351084699) (lf 3227973) (lf 102816351084699) (lf 102816351084699)) (node (lf 48934106587207) (lf 95667712540696) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 972878684850667668) (lf 68727060930605) (lf 131957099724906) (lf 972878684850667668)) (node (lf 132503030849681) (lf 139104597278908) (lf 132503030849681) (lf 132503030849681)) (node (lf 139100906021021) (lf 3490139) (lf 139100906021021) (lf 139100906021021)) (node (lf 16711884953) (lf 105563585773596) (lf 16711884953) (lf 16711884953))) (node (node (lf 221199) (lf 62129722695729) (lf 221199) (lf 221199)) (node (lf 2007225) (lf 3350935) (lf 2007225) (lf 2007225)) (node (lf 56630687899719) (lf 3457393) (lf 56630687899719) (lf 56630687899719)) (node (lf 14832853149) (lf 133053121708086) (lf 14832853149) (lf 14832853149))) (node (node (lf 15436464295) (lf 2007157) (lf 15436464295) (lf 15436464295)) (node (lf 12953526455) (lf 3457327) (lf 12953526455) (lf 12953526455)) (node (lf 15973728463) (lf 3408255) (lf 15973728463) (lf 15973728463)) (node (lf 1818840) (lf 128655746220096) (lf 1818840) (lf 1818840)))) (node (node (node (lf 5838675991) (lf 1925227) (lf 131955757547606) (lf 5838675991)) (node (lf 97318524510351) (lf 2072701) (lf 97318524510351) (lf 97318524510351)) (node (lf 1548349) (lf 3440975) (lf 1548349) (lf 1548349)) (node (lf 12617996333166656798742) (lf 1245208) (lf 12617996333166656798742) (lf 12617996333166656798742))) (node (node (lf 50031738724379) (lf 16913400045) (lf 133057014022256) (lf 50031738724379)) (node (lf 32439284424723) (lf 1958111) (lf 32439284424723) (lf 32439284424723)) (node (lf 16980091037) (lf 3514795) (lf 16980091037) (lf 16980091037)) (node (lf 12765570287955625000986) (lf 119857237147676) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 237593) (lf 132507124990184) (lf 237593) (lf 237593)) (node (lf 1499191) (lf 3547567) (lf 1499191) (lf 1499191)) (node (lf 5973286983) (lf 3277173) (lf 5973286983) (lf 5973286983)) (node (lf 6376087631) (lf 1523770) (lf 6376087631) (lf 6376087631))) (node (node (lf 58827831894059) (lf 68727597867093) (lf 58827831894059) (lf 58827831894059)) (node (lf 136902151184567) (lf 3408183) (lf 136902151184567) (lf 136902151184567)) (node (lf 7583948877) (lf 3539327) (lf 7583948877) (lf 7583948877)) (node (lf 194621209395299) (lf 1687630) (lf 194621209395299) (lf 194621209395299))))))
set_option maxRecDepth 65536 in
private def p2577748 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd61a3836705e9 0xd92188c2df0621 0x85c147436586ce 0xb841b982bc8893) (w 0xdce1ba837285c3 0x1ac18c833d05dd 0xb6c1a442ef82a6 0xd8a225c2090693)) (q (w 0x113615e837386e6 0x252174c2df05d1 0xdf415e444f80e2 0x114e03f809688a3) (w 0x30c175836905f9 0x48c0a340c380d6 0x11560f481f485fb 0x8aa18bc361062d))) (q (q (w 0x4bc1f543618476 0x4dc1ee412f87fa 0x7da097c12f027a 0xd64190413d836e) (w 0xc8e19f83228643 0xcc216cc2d90601 0xdbc183430186ea 0xf7c0238402860f)) (q (w 0xc06180836a8663 0x11521bcc3790579 0xb6c17b445783aa 0xc0e16e830288b3) (w 0xcaa22dc1d503e9 0xdd4194432b86ce 0xd641bd432986c6 0x26417bc2bd05ee)))) (q (q (q (w 0xbee16f82fa86eb 0xdb218fc32b063d 0xb74173445d86de 0x26416e82f888bf) (w 0xc540a942dd85ce 0x1ac16b82f085cf 0xbc612982c085af 0xb020a5c0b50295)) (q (w 0xdbc19942f983da 0x118606c829a8667 0x118e1d882c50755 0x11960a681b708c1) (w 0x33c073446781fa 0x79420040a18142 0xfcc0c683f888d3 0x81e10b820688d7))) (q (q (w 0xd5a1bec33f06f9 0xd9c1ae42db85b6 0xd761b1829486af 0x11b606680d50235) (w 0xbac237c369059d 0xa4a175c06b0002 0xdbc1ad427b84f6 0xb44167800086b7)) (q (w 0xb461b782f2859f 0xaa216fc2df0611 0x85c1ae42f384f2 0x9dc08f82b68613) (w 0x11c611d82b286bb 0x11ce1f680ef0819 0xaca1a7c359069d 0x43a159c2b901b2))))) (q (q (q (q (w 0xdbc1a643598182 0xb46168834c88eb 0xaaa1a6c2150405 0xd9c1a344778466) (w 0xd9e1278076868f 0xa7223cc2450581 0xa4a14ec29701ae 0x76c0fb447b835e)) (q (w 0x8961a7822488fb 0x11fe0a880d5029d 0x11bc18a44818176 0x53218ac1530002) (w 0xbaa237c0cd019e 0x60c21340bf817e 0x6e40fb42eb8716 0x32e06582748373))) (q (q (w 0xa4e15e83730525 0xccc1bb448384f2 0x121e15e81bd090b 0x12260b181670629) (w 0x882245c0d50535 0x7b423c448d8466 0x54c18b8326891f 0x62418a4185830a)) (q (w 0xf40e04317831e 0x36408c432782ca 0x1841ca449181a6 0x34c13a43818702) (w 0xc0c197449384de 0x5ee15f817a8607 0xdbc1bbc3770579 0xdf4197436d86da)))) (q (q (q (w 0xdf60cf836f857a 0xdf218dc31b02a5 0x92c160437d804e 0x125e19f832e892b) (w 0x44c24cc2df06fd 0xc4c1824113857a 0xaf4070837f060b 0x126e093810e8627)) (q (w 0x68a24ec30501c9 0x1dc073449f834e 0xdee1bd82bc80ef 0x80a226c44d0529) (w 0x41414d44a1842e 0x129612482c08947 0xada253c083045d 0x874105448b8916))) (q (q (w 0x12ae06c811a8953 0x84a256c219052d 0x72c0fa44af80ea 0x12ce0e581f88963) (w 0xaf20a9c31902a5 0xdcc14a431983c2 0xb0214ac0f10632 0xa1413743198482)) (q (w 0xcde19f833686e7 0xd3224cc4990579 0xcbc19f825f0696 0xcfe24c810e865f) (w 0xd3615e8485037d 0x1122242c21904bd 0x7b40fb44498592 0xb4e16980008933)))))) (q (q (q (q (q (w 0x1aa000c2d50001 0xdfc15e406b85da 0xb561b4831c857b 0x1aa176c3530681) (w 0xcf4169406b86a6 0x54e19e815285a7 0xbf2000c30d0001 0x52405042fd858e)) (q (w 0x5260f2837c8143 0x54a0f2c1e90581 0x5d20a9c1ad0352 0xc840e181a100b6) (w 0xde41bd83330656 0xfc24d405b86ee 0xc761998376861b 0x462190c165090d))) (q (q (w 0xc7c0ba433d810a 0xd0612182c0863f 0xd4e0ad81550629 0xd12193c1d1064d) (w 0x40c0a643698002 0x6fa1bfc13906fb 0xcdc1a543018602 0x5940ac8203037a)) (q (w 0xfc18082a88697 0x9940df4301824e 0x8aa186c2a9061a 0x5542444487847e) (w 0xda61b481fc8937 0x66c110834f0659 0x6340b2815903f6 0xc060e88300896b)))) (q (q (q (w 0x8d611b823505dd 0x53205dc0bb02a1 0x7b424a4237823e 0x74401f830c85df) (w 0xf40e881be861b 0x12e606c82b8896f 0x12ee01c80bd0235 0x53225ec3570669)) (q (w 0xb5c1a844bf81fa 0xa9611982a486a3 0xa3a260c0b9029d 0xa1c13842818502) (w 0x131613c82a48987 0xbf605880f305f9 0x66a263c0250911 0x2c40a344c982b2))) (q (q (w 0xaa413f823501e6 0x7ac0fb427f8556 0xa2409a82b68997 0xde41ab8268899b) (w 0x134607d829a899f 0xdbc264c18d0991 0x134614284d086df 0x134e14280c904e5)) (q (w 0x6fa186c1270619 0x34c25544d580aa 0x2bc05882d68957 0x2c607f814c815f) (w 0x35c16bc0d90299 0x13660c6819c89af 0xc2226dc18d0335 0x7b40fa430985c2))))) (q (q (q (q (w 0x137e05e80e689bb 0x442143c287056d 0x4ec0a644e185be 0x139609c814c89c7) (w 0x532273c0d70299 0xb5c14d44e9820a 0x36414c42d7820a 0x13b601f81be89d7)) (q (w 0xada277c0b30151 0xc7c26444f1819e 0x94c0be431f82b2 0x13ce0ed847882fb) (w 0x26227ac1db0581 0x30413544f780da 0x9ae1ad826a89f3 0xad227dc2fb0129))) (q (q (w 0x90425344fd81a6 0x43403684de89ff 0x43617d82df012a 0x3600a800d0711) (w 0xdd21c4c2f70135 0x541f7437580e2 0xe3c05983f889bf 0x294128807887f3)) (q (w 0x5641f840a5814e 0x35408c450187ea 0x4b40a64503819a 0x59c0b183168a0b) (w 0xad4040823c8a0f 0x532284c0d70a06 0x8ba285c12d0a06 0x9dc139450d8102)))) (q (q (q (w 0xe0c0c183c48a1f 0x144611e82b48307 0x532289c131029d 0xa62284c12d0a12) (w 0x85c12c45158436 0x8ec25c84708a2f 0x12e60b281c088e3 0x5e20e3c047038d)) (q (w 0x3fc073417982f6 0x7ec225837a82f7 0xfa40d7839a8897 0xf640d783988a33) (w 0x10f60b2843c87b3 0xb0228dc24d0581 0x75c22a451d84a2 0x121612184848a3f))) (q (q (w 0x11da179c2c305e5 0x77426c4477858a 0x12de0f084b689b3 0x1322193c1df064d) (w 0x77c1b744c983be 0x120e161848286df 0xd2a290c2470581 0x79c02d434b83c6)) (q (w 0x136e0ee84da80b7 0xc82262c2c90989 0x78c18f432183be 0xa561618294863f) (w 0x8120f1c1e30969 0xd140ff420583f6 0x10640ac8434896b 0x145603985148a47))))))) (q (q (q (q (q (q (w 0x111a106c21d0419 0xbc210ec435042e 0x85c22242f183da 0x5940e144318862) (w 0x14960b28226886b 0xc2a293c02901d1 0x7c26c406b80d6 0xf661ec83d28617)) (q (w 0x29e12380b7014d 0xd2a294c1af09b1 0xdb4179452b831a 0x143c154436d8586) (w 0xbe2154c2e106d6 0x304070450f849e 0x14b609a811a81c3 0x14be228832302e9))) (q (q (w 0x14aa01dc03b077d 0x11401d452b83f6 0x864121820a8077 0x9c00e83a28487) (w 0xe6400f83d2803b 0x13ec15e401d803a 0x13ee0b7831487a7 0x13e2298c02701c5)) (q (w 0x2cc0a744f9831a 0x96414682a68a67 0xa441518258851b 0xa9e1a782228547) (w 0xa6a29ac2190531 0x138415e4537836e 0x12ce0d384b289c3 0x7d229cc0d502a1)))) (q (q (q (w 0xa14251453b83ae 0x14f60ec81f48947 0x43a29fc0c1067d 0x4242324541808a) (w 0xdac25882f288cb 0x8de076823685e7 0x14da2a1c13b06f9 0x35415a41098212)) (q (w 0x7ec136453781ae 0x8e61a882388a8b 0x39a1a8c2890a21 0x1da2a3c0cf01aa) (w 0x86607f8219016a 0x3a2035c06b0255 0x2b426f412b81f2 0x152e062812a8a93))) (q (q (w 0xc5219fc0bd067d 0xafc10943158082 0x4be09783b68a9b 0x5e22a7c1a7006d) (w 0x135426c45518016 0x5a40e144d5831a 0x1c410241698086 0x104e00a84128aa7)) (q (w 0x9c22aac13b0a21 0x155e067827181b2 0x25a2acc12d06f9 0x541f0455b802a) (w 0x157e07b814c8abb 0x3a22b0c05f0795 0x120c21f402d805a 0xf922b1c4410886))))) (q (q (q (q (w 0x8b22b2c3b5007a 0x34401b45678462 0x1da014c0290a4e 0x7840b44037819e) (w 0x145e164851682d3 0x1352297c1df0a5d 0xb3413f41dd83ba 0x77e0ef84b884ff)) (q (w 0x141225cc0f709c5 0x14641f144d581ee 0xef40e8836c87c7 0x1094211841b0272) (w 0xfc1e54425823e 0x12c6258836c89c7 0x120c10e4519823e 0x17c1e3421d889a))) (q (q (w 0x1941c14569875a 0xe4c03083ca8707 0x7d40e584ec8ad7 0x63425883eb0796) (w 0x13b4258842c89db 0xddc199837f023e 0x3f40a68425081a 0x6e620584d50372)) (q (w 0x1582212c05f0789 0x157c28c83b10272 0x17c09c83c88963 0x12c625883af0abe) (w 0xeb402f853b078d 0xbca0dcc1b90962 0x534170840f023e 0x102c20681b901fa)))) (q (q (q (w 0xe0402f83828373 0x3fc233802c85e7 0xb60dc80b1019e 0x33c06c82190531) (w 0x12e401641b981fe 0x157c0638270805b 0x17c1cd402d805a 0x1cc128820c818f)) (q (w 0x113410e84308433 0x1cc1288212843b 0x9c602f83c080e7 0x11fa10ec21d0ac5) (w 0xe0e1e68381816a 0xeaa1cdc0f709c9 0x2841604425884a 0x17c1e440a1829a))) (q (q (w 0x6cc0144431875e 0xdc0a6402981fa 0xde07b81510142 0xec2050c07f0219) (w 0x93c25440fd80be 0x31e06383b4821b 0xbec05084130131 0xf3408680c7057a)) (q (w 0x1b40678527094a 0x47c05585050a8e 0xdc016814d02a2 0xe6c01b851d01ee) (w 0x28605584f6806f 0xbcc26080b90a71 0xe6c01680370052 0x2542a4809a8053)))))) (q (q (q (q (q (w 0xfcc21a83ee805b 0x6342a2403787ee 0x3d607a847a812b 0xfba086c0d309e1) (w 0x7ec29243ef8a02 0x7840f384108827 0x103c15284068823 0xffa152c2bb0812)) (q (w 0x78420141e783ce 0x1046177841083c3 0x10d60f081db08b5 0xa3a226c1db0389) (w 0x76c1b88365093e 0x1132147c2170576 0x9e414782a50396 0x11f2147c409081e))) (q (q (w 0x1014147840d0362 0x10d423484930816 0x75411f41e183c2 0x79c125822b038a) (w 0x78420881e103b6 0x13d20e2c1e709e6 0x7160f381c5049e 0x11da0edc07d0acd)) (q (w 0x71417041298252 0xb24161844283c3 0x8fe271842c83cf 0xa3e16182c50881) (w 0x2c00a84ef0799 0x71402281be854b 0xb860e284508577 0xc721b2c13909d1)))) (q (q (q (w 0x17c1ce431d838a 0x19c1ca4371876e 0xede03383ec873b 0xaa60e2833f0551) (w 0xcfe0e280710711 0x49e093803f0551 0xe720f3c1e7088d 0x59424642a980c6)) (q (w 0x2de05b80a88713 0xdc21cec061070d 0x6cc26542a98552 0x79e14781e686e3) (w 0x10461dd805f0741 0x10d61d4805f0785 0xf3a220c05f0749 0xf3e26f83f5067e))) (q (q (w 0xe9217bc1c505ed 0x7141bc444d80ce 0xefc03183f286f3 0xd360e2834c88a3) (w 0x11a61da806307b9 0x1720cdc1c50335 0x7140e0405d838a 0x6fe0e281be8383)) (q (w 0x67a0dec1c50379 0x7140d0419f838a 0x6760e2819c8343 0x5d20e1c1c50385) (w 0x7142414175838a 0xc4e0e2831288fb 0xa4a180c1c50601 0x71415e4293838a))))) (q (q (q (q (w 0xdde0e28376857b 0x44a1bdc1c506f5 0x7141864113838a 0x112e0e2844a861b) (w 0xdb2241c1c5099d 0x7141e9436d838a 0xdd60e2837487a7 0x14fa246c1c509c1)) (q (w 0x71410e449f838a 0xc260e28308843b 0xda014c1c50051 0x125c0cf4037838a) (w 0x103c16383ec838b 0xdce1b9840a894b 0x86a141c28304dd 0xba415e421b8a3a))) (q (q (w 0xdac13f44b180ba 0x48c15e81e10622 0xca423d427f858e 0xd32163c52904f2) (w 0xafc1154311831a 0x11401e812e8653 0x11ee0c681c2825f 0xa6a245c2890915)) (q (w 0x1032265c2890a6e 0x76409f82b70512 0xf22267c3ed0596 0xfb226fc2cb00c6) (w 0x7cc26544e180c6 0x78c1e042b38566 0x122c06a81a70a6a 0x8ec15882af0786)))) (q (q (q (w 0xefc1de82b30462 0x7a40f584e10776 0x133c26f837303da 0x7ec1a542af87da) (w 0x101429584068563 0x100420183ff0652 0x72c242825f042a 0x7a40f582bf0572)) (q (w 0xac4203425f83da 0x7cc1568297042a 0xa5e0c6823b0396 0xac626f8289056d) (w 0xa5c25680630781 0x97c15881f3055a 0x100212fc4df06e6 0x7b41ff429783d6))) (q (q (w 0xab412f8402855b 0xfb40f482af052e 0x18c1e2425f899e 0xfb416684cf04be) (w 0x914160825f894a 0x103416583ec852f 0x102416683ec855f 0xcba14bc2970563)) (q (w 0x5640f184c90462 0xa5c1ff41e383f6 0x23c0458110852f 0x82404985248117) (w 0x91c1a4834f079a 0x78c0ac81fb065a 0x10140b284c9063e 0x101c20082430806)))))))) (q (q (q (q (q (q (q (w 0x6c420581a7052e 0x129412f845b055e 0x826120822a83c7 0x12940f1822b8476) (w 0x98c1b982ae83c7 0x97c0fb82b103c6 0x97e0d1840083c7 0xf32104c209080d)) (q (w 0x6340d04297802a 0xac60ab8202855f 0xace0d7801f0339 0xaea093c1d1024d) (w 0x125c19b84d90966 0xb1420c42cb831a 0xc7e08281e2859b 0xca616284b90831))) (q (q (w 0xdda196c4970341 0x5a418a426b84d6 0xccc0e781cd0386 0xddc190815b02aa) (w 0x16e0c6816500b6 0x10ea0b4c1eb0802 0x741d481050a52 0x4e41bf839b029a)) (q (w 0xccc24b84b70786 0x10740c6837705c2 0x5402e431583d6 0x20401c83cd065f) (w 0x3841f181190236 0x41406684d907b2 0xdfc0a6801d01da 0xe521a5c1eb0272)))) (q (q (q (w 0x41408183c9058e 0x3042a0410381da 0x53408f812d076a 0xd2c1d980270206) (w 0x1740b981a08207 0x11400d82c78386 0x4b406783b501d2 0x40c07b839b029a)) (q (w 0xb64200818d096e 0xc1c199845f092e 0x7ac1bb82e106f2 0xaaa081c169062a) (w 0x47c1f3811103b6 0x10e41d684bf0ab2 0xf40e8832700be 0xf32088c39b078e))) (q (q (w 0x18400a847f07f2 0x9c0a0803d00ba 0x87410a82108283 0x111403681af052a) (w 0xeb407681050a62 0xf1c09c837f029a 0xb6408883d70282 0xc1c199845d08be)) (q (w 0x10841bb82e106f2 0x40e0f5829f0206 0xdea088c5570299 0x3542754141844a) (w 0x7461a7837a82d3 0xad2064c0c904e9 0xa4a0edc1350922 0x8ec042421181e2))))) (q (q (q (q (w 0x50210ec5370a06 0x11ac01b414182ca 0x8960b281c2806f 0x1232149c4d907a9) (w 0xc02090c03f0242 0x714170429584f2 0x2cc23f41c582b2 0xc0606280e6856b)) (q (w 0x2620e8c1d1044d 0xc5603682f785ee 0x44a193c49d0579 0x540ba41138182) (w 0x82611d82088697 0xffa1cac24d0a19 0x56415743a982f2 0xeb603383fc855f))) (q (q (w 0xeee22180ad07f9 0x5420bbc17707fd 0x36405843bd8166 0xf0e01480ff0a2a) (w 0x3fc069821b0531 0x34e1e1802902f6 0x2c20bdc3670581 0x5ee0bd80290a8e)) (q (w 0xffa10dc0cf0161 0x1052069c0d302f6 0x143c03b417b8652 0x34c0bd80ff077a) (w 0x5ee25c81e680ef 0x34c0bd821b00ed 0x86e166841480ef 0xa6620482c90819)))) (q (q (q (w 0x1dc05d42cd81a6 0x1552194c2cd01fe 0xb34194851b0512 0x86c17880ba8653) (w 0x1dc16680ff0652 0x151c0a6407781a6 0x11e403b40bb81ee 0xa4161841681a7)) (q (w 0x2c40dc81508437 0x106410d81b981fe 0xab406980770972 0x34e03183b880ef) (w 0xa520bdc17b03c5 0x13540f1421b8586 0xa8e16482a2852b 0xc22166c31f03cd))) (q (q (w 0x78c1e742f18592 0x754161840e8613 0x7d420681e90052 0xb0c21641d583d2) (w 0xb0c1c8431f8856 0x4ec14343298726 0x541c1817a86cf 0x444081417b80ee)) (q (w 0x12e4007838b0726 0xa403b81d501ee 0x5c4006838302f6 0x1dc14b82b500ee) (w 0xfa416183ea8053 0x8fc16183c88207 0xc5201fc31f007e 0x3540a880bb0156)))))) (q (q (q (q (q (w 0x3562af83830052 0x6c03682dd00b9 0x3dc01480bb01d2 0x33c1c1847f0156) (w 0xa54081803f0abe 0xe6c25c81d501aa 0x49c0308384807f 0xa3c03b818305d6)) (q (w 0xe6c0ea84d5007e 0xe14186838e819f 0x1174175818300c2 0x33c1bb83070666) (w 0x13540ea80770736 0x33e15a803f051e 0xa423f80a10175 0xa3c014c37b08b2))) (q (q (w 0x28606783cd007e 0x12e401f81e70051 0xf2416483c48053 0xa415a83cc807f) (w 0x28425c856a8053 0x3f2014c39b0052 0x12e4162802908ce 0x28423384248143)) (q (w 0xf12027c029009e 0xe6c050c3cb058a 0x1da027c04f0972 0x2ec28a83cd002a) (w 0xa405880ff01b2 0x36428a83cd05ee 0x2ac05880bb00da 0x13c01480ff02a2)))) (q (q (q (w 0x13c0dc8028809f 0x13e02982a88053 0x13a03bc0450449 0x10f4216404f809a) (w 0x13602680528163 0x682029c1590335 0xee205dc0e50606 0x4ec29940cf873a)) (q (w 0x11423683b481ab 0xee207bc039007a 0x7641dc40fd89c2 0x40e1f6806301ff) (w 0x40a01dc03b0ac9 0x3541cb41038a86 0xacc1798411002a 0xcd4174832b00ba))) (q (q (w 0x10040e581bf0672 0x7640818029003a 0x15a206ac1ed03d6 0x40c20080d5031a) (w 0x41421881eb03b2 0x40c09d814d01ee 0x35c066827303b2 0xefa06ac13b029a)) (q (w 0x40c06a80f78882 0x40c15481e903b2 0xb2c1e340d583b2 0xeca081c45100c6) (w 0x6c013812b00c6 0x78c0f482e10206 0x4341f681eb0802 0x40e06a82a908d2))))) (q (q (q (q (w 0xde0f1831d006d 0x35414385570205 0x3541b341038206 0x7b420841118206) (w 0x25425e8076824f 0x150c0814077831a 0x7a403b80f6812b 0x25409381eb0802)) (q (w 0x9c41d340778182 0x44403b85688257 0x84c0954077812a 0x10d404a82bf00ee) (w 0x17c1d94077812a 0xa403b812b8732 0x13e203bc0950206 0xd6c183835906ba))) (q (q (w 0xb84164844482a3 0xadc11d843f0512 0x117c0a8813b0572 0xa94179417b85c6) (w 0x10aa0c1c03b00ba 0x47c07882b70512 0xe94214835901c2 0x35403b812b02f6)) (q (w 0xc1c088803b0802 0x60c17282d905c6 0x7ac014801d024e 0xafc0f48103012a) (w 0x31a03bc095018e 0xbfc07240c7812a 0x3542b480c102a2 0x100408881e90076)))) (q (q (q (w 0x7ac0818029003a 0x31c03b806d012a 0x4ac04a81e901ee 0x1de0818029012a) (w 0x4fc15b80db0099 0x1de03b80d503d2 0xeba04ac1fd0905 0x1332063c3fb00ce)) (q (w 0x156a06dc07701aa 0x8340738309015a 0xbec204802d00da 0x5340f182bd079a) (w 0x46406b807d0102 0xafc0868135056e 0x36c03b80d503da 0x8f415c402d855a))) (q (q (w 0xb406a8077026a 0xcf406b814a805b 0x36c06a810c81b7 0x35415b802d00ee) (w 0xffc0a0840681b7 0x7b408c807d0806 0x35415c823100ee 0x4340f480db03c6)) (q (w 0x3d41d240db81aa 0x78c20d83f30856 0x34c097803681c3 0x7ac20081ed03d2) (w 0x36c098813708a2 0x11c40f48077053e 0x1da016c0d5005a 0x3540168287026a))))))) (q (q (q (q (q (q (w 0xc4425d826a805b 0x16c20f4037831a 0x105421f8427086e 0x1de0f183bb015a) (w 0x5d206ac1050a09 0xa41f640db8646 0x10ac18583ae81cf 0x67207ac423088a)) (q (w 0x34c07340f7892e 0x39e01681f481a7 0x9f404a40ff81fe 0x59416984890686) (w 0x4b40a7409582ce 0x39e0ec80e68207 0x4360e681890641 0xb1a05bc247016d))) (q (q (w 0x532088c18f0046 0x72208cc10502d2 0x95c11c412783d2 0x8141e9808d00f6) (w 0x7440b6837b0692 0x124c205407b83f6 0x4ae0fd8388811b 0x4b628980b50a11)) (q (w 0x8740a6412f8902 0x4b60968131025e 0x140c28882290581 0x13040a680d70a6e) (w 0x4b6098802d025a 0x6341d281af0855 0xf7a097c19f0342 0xb0c206407f80fe)))) (q (q (q (w 0x142c0f14131881e 0x1fe203807f00fa 0x4de20782c50811 0x4fe1d882c3075d) (w 0x52e22782f50aa5 0x5460f182cd0299 0x78a0b4c46f03c5 0x11fc0f1414f829e)) (q (w 0x4e403083c082db 0x78c1218105029a 0x78c01483d082f7 0x66e06a81e28307) (w 0x52c10a811903c5 0x5ec1c6411986e6 0x90c0c184070232 0x78c0b680b90156))) (q (q (w 0x9d4205411980fe 0x46608c81308297 0x88a0bdc48f07fd 0x1c40fd809b05a2) (w 0x4640b484c28137 0x83c04d840482d3 0xa41e8840700ea 0x102c03f809103c6)) (q (w 0x8c40bd8171001a 0x2e412e825b02d2 0x532006c1e3029e 0x340f181190a6e) (w 0x360f181190276 0x3428884e703c5 0x1fc006815080ff 0x26e133814a80ff))))) (q (q (q (q (w 0x1fc09d800d026d 0x6c412f400d83c6 0x63405d407f8802 0x100c03f802102b2) (w 0xffc22b80c100e2 0x92c09b840b080a 0x13fc13a82bf0492 0x2441ef846f094e)) (q (w 0x78c01483d1001a 0xca203fc39f0336 0x79c23f80b900ca 0x24603f813f03c6) (w 0xeaa01fc05f007d 0x8ac00640b98592 0x1fe03f82990122 0x4c416482090811))) (q (q (w 0xeba048c21f081a 0x24400640b98172 0x360f1807f08ca 0x2e4016853d007d) (w 0xf340a780b50a86 0x78c08281e3001a 0x78c09d81e3029a 0x1fe1c081e2807f)) (q (w 0x341e6803f03ce 0x28602f80a08123 0xfc16684610121 0x2e60f1809109d2) (w 0x2e4006807f0799 0x78c09c80a080ff 0x24403f81b708c6 0xf3405a84e9007e)))) (q (q (q (w 0x5b404881e3001a 0x3cc11a828c801b 0xc6c057800d028e 0x63413c8482807f) (w 0x48c087407f801a 0x59c0e14091808a 0x10408840a18086 0x3040498326815f)) (q (w 0xffa049c00d0226 0xa1420540b5802a 0x2ee137840a8173 0xa2a079c2730815) (w 0x340a3410f84c6 0x46600682908223 0x962098c00d0555 0x3413d4137801a))) (q (q (w 0x32e065840a8273 0x52209dc00d0625 0x340f0413f801a 0x52600682bc828f) (w 0xdda0a7c00d06f1 0x341704151801a 0x5b6006837a82d3 0xa020bdc00d0641)) (q (w 0x13442054183801a 0x67e006836e8337 0x120a0d8c00d0895 0x134c20541b9801a) (w 0x756006852e837f 0x12320f0c00d06e9 0x3424f41e3801a 0x816006833e83cf)))))) (q (q (q (q (q (w 0xc42104c00d0699 0xa0c205420f801a 0x88e251840a843b 0x44a064c0c90815) (w 0x340e24113801a 0x16e006805a838b 0x5020e8c00d03a1 0x155c2054141801a)) (q (w 0x8a600684b0844b 0x1da090c00d0241 0x34108407784c6 0xde00680368423) (w 0x25207ac26301e9 0x340864095801a 0x36006807a821b 0xa9a03dc0c10275))) (q (q (w 0xc3a115c16d03f6 0xcac0a74235828e 0x11f211dc4d90473 0x2f4079423d81da) (w 0x24e0498228847f 0x62e0c581950371 0x6f20b0c1610561 0x69c11d41958936)) (q (w 0x95e19681688373 0x542088c2350221 0x8aa11ac47708ba 0x75c0e342598466) (w 0x14ec02441c783d2 0x67611c819c8093 0x101420380710361 0x92425741b187a2)))) (q (q (q (w 0x96e22683f28473 0x13ea12ec3b7073d 0x7540de81c3000e 0x6340d681a90912) (w 0x7560e5820e800f 0x3da12fc23b0119 0x84409d816904ca 0xda2078c0f10042)) (q (w 0x2bc050826d00b6 0x117c24b833706ae 0x3de0c68169029e 0x22e092808b0261) (w 0x502092c0810471 0x11420141318466 0x10040d281ef0423 0xb64072801b004e))) (q (q (w 0x30403e8113029e 0x944109806d07be 0x22412484a68227 0x7ba089c11303df) (w 0x23408983d100e6 0x6407c80dc8227 0x90c1b0810f04ba 0x37207cc2490052)) (q (w 0x133414480fb00a2 0x46c07c84870952 0x92406280d30266 0x44c0658073010a) (w 0x90c092835080a3 0x1d410640c5826a 0x1d6040824906c2 0x20611881410751))))) (q (q (q (q (w 0x84c051809d04c2 0x944203807d0952 0x1440628075010a 0x14b408583310226) (w 0x115c025409d8226 0x12e089852d013a 0x84c051808109f9 0x115c201825100fa)) (q (w 0x1d420380850096 0x44c0288135018a 0x1d60f6817c8097 0x6940d181b30055) (w 0x276200808183d6 0x28c03a83ff00b6 0x4942578213080e 0x794201804b081e))) (q (q (w 0x12e08980510192 0x12c12482510109 0x69401384008097 0xafc03880e50036) (w 0x1022028c14f05b2 0x91c20383ff0262 0x1441e6839504a6 0x1d615f81c90806)) (q (w 0xd8c08c812d08e5 0x14842048147042e 0x103415f80bb04ee 0x45c03a840f043a) (w 0x32c1e8814b017a 0x1d603e804b080a 0x2f403a80510799 0x1014065814b07a2)))) (q (q (q (w 0x125405a40518096 0x8aa051c2bf00eb 0xa7c0518407001a 0x10141e68071040a) (w 0x5cc12283fe801b 0x7ec12c82270812 0x5b41a784070362 0x342078075080a)) (q (w 0xafc03e80df040a 0x1441e6804b080a 0x2b405a8096801b 0x21424a82410812) (w 0x341e8802907da 0x1f41e6816d08b2 0x115c201400d857e 0x9640e8840f02ca))) (q (q (w 0x101c1ff840903f6 0x341ca8253048e 0x12c202807d00a2 0x341268086801b) (w 0x222006c00d0106 0xbbc05a4051894e 0xf440428205079a 0xf34025840500fa)) (q (w 0x2b4247840880eb 0x11640bc800b012e 0xa41f683cd02da 0x6c2a5839e8107) (w 0x56424b81a100ce 0x100c200818d02d2 0xa41f681e903d6 0x14403a808307fe))))))))) (q (q (q (q (q (q (q (w 0x1f4006804b080a 0x81203ac00d0582 0x14406583d100fa 0x12c2028075001a) (w 0x5c41e680b5079a 0x144006817680a3 0x14602883ff03da 0x47c1cf837d07d9)) (q (w 0x1f40f1806500d2 0xfb2032c045070e 0xf7c1c380690206 0x5c04f840300ca) (w 0x5da00bc05107fe 0xffc006801703e2 0x27200bc3ff02f2 0x2a2032c0df004e))) (q (q (w 0x71203ac0b300f2 0x204200802f0a9e 0x2fc035402f8032 0x145c10b808f0546) (w 0x444071840d00de 0xbc07681070276 0x2a405b80ab0812 0x97407e806300f2)) (q (w 0xd541e8807507da 0x53c16c814706c6 0x764026402f880a 0x78c091811f081e) (w 0x104c203404d87be 0x6402680cb072a 0xa41f6825d01fa 0x1f40b6834f005e)))) (q (q (q (w 0x12c2028017001a 0x15c1c380510806 0x3c009801100b2 0x1d200cc00b002e) (w 0x48c1f6402f8052 0x115c207802f03c6 0xbc07e404d87be 0x2c02b804d038e)) (q (w 0x5c00c800f070e 0x1f4025800d00a2 0x7a402481c8801b 0x3f429980ce8033) (w 0x71c0f481c9022a 0x5a2017c0510032 0x78a024c15901b6 0x272026c123008a))) (q (q (w 0x59420980490196 0x3403e8395080e 0xbc0b6834f0806 0x12c202801700a2) (w 0x12e073840e802f 0xfb409083b9009a 0x19402e404d87be 0x13401483d1008a)) (q (w 0x5a422f801707be 0x1f4006802f0806 0xfcc02283dc801b 0x79c11b813a802f) (w 0x334079402f8182 0xa4040404d81ae 0x24c2ae822880a3 0x79c0a1807a80af))))) (q (q (q (q (w 0xdc4028825c80cb 0xb9c16a815c80a3 0x11b4255829a80d7 0x2bc0ad819480df) (w 0x10ac20b812f031a 0x1d60d781ab0066 0x9e408f803707c5 0xec41b6818d0576)) (q (w 0xb403a83af074a 0x69c0fc81cb03da 0x5a419b849708be 0xde0f5840103d2) (w 0x5c03ac20f07e5 0x7ac20081cb05ae 0x35401c8074802f 0x7a4033801700de))) (q (q (w 0x7e40e581eb0802 0x5e1cf8037034e 0x8fa01bc0bd0135 0xa41ec813b09ae) (w 0xd40198017018e 0x1be0f58401035e 0xfbc101803704ad 0xa742a6821507ea)) (q (w 0xd1c071806d0446 0x4ec0a4814f060a 0xd401981ed00ce 0x5c037819b07a2) (w 0xe7c0f58401034e 0x740788292802f 0xce0b4849701ea 0x10b41b1827901c1)))) (q (q (q (w 0xcc11d81470052 0x31c0148032806b 0x7ac20081e9002e 0xd4018847c806f) (w 0xb400b8029075a 0xdc0f481eb0802 0x10040f480170066 0xe92018c08d03d6)) (q (w 0x2f407b403384be 0x5c0cf823d01d2 0xec40f583a3075e 0x12d40b040358062) (w 0x23201bc5070002 0x6c00e8025006a 0xb40f683a10066 0x7ac1d18017074a))) (q (q (w 0x53200ec1e90062 0x7c11d4031844a 0x96c0f58401002e 0x3440f9804e803f) (w 0x13411280f30536 0x7c00e80b9037e 0x414018401f83d2 0x17c1b283be8063)) (q (w 0x8ec0f4801f003a 0x10041e88021002e 0x860f5801f0052 0x740108031003d) (w 0x136c0e6849a803b 0x125c19b81dd0386 0x5a4011802500aa 0xe8c00b818d0476)))))) (q (q (q (q (q (w 0xb41d883a503d6 0x740f683a103d2 0x341174017811a 0x16c1fb401d857e) (w 0x1dc1dd83f107e6 0xaba00ac0150132 0x7e21683db004e 0x69c02a81d503f1)) (q (w 0x5a424b84db04ae 0x73c0c34021831a 0xb3c04a8325037a 0x100a018c169066e) (w 0x7a420140338042 0x1540dc81f8806b 0x6340de847b0396 0xcdc21684190162))) (q (q (w 0x1a4018404d82d2 0x5640ad815507ee 0x117c02d80af0142 0x6340b48337092e) (w 0x740268255055a 0x1004010802d03da 0xf32018c1e903d6 0x84c039806d002a)) (q (w 0xab402d8159085e 0xbec15f80210062 0x100400e804d0292 0x7a401681ed03d6) (w 0x64c24d4015806a 0x72c0fe81bd04d2 0x69c16981f90686 0x8ec05780a102b6)))) (q (q (q (w 0x106400f818d0042 0xcdc24b845f085a 0x9c0a8835b02d2 0x56c04a401d87a2) (w 0x57c0b48497055e 0xab400fc18d0476 0x72c10781bd0082 0x8411d81a703f2)) (q (w 0x9c0b48337031a 0x5410f801d07a2 0xb40f681eb0802 0x760f4840303d2) (w 0x6f4020801f07fd 0x69c0fc81cb041e 0xcdc0c680210476 0x7ac200804d02d2))) (q (q (w 0x100c0f4802d03da 0x541e88027003a 0x560f481eb0802 0x5a00ec37f002d) (w 0x63410d401f8ab2 0xe4c1c58391070a 0x36408483b900c2 0x100423f837d0166)) (q (w 0x5c01681e903d6 0x5400e801f002a 0x15c1bf803a803b 0x7b41e683d1004e) (w 0x100400b801d03d2 0x15640f580150052 0x560468015002e 0xd0200bc043062d))))) (q (q (q (q (w 0x76426e401d802a 0xb600e8408803f 0x7f403f818b03a5 0xb3c000833b068a) (w 0x140d4806a8003 0x95c11d805d02be 0x5ac0a482e9065e 0x6340b483370386)) (q (w 0x240004005841e 0x94011809708a6 0xf34056800500b2 0x70c0b5840d0432) (w 0x5a410782fb066e 0x634031801d0292 0x100401683df008a 0x6201820100a2))) (q (q (w 0x9c1ef804500c9 0x1ea002c0510802 0x141f2842b01de 0x100400083d1004e) (w 0x72c26e400180a2 0x600083ec800b 0x232004c0150a39 0x5416040018002)) (q (w 0xb603983cc8047 0xf32018c2510799 0x75c07e40098012 0x6000803588aa) (w 0xc6201dc01503e9 0x94003404d802a 0x67c0ac80af055e 0x5a419b849708be)))) (q (q (q (w 0x105c0ac8020800f 0x14420084330856 0x13e00084048043 0x100402780070805) (w 0xffc000802100a2 0x8610883de800f 0x1442008005041d 0x1600380210806)) (q (w 0x440e281ad062d 0x70c02480590026 0x131a003c0510802 0x6ec0298257035a) (w 0x2bc0e781cd000e 0x5a419b845f092e 0x86028840102b2 0x6240b181530305))) (q (q (w 0x51c1b182090382 0xd7c1a18169066e 0x6ec029405785da 0x15c0b7800702a6) (w 0x5a419b84970686 0x1a029c0510802 0x1e0ef816502de 0x17418b8003040d)) (q (w 0xe0cc81ad032e 0xbc415081450a2d 0x6b40c240578892 0x1660e781cd00ae) (w 0xda02ec04507bd 0x1c0e28167004a 0x53c1a38169066e 0xde0288401031e))))))) (q (q (q (q (q (q (w 0x70401b847907fd 0x7dc0e581a70412 0x540b483370076 0x1c02981fe8077) (w 0x148c2508169066e 0x102410b80e70832 0xd1c07e80510802 0xec2044007829e)) (q (w 0x14027840d00ba 0x59c001803680a7 0x117c028840102fe 0x704104814f068e) (w 0x1741ff8169066e 0x14c002804f081a 0x6b4091803e8007 0x734010805707c2))) (q (q (w 0xc3c2008003039e 0x51c1b5836306aa 0x1402e803b000e 0x144027840d00a6) (w 0x12c07e40018002 0x6b409f80c28007 0x24413f808b02ae 0x8240c783df05fa)) (q (w 0xb7c0a3836b061e 0x1a420080590292 0x1440a3836306aa 0x4001840902e2) (w 0x14206805d0076 0xfb401a8403009e 0x6040bf83168003 0x68c0da802a8007)))) (q (q (q (w 0x4f2002c015034a 0xbc0464007802a 0x9c00c8403008a 0xa41e880510802) (w 0x2cc052401587be 0xcbc00783cd070e 0x66005800d0052 0xf32010c2530799)) (q (w 0x14cc1e6402b814e 0xd61ca83cc805f 0x4da01bc0510801 0x34116403b815a) (w 0x9740038000807f 0x85401d4001802a 0xfc12482310416 0x560238000800f))) (q (q (w 0x201dc11d0001 0x76c000403f8196 0x11e1808000808b 0xd4a000c0350001) (w 0x2840d4803582fe 0x63411d80af04ae 0x10b422184470832 0x5a419b849708be)) (q (w 0xee05e803a8097 0x4e2023c101008d 0x70c24480ed0352 0x154012806d01d6) (w 0x2bc0c080990036 0x111c1dd804b031a 0x125c22f842d0886 0x51c1b18169066e))))) (q (q (q (q (w 0xdc014814905f6 0x9612484868037 0xe401b80270451 0x34c1e8404b824e) (w 0x49c00a80b50096 0xc400284a88097 0x6407e4005805a 0x9c0b4822908be)) (q (w 0xb41e880050802 0x49c01c80150096 0xd41a5400587fe 0x942038165021a) (w 0x10402180ff081e 0x5a41148323007a 0x37c0408401004e 0x6a00ac4030812))) (q (q (w 0x101c023805b01fe 0x97404c800700da 0x5b403182fb05b6 0xfb405680370292) (w 0x541e88029007e 0x100c20483ff016a 0x6440ce4005800a 0x56c1a9801702f6)) (q (w 0x5d4021818102fe 0xc8c01381650452 0xcdc24b845f015e 0x14004400782d2) (w 0x2b423f83ec800b 0xca00ac1e10156 0xdc0ac80fd0a3e 0x541e88029007e)))) (q (q (q (w 0x101420483ff016a 0xbc1f64015800a 0x8d40948387023e 0xee420781cb00c2) (w 0x101c28f845708aa 0x1c01b40178002 0x5640018256800f 0x44009809d004e)) (q (w 0x420380df000e 0x54422e80170806 0x88411880448007 0xfc09581fb081e) (w 0x100c0b2800307a2 0x54423a845d002e 0xffc00a8001080e 0x3400284050812))) (q (q (w 0x3c01583868003 0x3400083ff0016 0x101400e80008007 0x12c20181650092) (w 0x13420380b5006e 0x3f2002c3ff0002 0x1012003c51f0706 0x100c0b280490012)) (q (w 0x140018037000e 0xffc000804d080e 0x392001c48f0003 0x8a403880390076) (w 0xc141278405004e 0x3401b82f90292 0x131420640058002 0x12640db840f0396)))))) (q (w 0x34c12e801f09ba 0x141e88029007e 0x92c203815108ba 0x4001840905f2) (w 0x2001c0010aa2 0x1180030042 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577748 : (runProg 5 (evenMask 217) (s2577748,get4 s2577748 0) p2577748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h40 h55 h59 h61 h79 h90 h95 h97 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u17 := (R u97 Z3990 97)
  have u50 := (R u97 Z4089 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2577748 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2594,(R u97 Z4082 97),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z1064,(R (R Z2990 u26 26) u50 50),Z1064,Z1064⟩,⟨Z1430,Z3575,Z1430,Z1430⟩,⟨(R u40 Z2017 40),Z3895,(R u40 Z2017 40),(R u40 Z2017 40)⟩⟩,⟨⟨Z522,(R (R Z2721 u55 55) u61 61),Z4121,Z522⟩,⟨Z1162,Z3194,Z1162,Z1162⟩,⟨Z1503,Z3684,Z1503,Z1503⟩,⟨(R Z2196 u59 59),Z3928,(R Z2196 u59 59),(R Z2196 u59 59)⟩⟩,⟨⟨(R u15 Z631 15),(R u127 Z2834 127),Z4163,(R u15 Z631 15)⟩,⟨Z1248,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1248,Z1248⟩,⟨Z1606,Z3771,Z1606,Z1606⟩,⟨(R Z2300 u61 61),Z3955,(R Z2300 u61 61),(R Z2300 u61 61)⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R (R Z2909 u104 104) u128 128),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3341,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u40 (R u34 Z1811 34) 40),Z3854,(R u40 (R u34 Z1811 34) 40),(R u40 (R u34 Z1811 34) 40)⟩,⟨(R u63 (R u15 Z2398 15) 63),Z4053,(R u63 (R u15 Z2398 15) 63),(R u63 (R u15 Z2398 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z2620 u55 55) u59 59),(R u97 Z4096 97),(R u1 Z213 1)⟩,⟨(R (R Z1075 u69 69) u81 81),(R u90 Z3004 90),(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z1439,Z3596,Z1439,Z1439⟩,⟨Z2065,Z3906,Z2065,Z2065⟩⟩,⟨⟨Z548,Z2730,Z4130,Z548⟩,⟨(R Z1180 u95 95),(R Z3200 u61 61),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1516,Z3716,Z1516,Z1516⟩,⟨Z2226,Z3935,Z2226,Z2226⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u127 Z2843 127),(R (R (R Z665 u69 69) u73 73) u79 79),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R u90 Z1268 90),(R u63 Z3269 63),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z1643,Z3789,Z1643,Z1643⟩,⟨(R (R (R Z2328 u101 101) u105 105) u125 125),Z3959,(R (R (R Z2328 u101 101) u105 105) u125 125),(R (R (R Z2328 u101 101) u105 105) u125 125)⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),(R (R Z2933 u59 59) u61 61),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3467,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1872,Z3866,Z1872,Z1872⟩,⟨(R u127 (R u112 Z2411 112) 127),Z4063,(R u127 (R u112 Z2411 112) 127),(R u127 (R u112 Z2411 112) 127)⟩⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R (R Z2644 u99 99) u113 113) u123 123),Z4104,(R u15 Z315 15)⟩,⟨Z1129,(R Z3093 u59 59),Z1129,Z1129⟩,⟨(R (R Z1471 u31 31) u61 61),Z3619,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R u34 Z2128 34),Z3916,(R u34 Z2128 34),(R u34 Z2128 34)⟩⟩,⟨⟨(R u16 Z571 16),Z2753,Z4155,(R u16 Z571 16)⟩,⟨Z1200,Z3223,Z1200,Z1200⟩,⟨Z1530,Z3733,Z1530,Z1530⟩,⟨(R u112 Z2255 112),Z3939,(R u112 Z2255 112),(R u112 Z2255 112)⟩⟩,⟨⟨Z704,(R u127 Z2850 127),Z704,Z704⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3318,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3817,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨Z2339,(R u97 Z4037 97),Z2339,Z2339⟩⟩,⟨⟨Z935,(R (R (R Z2960 u113 113) u123 123) u125 125),Z935,Z935⟩,⟨Z1404,Z3496,Z1404,Z1404⟩,⟨Z1958,Z3876,Z1958,Z1958⟩,⟨(R u127 Z2422 127),Z4068,(R u127 Z2422 127),(R u127 Z2422 127)⟩⟩⟩,⟨⟨⟨(R u90 Z497 90),Z2678,Z4113,(R u90 Z497 90)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z3119 u123 123) u128 128),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3639,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2174,Z3923,Z2174,Z2174⟩⟩,⟨⟨Z618,(R Z2779 u50 50),Z4159,Z618⟩,⟨Z1228,(R (R Z3227 u125 125) u128 128),Z1228,Z1228⟩,⟨(R u90 Z1538 90),Z3741,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2273 u100 100) u106 106),(R u97 Z3948 97),(R (R Z2273 u100 100) u106 106),(R (R Z2273 u100 100) u106 106)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R Z2881 u55 55),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3333,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z1763,Z3830,Z1763,Z1763⟩,⟨(R u112 Z2371 112),Z4048,(R u112 Z2371 112),(R u112 Z2371 112)⟩⟩,⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),Z2966,(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨(R u90 Z1423 90),Z3542,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R (R Z2006 u99 99) u101 101) u104 104),Z3883,(R (R (R Z2006 u99 99) u101 101) u104 104),(R (R (R Z2006 u99 99) u101 101) u104 104)⟩,⟨(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),Z4076,(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2487 u80 80) u104 104) 112) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z2615 u55 55) u59 59),(R u97 Z4084 97),(R u1 Z100 1)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z2992,(R (R (R Z1070 u69 69) u81 81) u86 86),(R (R (R Z1070 u69 69) u81 81) u86 86)⟩,⟨(R u90 Z1432 90),Z3578,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u40 Z2021 40),Z3896,(R u40 Z2021 40),(R u40 Z2021 40)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z2722 u55 55) u61 61),Z4122,(R u15 Z525 15)⟩,⟨Z1167,Z3195,Z1167,Z1167⟩,⟨Z1504,Z3686,Z1504,Z1504⟩,⟨(R (R (R Z2217 u99 99) u105 105) u123 123),Z3929,(R (R (R Z2217 u99 99) u105 105) u123 123),(R (R (R Z2217 u99 99) u105 105) u123 123)⟩⟩,⟨⟨(R u15 Z633 15),(R u127 Z2837 127),Z4164,(R u15 Z633 15)⟩,⟨(R (R Z1259 u17 17) u26 26),(R u63 Z3265 63),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u16 Z1618 16),Z3773,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2302 u61 61),Z3956,(R Z2302 u61 61),(R Z2302 u61 61)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z2912,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3462,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z1854,Z3858,Z1854,Z1854⟩,⟨(R u63 Z2399 63),Z4054,(R u63 Z2399 63),(R u63 Z2399 63)⟩⟩⟩,⟨⟨⟨Z300,(R (R (R Z2641 u99 99) u113 113) u123 123),(R u97 Z4098 97),Z300⟩,⟨(R u18 Z1083 18),(R (R Z3012 u106 106) u114 114),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1447,Z3602,Z1447,Z1447⟩,⟨Z2067,Z3908,Z2067,Z2067⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R (R (R Z2747 u101 101) u113 113) u125 125),Z4131,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨Z1182,(R Z3201 u61 61),Z1182,Z1182⟩,⟨(R Z1525 u26 26),Z3719,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2227,Z3936,Z2227,Z2227⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u127 Z2846 127),(R (R (R Z666 u69 69) u73 73) u79 79),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨Z1274,(R u63 Z3271 63),Z1274,Z1274⟩,⟨(R (R Z1654 u95 95) u128 128),Z3791,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨Z2329,Z3960,Z2329,Z2329⟩⟩,⟨⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R Z2935 u59 59) u61 61),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u26 26) u50 50)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3488,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u34 Z1910 34),Z3873,(R u34 Z1910 34),(R u34 Z1910 34)⟩,⟨(R u127 (R u112 Z2414 112) 127),Z4064,(R u127 (R u112 Z2414 112) 127),(R u127 (R u112 Z2414 112) 127)⟩⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R (R Z2646 u99 99) u113 113) u123 123),Z4109,(R u15 Z318 15)⟩,⟨Z1141,(R Z3094 u59 59),Z1141,Z1141⟩,⟨(R (R Z1473 u31 31) u61 61),Z3620,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u34 Z2131 34),Z3917,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩,⟨⟨(R u16 Z572 16),Z2755,Z4156,(R u16 Z572 16)⟩,⟨Z1216,(R (R Z3224 u125 125) u128 128),Z1216,Z1216⟩,⟨(R u90 Z1532 90),Z3735,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u112 Z2256 112),Z3944,(R u112 Z2256 112),(R u112 Z2256 112)⟩⟩,⟨⟨(R Z720 u80 80),(R u127 Z2852 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3325,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3823,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,⟨(R Z2355 u48 48),Z4039,(R Z2355 u48 48),(R Z2355 u48 48)⟩⟩,⟨⟨Z961,(R (R (R Z2961 u105 105) u123 123) u125 125),Z961,Z961⟩,⟨Z1412,Z3538,Z1412,Z1412⟩,⟨Z1971,Z3880,Z1971,Z1971⟩,⟨(R u112 Z2462 112),Z4069,(R u112 Z2462 112),(R u112 Z2462 112)⟩⟩⟩,⟨⟨⟨Z512,(R (R (R Z2696 u84 84) u100 100) u114 114),Z4114,Z512⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z3120 u123 123) u128 128),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3641,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R Z2191 u59 59),Z3924,(R Z2191 u59 59),(R Z2191 u59 59)⟩⟩,⟨⟨(R u15 Z621 15),Z2781,Z4160,(R u15 Z621 15)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u63 Z3235 63),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u90 Z1539 90),Z3742,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2281,Z3949,Z2281,Z2281⟩⟩,⟨⟨(R u15 Z735 15),Z2889,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z3335,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z1764,Z3835,Z1764,Z1764⟩,⟨Z2382,Z4049,Z2382,Z2382⟩⟩,⟨⟨(R u18 Z983 18),Z2968,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u90 Z1424 90),Z3543,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R (R Z2007 u99 99) u101 101) u104 104),Z3884,(R (R (R Z2007 u99 99) u101 101) u104 104),(R (R (R Z2007 u99 99) u101 101) u104 104)⟩,⟨Z2499,Z4077,Z2499,Z2499⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z2616 u55 55) u59 59),(R u97 Z4092 97),(R u1 Z101 1)⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u90 Z2995 90),(R (R (R Z1072 u69 69) u81 81) u86 86),(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨(R u90 Z1433 90),Z3579,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R u40 Z2033 40) u48 48),Z3902,(R (R u40 Z2033 40) u48 48),(R (R u40 Z2033 40) u48 48)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z2724 u55 55) u61 61),Z4123,(R u15 Z530 15)⟩,⟨(R Z1176 u95 95),(R Z3198 u61 61),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1509,Z3689,Z1509,Z1509⟩,⟨(R (R (R Z2222 u99 99) u105 105) u123 123),Z3930,(R (R (R Z2222 u99 99) u105 105) u123 123),(R (R (R Z2222 u99 99) u105 105) u123 123)⟩⟩,⟨⟨(R u15 Z634 15),(R u127 Z2840 127),Z4165,(R u15 Z634 15)⟩,⟨(R u90 Z1262 90),(R u63 Z3266 63),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u16 Z1623 16),Z3774,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R (R Z2323 u101 101) u105 105) u125 125),Z3957,(R (R (R Z2323 u101 101) u105 105) u125 125),(R (R (R Z2323 u101 101) u105 105) u125 125)⟩⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z2922,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3463,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1866,Z3860,Z1866,Z1866⟩,⟨(R u63 (R u15 Z2401 15) 63),Z4055,(R u63 (R u15 Z2401 15) 63),(R u63 (R u15 Z2401 15) 63)⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z2642 u113 113) u123 123),(R u97 Z4100 97),(R u15 Z308 15)⟩,⟨(R u18 Z1089 18),Z3086,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3613,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2076,Z3912,Z2076,Z2076⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z2751 u101 101) u113 113) u125 125),Z4132,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨Z1191,Z3220,Z1191,Z1191⟩,⟨(R u90 Z1527 90),Z3721,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2231,Z3937,Z2231,Z2231⟩⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u127 Z2847 127),(R (R (R Z670 u69 69) u73 73) u79 79),(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u63 Z3273 63),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3803,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨Z2335,(R u97 Z4021 97),Z2335,Z2335⟩⟩,⟨⟨Z917,(R (R Z2938 u59 59) u61 61),Z917,Z917⟩,⟨Z1394,Z3493,Z1394,Z1394⟩,⟨(R u34 Z1911 34),Z3874,(R u34 Z1911 34),(R u34 Z1911 34)⟩,⟨(R u127 (R u112 Z2416 112) 127),(R u97 Z4066 97),(R u127 (R u112 Z2416 112) 127),(R u127 (R u112 Z2416 112) 127)⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z2647,Z4110,(R u15 Z320 15)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z3096 u59 59),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1481,Z3632,Z1481,Z1481⟩,⟨(R u34 Z2134 34),Z3918,(R u34 Z2134 34),(R u34 Z2134 34)⟩⟩,⟨⟨(R u16 Z584 16),Z2767,Z4157,(R u16 Z584 16)⟩,⟨Z1217,(R (R Z3225 u125 125) u128 128),Z1217,Z1217⟩,⟨(R u90 Z1533 90),Z3737,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2259,Z3945,Z2259,Z2259⟩⟩,⟨⟨(R u16 (R u15 Z725 15) 16),Z2859,(R u16 (R u15 Z725 15) 16),(R u16 (R u15 Z725 15) 16)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z3327,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z1751,Z3826,Z1751,Z1751⟩,⟨(R u112 Z2358 112),Z4040,(R u112 Z2358 112),(R u112 Z2358 112)⟩⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,⟨Z1413,Z3539,Z1413,Z1413⟩,⟨(R Z1984 u55 55),Z3881,(R Z1984 u55 55),(R Z1984 u55 55)⟩,⟨(R (R u112 (R (R Z2485 u80 80) u104 104) 112) u128 128),Z4073,(R (R u112 (R (R Z2485 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2485 u80 80) u104 104) 112) u128 128)⟩⟩⟩,⟨⟨⟨(R u15 Z518 15),(R (R (R Z2699 u84 84) u100 100) u114 114),Z4119,(R u15 Z518 15)⟩,⟨Z1156,(R (R Z3122 u123 123) u128 128),Z1156,Z1156⟩,⟨(R (R Z1499 u95 95) u125 125),Z3642,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R Z2193 u59 59),Z3925,(R Z2193 u59 59),(R Z2193 u59 59)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z2802 u86 86) u102 102) u114 114),Z4161,(R u15 Z622 15)⟩,⟨Z1235,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1235,Z1235⟩,⟨Z1542,Z3756,Z1542,Z1542⟩,⟨(R Z2297 u61 61),Z3950,(R Z2297 u61 61),(R Z2297 u61 61)⟩⟩,⟨⟨(R (R u15 Z750 15) u31 31),Z2898,(R (R u15 Z750 15) u31 31),(R (R u15 Z750 15) u31 31)⟩,⟨(R u90 Z1337 90),Z3337,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z1769 u33 33),Z3837,(R Z1769 u33 33),(R Z1769 u33 33)⟩,⟨(R u63 Z2394 63),Z4050,(R u63 Z2394 63),(R u63 Z2394 63)⟩⟩,⟨⟨Z1023,Z2971,Z1023,Z1023⟩,⟨Z1426,Z3553,Z1426,Z1426⟩,⟨(R (R Z2009 u99 99) u104 104),Z3885,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R (R (R Z2511 u17 17) u33 33) u50 50),Z4078,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R (R Z2511 u17 17) u33 33) u50 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),(R (R Z2619 u55 55) u59 59),(R u97 Z4094 97),(R u1 Z205 1)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),(R u90 Z2998 90),(R (R (R Z1074 u69 69) u81 81) u86 86),(R (R (R Z1074 u69 69) u81 81) u86 86)⟩,⟨(R u90 Z1436 90),Z3591,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R u40 Z2037 40) u48 48),(R u97 Z3905 97),(R (R u40 Z2037 40) u48 48),(R (R u40 Z2037 40) u48 48)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z2726 u55 55) u61 61),Z4129,(R u15 Z531 15)⟩,⟨(R Z1179 u95 95),(R Z3199 u61 61),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1510,Z3691,Z1510,Z1510⟩,⟨Z2223,Z3934,Z2223,Z2223⟩⟩,⟨⟨Z654,(R u127 Z2841 127),Z4167,Z654⟩,⟨(R u90 Z1265 90),(R u63 Z3268 63),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z1628 u31 31),Z3787,(R Z1628 u31 31),(R Z1628 u31 31)⟩,⟨(R (R Z2325 u105 105) u125 125),Z3958,(R (R Z2325 u105 105) u125 125),(R (R Z2325 u105 105) u125 125)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z2932,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3465,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1867,Z3861,Z1867,Z1867⟩,⟨(R u63 (R u15 Z2402 15) 63),Z4062,(R u63 (R u15 Z2402 15) 63),(R u63 (R u15 Z2402 15) 63)⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z2643 u99 99) u113 113),(R u97 Z4102 97),(R u15 Z309 15)⟩,⟨(R u18 Z1094 18),(R Z3092 u59 59),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3614,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2077,Z3915,Z2077,Z2077⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R (R (R Z2752 u101 101) u113 113) u125 125),Z4153,(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨Z1197,Z3221,Z1197,Z1197⟩,⟨Z1529,Z3722,Z1529,Z1529⟩,⟨Z2233,Z3938,Z2233,Z2233⟩⟩,⟨⟨Z671,(R u127 Z2849 127),Z671,Z671⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3317,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3806,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨Z2337,Z4035,Z2337,Z2337⟩⟩,⟨⟨Z926,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z926,Z926⟩,⟨Z1401,Z3495,Z1401,Z1401⟩,⟨(R u40 (R u34 Z1916 34) 40),Z3875,(R u40 (R u34 Z1916 34) 40),(R u40 (R u34 Z1916 34) 40)⟩,⟨(R u127 Z2420 127),Z4067,(R u127 Z2420 127),(R u127 Z2420 127)⟩⟩⟩,⟨⟨⟨Z336,Z2652,Z4112,Z336⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z3118 u123 123) u128 128),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1490,Z3635,Z1490,Z1490⟩,⟨Z2172,Z3922,Z2172,Z2172⟩⟩,⟨⟨(R Z614 u80 80),Z2768,Z4158,(R Z614 u80 80)⟩,⟨Z1218,(R (R Z3226 u125 125) u128 128),Z1218,Z1218⟩,⟨Z1536,Z3739,Z1536,Z1536⟩,⟨(R u112 Z2268 112),Z3946,(R u112 Z2268 112),(R u112 Z2268 112)⟩⟩,⟨⟨(R u16 (R u15 Z726 15) 16),Z2872,(R u16 (R u15 Z726 15) 16),(R u16 (R u15 Z726 15) 16)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z3328,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z1754,Z3829,Z1754,Z1754⟩,⟨(R u112 Z2359 112),Z4047,(R u112 Z2359 112),(R u112 Z2359 112)⟩⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2965,(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z966 u67 67) u81 81) u84 84)⟩,⟨(R u90 Z1421 90),Z3540,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R (R Z2005 u99 99) u101 101) u104 104),Z3882,(R (R (R Z2005 u99 99) u101 101) u104 104),(R (R (R Z2005 u99 99) u101 101) u104 104)⟩,⟨(R (R u112 (R (R Z2486 u80 80) u104 104) 112) u128 128),Z4074,(R (R u112 (R (R Z2486 u80 80) u104 104) 112) u128 128),(R (R u112 (R (R Z2486 u80 80) u104 104) 112) u128 128)⟩⟩⟩,⟨⟨⟨(R u15 Z519 15),Z2700,Z4120,(R u15 Z519 15)⟩,⟨Z1158,Z3177,Z1158,Z1158⟩,⟨Z1500,Z3683,Z1500,Z1500⟩,⟨(R Z2195 u59 59),(R u97 Z3927 97),(R Z2195 u59 59),(R Z2195 u59 59)⟩⟩,⟨⟨Z628,(R (R (R Z2805 u86 86) u102 102) u114 114),Z4162,Z628⟩,⟨Z1247,(R u127 Z3260 127),Z1247,Z1247⟩,⟨(R u90 Z1545 90),Z3763,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2299 u61 61),Z3951,(R Z2299 u61 61),(R Z2299 u61 61)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R (R Z2906 u104 104) u128 128),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1341,Z3339,Z1341,Z1341⟩,⟨(R u34 Z1801 34),Z3847,(R u34 Z1801 34),(R u34 Z1801 34)⟩,⟨(R u63 Z2396 63),(R u97 Z4052 97),(R u63 Z2396 63),(R u63 Z2396 63)⟩⟩,⟨⟨Z1038,Z2977,Z1038,Z1038⟩,⟨Z1427,Z3574,Z1427,Z1427⟩,⟨(R u40 Z2014 40),Z3886,(R u40 Z2014 40),(R u40 Z2014 40)⟩,⟨(R (R (R Z2513 u17 17) u33 33) u50 50),(R u97 Z4080 97),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R (R Z2513 u17 17) u33 33) u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577748 ok2577748)
