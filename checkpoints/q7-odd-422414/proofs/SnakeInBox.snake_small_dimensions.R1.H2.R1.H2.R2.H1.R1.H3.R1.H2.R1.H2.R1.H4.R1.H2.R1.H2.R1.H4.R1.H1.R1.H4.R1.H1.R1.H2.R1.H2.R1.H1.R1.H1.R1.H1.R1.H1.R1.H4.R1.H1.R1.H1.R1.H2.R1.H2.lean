import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16108003440) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8707709976289488486540) (lf 981902380739747986) (lf 3440943)) (node (lf 783705509597364358) (lf 16443154611) (lf 995415378645057692) (lf 3490145)) (node (lf 86322065875085) (lf 4094124061) (lf 9150634525732254580904) (lf 136349106503696)) (node (lf 100616656707719) (lf 99739700883462732043010058) (lf 13724918087123332661300) (lf 128654538260526))) (node (node (lf 9597689991) (lf 3288719401) (lf 1761367) (lf 3473723)) (node (lf 12013707411) (lf 12349530290) (lf 106994141352965631956762658) (lf 3391851)) (node (lf 1310862) (lf 175925887369248) (lf 1941613) (lf 10469269532)) (node (lf 12416524455) (lf 14027432139) (lf 136905641238713) (lf 12482797626))) (node (node (lf 1812062219) (lf 63225878454323) (lf 136903761928345) (lf 3293509)) (node (lf 47832446984199) (lf 101717107974297) (lf 57731273482279) (lf 3539315)) (node (lf 319523) (lf 56630151028807) (lf 1925295) (lf 11677319203)) (node (lf 58827026554891) (lf 5436465229) (lf 3129438) (lf 16107044931))) (node (node (lf 112710479126669) (lf 133603213598867) (lf 120960977617098) (lf 3277139)) (node (lf 10537361555) (lf 1414163272303001642) (lf 62129454243881) (lf 3506559)) (node (lf 1482925) (lf 7047094345) (lf 63228563054643) (lf 15704809578)) (node (lf 1417261) (lf 63228026216531) (lf 3293463) (lf 128657222615126)))) (node (node (node (node (lf 1204363) (lf 16644874360) (lf 1204363) (lf 1204363)) (lf 25841409253391) (lf 6241820755) (lf 3162419)) (node (lf 7674566190327676371080) (lf 12685058197) (lf 6376087639) (lf 3309923)) (node (lf 121506572181645) (lf 12685107381) (lf 1630362445917470794) (lf 95667712540696)) (node (lf 127005875298439) (lf 129207314768011) (lf 16443662549) (lf 102266795671606))) (node (node (lf 13355835527) (lf 7583703085) (lf 1540282755446259734) (lf 3350935)) (node (lf 945853788618653843) (lf 1515577) (lf 1089997568963535010) (lf 3178861)) (node (lf 2214830105) (lf 680003) (lf 13429734148748914294828) (lf 102265050841116)) (node (lf 11879653513) (lf 15906513101) (lf 136905574121656) (lf 12483076154))) (node (node (lf 5033385995) (lf 63225610002451) (lf 1794139) (lf 3293511)) (node (lf 119309428007061) (lf 136901614297241) (lf 1612345298024710182) (lf 3252619)) (node (lf 1368227) (lf 56630151012359) (lf 62129722695729) (lf 12482723875)) (node (lf 90068884532266470469812234) (lf 62127843434513) (lf 3285391) (lf 14630469710))) (node (node (lf 918828892453707914) (lf 8929061900174174208146) (lf 1810525) (lf 3424599)) (node (lf 120409073885339) (lf 103916399648939) (lf 66528037642281) (lf 10939924496)) (node (lf 1368103) (lf 15638012103) (lf 1666395090623021106) (lf 16241680498)) (node (lf 4094042157) (lf 102157552558725185994768402) (lf 3195173) (lf 14630559834)))) (node (node (node (node (lf 1105927) (lf 136354877866086) (lf 1105927) (lf 1105927)) (lf 1360112928808026126) (lf 14832804051) (lf 3408183)) (node (lf 7674638256168252833928) (lf 31339772698647) (lf 193520355475536) (lf 3424615)) (node (lf 8117414157133615939724) (lf 12684992669) (lf 15906726115) (lf 117657945423896)) (node (lf 3288670247) (lf 128657491845258) (lf 9150688575524852891828) (lf 119858981978166))) (node (node (lf 92918464454791) (lf 97318524493969) (lf 14497276102) (lf 3473729)) (node (lf 954862087519248530) (lf 8120639543) (lf 893029) (lf 3375473)) (node (lf 2214797329) (lf 11953940565911115726914) (lf 16175177933) (lf 119857237147676)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 16443482301) (lf 131953878499386))) (node (node (lf 11476787339) (lf 92487031319405306755432466) (lf 50033349713947) (lf 3342667)) (node (lf 972865490711117960) (lf 1116994424628740264) (lf 128108608413863) (lf 3187075)) (node (lf 368681) (lf 98531217821732469624815622) (lf 1657386792527724592) (lf 1335374)) (node (lf 102816082649227) (lf 7583965201) (lf 3449251) (lf 15704342606))) (node (node (lf 43433863536647) (lf 4094074931) (lf 6241820701) (lf 3391835)) (node (lf 14698111115) (lf 103366643826858) (lf 136905372803303) (lf 9664225296)) (node (lf 30239724199943) (lf 14564270217) (lf 134156727894226) (lf 102266258800686)) (node (lf 12684992683) (lf 133605092925651) (lf 3326245) (lf 131956025983066)))) (node (node (node (node (lf 4764852231) (lf 133057014022256) (lf 4764852231) (lf 4764852231)) (lf 11745452175) (lf 16443449557) (lf 3522871)) (node (lf 5570224147) (lf 1396146124410372118) (lf 193520221159456) (lf 3211625)) (node (lf 10738679950) (lf 4094042145) (lf 130307900137643) (lf 128653061865496)) (node (lf 3825606697) (lf 7315497035) (lf 1693419988130267192) (lf 128655075131446))) (node (node (lf 900812294115631238) (lf 1080961229026328744) (lf 136903762043081) (lf 3178821)) (node (lf 30238247673863) (lf 8120639541) (lf 1941733) (lf 3506545)) (node (lf 10805813393) (lf 1876181) (lf 1974507) (lf 128653330300956)) (node (lf 58827026571307) (lf 12322848423588720623630) (lf 16376365244) (lf 14362001475))) (node (node (lf 13624500363) (lf 133603213615283) (lf 12765570287405265141786) (lf 3457359)) (node (lf 1269787) (lf 1531963) (lf 1044962122311188646) (lf 3383707)) (node (lf 1482915) (lf 126457260597382) (lf 1085497268139327664) (lf 14631067738)) (node (lf 8633913991695816810658) (lf 50033618231379) (lf 3383707) (lf 119861129461846))) (node (node (lf 96216999387271) (lf 4094074901) (lf 14832853197) (lf 3318163)) (node (lf 8043618171440365453450) (lf 102816283967642) (lf 136905372803241) (lf 126453501706256)) (node (lf 88859811084653856798556166) (lf 58829174317131) (lf 2007157) (lf 119858445107246)) (node (lf 15906250925) (lf 120410953375891) (lf 3162411) (lf 15436914790))))) (node (node (node (node (node (lf 1138823) (lf 16241279077) (lf 1138823) (lf 1138823)) (lf 1433647) (lf 1089988771796639890) (lf 3457327)) (node (lf 44533509398541) (lf 12685090997) (lf 778331) (lf 3514795)) (node (lf 121506572230805) (lf 4094074909) (lf 9150666052578913616040) (lf 85772107743256)) (node (lf 127005875314855) (lf 99740291233316286277107722) (lf 16712114419) (lf 131953073193006))) (node (node (lf 11208302727) (lf 3288719377) (lf 47834326425623) (lf 3506491)) (node (lf 12013756563) (lf 101167352135846) (lf 106994141370980030466244642) (lf 3441003)) (node (lf 1261710) (lf 175925618933792) (lf 62129722712141) (lf 10940022812)) (node (lf 11342766217) (lf 14832738507) (lf 136905641107641) (lf 12482887738))) (node (node (lf 2885804043) (lf 63225475784723) (lf 1117012018962530504) (lf 3342661)) (node (lf 10256632912558071889926) (lf 136901614297269) (lf 1612345848116297798) (lf 3277173)) (node (lf 352291) (lf 56630687899719) (lf 1892527) (lf 11678277678)) (node (lf 58827831861259) (lf 5436465225) (lf 3162371) (lf 16241279043))) (node (node (lf 112711552868493) (lf 6863008549520194945170) (lf 120960977617050) (lf 3293523)) (node (lf 10537361547) (lf 1414163272303001626) (lf 66527500755017) (lf 3539327)) (node (lf 1876141) (lf 12101532530700077023240) (lf 1666395641519816786) (lf 16107044899)) (node (lf 3288703019) (lf 50033618214931) (lf 3375385) (lf 131955757547606)))) (node (node (node (node (lf 1335435) (lf 128658296356966) (lf 1335435) (lf 1335435)) (lf 1360113478899417126) (lf 7852433491) (lf 3277107)) (node (lf 7674638247921714299016) (lf 16443220149) (lf 6376087631) (lf 3342691)) (node (lf 121508719730837) (lf 12685107373) (lf 1630362445917470762) (lf 100065759117336)) (node (lf 8486322024707362447522) (lf 128657491853515) (lf 16443662517) (lf 12214362166))) (node (node (lf 13356032135) (lf 7583703081) (lf 119311441748167) (lf 3375425)) (node (lf 86321931657363) (lf 3825655861) (lf 1089999767986790562) (lf 3244397)) (node (lf 2214830097) (lf 811075) (lf 16175177963) (lf 10469531676)) (node (lf 15637815465) (lf 15906611405) (lf 136905573990584) (lf 15369453626))) (node (node (lf 10403029131) (lf 63225878437907) (lf 51133398278219) (lf 3342663)) (node (lf 119309428072601) (lf 136901614280857) (lf 15638257891) (lf 3375481)) (node (lf 1400995) (lf 56630687883271) (lf 62129454063665) (lf 12483584058)) (node (lf 102816082665643) (lf 7583965261) (lf 3293443) (lf 827470))) (node (node (lf 1171471) (lf 8929061901273685835922) (lf 6241869909) (lf 3490135)) (node (lf 12550627475) (lf 103916399648923) (lf 108807456308923179341512744) (lf 95667175669776)) (node (lf 30239724216359) (lf 13490512009) (lf 134706483716275) (lf 16643981347)) (node (lf 7315267629) (lf 102158438002440724053245970) (lf 3227941) (lf 15369715802)))) (node (node (node (node (lf 1006706695) (lf 131957099724906) (lf 1006706695) (lf 1006706695)) (lf 11879702699) (lf 16443416787) (lf 3424567)) (node (lf 1204243) (lf 1396146674501828646) (lf 193520355475488) (lf 3457383)) (node (lf 8117414155484147122316) (lf 851282596235411612) (lf 15906726091) (lf 119856968712216)) (node (lf 3825541159) (lf 1679437) (lf 2039929) (lf 12214640694))) (node (node (lf 110510650499207) (lf 132503030833297) (lf 14430126278) (lf 3506497)) (node (lf 954862087519273109) (lf 66524279136297) (lf 958565) (lf 3441009)) (node (lf 270361) (lf 1679561) (lf 16175177901) (lf 10469810204)) (node (lf 8560118009301034123400) (lf 44535523139655) (lf 15906611389) (lf 133053390143546))) (node (node (lf 13624270987) (lf 102816619602099) (lf 12765570287955625001034) (lf 3359055)) (node (lf 972878685320454292) (lf 1116994424628740248) (lf 15504007367) (lf 3219847)) (node (lf 10773348927599370633250) (lf 127008023060679) (lf 1657386792259289136) (lf 14362001443)) (node (lf 129205167055019) (lf 132505178579089) (lf 3482023) (lf 16107044942))) (node (node (lf 9961593089371192508422) (lf 7852171315) (lf 6241755165) (lf 3490139)) (node (lf 14698373275) (lf 103366643826842) (lf 136904835915977) (lf 9664315408)) (node (lf 56628540203047) (lf 15638012041) (lf 134156727894194) (lf 11677491246)) (node (lf 11611234445) (lf 118211795902611) (lf 3162407) (lf 133055537627226)))) (node (node (node (node (lf 2617434119) (lf 136355548954736) (lf 2617434119) (lf 2617434119)) (lf 792729753094504590) (lf 16443482325) (lf 3359035)) (node (lf 3422773267) (lf 101717107957927) (lf 1859683) (lf 3309929)) (node (lf 10738679950) (lf 3825606689) (lf 15772442827) (lf 131951596797976)) (node (lf 7046832169) (lf 6241787981) (lf 206716307144760) (lf 131953610063926))) (node (node (lf 900812294652502150) (lf 1466419) (lf 119311441666201) (lf 3195205)) (node (lf 47830433718279) (lf 3825541145) (lf 2007269) (lf 3359091)) (node (lf 10805780625) (lf 125358554317000) (lf 1974503) (lf 131951865233436)) (node (lf 58827831877675) (lf 12322848423588720590862) (lf 15839494332) (lf 14630469699))) (node (node (lf 7453250302387237781643) (lf 102816619585683) (lf 121510733439179) (lf 3490127)) (node (lf 50031738724379) (lf 33539064487979) (lf 1908841) (lf 3408255)) (node (lf 1417385) (lf 1646665) (lf 1990771) (lf 15435874339)) (node (lf 8633859947400709554314) (lf 63227757764691) (lf 3162383) (lf 14362124374))) (node (node (lf 11745239183) (lf 7852236853) (lf 14832853149) (lf 3375457)) (node (lf 1286173) (lf 1548349) (lf 136904835670185) (lf 128652524994576)) (node (lf 88859811120682653817520134) (lf 58829979639883) (lf 66528306159701) (lf 11677769774)) (node (lf 12684992653) (lf 133605092909203) (lf 3309867) (lf 15704342629))))) (node (node (node (node (node (lf 1204359) (lf 16242221170) (lf 1204359) (lf 1204359)) (lf 26941189349415) (lf 1089990970819895442) (lf 3506479)) (node (lf 114908697059469) (lf 12416622741) (lf 778327) (lf 3539297)) (node (lf 103914386186381) (lf 4094009373) (lf 1925227) (lf 10200834072)) (node (lf 100617059360903) (lf 129207314784459) (lf 136905641320661) (lf 133052584837166))) (node (node (lf 13355786375) (lf 7583703087) (lf 1540282755446358086) (lf 3522875)) (node (lf 14161240211) (lf 12349530278) (lf 133606435250403) (lf 3457387)) (node (lf 1318945) (lf 581699) (lf 62129722712109) (lf 95667980976156)) (node (lf 15637749927) (lf 15906480331) (lf 136904835801273) (lf 117660227125306))) (node (node (lf 5033287691) (lf 32439284424723) (lf 977398781112287384) (lf 3162439)) (node (lf 10256777027746147745798) (lf 101717107875993) (lf 1612345848116297766) (lf 3309941)) (node (lf 417827) (lf 56630687948871) (lf 131957100691630) (lf 12214255651)) (node (lf 90067113590792198824411146) (lf 7583965263) (lf 3187075) (lf 16643981379))) (node (node (lf 112711552966797) (lf 8929061901273753084066) (lf 120960977551514) (lf 3342675)) (node (lf 12550643867) (lf 1414163272302936090) (lf 66527500754985) (lf 83572547584016)) (node (lf 1876149) (lf 14027399367) (lf 1666395641519816754) (lf 16107462768)) (node (lf 4094009387) (lf 63227757748243) (lf 3375389) (lf 133055269191766)))) (node (node (node (node (lf 1335443) (lf 131956831289446) (lf 1335443) (lf 1335443)) (lf 1360113478899417102) (lf 7852499029) (lf 3326259)) (node (lf 7674638256168252850316) (lf 1499191) (lf 6376054863) (lf 3359079)) (node (lf 8117288054694580748428) (lf 12685107357) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 8486285992611741450374) (lf 119860459298954) (lf 16712114389) (lf 12214452278))) (node (node (lf 891803995215036551) (lf 7583703057) (lf 118761685926086) (lf 3408193)) (node (lf 99516339658901) (lf 3825655849) (lf 827491) (lf 3342701)) (node (lf 2214830097) (lf 696393) (lf 15906726093) (lf 10469621788)) (node (lf 12416524425) (lf 14832738445) (lf 1121530463204868280) (lf 126456320278586))) (node (node (lf 11476770955) (lf 92484965266054652776169490) (lf 51133398278171) (lf 3424585)) (node (lf 119309428007049) (lf 136901614182553) (lf 128108608643271) (lf 3424633)) (node (lf 1466531) (lf 98530627489893313900199942) (lf 1657386792527921232) (lf 1335363)) (node (lf 102815948431499) (lf 7583965257) (lf 3326211) (lf 1876046))) (node (node (lf 43433863553039) (lf 1482805) (lf 6241869901) (lf 3539287)) (node (lf 14698111123) (lf 103916399583387) (lf 108807751456828358694338600) (lf 100065222246416)) (node (lf 56628003282983) (lf 14564335817) (lf 134706483585203) (lf 16644333688)) (node (lf 7315365933) (lf 102158438020455122562727954) (lf 3260709) (lf 126458467762266)))) (node (node (node (node (lf 1543626759) (lf 133056611369066) (lf 1543626759) (lf 1543626759)) (lf 96218744414351) (lf 14295916693) (lf 3473719)) (node (lf 1812127763) (lf 1396146674501828630) (lf 1585318752055590944) (lf 3506535)) (node (lf 8117414157133615890572) (lf 4094107697) (lf 15906726059) (lf 10201374744)) (node (lf 2751782921) (lf 5436448843) (lf 66528306077753) (lf 15369420854))) (node (node (lf 92919001391241) (lf 132503030800529) (lf 136903762043093) (lf 3522881)) (node (lf 30238247673875) (lf 66524279136281) (lf 1876195) (lf 3457393)) (node (lf 270353) (lf 1745097) (lf 15906480301) (lf 15369207836)) (node (lf 1400875) (lf 44535523139599) (lf 16376496348) (lf 136351925076026))) (node (node (lf 11476885643) (lf 100617462112403) (lf 12765570287955625000986) (lf 3408207)) (node (lf 972878684850651272) (lf 1116994424628641944) (lf 15504007335) (lf 3416479)) (node (lf 1384611) (lf 118210990497927) (lf 16175177961) (lf 14362632278)) (node (lf 129205167022219) (lf 132505178546321) (lf 3514795) (lf 16241279054))) (node (node (lf 9731956875) (lf 4094107701) (lf 12839352759550854397980) (lf 3244381)) (node (lf 120409073868947) (lf 103366643761306) (lf 136904835915945) (lf 117657408552976)) (node (lf 56628003266567) (lf 1663051) (lf 134156727763122) (lf 11677581358)) (node (lf 15906218155) (lf 133605361361107) (lf 3260711) (lf 136354072559706)))) (node (node (node (node (lf 4764917767) (lf 136355683172466) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 14832803989) (lf 3391803)) (node (lf 5570256915) (lf 101167352135846) (lf 63229100089443) (lf 3342697)) (node (lf 1310874) (lf 175925887434800) (lf 15772442795) (lf 133051108442136)) (node (lf 7046897705) (lf 7315529805) (lf 206716307046456) (lf 133053121708086))) (node (node (lf 900812294652559497) (lf 32439284441139) (lf 136903762043033) (lf 3227973)) (node (lf 47832447000599) (lf 8120639529) (lf 1892455) (lf 3391859)) (node (lf 88521223381137) (lf 1630279) (lf 1974447) (lf 133051376877596)) (node (lf 32438747488267) (lf 12322848423038629232654) (lf 134156258083004) (lf 15435874371))) (node (node (lf 95117487743115) (lf 133603213631667) (lf 121510733439131) (lf 3539279)) (node (lf 50031738707987) (lf 33539064422427) (lf 66528037642343) (lf 3441023)) (node (lf 1482921) (lf 5436416071) (lf 64329148555347) (lf 15436374118)) (node (lf 8633913990596238000266) (lf 63228026200147) (lf 3211535) (lf 15369683030))) (node (node (lf 11745222795) (lf 12416622771) (lf 14832803997) (lf 3440993)) (node (lf 85837127663781805736280076) (lf 4094124085) (lf 9150666052579048063176) (lf 131951059927056)) (node (lf 100617059377319) (lf 50033081278475) (lf 66528306159669) (lf 15369355310)) (node (lf 15906349229) (lf 133605361344659) (lf 3359023) (lf 15705350250))))) (node (node (node (node (node (lf 1335431) (lf 16643981413) (lf 1335431) (lf 1335431)) (lf 26941189349391) (lf 1744981) (lf 3522863)) (node (lf 114909770817673) (lf 16443187381) (lf 778319) (lf 3162467)) (node (lf 121506572230797) (lf 11658617006051033448476) (lf 59930564976683) (lf 10939990040)) (node (lf 127005875364007) (lf 120410282221707) (lf 136905641320629) (lf 136351119769646))) (node (node (lf 11208351879) (lf 62125695688721) (lf 1540282755446358038) (lf 3277117)) (node (lf 14161436819) (lf 12282380454) (lf 1053968771944571042) (lf 3506539)) (node (lf 2214830105) (lf 614467) (lf 13429720636300764741676) (lf 100066027552796)) (node (lf 12416589993) (lf 14832771277) (lf 136905574121688) (lf 119859250413626))) (node (node (lf 2885902347) (lf 63225878470707) (lf 1117012018828214424) (lf 3211591)) (node (lf 10330428900450345598996) (lf 136901614297257) (lf 1612345848116068390) (lf 3342709)) (node (lf 811043) (lf 47834057990151) (lf 1974385) (lf 12215148598)) (node (lf 90068884478223274941366282) (lf 5436465169) (lf 3195139) (lf 14362001486))) (node (node (lf 918828891648401546) (lf 8929043885775664726162) (lf 120410617757850) (lf 3359063)) (node (lf 14698127515) (lf 1414162721943142426) (lf 66528037642313) (lf 85771570872336)) (node (lf 1026919682631073954) (lf 14564270279) (lf 1666395641519685682) (lf 16241279011)) (node (lf 7315234859) (lf 63228026183699) (lf 3178789) (lf 136353804124246)))) (node (node (node (node (lf 89070240874630) (lf 133056342933606) (lf 89070240874630) (lf 89070240874630)) (lf 1360113478899384334) (lf 14564368595) (lf 3359031)) (node (lf 7674638256168252850312) (lf 31339772796967) (lf 6241787937) (lf 3408231)) (node (lf 8117414157133615939732) (lf 12685058205) (lf 1630361895557480490) (lf 10201186328)) (node (lf 1384489) (lf 128656552321162) (lf 16712114357) (lf 117659958689846))) (node (node (lf 84122371432583) (lf 97318524526737) (lf 14497276114) (lf 3440961)) (node (lf 117108525703317) (lf 3825655833) (lf 860261) (lf 3285391)) (node (lf 270365) (lf 696397) (lf 15906726061) (lf 117658213859356)) (node (lf 15637881001) (lf 15906480269) (lf 136904768684216) (lf 128655343566906))) (node (node (lf 10403045515) (lf 92487031301390908245950482) (lf 51133398212635) (lf 3244363)) (node (lf 828750302635262088) (lf 833265998702641304) (lf 15638257863) (lf 3449251)) (node (lf 1859747) (lf 98531217785703672605851654) (lf 1657386792527921200) (lf 639011)) (node (lf 129205167038635) (lf 5436416017) (lf 3350935) (lf 15435874382))) (node (node (lf 43433863536651) (lf 3825639475) (lf 6241869853) (lf 3359067)) (node (lf 12550627467) (lf 102816351084699) (lf 108807751488355205353373736) (lf 102264245534736)) (node (lf 56628540153895) (lf 15638143177) (lf 133605898215603) (lf 100067235512366)) (node (lf 11879686315) (lf 120410953392339) (lf 3309861) (lf 128657491050586)))) (node (node (node (node (lf 2617368583) (lf 136355146301546) (lf 2617368583) (lf 2617368583)) (lf 11745452199) (lf 14832836821) (lf 3506487)) (node (lf 3422740499) (lf 1396146674501730326) (lf 193520355377184) (lf 3539303)) (node (lf 10805797007) (lf 4094107681) (lf 130307900334251) (lf 126454038577176)) (node (lf 7046766631) (lf 6241755211) (lf 206716307144808) (lf 126456051843126))) (node (node (lf 110511187435657) (lf 797232803100295312) (lf 119311441764505) (lf 3547567)) (node (lf 47830433718291) (lf 3825639449) (lf 1908965) (lf 3482023)) (node (lf 10805813401) (lf 1745101) (lf 8855504637150434525356) (lf 126454307012636)) (node (lf 32438747504683) (lf 12322848423588720623686) (lf 16376496316) (lf 639043))) (node (node (lf 13624369291) (lf 133602945179827) (lf 12765570287955624935450) (lf 3440975)) (node (lf 972878685320454280) (lf 1116994424494424216) (lf 15503777959) (lf 3359103)) (node (lf 1417379) (lf 127008023044231) (lf 16175177905) (lf 14630469667)) (node (lf 6862972516324592599178) (lf 1728595) (lf 3547567) (lf 16643981390))) (node (node (lf 9731956871) (lf 7852204085) (lf 14832853205) (lf 3342685)) (node (lf 120409073868939) (lf 846779546229620890) (lf 136905372803273) (lf 119856431841296)) (node (lf 88858040197222780681601030) (lf 50033081294923) (lf 133605831098546) (lf 117659421818926)) (node (lf 12685025453) (lf 133605361377491) (lf 3326247) (lf 15435874405)))) (node (node (node (lf 4765048839) (lf 3288719405) (lf 16443416725) (lf 3440955)) (node (lf 10403094675) (lf 101167352135846) (lf 106993846205060452603936802) (lf 3359083)) (node (lf 10738679950) (lf 175925887434784) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 11879653543) (lf 7315628109) (lf 136905641238745) (lf 136351656640566))) (node (node (lf 1138699) (lf 63225610018867) (lf 136903762026649) (lf 3260741)) (node (lf 47832446984211) (lf 8120639513) (lf 57731273482311) (lf 3424627)) (node (lf 88521156264080) (lf 47834058006599) (lf 1925351) (lf 136349911810076)) (node (lf 58827831894059) (lf 1712209) (lf 134156258083004) (lf 15704342595))) (node (node (lf 95118293082253) (lf 133602945163411) (lf 120410684874907) (lf 3162451)) (node (lf 50031738707979) (lf 32439015923739) (lf 62129454243913) (lf 3473791)) (node (lf 1876137) (lf 7047028807) (lf 64329148424243) (lf 15704342563)) (node (lf 8633913991695749628042) (lf 63227623530515) (lf 3162391) (lf 126458199326806))) (node (node (lf 11745222791) (lf 12685058227) (lf 14832738461) (lf 3473761)) (node (lf 121506840682651) (lf 4094124077) (lf 8855486620552901755048) (lf 133050571571216)) (node (lf 96218610196615) (lf 58829174300683) (lf 13724904574675183108148) (lf 126455514972206)) (node (lf 15906218125) (lf 1089990970954121427) (lf 3408175) (lf 16107044965))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1baa40fc4b10a4d 0xeda410c22d044a 0x20961e28823890e 0x209e192832b0985) (w 0x20a6150856d085d 0x20ae0a081470989 0x1a32416c36d0675 0x1b3c300482f8db2)) (q (w 0x20c636c862a8c03 0x1b3231ac5d70c69 0x18be31788338d9e 0x20d636686cf0d65) (w 0x17f241bc43b0675 0x1b3c33e48398db2 0x165a33ec4970d9a 0x1b5c2e0483b89ba))) (q (q (w 0x1b6436545d98bb2 0x20fe36c86d6907b 0x125c420c5c10cf6 0x130c41786ca9087) (w 0x186a422c4dd1076 0xf4437c461b8db2 0x19e42f74847901a 0x212619881530c82)) (q (w 0x1324425c5d30d25 0x20fe41f86ca909b 0x214641d884f8b82 0x183a2fec8310bf9) (w 0xaa4150483d907a 0x215636c86b090a7 0x1b2435548578dae 0x216619885270c7a)))) (q (q (q (w 0xbc242dc1730415 0x894191485d84ba 0x1fc4237873a90bf 0x218e37085c090c3) (w 0x21962e085d70dc5 0x832433c3010e75 0x19ec24b4869837e 0x534130800e90d7)) (q (w 0x179c368860890db 0xa4a127c153049e 0x8c01d46098562 0xd941b684308047) (w 0xdb613e826286cb 0x21be0f881f50b6d 0x16ba438c61b0c55 0x160c2ba4873887a))) (q (q (w 0x21de18682f290eb 0x34243cc755001d 0x1a0c340487b8876 0x196243fc63310fb) (w 0x1a0c32d46598d6e 0x184a440c6050cb7 0x1b6433745d18ba2 0x188a441c67b0cdf)) (q (w 0x1b5430e45d58baa 0x17562ea86728c3b 0x3a3acc759001d 0x384071874b8e96) (w 0x1b7636e85c0910b 0x20da432c8650c31 0x174c3014837886e 0x183e36c860e910f))))) (q (q (q (q (w 0x12ec2da48898c56 0x1b3c334488b8972 0x199e36c86668cd3 0x1b7a446c747001d) (w 0x180e2e086030d6e 0x175c303488f841e 0x195e33486568c0f 0x22463c782b10fcd)) (q (w 0xcea449c187054d 0x199c33d489588f2 0x226616482a0912f 0x17b412885c90c15) (w 0x1f743aa816684a3 0x182e31c83308b93 0x1d5625c84bb0b6d 0x173e0a985cf0be1))) (q (q (w 0x4722f8c07d023d 0x160c2d5489b81d6 0x227e25d8572913b 0x3a450c05105f1) (w 0x1d1e3c487471136 0x48a451c87f0641 0xfe421748a581e6 0x5240a682a6914f)) (q (w 0x3bc07587589153 0x1f409148ab81e6 0x15ca457c0ef115b 0x3b408e48b18b06) (w 0x22d636c86529167 0x1b5433848b78cf6 0x22e62c185a68ce3 0x2c2300c6010c25)))) (q (q (q (w 0x2c6144841d0216 0x203c309c3e10fd9 0xc8441886d69177 0xc0439b46d78b82) (w 0xc043d948bd8f5a 0x1d0c00748bf8e7a 0x22a6454800e9183 0x15c23a8c751001d)) (q (w 0x44a461c4b50976 0x632462c47f0622 0x1a0c370418d8292 0x12dc25d85a88dc3) (w 0x232612d82a0918f 0xb4a465c5d30d69 0xc8a169c2d502ba 0xf5c23342d58446))) (q (q (w 0x1b3c35f48cd86ea 0x1aee36c86ba8d7f 0x1a7a467c1370239 0xe3a34fc31f1062) (w 0x20c623184670746 0x1fb211bc1a7046d 0xbca468c79102e6 0xb8a469c27d0506)) (q (w 0xa4a46ac31f10e2 0x91c0df82110c02 0x235e36885c28c03 0x23660a980010bce) (w 0x166a46dc1b90382 0x1dc37b48dd8af6 0x1af246fc0f31156 0x20f414946bd8daa)))))) (q (q (q (q (q (w 0x23860df8210907b 0x205a01cc3710071 0x17f419048e38562 0x8ec14e45fd841a) (w 0x170c00048e582d2 0x187434745c38b8a 0x1a3e443820a8b8b 0x239e15782b10e3d)) (q (w 0x62a474c87105c9 0x6fc3c3418b8292 0xac43b748eb8f6a 0x23be24387d491db) (w 0x1f5a478c4870f19 0x3cc23148f3890e 0x120c24387c891eb 0x23e612382e691ef))) (q (q (w 0x189247dc1730421 0xad42cd45d78bae 0x23f60b984c88c4b 0x12a60a784b50951) (w 0xa4a30ac5d30c29 0x12143e348ff8982 0x240e15883229203 0x194a482c4dd0b39)) (q (w 0x174c318465390aa 0x21562bc85b48ba7 0x1ad246ac30111a9 0xbec2dc45d38ba6) (w 0x14ac2da46b58af2 0x242612388d4920f 0x118444ac4771129 0x240624389009217)))) (q (q (q (w 0xa52486c4190b21 0x5cc30048899112 0x243e14085b88c03 0x24462b1852110a9) (w 0x16e2489c45d05e9 0x118a48ac4690af2 0x1adc352491781ea 0x16d235bc6210d4b)) (q (w 0x1a4a48cc5bb0516 0x185626482930c2a 0x16ec2da828b0b21 0x13242e288f88d27) (w 0x171624e8173037e 0x143248dc24705c5 0x1b54350491d837e 0x1b5624387508d43))) (q (q (w 0x1ade17286b70a15 0xbec48fc5210b75 0x248e2eb82e09243 0xbe2492c4870f45) (w 0x106c2dd492781e6 0x24ae24387ce9253 0x197a496c2b111e5 0x88c37e465f8da2)) (q (w 0x80c112892f8f06 0x2086410892e9263 0x119a497c6670d61 0x1b3c348493387ee) (w 0x24d602a811e8d23 0xcea49bc02b0865 0x3b40914939882e 0x24f60ad82d69277))))) (q (q (q (q (w 0x4fa49fc27f0625 0x2444284494188f6 0x250e2bc85a69223 0x169c2d581af09fd) (w 0x251e352850c928b 0xa844a4c1a10319 0x28c4a6c2a71297 0x1c1c007494f823a)) (q (w 0x254635985528e0f 0xcc400088d70c71 0x150c2a084a68c73 0x8f412288d891af) (w 0x5560aa800e92a7 0x15ca4aac075023d 0x97415349578936 0x256e12e82f892b3))) (q (q (w 0x16d24aec21d0ab1 0x103c230495f8832 0x1f6406d872e92c3 0x1bcc111877492c7) (w 0x129e25a84a692cb 0x1dd24b3c4870fa1 0x228c2494969890e 0x25ae1e884969147)) (q (w 0x10ba4b6c6830d71 0xe14232496f87ee 0x20dc218497188f2 0x25d620d857092e7) (w 0x25de27d84390b4d 0x25e62d381af0b55 0x25ee2198367085d 0x22a128c25102a5)))) (q (q (q (w 0x118a4bec3a7075a 0x15da4bfc4670746 0x954150498184ba 0x170441f859a84ab) (w 0x260e4208492907f 0x114c4c2c6710db5 0xdf431c49878b82 0x15c1c7498986ee)) (q (w 0x164202bc46308c2 0x15a24c5c2810ada 0x12424c6c50f05be 0x263e1e283b9116e) (w 0x26462148897092d 0x264e1f183d90c71 0x2656140828b05e1 0x19f626e867d0b39))) (q (q (w 0x24404680210075 0x115444184928077 0x265e09d81209107 0x15ca340c96d0d01) (w 0xf342a6496d84ba 0x39c08f44df89be 0x266e092831e9333 0x462432c8650529)) (q (w 0xeda4cec0750276 0x1dc24cfc497116e 0xf142a649a185f2 0x269609787249347) (w 0x125a4d3c1d512b5 0xf143c149a98786 0x1b8433549ab892e 0x1b6c2e046e18b82))))))) (q (q (q (q (q (q (w 0x11bc18687248db7 0x1c224d7c5b9135b 0xb1415249b181a6 0x11a44d749b38302) (w 0x190e3218330935f 0x264605e81331321 0x19aa4dac1250239 0x175c371466b8d06)) (q (w 0x26e62e082e7136f 0x137441d88350a99 0x186241ac77f0f06 0x4cc4c146198c6e) (w 0x162428885708c6f 0x1e0c1e288349377 0x26f61e28550906b 0x26ec4dfc52d0675))) (q (q (w 0x104c4a249bb8efa 0x1df4296833b081e 0x24bc21249c19376 0x1dd41e283450a9a) (w 0x14b419d83f10eee 0x1e0c4e0878709ba 0x26ec1eb85210efa 0x24be29584830efe)) (q (w 0x24bc3bc83f5137d 0x1702497c77d1376 0x19e4362485790ae 0x9dc198857f0c82) (w 0x15342cb859d0796 0x137435886cb09be 0x26fe26e84c29377 0x15ca4e0c1a70549)))) (q (q (q (w 0xcc24e1c58704ae 0x14fc497463d8c7a 0x27162c18570925f 0x11a44e3c8410921) (w 0x120c49785830b6a 0x27263c18775078a 0x242a4e5c5830b69 0x27243bc89cd870a)) (q (w 0x13fa4e4c77d0676 0x225c24841a5834a 0x190419848978852 0x273e24d85708c83) (w 0x149c36781eb12a1 0x165c41a86a90d9a 0x15c434385790da2 0x1d043b9849b0946))) (q (q (w 0x1374282855b0ef6 0x149e3c183c50efe 0x1244366c4690b69 0x1a342bc86d90cf6) (w 0x1dfc26e84c3108a 0x20d63c183c50906 0x20d4422c33d0865 0xe4c49787750a4e)) (q (w 0x27243c3877d0676 0xd14293883492a3 0xe4c3bf892f0eea 0x27343bb87790f0e) (w 0x27343bc89510efa 0x149e4e4877d0676 0x13ba4a8c1eb10b1 0x65e26184c9032e))))) (q (q (q (q (w 0x4840708077001d 0x47439286eb01c6 0x1d0c092812f026a 0x272615088ec8e87) (w 0x272a293c5390a4d 0x1df429c8945082e 0x16aa4e6c585125e 0x1a0c33949d1887e)) (q (w 0x1a0e4e685268ce7 0x17024e6c0f708cd 0x21443c149b7936e 0x162429349d38efe) (w 0x24bc20b85b493ab 0x1e1a293c9d50a4e 0x14e42b8849b106a 0x1dfc3ba8777068a))) (q (q (w 0x11a41e28490906b 0x19ec41a877908c2 0xd14261868d0db2 0x10bc3c1877709ba) (w 0x24bc29c851b0eea 0x126c34187870efe 0x25a429389d50ae2 0x1a0e4db82e28a4f)) (q (w 0xb82346c8410929 0x261422a46d98476 0xd141db48358b82 0x26161a288249083) (w 0x482293c53f0a4d 0xc8a4dbc11d009e 0xb943b849d5855e 0x8e0d1802293af)))) (q (q (q (w 0x9a20d1c14f094d 0x12ec2c84269829a 0x12ae0a784aa894f 0x75a133c14d04cd) (w 0x52c0ec41d78296 0x7760a581dc83b3 0x9aa0edc14b03b5 0x534132426b829a)) (q (w 0x98e0a6826284cb 0x14da0efc14b03bd 0x12dc27e45378972 0x13fe25b84fe89fb) (w 0x1402281c4b70a05 0x5341b64501896e 0x164625d890c86db 0x262a46bc14f11ad))) (q (q (w 0x50c0e3490d8976 0x13ae25784ea838f 0xd422bfc4b30afd 0xc9c1c14351864a) (w 0xe0619383808707 0x13b20e4c1430391 0x12bc27744ed895e 0x1606259858089df)) (q (w 0x5da126c1450499 0x12c429441778282 0xfb619483ec8a53 0xfaa1f4c32907d1) (w 0x50c0e243eb8652 0x5ee0a0817a838b 0xd3a0bcc14102f1 0xc941a6434f864a)))))) (q (q (q (q (q (w 0x12860a384a0869b 0x128a24fc147093d 0x19446244a3828e 0x93e0a2824e80cb) (w 0x2622462c14311b5 0x121c4cf48db864e 0x262e19489929313 0x220a44bc485112d)) (q (w 0x172c00048838906 0x17362e680008b97 0x54a000c5c70001 0x17a40a945c78bce) (w 0x17a62f581528bcf 0x54a2f5c5ed02a5 0x18ec19841538bde 0xcc631f83308bdb))) (q (q (w 0x17021b1c64d06c5 0x1b7c2e045ef8dc6 0xd8e36783628b83 0x191231dc6d10d0d) (w 0x1b442ed463f8da2 0x177e36885de8bb7 0x17e22f9c6d10be5 0x1b4c00045f98da2)) (q (w 0x179e36985e68003 0x17a22f6c6d30bd9 0x1b2431e45e98d92 0x17d635785f48c7b) (w 0xcc22f5c6af0bd5 0x19e42f043318d5e 0x191633c86488bc3 0x172a324c6790cc5)))) (q (q (q (w 0x19e432045cb8cf2 0x17de31485f68c83 0x1732306c6290c19 0x52400745cd8c52) (w 0x5660ac800e8293 0x3a0a7c14f001d 0x534007414b8296 0x55e0ab800e829b)) (q (w 0x3a314c74d001d 0x1da4007464d8eba 0x19e63b2800e8cc7 0x3a343c723001d) (w 0x1d8400746af8eda 0x3e374800e8d93 0x59a003c00702cd 0x340b3400b8016))) (q (q (w 0x59e19584a0801b 0x128a24fc32b093d 0x12b40b344a18656 0x127e256849e82cf) (w 0x12aa250c4ad0941 0x12d446b44a3896a 0x1b3e209890c8957 0x2102368c487131d)) (q (w 0x1c0a646d386f6 0xc0418f46df8016 0x138c27288488dc7 0x1c8e02a81da8dd3) (w 0x25323a6c949054d 0x7c40ed475d800a 0x2943b0c2f905e6 0x176431547658012))))) (q (q (q (q (w 0x1db62e985508ed3 0x15da420c41112e9 0x71246bc5730826 0x182c2fd85c301ba) (w 0xcfc0f3839f0c82 0x114c22c8043068e 0xee41db85090a1e 0x218c32c86a50ce6)) (q (w 0x1d043b9877b0b82 0x7f429b41c586f6 0xbca4a4c5b9121b 0xcfc31c497581ca) (w 0x126c284498f868e 0x267e05384009327 0xc824ecc05103b5 0x66c2e7476d8eda))) (q (q (w 0x27763b4832293b7 0x18be191862f0b39 0x2c00680071181 0x8ec1eb857493bf) (w 0x278e00280f893c3 0xa824abc23b12ad 0x8ec42949e584be 0x279e1fd843290a7)) (q (w 0x236a4f4c3570865 0x1da418f49eb87ce 0xaa415f89b093db 0x16d4290854c9363) (w 0xee4020845893df 0x27ce2bc856293e3 0x13aa4fac6410d35 0x4824fbc5e70d32)))) (q (q (q (w 0x3cc23249f980ee 0x3c407688c093f7 0x25264a485b49183 0x16342da49fd8b1a) (w 0xc8c2e9855293ff 0x1d76053875c9403 0xbca501c28b094d 0x10ca502c0d90476)) (q (w 0x280c2dd4a078052 0x24bc4864a038b6a 0x162423486cd0b72 0x271c486c77d0676) (w 0x28263c183c50f0a 0xee41a380431315 0xdec0e2850f104a 0x1a841e287410ef6))) (q (q (w 0x716431865b0db6 0x714505c53f0f01 0x190434481c582ce 0x165c24884e708d6) (w 0x1b74431883310fa 0x1e1c3b9877b0eee 0x283625e8775078a 0x642f6864706a1)) (q (w 0x165c41283b909ce 0x1b7443188330cb6 0x6a40444a0f878a 0xe44029800b011a) (w 0x16ec1d8858b0622 0x283a1c8c0610b6a 0x1e0c3b9877b08d6 0x1e1c4e984bd0726)))))))) (q (q (q (q (q (q (q (w 0x28463bc837b0842 0x19941a8832d07d5 0x10404e85cd0c96 0x209422984570032) (w 0x1b4433d88b50cde 0x1dcc1bd8a110922 0x28243c183c50e82 0x1e1c4e984bd0ef2)) (q (w 0x274c5068a0b0842 0x28241c987830f0e 0xee2196c7750ef2 0x20841bd808d00d6) (w 0xea42a88781043a 0x1b3429083af0a5a 0x196c43e86b10922 0x1e0c1e288630bb2))) (q (q (w 0xfae1eb842c811b 0x282419685790119 0x1baa196c7790eea 0x1b4c1df83c70722) (w 0x11bc392853b0efe 0x1de43ba877d08d2 0xef21c8c5310f02 0xd1408f864b80d6)) (q (w 0x115c06c853b0efe 0x19c43bc837b0722 0x1e04431865b0db6 0xd0c21243918eea) (w 0x18ec1eb864102ce 0xae42e3857102a6 0x143428481bb0936 0x1b344d785210ee2)))) (q (q (q (w 0x1d043b9877b08da 0x12f427543438f0a 0x17b42b886990346 0x114c1b083c107ae) (w 0x101c2c483430922 0x165c0ce83910676 0x20cc33886a110fa 0x1b6c431883f0cd2)) (q (w 0x1df43c0837b0dba 0x1de43ba87730ef6 0x1e1c29c85470f0a 0x3744c743438eee) (w 0x8ec1eb82e3084a 0x70c24d88d70ae2 0xbec28685090676 0x16e429085310ee2))) (q (q (w 0x11b420686cd135e 0x1dcc3bd877d08d2 0xe461bd85790e82 0x143c28481e70a51) (w 0x18f424d86ab0cdf 0xf641e183c10ae2 0xe44229849107ae 0x19a433886a110fa)) (q (w 0x1b7436d88630bae 0x1dcc3bd837b0bde 0x1e021c8c5790a8e 0xd0c1c886d18a72) (w 0x1e143bc87750eee 0x1b3441488ec8687 0x264a1c8c2a90a62 0xfc436685710a42))))) (q (q (q (q (w 0x1df41c8833b0b12 0x114c1eb842e8723 0x20fc33886a10722 0x277a1c8c37b0db6) (w 0x4bc45148298efa 0x1b441c88784931f 0x68c2b843918f0e 0x14c419d83f10a76)) (q (w 0x1df423486cd120e 0xf5c1bd84529327 0x14e4338842f0f02 0x264e3ba89930db6) (w 0x264a4efc53b0345 0xcb41a183910af2 0xcb63c287790eea 0xe4623489ad0b75))) (q (q (w 0x159c154823b1391 0x1b7435f8855107e 0x11c04a85cc9327 0x26b61bd850d08b2) (w 0x25c46d89f10b99 0x14844d6849f0ad2 0x190432186891326 0xd1c234846d08d6)) (q (w 0x109c2488345067e 0x1a8432d887d084a 0x218c33486bf0ce2 0x1e0c1e286dd0db6) (w 0x1dd43a087730ef6 0x27263bb899387c2 0xd1c23689ad0c85 0x10942138453067e)))) (q (q (q (w 0x1b6c33486710d42 0x1e04203837b0dba 0x1484298852b0676 0x1d043b9877b0efa) (w 0x107c4d8883e935b 0x26c63668a0310aa 0xf844d6855b08d2 0x261a4d6c7750f0e)) (q (w 0xecc248498786f6 0x19c443e842508a6 0x1b7436d88630cd2 0xf844e489ad13e3) (w 0x26b63c387750eee 0x20941a8c01906a1 0xb924e4c3c50772 0x54c3b882fb03c6))) (q (q (w 0x15e42be89af0b72 0x26be23487410ef6 0x127c4d7844b0ac5 0x1a244e4837b089e) (w 0x139c2f686410c8e 0x15342a884dd09d2 0x11ac23687730ef6 0x1afc2f785d7078a)) (q (w 0x1ac4431865b0dba 0x14844d849af8bb2 0x10843c3855b135e 0x14ec3bf49c988d2) (w 0x1484284849d1413 0x156c4d84a0d86f6 0x1e024d8c4690f0e 0x26c4508c52b141a)))))) (q (q (q (q (q (w 0x27243c186db0d42 0x271a4d6c9ad0eea 0x67427549b1878a 0x12742ae883f0b2e) (w 0x1aac33786dd1066 0xf742f6863d0d32 0x1b6c350837b130e 0x12441e183c10da2)) (q (w 0x1dcc3bd886310fa 0x1e1c4d8878309d7 0xcb43ba89ad0abb 0x11fc19d432d8ef2) (w 0x1ac08d466f88fa 0x26b64d887828da3 0x26ba4e3c5cf0d59 0x1dd43c187871326))) (q (q (w 0x1b3420c8a029327 0x11a42ad89930a42 0x26ec2bc8a0e9327 0x1dcc3bd85d9011a) (w 0x24bc3c0837b0f06 0x1e1421087870a42 0x26ee1bd8a0a935f 0x11b43b9877b141e)) (q (w 0x15e44e984bd08d6 0x110c21089af0d9a 0x264c3c2890d066e 0x1e0c4d6846d08d6) (w 0x2832486c7750f0e 0x14ac3c086db0d42 0x13ae2a384ea9327 0x1e1a4afc41712bd)))) (q (q (q (w 0x273c28444eb89d6 0x103c1bd86db0d42 0x14c43c0833b0b12 0x26b63be8521125e) (w 0x10cc08d833d0c95 0x261c22b83d701b2 0x196c29c878106f6 0x110c36d88630ce2)) (q (w 0x13ac3c289ad12be 0x1de4196890d0eea 0x264c4af8a0289d7 0x1a7c284464b8ab6) (w 0x1c2424d8133057e 0xd0c3be88370ae2 0x162420785b905f6 0x14c43c0833b06f6))) (q (q (w 0x1e1c3be8521125e 0xd0e3c287790eea 0x54c15081bb0db1 0xae42cb84e30c82) (w 0x175c41982a911da 0x1e042f786dd107e 0x14ec29c818f0efe 0x162c17d83111052)) (q (w 0x1b342dd87710af2 0x192c3c283430722 0x11b4235846f0e4a 0xcb448684eb08d2) (w 0x1e1c3a087730ef6 0x1162196c7790eea 0x4cc18f4343931a 0x15f415c883e89d7))))) (q (q (q (q (w 0x139c114864102a6 0xf142a6855109d2 0x11ac23685c11196 0x1a7e224832c8c97) (w 0x192a36cc125092d 0xcd42ad8a030a42 0x218c43e86d90d3e 0x1e1c4d88469078a)) (q (w 0x192e3bd87730e82 0x257c34fc413085d 0x1df450886930b6a 0xd14504490d8ab6) (w 0x24343bb83e1084a 0x218c36d866b0d42 0x192c3c1855d08d2 0xee41a883b68abb))) (q (q (w 0x192e29c878286a3 0x1d0c4c1490d9362 0x115c02083bc8e87 0x132400d88db0b86) (w 0x182c34484a10852 0x21f424883c10c82 0x19a434886710cb6 0xf8c36e86db10c6)) (q (w 0x1dfc1a289f107b2 0x10a400a83bc91b7 0x87436b4347868e 0x1dfc4dd8350931b) (w 0x191c3c183c50842 0x264e3b9877b0bda 0x9de2ce82770afd 0x1b0c4c984dd1076)))) (q (q (q (w 0x1b64196835b0662 0x218c419865b10fa 0x1dec3c183c50dba 0x11b422487870ee6) (w 0x1b662ae874308d6 0x1b624c9c3f10ae1 0x16244c949ad8a76 0x9de13b85969327)) (q (w 0x20fc2bf827b063d 0x35a4d7c5ef0c6a 0x1c2421d813d006e 0x26bc4e4c2a9057e) (w 0xedc1e3848f0dd6 0xcc43618277097e 0x14244c9833b06b6 0x14c43c081a306f6))) (q (q (w 0x1dec3be85210a56 0x11ac23687850ee6 0x1b74419846f0e4a 0x218c32d86db0d42) (w 0x272437549af8efe 0x1e1c0928135065a 0x27261df895c865b 0x136c19684970642)) (q (w 0xbec2bc883f0b2e 0x21f44d785bb0d9a 0x1b7443186351066 0x1e1c36c89ad0bde) (w 0x11bc39284690892 0x2092196c55d0e86 0x1dfa36cc4250896 0x1dec3208689038a))))))) (q (q (q (q (q (q (w 0x1b6419f83450ee6 0x1b7443186690cb6 0x1e0a0e2c46b08da 0xcb43bb81c51412) (w 0x1e024d6c55d0e86 0x26be290852b0a1a 0x16ec1c882fb13ad 0xf0c4c58043135e)) (q (w 0x11341a383b7077a 0x1a8432d84250896 0x1b6c43185d70cd2 0x26b41a285ef0dba) (w 0xcb43bb81c50f06 0x11b423487410ef6 0x15ca0e2c55d0e86 0x157612b832d8b16))) (q (q (w 0x26b6295853100ad 0x654009829102ed 0xd8c1dd84c70b3a 0x17d419883c309c6) (w 0x20cc34887730ef6 0x11a44d687788027 0x1b74334842507ae 0xe5c1db4177868a)) (q (w 0x14e402b41958736 0xcc650183370523 0xedc02280150b99 0x156c19843638776) (w 0x654009866107da 0xf5c204809902ee 0x19a432d84250852 0x1e1c1a286dd10c6)))) (q (q (q (w 0x1ddc23481c50ef2 0xc1415e81528027 0x20a4190832304da 0x1d043bd821d046a) (w 0x10a404c83ec82ef 0xf941b14195884a 0x18f419f84250852 0x138e23a86750cee)) (q (w 0x2641f683630cc9 0x28221f6c4250852 0xe941c740138026 0x19861e186408beb) (w 0x19961e1833f07d9 0x19de092806b1331 0xcc42da84131405 0x5de11981768663))) (q (q (w 0xe7c4d7c31b0aa1 0x1dec09784e2939f 0x20a2271c7410ee6 0x19dc1dc49d7861e) (w 0x282623983970e4a 0x1b74334877909c6 0x218c43e84970cb6 0x19d423a44e3878a)) (q (w 0x4bc4e784758c7a 0x1dec09784748ceb 0xf5c2b849cf8ee6 0x199450489ce9417) (w 0x19a43a0877309c6 0x21f424b865b0dba 0x4c3c183c510c6 0x138e0e287790eee))))) (q (q (q (q (w 0x23b40c488c108c9 0xdd415488ed054a 0x274c41f86770772 0x138c238840d0e4a) (w 0x218c32d887d092e 0x1e1c0098783078a 0x4e23481c50ef2 0xeec1db80450705)) (q (w 0xd54019802c8707 0x13240b488c100ee 0x125c1e383b30dd6 0xde42328475025e) (w 0x158c284857b06ea 0xd6c29d877f093a 0x15c1eb83ef0676 0x148429585310f02))) (q (q (w 0x1dcc3bd877d0662 0x1a4400984690f0e 0x1b6c35086dd0d7e 0x7143bc886310fa) (w 0x139c33a40338ab6 0x1dcc3bd883f0b2e 0x170446586dd1066 0xcc6431887d092e)) (q (w 0x54c26e864506a1 0x4bc23a83970452 0x15342a884e909ce 0xcc42be88550a42) (w 0x11a43a087730ef6 0x125c2e088cb0cb6 0xcc6431887d078a 0x23745018521135d)))) (q (q (q (w 0xf1424b8331080e 0x1e1c2ad80330f06 0x20cc009842108d2 0x232c431887d0dba) (w 0x1562019c1c50b82 0x14e402b853102ee 0x1904362827709b6 0x11a43b9877b08ea)) (q (w 0x39c39241778ef2 0x1bac0bb84710663 0xf041e3848f0f06 0x1e1c1df83c3078a) (w 0x1e141fb846908c6 0x21141db41778ef2 0xfdc230837502ee 0x20cc32d80330f0a))) (q (q (w 0x17bc36e88630c6a 0x7143bc801308d2 0x154c1cf89508027 0xe5c28440338a9a) (w 0x173c34e4177873e 0xcc60978330838b 0x124a009c0130e85 0xe5e18f835190fe)) (q (w 0x75a271c3530861 0xe24232464583e2 0x19d6180898e8ccb 0x99a33bc3570861) (w 0xbe43a1c2f504fe 0x192e1e2864a908b 0x23062c582590ae5 0x23b623280a50805)))))) (q (q (q (q (q (w 0x10924a8c0a30541 0xf5c212498f868a 0x1d960538764935f 0x11924e7c3d70acd) (w 0x2405289d3871e 0xc7a504c0570806 0xee2506c83f0d6a 0x39c23283750da2)) (q (w 0x494507c12f0e4a 0x284e1aa84309423 0x218c43e85391355 0x1e0c1e28a109357) (w 0x26ac2e086590a72 0xf1434649ab8ef2 0x192c09784949423 0x11ec392886310fa))) (q (q (w 0x26ae3bc89ab08d2 0x4724fac9f509d9 0x285e0738a158272 0x15c50cc5310b69) (w 0x15a42b283d70af2 0xf5c1ba89109437 0x1b8a488c46308ca 0x91c3b782a10552)) (q (w 0x1c9448880f30ee2 0x18d450d823b142e 0x1b6c2f786bf0d42 0x14ec3bf849d0dba) (w 0xf141e387830dd6 0x9f41344a178f02 0x62450dc2a7054a 0x287e43e8496943b)))) (q (q (q (w 0x1de43c28a171085 0x1e0c1e28a0e942f 0x4942e086590a76 0x1a841988910941f) (w 0x127436e86db0d7e 0x1e1450b8a0f0efe 0xcc64d587810ef2 0x26ae1a984390861)) (q (w 0x4bc507c4691305 0x1de4198847b0e4a 0x10e421a833a8663 0x288602a81d6942f) (w 0x288e220843f0675 0x20b620b83a71059 0x20a2476c8ed08c1 0x66c4fa4a258506))) (q (q (w 0x136c2cf89ee93eb 0x163c16185a893df 0x14bc18585ba944f 0x163c18485b89453) (w 0x1c244c8876e9457 0x147a4c8c2cd058e 0x25c429685bb05da 0x28c1334a2d870a)) (q (w 0x20a2517c2f105ea 0x14fc25449919322 0x158a519ca2d1463 0x209251ac6dd0d7e) (w 0xf5c228842d067a 0x28de12d82a688a3 0x16ea51cc2c30b55 0x275a51dc52f0622))))) (q (q (q (q (w 0x20a24ebc5b912f2 0x136c2d78a27058e 0x28f6290852f0a9a 0x159251fc2c70b5d) (w 0xc7c0a9827111fe 0xb3438481330452 0x190426d85af0552 0x137c2a8854d0ede)) (q (w 0x1dcc3bd8521147a 0x14e43c1818f0e82 0x17e40e382e4831f 0x2094354837d089e) (w 0xcc2a68341103e 0xaa411485af09b6 0x1dcc3bd831f0642 0xce1e2846b08da))) (q (q (w 0x1bac166803501ad 0x49409981350e12 0x16ec3b882fb0066 0x1e0c1e2818f0722) (w 0x15e42c788290a72 0x11bc3928a3b13ae 0x1414234846d08d6 0x1764358862b0026)) (q (w 0x1afc2e888630cb6 0xcc436d861d0dba 0x243429f877f0f0a 0x1c2405e876e8067) (w 0x71e1ba851e831f 0x63e16382cd031d 0x137e18783111051 0x11a423787250b76)))) (q (q (q (w 0x153429089b10dd7 0x13c427a8783078a 0x176435884db0026 0x1732486c33111ff) (w 0x1dc41a181c307ce 0x11b423583910c86 0x143c3a087730ef6 0x261a0e1c5090a42)) (q (w 0xd043bb81c307d6 0x130c19e83450692 0x1a84486877f093a 0x1b6c33986910d7e) (w 0xdec3c288630dba 0x136c19880330f02 0x115c22884528687 0x15341af89f487d7))) (q (q (w 0x1e0c1e288250aa2 0x1dcc3bd85210a76 0x1362228c4bd0b26 0x209419e86eb0342) (w 0x16bc228853b0f06 0x1c22228c46b08da 0x1dbc16486eb89d6 0xaa42b282db048e)) (q (w 0x1dc42d385af0af2 0x142428785210722 0x1a84228877f093a 0x18ac358865b0d7e) (w 0x176443186dd0db6 0x1e041bd84a30f0a 0xd0c00983310066 0x114629d87828723))))))))) (q (q (q (q (q (q (q (q (w 0x19cc1f0877707d6 0x1e1443189870cb6 0xcc4019878106f6 0xb7c4d043eb8722) (w 0x169c2bc85650476 0x115c28780d9036a 0x1b6c33986bf0d42 0x1dfc24e88630dba)) (q (w 0x4c1a1839107d6 0xcc3c0837b0f0a 0xf744f540338662 0x1c9426f85b88687) (w 0xa921c8c46908de 0x26d424b43eb8306 0x11643c180d9078a 0x19ec3bb83e10a76))) (q (q (w 0xcc443186730bb2 0x4cc24b47718f0a 0x14ec3c183c5121b 0x19ec3b8843d0e12) (w 0x26ec00980330bb2 0xb1c1f547718662 0x263e1f0898e87d7 0x176433d864b1219)) (q (w 0x263c3bb843d0e12 0x1dc43bf88630cd6 0xcc00987850662 0x10f431b8708921b) (w 0x218c335898f0eee 0x1e1419887710efe 0x70a019c0130066 0x12741bd83490682)))) (q (q (q (w 0xf0c00b81c28683 0xd041db83bd0992 0x1e041bd849d0066 0x1a4435f86a1121a) (w 0x1b7436d865b0ce6 0xcc43b8877f10c6 0x36408e40338f0a 0xcc6370898e8387)) (q (w 0x272a1a0c5871471 0x1df44978771912a 0x24be1198558921b 0x1b3636685310a89) (w 0x16da4d0c1fd0b71 0x137c4d249bb8a42 0xeac1d28460934b 0x275c23c89ca93af))) (q (q (w 0x287a4f5c3f7142e 0x27bc39286b9025e 0x13d43c184df078a 0xe9c19d44df89e2) (w 0x27be12e82f28d73 0x149c29f835b11b5 0x1d043b9877b0a0a 0x27c41eb80330ab6)) (q (w 0xd144d785708a4f 0x15d23bdc77f0346 0x260a46dc58704b2 0x11a423f87250252) (w 0x10f429687091396 0xcc009877d142e 0x196c33586d88e4b 0x1dfc1a288630a4e))))) (q (q (q (q (w 0x1b6639287770a7e 0x1b6423489070f05 0xcc00985830a4e 0xe0a293c7250eee) (w 0xd8c1f68651065e 0x19ec05b88b50cce 0x2642197c491112e 0x272c2dc852f0506)) (q (w 0x1dfc1a2832f08d2 0x192c38485a90a7e 0x1de4486844106de 0x141439287770a4e) (w 0x160c2ad87410ee6 0x1142197c0330026 0xbec4cd43639362 0x11a429d85b9011a))) (q (q (w 0x23fc2d482a906c6 0x18ac01980130b06 0x1b344c3408d8bb2 0x2340d1857107ae) (w 0x4c2c1877d142e 0x23619787810066 0x16e416682fb0dd5 0xaa41b184690722)) (q (w 0x4c2c188ff0b52 0x1dec2ec862b0066 0x218c335808d0eee 0xcbc01980130b06) (w 0xe0e07982f4811b 0x199c14a89e1084d 0x4cc18f862b0c1e 0x63c16387090ede)))) (q (q (q (w 0xaa41418829059a 0xbec0fe84df0b52 0xd8c23489cb0b72 0x1de44f587770b06) (w 0x1df40098033011a 0xf5c3708424831f 0x1dfc0d183450ae2 0x1de44f58777031e)) (q (w 0x1df42c1832f011a 0x26ea046c0130066 0x1ac424a854d134a 0xc34240418f8cf6) (w 0xcbe2c189cb0b6e 0x25e41e285d9031d 0x2342c185a709b6 0x16da0c7c0130066))) (q (q (w 0x282c4c343638a66 0x1e0c27887810346 0x2342c185a7031e 0x272a1c8c0130066) (w 0xfd444a833b0a62 0xfb41c8877887db 0x13dc29c81a30ae2 0x1df40c7878309e2)) (q (w 0xcc04685830b4e 0x7f4512418f8026 0x63c23489cb0b72 0x2342c189790b56) (w 0x15ca009c0130066 0x172a019c571133e 0x6ac27f408d812a 0xcd42c68944831f)))))) (q (q (q (q (q (w 0xe4629785b68357 0xcea1fac9fd0675 0xd3a228c89513fe 0xd3e2138425003a) (w 0x120226fc5ed0c8d 0x8ac2e74527866a 0x5bc26242298452 0x157c14a454d89ca)) (q (w 0x9be137824e8abf 0x10ba325c1250241 0xcdc221465187f6 0x98417c44438666) (w 0x1b66427859c8d9b 0x1012370c681092d 0x15e42b346eb881e 0xcdc2988a028e13))) (q (q (w 0x13d416685ae8e4b 0x1de619b85368e83 0x125c2ce854b0645 0x176443e88330c56) (w 0x109a2a5c8630dba 0xf84212477b87c2 0x4e00987748efb 0x190a2eac5d505c9)) (q (w 0x936139824d0c1a 0x169a306c58f0b55 0xb923bfc5b5105a 0x36c22a47818bae) (w 0x171c2fc81c88f07 0x11bc18687268bf3 0x213e0e882f49053 0x1e7a44bc0e11119)))) (q (q (q (w 0x74c17c48ff857e 0x225e0718896921b 0x93a4c8c1d505f1 0xafc1cb499b8136) (w 0x87c11085c6872f 0x26961ce8528933f 0xc7a33ac46f0ce9 0x54a4d7c2fd056e)) (q (w 0xbe24f0c21f0442 0x22324f8c2f504fe 0x27d63ca800d0016 0x173a4fec3c70dd9) (w 0x3a417a49ff857a 0x282e13f85b881d3 0x15c24fac00713e9 0xbd250fc419081e))) (q (q (w 0x103c2004a25861a 0x28f62bc85be9473 0x16e2520c2bf0b35 0x11a42dc4a43861e) (w 0x291e45b83b8948b 0xbca4fac79513e9 0x13743174a4984c2 0xdcc01d462f844a)) (q (w 0x15ca01dc0910362 0xbc2525c2590b0e 0x27f2526c2f50146 0x27f63b7878d00f6) (w 0x215636088550ac5 0x16ec2eb82fb05c9 0x1afc4f9485590aa 0x142c17d86a30b72))))) (q (q (q (q (w 0x225423146a38d6e 0x27ce0b4820e8d6f 0x244635086bd1221 0x27ca2d6c5790b59) (w 0xa0413349f38c0e 0x29462d882f4949f 0x118a327c5e90c9d 0x181c1064a53882e)) (q (w 0x294e529833a94ab 0x10cc21783670d6d 0x23a6474832094af 0x98a52cc6eb0861) (w 0x296e2bb85710502 0x1f403f88b30da9 0xd6252ec8f70242 0x10cc2178a5f86ce))) (q (q (w 0x1b54531c3f914c3 0x23dc2a1807d00fe 0xa042bb4a659202 0x2362533c3f70ae2) (w 0xd5444a4a6983ca 0xf5c2bc84330b72 0x29ae24e85690aca 0xfdc53382630aed)) (q (w 0xd54065844694cf 0x10cc21784190b46 0xa9413483f70ae2 0x1afc5354a6d854e) (w 0x7c412388f90c3e 0x24ac4b381dd11de 0x12ac2a1854114ce 0x14001828d0f9a)))) (q (q (q (w 0x48c07987a301b2 0x23dc03f84850f8e 0xb8a535c1b5090e 0x15a436085d70602) (w 0x1b06123893707ae 0x1cb407983010f45 0x23dc03f812301ce 0x18ac1904a6f890e)) (q (w 0x87453782e30c36 0x127412386c10436 0x299c495896711de 0x12ac2a1854114d6) (w 0x3cc07387a30e5a 0x1403f812301b2 0x23dc24284870f8e 0x1b061468a5d024a))) (q (q (w 0x24ec3a880f10245 0x121c47b86c114ca 0x29ae0e888448d83 0x23dc07880ed0da9) (w 0x25fe4bf8a5294df 0xa9c152827d14d9 0x48c0798a6f030a 0x23dc2558a651276)) (q (w 0x1f1c36088f114ba 0xa92360c485090e 0x4cc3894a53830e 0x29960df820a94bb) (w 0xb944f081bd0b95 0x8f431a85d7063a 0x132430a8697048a 0xa9c478461582e6))))))) (q (q (q (q (q (q (w 0x186c171823b048e 0xc841fb88ef0c56 0x4bc18089650866 0x1cb403b80270052) (w 0x3cc0738a6f0f46 0x1b043e3811d01b2 0x186e243848511ee 0xcf41ab86151255)) (q (w 0xfdc53384330936 0x23c4008890911de 0x186c09046158602 0x2426078811e8c37) (w 0x5740d082690541 0x2352536ca1b031a 0xa9c152823b0552 0x5b446c48d5824a))) (q (q (w 0xeac2404a7182ea 0xbac539c5b90b6e 0x91c2b34a758ae6 0xc9426f834c94ef) (w 0x137e35e8566869b 0xa4a53cc6070415 0x8944ea4a7b848e 0xcac25688d893ab)) (q (w 0x29f624387cc91b3 0x29fe1b783690861 0xc0438781370e59 0x89409289d50642) (w 0xb41ab892a9503 0x1b044b4816902e6 0x2a1653388ee9507 0x186a543c53912cd)))) (q (q (q (w 0x9fc48748d591aa 0xb0c31788f2921f 0x1b044b4861b024a 0x1b042a24a898552) (w 0x14540f885ba9517 0x282a546c6c103ae 0x285c54482a10d9e 0x147c297852d000e)) (q (w 0x24ac0c08a7d151a 0x2a2c3e9802b0862 0x62449b83f70952 0x23dc24387a311aa) (w 0x1a8c29088549417 0x14e44b381bf093a 0x11741fb88ef1416 0x24dc49583d708be))) (q (q (w 0x1b044b488d50312 0x1e8c0788a6f01b2 0x39c243872d01e6 0x24aa351c8f70246) (w 0x1afc2b4849d0a76 0x25a40df88f90c3e 0x23bc54382470d82 0x187e47b83d707ee)) (q (w 0x259c0d185c51509 0xcf41ab892b0a72 0x25a447b861f0866 0x23c424387a30d82) (w 0x24b441e89048b8b 0x89c347461f91e6 0x25f447c86f30c42 0x11840da81d703de))))) (q (q (q (q (w 0x285c4eb83850a3e 0x23bc25482470c3e 0x29f4360896911ee 0x2a020f7c92b0f46) (w 0x126c26486970c6a 0x2a2c54181ef14ce 0xcf41ab80251256 0x25a430d8433085e)) (q (w 0x17143e980f10d82 0x3cc35187a311e2 0x48c06c8a6f11ee 0x14b428f41ef890e) (w 0x12a40c5815b03ae 0xec4043803c8317 0x147c0eb81f302b6 0x10e40c5802d0a5a))) (q (q (w 0x1b042158a17087a 0x117c0788a7d0c36 0x1a8c2e28a8b08ba 0x48c06c80f314de) (w 0x23dc0f783f70952 0x16ec322851e805b 0x10c41aa833b0a5a 0xfbc22e8a7d005a)) (q (w 0x171454583f70952 0x7bc22f80d914de 0x48c07980f10d46 0x1852016c6c111ee) (w 0x12f4016803d925a 0x1b044b4861b024a 0x1cb43a787b70f96 0x1e8c06c8a6f01ce)))) (q (q (q (w 0x23dc09180f3090e 0xf2016c6a311e2 0x1b044b4861b024a 0x1cb43a787b70f96) (w 0x121c3d180d901ce 0x1a8c47888f701e6 0x185201ec12314de 0x23dc30d8125055e)) (q (w 0x1c3c47886c112d2 0x24ac33b803d087a 0x1e8c39686a3005a 0x121c3e587b70e9e) (w 0x36453780f301ce 0x23dc49d88f70246 0xf624387d2805b 0x1af428788cd0ad1))) (q (q (w 0x127447d85ff0d42 0x10bc0148a5e810f 0x9c50d418b8866 0x187c01e41d794da) (w 0x24b430089670a72 0x25a4495817300d6 0xfe40eb88f1048e 0x62c1fb88ef0d82)) (q (w 0x7be49288f7005a 0x285c2b38a7f1285 0x18444b886bd0676 0x1ac300829312ce) (w 0xfbc1eb8a7d022e 0x91c4b4892b02e6 0x1b041fc81d711e2 0x186c0c583f711de)))))) (q (q (q (q (q (w 0x7bc49288f7005a 0x285c53f85ae83e7 0x6fc04343b18676 0xaa41d8897112ce) (w 0x23c412381ef03e6 0x45c035892503ae 0x24ac53e86c112d2 0xfdc47783f907de)) (q (w 0x23dc016861b0316 0xc842438964810f 0x18b417d86d500ee 0x119448885bb00a6) (w 0x45c09284790a62 0x7be30d88f70d82 0x14c0288a5108c9 0x10c42d380290daa))) (q (q (w 0x45c19d8a1714fe 0x62c1fc83ef14fa 0x21c47b802d0c36 0x151424e81ee83e7) (w 0x1b040f9897112ce 0x23bc1fc892b022e 0xb430d818b07ee 0x1c942a241ef91ee)) (q (w 0x1b0408b897108f2 0xb430d818b07ee 0x11920f9c1ef11ee 0xa41c789731282) (w 0xb408b800300ee 0x7cc47b8a7d0c36 0x145436785b68763 0x2122215c2f505e6)))) (q (q (q (w 0x79c1ce857b0afa 0x154c2b3816d0962 0x8ec10788270a9e 0x20e441786bb1196) (w 0x6d4315863105f2 0x8942fe83210286 0x1374545842b05f6 0x45c0358125007a)) (q (w 0xf5c49586c112d2 0x23cc04383f711de 0x7cc19d835b03de 0x23dc0c583ef14fa) (w 0x3520f7c61b005a 0x2c41b82370352 0x9fc185813f0ab2 0xbd423d80b10b66))) (q (q (w 0x14c028846505f2 0x1b041d886d500ea 0x14e404383f9022e 0xcec53f836503de) (w 0x62c1f78a7d03e6 0x21e30d802d11ee 0x25fa058c4870de5 0x356219842f06a6)) (q (w 0x12620d4c53b010d 0x5a4107860510fa 0x225453f835309b2 0x89c53e806b024a) (w 0x2c41e886c112d2 0x11a40d4803d00ea 0x21c29f84a308ca 0x23dc08b80531266))))) (q (q (q (q (w 0x16d201ec61b005a 0x11941d28a030b3e 0x136453f833b112a 0x19dc01480270946) (w 0xfbc1fc86d50a7e 0x21c01e80d507ee 0xb408b88f714fa 0x29fc27e402d8c36)) (q (w 0x39c23d8464807b 0x100c2088464810f 0x247c28640b1939a 0x6a6208840281ab) (w 0x82a016c02d1201 0x12743f741ef82d2 0x89e24e856483e7 0x98a11bc58312d9))) (q (q (w 0xe8c13f851f05d2 0xd4e29685b50b6e 0x16dc22d82e90a3d 0x16cc489435b8b6a) (w 0x16e41758464874b 0xd6c2898515074a 0xdbc01985a906da 0x29c1a9833b142e)) (q (w 0x287c2c185730ae2 0x98c1ad832e874b 0x287c1d281650972 0x15cc2b880a706a6) (w 0xc2c2db432f8b06 0x9f425b86df0a5e 0x16ac4bc85a706da 0x15cc2b880a7065e)))) (q (q (q (w 0xd141dd432f8b06 0xf14523849686a7 0xe96112854e86b7 0x198a1d8c9230bdd) (w 0xfbe402800b000e 0x1eac00580070e95 0x116e03f81208857 0x16ea215c00d0855)) (q (w 0x3bc17a445f88d2 0x1174208840488c3 0x16dc20d84a68933 0x61415344fd8b76) (w 0x145607581228a27 0x10bc2e2c0cb0241 0x17fe14182f08bfb 0x28ba300c13b13f1))) (q (q (w 0x104420046058616 0x185649484a68c23 0x76c1d5853d0a6d 0x186e43785b90b6e) (w 0x7d429b853d03b5 0x186c19b841b0b76 0x186e03f821a83eb 0xa9a30fc9a10b69)) (q (w 0x14fc25146218146 0x9f42ff44d989b2 0x69c0d0821a8bff 0xf1c1e887d28c5b) (w 0x9c2e284308c8b 0xbbc0a582a70056 0x3e2347c05501d6 0x9a409b85fd07ee)))))))) (q (q (q (q (q (q (q (w 0x14289845b00fe 0x12ac2b946978582 0x10bc2d185708d47 0x1b0623787288d77) (w 0x298222fc52108bd 0xdec1dc46d58a86 0x20f6070811c905f 0x3a42ac3fb14c1)) (q (w 0x21be03f807b00fa 0x233649b802b14b1 0xbe246ac07f0245 0x1dc45448ef814e) (w 0x20409148f180ea 0x23de29c89de91e7 0x1e5a47cc5830b6d 0xddc4c548fb893a))) (q (q (w 0x84c2ff437786fa 0x14de1d5853686fb 0x20922ffc30905e1 0x14dc2dc49018cb2) (w 0x1e410d45378b6e 0x1ae203cc23102fe 0xc2c17842318836 0x16ac1b781a48d73)) (q (w 0xd140cb49058b52 0x24461e28494832f 0x894489c4dd0a9d 0x249601b80d09247) (w 0x195e2128657076d 0x16ea074c30d01d1 0xee2118c5b70462 0x122c1bd88630cb6)))) (q (q (q (w 0x156429d85009253 0x24b601686369257 0x16da4a0c02d0ed1 0x4bc4c149438a56) (w 0x25a61bd845692cf 0xd624bfc3d50675 0x262e2028431000a 0x16940d7836f0a05)) (q (w 0x140e0df850a835f 0x16fa2d2c881041d 0x27724d0c66f0622 0x17024e6c133055e) (w 0xa92426c49d109a 0x188408e49df8292 0x15b405382688c43 0x3c40a44a0b8502))) (q (q (w 0xebc0334a4781da 0x3bc07588a880cf 0x154252fc12314a3 0x299e3588469123e) (w 0xebc03083130b75 0xccc19b844494df 0x1266052849894fb 0x1b7a0d2c4b70349)) (q (w 0x12243bd46df801a 0x1b4e24586d28ef7 0x23624c7c48b131d 0xce40d548d9828e) (w 0x28760028a1c8357 0x2412198c48b0661 0x58c4d04905918e 0xd1e24683469343))))) (q (q (q (q (w 0x1ba2538c14114e1 0x123432b46e9895e 0x29be0318a6e8caf 0x24423bec4890ef9) (w 0x11e45164911890e 0x19d62418674945b 0x29aa1adc48706b5 0x121c4d84a6b8012)) (q (w 0x261e24589869363 0x28ca1cbc133072d 0xc34b4a3388f2 0x29be1d68a6e8d2f) (w 0xeea540c3010dad 0x12141a283c700da 0x10ae3d5842a890b 0x118a541c1851435))) (q (q (w 0x12742624a8588d2 0x278e00189e2950f 0x21f42494a898246 0x1b9c1e3872c9517) (w 0x2a3e1a284c6951b 0x632548c0a304d1 0x10c2549c269000a 0x160c2d44a9586b2)) (q (w 0x24160c38904952f 0x48c15082811521 0x241648282a49523 0x26dc54cc07f0cf1) (w 0x254408e4a9b8242 0x13b60e284ec953b 0x52254fc1d70245 0x16a2550c2a5030a)))) (q (q (q (w 0x343574aa38516 0x202640480070016 0xa82552c37b0a1d 0x1c8c1794aa784ae) (w 0x2aa629985ba8e47 0xd8a555c3e10ac5 0xbc230ac5330c2a 0x53a14dc21b0536)) (q (w 0x12d4003800b001a 0x2abe12986de955b 0x189a558c00d0291 0x28c428f46278bd6) (w 0x2ace12e82a09463 0x2ad60c08aaf0541 0x16e255bc2290c85 0x24e224cc6cf0932))) (q (q (w 0x2ae6217843306ce 0x129a55dc45d0801 0x1de629b84fd0ef2 0x13f255ec0270549) (w 0x2a120fcc77903f2 0x94c3bc4a8587ae 0x2b061238294957f 0x2b0e16182c71559)) (q (w 0x24ca562c30905e5 0x16aa499c05500b2 0x1d942ba4ac7859e 0x2b2e0be82a49593) (w 0x52a526c1cb1499 0x1d42566c00d000e 0x1f34006800b000e 0x1f3c0b9878c959f)))))) (q (q (q (q (q (w 0x16862d0836295a3 0x1e62569c06d0fa9 0x260a56ac789037e 0x11bc3ac4ad7805a) (w 0x4a43724ad98d0e 0x20bc3c64adb825a 0x1c326482f8f32 0x1fe63fc800b001a)) (q (w 0xee21f7c00d07dd 0x17ba440c20d1102 0x5cc4084a7994f2 0xfdc52b4add8f3e) (w 0x82c0218a6894af 0x15e44ab4a69841e 0x1a442cc8609098a 0x21724abc8330ba2))) (q (q (w 0x8941904adf839e 0x2b8e122829895c3 0xb44314ae5812a 0x29de1f08a7695cf) (w 0x18642cc84c114f5 0x2ba62ec85ef0d96 0x1f64397847b0b71 0x12ec25b85a695d7)) (q (w 0xd141bd880a95db 0x8e2577c3bb0772 0xac44ee4239834e 0x28b42a08a2093bb) (w 0x9742ba4a218a3e 0x24f60b0893c945b 0x13aa2eac5d508ad 0xafc2754af18c6a)))) (q (q (q (w 0x47c071887895e7 0x2bde01685d895eb 0xa9257cc0e50239 0x224418f4afb8312) (w 0x83400b817a95fb 0x6c0bc4aff8416 0xbfc17e89fe9603 0x27fe112832110be)) (q (w 0x2c0e2e385f315fd 0x260c57f840d1075 0x190c2e386070be6 0x6fc4ff82ff0bde) (w 0x217c15e82b90642 0x27fe03d811e9077 0x5e62e385f302f1 0xc7c53d82fd0036))) (q (q (w 0x17bc43286350c32 0xe7c42c4aff848e 0x2166352850a873f 0x21e2582c0e312a9) (w 0x1e042f74b0780fe 0x2c2607081188f03 0x235e2bb88d70801 0x1722585c02d1085)) (q (w 0x1252586c30f0622 0x232c43e855108be 0x2ada318c6310c66 0x160c57e4ab78796) (w 0xb42f785b90c6a 0x2c3e237878295fb 0x171a588c40b0b01 0x6440bc45f38be6))))) (q (q (q (q (w 0x91c3048ac10036 0x277457482fd05fe 0x1d4c3ed87e71122 0x1af42b285ef0c32) (w 0x1e3c3f282470db6 0x13e451185ae8037 0x17220bcc2cd0a62 0x5e63ee81790a66)) (q (w 0x24fa574c02d0db5 0x4f4033493f83fa 0xa0408781130b7e 0x2405180a102c2) (w 0x19a132c26b04ca 0x43c089813d03fe 0x296c00480a30142 0x16e42dd856b1416))) (q (q (w 0x15e44e7406784ca 0x1a8a135c46304cb 0x14c43c456b8b06 0x21c459899908b6) (w 0xb42f745bf826e 0xc7c2b588908d47 0x1f9411d86a30c6a 0x26663d2878f048e)) (q (w 0xabc4e7c941063d 0x2632589c7111417 0x70c341498d805a 0x1e9409b8b15805a) (w 0x26663c78b131332 0x2bd6584845b15e9 0x4d437a807b024a 0x21e24ccc9991613)))) (q (q (q (w 0x2bd408e807d01c2 0x20fa57ac13708b6 0x19c2b587e71122 0xbec2dc8579005a) (w 0xc5457f40679332 0xedc2a8819b097e 0x24441e289a30896 0x5e42b285670fc6)) (q (w 0x1af432d887d1196 0x1b6c43185c10b1e 0x19c3f2801b048e 0x16e42dd85790a42) (w 0x16fc3ec802d0f8e 0x80c3c787530fb6 0x1e944cc82ff05f6 0x19e4a083228037))) (q (q (w 0xb441f4179843a 0x15e42c187e7076f 0x14f43f144bf8b72 0x1bd44e6822d0b7f) (w 0x2c1a4a0c139005a 0x2bfe08e812101c2 0x2bfa583c0df1371 0x6442e385c3007e)) (q (w 0x186405a80b914f6 0xb42f78865139a 0xabc3a987db0f72 0x12fc3f28941048e) (w 0x1e3c00d8711055e 0x266417e82ff05f6 0x2a0200dcb090f4a 0x6c39785bf045a))))))) (q (q (q (q (q (q (w 0x4ec37a802d0f4a 0x15ac49f89ca807f 0x1e3c01f8b12816b 0x1e9400d872f0602) (w 0x2d444889ce807f 0x1e9400d872f0602 0x2e60168682816b 0x2d43f282471629)) (q (w 0x1cbc180878f007e 0x2bf201fc7a50036 0x1e9400d872f0602 0x9ac2dc40b5807e) (w 0x1b7406c89630d7e 0x1f94123802d0d06 0xc043c7803f016a 0xfe3d2801b0e5e))) (q (q (w 0xfa05ac5830b71 0x6e00d872f025e 0x1f1a01fc2470d05 0x9ae016812f1422) (w 0x4cc25fc02d141d 0x15ae00d8af50e22 0x6c234826b0b7d 0x1a3200dc56b0e5e)) (q (w 0x6fc250426b88de 0x5400e82110992 0x267c31d85df018a 0xa5c53d823d048a) (w 0x13ba2b5c1730526 0x24fe26284c906be 0x18641228ae50d05 0x5ac14949418bde)))) (q (q (q (w 0x221c10842b38566 0xec60df83b092c7 0x1a44579856b0639 0x1b7431a86070c32) (w 0x14e43f149998bde 0x2bd618e8ae5844a 0x1f6c3f388911331 0x26663c7802d0ea6)) (q (w 0x2bf618e84eb0ad5 0x22c43f0823b0761 0x131424d8aff865e 0x5cc2c185a909b6) (w 0x2c263c786dd0d22 0x172c00a8ae5041d 0x1f840de81b702a6 0x91c1d882e10532))) (q (q (w 0xab41558b090fca 0x18643488afd0552 0x250430e86350c0e 0x1ee436d85ef0dba) (w 0x5cc01687530fb6 0x1ddc3d289990f1e 0x14fc3f049998036 0x5410881bf15cb)) (q (w 0x8f40a985e1018a 0x182414b8221043e 0x181c30c8af3063a 0x1f6c2f789410c6a) (w 0x1ddc3c787a50ea6 0x1f824a0c02d0036 0x18ec0b38af50a1e 0x8f44a9899f0092))))) (q (q (q (q (w 0x87c10282e105ca 0x18743508635063a 0x1ee42ad86db0bde 0xb43d287530fb6) (w 0x1ddc3c7816b02e2 0x81418e4af58036 0x187431a82e115fb 0x1f9412386db0bde)) (q (w 0x1e3c3d2894115ea 0x1f7c016801b0eee 0x25064cc87e71122 0x82c112853b0fc5) (w 0x2bfc25287e1037e 0x2bfe3ef85ef0c0e 0x2bd414783b115c9 0xb43ef8aff0f1e))) (q (q (w 0x2b963d2801b0eee 0x2bd62b28b110ad1 0x173c31d86c7093e 0xab41558aff8b8e) (w 0x2c2457e82929613 0x18d430c82e1036e 0x1b6c2f7861d0d7a 0x2b943f282470762)) (q (w 0x1e3c3d287530fb6 0x164c016801b0eee 0x2bf6252832e95cb 0x25064cc8ae51281) (w 0x189431b840d0afd 0x8842e786c70ad6 0x182453d82db0416 0x181c30c88330d22)))) (q (q (q (w 0xbfc0b985ef0dba 0x1bc3e3456b85fa 0x82c00a822112a6 0x182414b82db0422) (w 0xbfc3a987db0f72 0x14a411288688c4b 0x143c2858399008a 0xb6c4a9853f0fc2)) (q (w 0x1f6c2e786ad0f72 0x266617e875305fe 0x143c4dc80490119 0x219429f87e1037e) (w 0x171c31d81671332 0x18940b8816b02a6 0x17bc35086070c32 0xbf417f855b0db6))) (q (q (w 0x1f9c448856b0fbe 0x6c3bb802d1282 0x1f6c3a987a50f1e 0x6f4583408d8f72) (w 0x15ec04c83e90b96 0x1b6c35e85650ad2 0x269428643e98c92 0x4cc0248b0b13aa)) (q (w 0x26e404a80c50b96 0x1ab41f4849f037e 0x171c2e785e10c76 0x29ec159817102a6) (w 0x219435086350c32 0x1f9412386db0bde 0x1f6c3dc856b011a 0x6c3bb878f0ea6)))))) (q (q (q (w 0x250417e82ff005a 0x23644887e70f4a 0x89451189cd0e21 0x14ac26d87e30b4e) (w 0xcc24d81a3098a 0x2d423e847f08f6 0xb43ee858311f2 0x220a04ac173097a)) (q (w 0x15e42c08aeb081a 0x542e580990ace 0x83c36381bd05ba 0xc540a985cf0416) (w 0x29ec14c82ad062e 0x1a4404a87e5048e 0x1b7435e86070c32 0x1ee40b986db0bde))) (w 0xbec01687530fb6 0xc0439782fd05fe 0x958b26 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,11677712430),(13,963872587053916246),(17,109962371203209),(22,95),(25,9003105606939157643476),(28,977373487780929670),(29,70427603630808318149271692),(30,1117024664621465815),(31,4243174508307478405146),(43,1053963273782313164),(50,923333041904107668),(51,3758489632),(60,788223404620783751),(67,14698496157),(70,1117010367815794774),(74,616558820895885381851796660271),(88,599229175598864247485581377675),(90,136905506914492),(92,32989308665882),(106,13356433604645011144746),(116,120409073991837),(164,91819019944070),(165,94018043199622),(166,98416089710726),(167,124804368777350),(169,14905419600110310195234),(170,92918531571846),(171,95117554827398),(172,99515601338502),(179,194621209362531),(187,1630361895557636173),(188,11878727712),(189,10847144912192706764806),(197,126458267320463),(198,1035923583082487942),(199,1080992019110232241),(202,846853145309238580850876645446),(203,59822521210098784730603259450071048264),(209,15705358563),(210,1080992019110232231),(212,1089992620221554834),(213,1121528264047395029),(215,131957033476281),(225,1310747),(226,13318999609771288756258),(227,1062978719843696715),(228,10994736881380184383498),(235,73148498426729119146459279),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(239,1053944579064422538),(247,1360178899908419626),(249,8634058074443668545626),(250,1053959423410921610),(252,74962330121231250302075057),(275,13651113095330943262770),(276,15089945614031377539106),(280,1062974870412394684),(283,1121529913046163639),(284,1080965627274182828),(294,19441987887311658655405553198144315410),(295,282280554095039643588122443794),(296,2312442300355490579888528234397714),(298,101167352160403),(305,837769598330101906),(306,1666466566462398514),(307,1089971177462849682),(308,1089973376486105234),(309,423388398120861725),(311,282280554205729115229634494482),(315,13873626949019069382740),(328,1085488471173906636),(333,465521978879489530049099808910),(345,11437526291494759424041),(361,136351858475160),(362,1441182670238515217),(406,133605830860978),(407,1121529913650462902),(408,517970588104056911),(416,1121529912375042229),(417,2332724719933924086383570313297926),(419,12619077196526933065735),(422,247614002861602096447494873094),(423,846849518089057877544720253000),(424,176477925244960),(425,100949106390486919353589774),(429,508950193568481294),(433,134156593365165),(434,14430118089),(438,837771247731761298),(443,2028466291749516073564784185065478),(446,842274847292006575),(448,12175256455500821782538),(449,120409141239978),(456,134156190711981),(459,544987238132842521),(463,269902968788200383292715319340),(466,1657386792527921199),(472,3948026603128125538351),(475,8121122872),(501,136904701305001),(502,75264598474123358187970760),(503,8929251051358054056050),(506,75264487762133718606119112),(533,837768498281513018),(545,136354006221005),(552,9187541523578440220872),(557,11745362055),(559,12617359453),(560,103366643761291),(570,247616118703174372530829410332),(578,12322888959833657434129),(588,9150675047680855924891),(591,194620672491619),(592,194621209395299),(593,16242262243),(595,1117027414004367540),(596,16242229475),(597,1859759),(607,1810464),(620,1089998668676251814),(623,1878064824006098994),(625,127008090284233),(629,175925887434777),(630,2434149150677748454006948261855266),(631,13282196226605859799080),(638,1117025764334076084),(639,1080992019110232232),(640,1117020816129196200),(641,13355929156955920621615),(649,100617260753031),(650,12550561934),(659,995415378108162204),(660,1639371844329504812),(667,1099010266178748588),(677,544997683627491360),(678,13208413748962376736809),(686,133605830877365),(687,93696068076206599713513494),(703,1675403390463148084),(712,1117027414004408500),(720,9187564044323275612333),(722,1508732266602610702),(726,1121523865061097589),(735,117659489140822),(736,3473502),(737,14351864145614343323654),(738,119309428007054),(739,14315123789751604543522),(740,963869287847886934),(741,14942159955973048975366),(742,15089733908562725388294),(743,15089887040847405711394),(744,3449143),(745,3023169),(746,232760536037143348928926007322),(747,3547451),(748,3383390),(749,3186959),(751,3186967),(755,14499591230488700059682),(756,14647165183078376472610),(757,14794739135668052885538),(758,14499591248083033849922),(759,3539038),(760,96218006110347),(761,10884029392041627942946),(762,130307833028746),(763,3350823),(764,2150183023526277184971203076702218),(766,968389381021966478),(767,102816485359786),(768,10268844167),(769,2482270),(770,8929066404873380405418),(771,3547439),(772,1396182408629731366),(773,14315123807345938333762),(774,136903694680245),(775,3383607),(776,995415378779332754),(777,8486484121853924925523),(778,9150675064173530349741),(780,3547447),(781,792729753094504583),(782,3416379),(783,16376365229),(784,100616455323795),(787,11695686131284848214050),(788,80273610948675),(790,833262149740863630),(791,4464621029224211669024),(792,97023233508804146370052128),(794,3547457),(795,6308986905),(796,2028448957264014187361744988487686),(797,3187043),(798,14647165200672710262850),(799,3187015),(800,14942313105852063088706),(801,15052993570294320398402),(802,16106790929),(805,1163297),(806,1035908187906162790),(807,12212194965348715659298),(808,133605160050835),(809,3023183),(811,3210102807980673679430),(812,3481935),(813,3514703),(815,3187027),(816,122407428963142850071593026),(817,1089951383434608754),(818,1058466873409224843),(819,3383639),(820,3449175),(821,3514711),(823,125359158263965),(824,3416411),(825,3514715),(826,50031738880029),(827,127008090284167),(828,1080944184179867760),(830,36574175471425634928361504),(832,3023201),(833,423371354281492506),(835,702641815480746012),(838,51683221176352),(839,64986662719836433367130265),(840,3449191),(841,9150675061427435962580),(843,532370438769445160685260710023),(847,134704671678677),(848,3416427),(849,432),(850,3481963),(855,1116972981198831736),(858,14764908605),(859,1026941125658214554),(860,102816283992234),(861,9187573047676051800249),(862,3416435),(863,3449203),(864,837755298839748666),(868,1053922586415644778),(870,1094477525197996179),(871,136355885244595),(872,10738679823),(873,100949254004974105169363023),(874,118211594281094),(875,51681073430560),(876,66527433572408),(877,3407966),(878,3440734),(879,1026919683100868776),(880,202866204213280),(881,1441184320109936669),(884,2454431560583041301546289728946210),(885,1089990971155439762),(899,684627416971264024),(900,1666466560019677234),(913,70729097265498520043225259),(914,1117025764669882573),(928,1121523315305160857),(929,73146911988722182323912850),(931,6715335494645951447094),(933,837749804301860922),(934,8486335540454718029958),(936,80273610948686),(938,1876156),(940,981864992377716826),(942,1035943925054292115),(944,8633918497494601515146),(946,1053958323832209555),(948,2629726),(950,4169450593402606714912),(952,9187573053174482428104),(956,74962330121231250302075052),(957,1540294300586926102),(958,1540294300586926150),(959,9187577556774378307793),(960,423371354281426970),(961,104575551798932480008347677),(1020,1035926881885814886),(1028,1116991675178483832),(1039,1639370194860736556),(1040,131953073455153),(1041,1504246261309063238),(1042,1504264403250921542),(1043,196819561537603),(1044,6973711533054328791094),(1045,196819561537571),(1046,125359158403281),(1047,827014675118119710667733123086),(1048,1053962723422060682),(1049,3449209),(1050,423388948615282714),(1051,1026940026482163865),(1052,3383599),(1053,18883483704888716559820497047745214599461562624610296893030432),(1054,10738704531),(1055,66528238878776),(1056,133605831188693),(1057,6308888608),(1058,8929066404872709161106),(1059,1080990364070625361),(1060,2028448957264014187371642338213922),(1061,3481959),(1062,4243233078744483151910),(1063,846779546028163211),(1064,544999334170386526),(1065,12281389107),(1066,1094501167717834886),(1067,3022942),(1068,1914089222441812010),(1069,11142297321521979711530),(1070,1094478076094898346),(1071,1441214006924009504),(1072,1080983767806247005),(1073,3506270),(1074,423369154989801494),(1075,1080949679992578107),(1076,11142315338119512449038),(1077,226505704210464),(1078,1094477525801844870),(1079,96217066496016),(1080,2629947),(1081,1121523864993988761),(1082,136905506832562),(1083,102816283861146),(1084,963850593868234838),(1085,7933005263191407755400),(1086,3514721),(1087,2892097),(1088,232756908816962640674497576974),(1090,837755852756664378),(1091,3481903),(1092,1445686270402904086),(1093,1876188),(1094,819735405792378934),(1095,423364756406321166),(1096,1117010367546572857),(1097,127005875388591),(1098,125359158419656),(1099,819741454247182390),(1100,136901480038553),(1101,12550668435),(1102,136905506881720),(1103,133606032556210),(1104,842270997189091467),(1105,423388946534629408),(1106,14698373262),(1107,120411020517523),(1108,100615112966278),(1109,102814740168794),(1110,11745312907),(1111,12550791307),(1112,136905506963634),(1113,14698152083),(1114,3383631),(1115,2892111),(1116,136905507012824),(1117,8929260079443331440723),(1118,1035930179346415677),(1119,1089973374874959933),(1120,133605830910133),(1121,16309330130),(1122,2170465435547780508135207559380998),(1123,16711983288),(1124,102816686727315),(1125,3481969),(1126,8929206034602898112647),(1127,10537353369),(1128,8486484158686758821927),(1129,102816753819802),(1130,11745312903),(1131,8966135553199758000274),(1132,29922832695026112912244742),(1133,1121529911972421813),(1134,1693419988063002680),(1135,842258352066740240),(1136,11142315338119445266446),(1137,1117021357562339383),(1138,101167351095335),(1139,136349642858551),(1140,2213875027614258954266),(1141,9150422825756194070571),(1142,8929215044004330766538),(1143,950362337122140307),(1144,100615113023631),(1145,783711007222612102),(1146,120960977617083),(1147,1974499),(1148,136905507045564),(1149,8486321992267675230262),(1150,13208332681418425950255),(1151,1116992766971658265),(1152,1914091969341636678),(1153,1441218404903419936),(1154,9187577558970179969199),(1155,134156593750236),(1156,120407261823115),(1157,1026941125658230984),(1158,1058448728716075162),(1159,14765433011),(1160,1585329197416046624),(1161,13577348635934797389872),(1162,12617424989),(1163,990912328639144083),(1164,15839494325),(1165,11585073225236054728730),(1166,13355929156954310008879),(1167,14765490285),(1168,14764843069),(1169,13577348635934797389871),(1170,7969898751338826858641),(1171,120409074057386),(1172,481935193277063182),(1173,74962293209714411527602344),(1174,753689),(1175,8892393620597372199057),(1176,131951059410991),(1177,1094495120404078731),(1178,94018982756491),(1179,118211594215559),(1180,1026942225639637192),(1181,14698045582),(1182,136351858401432),(1183,891425031574052344718489354278),(1184,963872587053187132),(1185,134156593750204),(1186,75264635363109006095352008),(1187,1914089222441615402),(1188,1099010266179010764),(1189,8486326530506415726726),(1190,1035928531555958918),(1191,8486326528306452783238),(1192,101167351947411),(1193,16616688732438838669006218255830958086),(1194,87971266175115),(1195,1042418959786412277014991396902),(1196,133603213631654),(1197,1094477526070542490),(1198,1085497268139327537),(1199,15839469781),(1200,990912329109119178),(1201,1914055682974597134),(1202,95667175931953),(1203,6308986909),(1204,104576031423286146071388186),(1205,1585329197549879313),(1206,1099011914909311159),(1207,133605361385687),(1208,129207314784410),(1209,1026938926232289433),(1210,103366643826845),(1211,1121530462063894697),(1212,136905573990569),(1213,14430126281),(1214,8154384215269987958920),(1215,8892357580805304320145),(1216,1094498968359362743),(1217,6308986912),(1218,12322934004626561294410),(1219,481935743771099215),(1220,360331405865566240),(1221,599232500292505206097327055048),(1222,11878760480),(1223,12618090917005437362255),(1224,1058448728715903115),(1225,133605831139541),(1226,134702725243050),(1227,10268844174),(1229,282280554095039643588122443803),(1230,84672664182923),(1231,14315123789751940145186),(1232,1099008064873668765),(1233,1657386792527921231),(1235,8966176068551893532811),(1236,1585318751183118368),(1237,136904701567177),(1238,1085497817089925330),(1239,1441184319908610073),(1240,7584055375),(1241,100616656593031),(1242,1261601),(1243,1310859),(1244,423370803921633306),(1245,16376103021),(1246,1657386792527716400),(1247,13208413754460270772294),(1248,100617193595046),(1249,1121529913046130869),(1250,136905506963666),(1251,13466573562360965169186),(1252,1085497268138287153),(1253,136905507045596),(1254,51680737886233),(1255,4026990624),(1256,1121530461929537689),(1257,8634067138824306376842),(1258,11806425144171730042905),(1259,130306826453197),(1260,1053937981860438159),(1261,123616539322239865447612450),(1262,544987235649716256),(1263,828762946549137542),(1264,14905419600110645796898),(1265,981886983818403975),(1266,133603012305043),(1267,133605092802707),(1268,127008023134343),(1269,9187573048775831920855),(1270,51681073496096),(1271,1094478076094898330),(1272,102816485294234),(1273,1950150451093954574),(1274,819754099772031030),(1275,2271889873848535090615370251567138),(1276,10738606215),(1277,120960977551547),(1278,819733752699076654),(1279,96218006110353),(1280,4169432579003828797472),(1281,1117025764334338260),(1282,103366642786331),(1283,118211594018951),(1284,73148646153823890047664332),(1285,32989040082969),(1286,11806907065618896715808),(1287,14831829024),(1288,508958441114034208),(1289,118761685852295),(1290,10537353361),(1291,1121521666105204940),(1292,134156593627341),(1293,1089973376687325330),(1294,1089998115900416135),(1295,133605831155925),(1296,584378731273516571565011337371),(1297,1121521666105114777),(1298,102815746990234),(1299,136904768413877),(1300,129207381745837),(1301,136903963140277),(1302,1099011913835569335),(1303,8929070911221921120426),(1304,1090000867967975594),(1305,1090000317138444475),(1306,522480785271013458),(1307,102816619479187),(1308,981904030141407378),(1309,129207381631133),(1310,129757137567861),(1311,1121523865061089449),(1312,206716307144729),(1313,134155184021661),(1314,16376103005),(1315,120407731691654),(1316,1094478076094660755),(1317,1121529913046163637),(1318,846779546028318867),(1319,1103514961828012178),(1320,102816619389062),(1321,127005942538415),(1322,1950085030084952078),(1323,1094500068475199642),(1324,8929206034605851328658),(1325,8966135548799832473746),(1326,119856968712225),(1327,102816619282566),(1328,126458267320454),(1329,1035948325248065670),(1330,11142315338119512449062),(1331,15200963855595264933936),(1332,3367548648892260790728930442054176270729756678),(1333,8929066404873044705419),(1334,73148498426729119146459270),(1335,923340190273118349),(1336,2089335797133173826439968242941962),(1337,1098998170074448028),(1338,604188189753717385469403299995),(1339,111829918476942290041921591),(1340,423364756406353958),(1341,11437499272096421175334),(1342,119311374590104),(1343,15638126793),(1344,423370803787333661),(1345,8929061901823173083271),(1346,120406858768467),(1347,13208386729564038815782),(1348,981886983818297479),(1349,235851553144864),(1350,85771571306524),(1351,13208337187767973437478),(1352,9039994569494434865294),(1353,599232499111751435999570624679),(1354,1035946675981058182),(1355,136905507012792),(1356,8855225365589321138288),(1357,1080960128574963824),(1358,101167351988371),(1359,73148498426729119146524818),(1360,828762948495360138),(1361,1121523863249158325),(1362,13355924648408021327914),(1363,133603012305077),(1364,132505916637357),(1365,13651113095330339184727),(1366,124806650757288),(1367,8412557571359201657000),(1368,68915413320611904489603206),(1369,133603213639863),(1370,68915671629080378624761991),(1371,2292159898610926742703633380810786),(1372,1026942225505468620),(1373,8154424767462272884882),(1374,101167351849095),(1375,5030636817228811489075762612822188),(1376,11437499272096421175318),(1377,1121521114201645228),(1378,102816485359770),(1379,75264635254996223537774744),(1380,73753441168057331587858579),(1381,101167352111273),(1382,8412526040113959207050),(1383,98967590600782),(1384,1035927975088218151),(1385,1089933785140699151),(1386,8633913996085943459883),(1387,753696),(1388,8043483057952845250653),(1389,83572547657757),(1390,9150620988537844391975),(1391,8966176069101918019757),(1392,1441214007192444960),(1393,11437247068317056942099),(1395,428),(1396,416),(1397,9002974981650651987996),(1398,16711983320),(1399,6774904233074746505169469876854798),(1400,238048294404121),(1401,175929981108249),(1402,112443752355270242096021554),(1403,413),(1404,12550668445),(1405,127005942538375),(1406,1121529913650503862),(1407,503637843795665278203456558679590902759458),(1408,10847144907794660253719),(1409,411078048925814595148352666896638757109794),(1410,87971467501707),(1412,503637843795665278203456581200338221367330),(1413,655392),(1414,963874235381686358),(1415,12765570287405265018909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140c0998a8b0d4d 0x129451187e10e22 0x13cc01985a70936 0x11f4337847f08f6) (w 0x23e405a852108d2 0x1f7c01687dd0b06 0xc545328b088133 0x31612382ff0526)) (q (w 0x143416ec47b123d 0xfa606f80490fb2 0x37404e870915d5 0x6fc4dc83e90b96) (w 0x18ec3638af5093e 0x5ac0a985c70b9e 0x181c30c80c502e2 0x1b6c2f786a10d7a))) (q (q (w 0x25404c87e5048e 0xb43a987db0f72 0x1cbc17e82ff05f6 0x250404685930602) (w 0x6c3bb878f0f4a 0x127c2be85648037 0xfd2046c68902a6 0x25619a83371082)) (q (w 0x82a04cc8950b71 0x29c13140c5836e 0xb0c16385c884c7 0x11f61e9897e87d3) (w 0x17222b5c1bf05c1 0x9ba2c0c2350466 0x26e17282e10136 0x9be14382830b6d)))) (q (q (q (w 0x1b5a2f0c49d0ad1 0xf14421462585f6 0xb4344c7c70c93 0x1c2626e86d88d4f) (w 0x227454b836f031d 0x2d41b7866e831f 0x16aa441c89d152e 0x289c2c784ff06de)) (q (w 0x163c13f8536923f 0xb4312494182c2 0x25fe0b482a28c4b 0xc7a4ccc4691515) (w 0x271c29449a58136 0xf2c1e6883a938f 0xe64294483b90d6 0x299611286d6944f))) (q (q (w 0x176431586cb1075 0xd8c1f4483b844a 0x2a2e3ee85831106 0x82c1cc816d138d) (w 0x1a8444385030a1e 0x1f9424e86db0b82 0xc0417e872f1516 0x1f6c36b82fb05fe)) (q (w 0x6fc2a3801b0ea6 0x1ab4294416d8f4a 0x143c2e78ae58732 0x1b1c57a4aeb8a06) (w 0x11453885cf0496 0x143c434820b0326 0x1a8435e88870646 0x176436d85c10c56))))) (q (q (q (q (w 0x1f6c3dc87e5093a 0xca583c1bf0ea6 0x160c04a80b508f6 0xc0417e872f160e) (w 0x1f7c0d186d705fe 0x1f8c11285930fba 0x163c29b40958fc2 0x137442b8552960f)) (q (w 0x1804027887890af 0x2c2641e811d0242 0x127436d86a10a1d 0x1764533868c9623) (w 0x8941e286d705f6 0x14e43bb87e30f8e 0x1a243f14a678a82 0x2c4e3bb86898a7a))) (q (q (w 0x2c442e78ae50a05 0x1a844d28241093a 0x88410f862b0c3a 0xec436b85d90db6) (w 0x1f6c3dc87df1076 0x1f9c00d828d0ea6 0x1f8a41dc7a5037e 0x20ec4d2c53b14ca)) (q (w 0x4f4584483b9626 0xafc03687110dea 0x2b963d2832310d2 0x1674206839b0dd1) (w 0xc541db89831086 0x1b2c44387c715ca 0x1f7c2ec85c10c56 0x1f9c01687530f72)))) (q (q (q (w 0xc0439782fd05fe 0x20e45724b158f4a 0x8941e2886b0c62 0x2c5429d87e30f8e) (w 0xbec180872f1626 0x1f843d287e71076 0x2b2a41dc02d14ce 0xb4344486b858e)) (q (w 0x210c1da89628d13 0xa9458885c102d2 0xb1c27c8a970fca 0x1e940df801b161a) (w 0x188c4cc89ca92c7 0x8ec18982e10a66 0x266617d88b10aba 0x2b2e2e7869d127d))) (q (q (w 0x92c120869114e2 0x2c441d886dd06fe 0x258c4cc87e5093a 0x88410f87e30f8e) (w 0x1f7c0d186d7044a 0x6c3a987db0f72 0x1ddc0df883b0b26 0x299c3f087a50d12)) (q (w 0xbec4d282fb005a 0x258e01686890eee 0x1a843ec82dd0a05 0x127458886db06f6) (w 0x6fc00d8a8b0fca 0xfa454b42dd8f4a 0x160c47c83630aaa 0x9044e3850287d3)))))) (q (q (q (q (q (w 0x1b6c1d883790d42 0xfa43f2849d1622 0x87c16e872f0602 0x151c0b687c70442) (w 0x1d4c3ed87df012a 0x1f843d281bf0036 0x5b60f782a4812b 0x217c15482250c06)) (q (w 0x1f1c11283c50c62 0x258c04a853b0fc6 0x20ec3448777037e 0x6c3d28a670fc2) (w 0x2c2437a4095805a 0x4cc09a872f0e22 0x2540f7c125025e 0xb761bd891c812b))) (q (q (w 0x240a1f4c2b10e4d 0x189c18346318446 0x189e1a288fc860f 0x1bf2344c56f065d) (w 0x191632286f3078a 0x1f22388c3c70df1 0xdbc2224753878e 0x20ee2d585a9082e)) (q (w 0x23fe47388ff0e15 0x2b3248ec3c70ded 0xb2c2d549638016 0x160c01949998b1e) (w 0x299e29885ba934b 0x223a538c66f0676 0x8d436f488f82e6 0x14ac37d4a8b8466)))) (q (q (q (w 0xd144264acd8dfa 0x1c8c1784ae582e6 0xfbe40283ee8e47 0x2aa2584c6451085) (w 0xac43764b0d8616 0xc7c1118b138e02 0x14642fa4b158642 0x8944de451980b2)) (q (w 0x17d434089108beb 0x244434089a2937b 0x244443f885e8d03 0x11cc238864290ff) (w 0x1eec4c387be962f 0x27cc1524b198652 0x114c04e85c293e7 0x1c403783b508ae))) (q (q (w 0x2c7623789829637 0x16960b985a506a5 0x117a58fc1bf1371 0xc44554445f85f6) (w 0x12cc25785969553 0xaf417f81529643 0xb5436b86410572 0xf1c4214b23879e)) (q (w 0x2c9e15482a4964b 0x83c1918b2982d2 0x148416e8acc9657 0xc8410382e4965b) (w 0x16ba597c6330c46 0x14ac2dd44f189e2 0x44602f81109663 0x2b160058aaf1589))))) (q (q (q (q (w 0x442599c2810dbd 0x2b406741118622 0x2b4187810e966b 0x23ae4758816966f) (w 0xb3459cc4f910e5 0x2cf600183589677 0x84256fc30b15bd 0xc4447c46038c06)) (q (w 0x8944ee4b3f8a5e 0x2d0e16082a09683 0x2d1609781350dcd 0x53a5a3c4851021) (w 0x12425a4c1a30312 0xd0c22a4b4b8786 0x161c2d5434388ae 0x5cc54745878596))) (q (q (w 0x1676158859c969b 0x4625a7c3450991 0x4d436b4b5180ee 0xfa61f4873e96a7) (w 0x2d563c682b10fad 0x20264fa82b11011 0x16a25abc12f1639 0x19e25acc2cd09ea)) (q (w 0x10aa5adc821133a 0x26725aec311061e 0x4bc5404b5f81c6 0x2d8e23d85ba96c3) (w 0x19e25b2c3c31085 0x2d9e0058007001a 0x21225b4c12f0e59 0x21263b187ff0f82)))) (q (q (q (w 0xdb25b5c28f05c1 0xdb62b88573014e 0x2a5a5b6c0df0b95 0x3745b64b6f89f2) (w 0x2dc618586de96db 0x1bea5b9c173150d 0x1bba5bac80b090a 0x205a5bbc7ad090a)) (q (w 0x15ca5bcc7b5037e 0x6fc409428b8516 0x20ec2dc4b7b8f62 0x4cc38d4b7d8b1e) (w 0x2c003875896ff 0x20045b34b81801a 0x2e0e1a2880c96cf 0x18325c0c7eb1701))) (q (q (w 0x4c4373460d8586 0x1cea56dcadb0e06 0x1f9a5c2c71b0252 0x22c25a3c701168e) (w 0x13ec2224b878dbe 0x13ee54b889d143e 0xa94219802b14c1 0x2e2619b8446943f)) (q (w 0x2e2e3ea83c70dfd 0x2e00580071561 0x10bc2198367088d 0x1b0636087a69563) (w 0x1a7e2c8869f094d 0xa920c6c02b0319 0x1e8a549c2a11526 0x277a3d2c7a516ee))))))) (q (q (q (q (q (q (w 0x4840718b77957a 0x24224f2c9e5023a 0x2bec4ef490980ea 0x2e3e4788120971b) (w 0x1f5a5bacb750fa1 0x1bfa5c8c70100da 0xc345ae4ad395a6 0xd4e246835296bb)) (q (w 0x2c12241c483161d 0x121c4d44b0f8272 0x2a6e29e8a9a9353 0x1852276c4af09d9) (w 0x984564461582c2 0xe7e258839e9593 0x2bba4e3c4b1138d 0x5144a944898912))) (q (q (w 0x12362468ae492a7 0x2d2a572c48b1635 0x122c4b44487890e 0x28862968a2092d3) (w 0x1f5a1a1c48b0685 0xf1c1dc448b968e 0x2c6e1e3835295df 0x274a058c0530161)) (q (w 0x20c42018411066e 0x1f0c3be87b893a7 0x233452f4b47864a 0x2962466c11701e6) (w 0x1b9a52cca070052 0x1f4a5a5c6f708de 0x68a5c9c80d090a 0x2a2453045118a22)))) (q (q (q (w 0x36c39c4a898316 0x13c54e8b76972b 0x2c25bbc11d0242 0x136c2ac40b18012) (w 0x154c3298352972f 0x2e662b0850e8ca7 0x1fb25cdca9d1719 0x10a43bd8b9d868a)) (q (w 0x1cdc06d87ec973f 0x2e8e12d814c9743 0x7e262801f0699 0x244a1a6c4c114f1) (w 0xdec44044c19376 0x26ee15f862e9103 0x1c32437c13510dd 0x252c4ac4ba58266))) (q (q (w 0x96c4a6494b84ba 0x4944378120974f 0x2eae09d889a9753 0x265a151c2a90545) (w 0x20f45d4499780f6 0xa9c0538a1a975b 0x2ec65878678975f 0x11925d9c9970c89)) (q (w 0x1644b688d70b62 0x269c17982f90346 0xbd41858ac4934f 0x2ede03d813e976b) (w 0x48a4d3c25d134d 0x7345624bb980ea 0x244d34ac5976a 0x2ed629085bc934f))))) (q (q (q (q (w 0x15e423482fb1246 0x21444c186d70d62 0x4fa491c2250bb2 0x47403a8051144a) (w 0x73455f4a258246 0x73617a82f303aa 0x4c11286d705f6 0x2e8c1794abf9296)) (q (w 0x2ef65d388a89777 0x26d4528ca51157e 0x3ac0728686957f 0x2afc5e0c0ef177f) (w 0x2d4a528ca51025e 0x2d6c37e81cd05f6 0x252c5288009133a 0x2e9c33c41cd944a))) (q (q (w 0x19e20e6ca51039a 0x7344cec0ef01d6 0x22f453241cd94a2 0x1b86370855294a3) (w 0x210a55fc9230025 0x2afc5288a15108e 0x32423c013039a 0x19bc088810f061e)) (q (w 0x29460558035006e 0x192a423c9b5108d 0xf143e74abf809e 0x4c4918b539086) (w 0x2d6e07688a89247 0x211c027864b1245 0x83c47282e29787 0xf1430385d70f46)))) (q (q (q (w 0x215c2f782a9062e 0x239603582250e12 0x239432680e10e6d 0x4bc09280d90242) (w 0x211c49180131786 0x24c45914847839a 0x21842358b0f0dfa 0x1d8c42189830736)) (q (w 0x176431587ff0f82 0x14c09148e58fe2 0x11a4591c4651247 0x1ec4009898311ca) (w 0x4a5e1c847039a 0x2f0c07887b111ca 0xb52472c1cd108e 0x4dc37e871b057e))) (q (q (w 0x1c6a5e1c11d142a 0x2d8457989310276 0x4745e1873b0602 0x2f0e3d885d90c56) (w 0x2f1607680e110c1 0x19e45e18bc79306 0x211c0e6801311ca 0x1bf441e8bb0839b)) (q (w 0x49409781350e76 0x24420e6c847039a 0x7b4489484788de 0x190c11485cf0dae) (w 0x214415e82b9081a 0x1374413882b0e12 0x2c8436e86910d62 0xf2c1e685d90d96)))))) (q (q (q (q (q (w 0x8a65a988431306 0x209e0a6814b05f1 0x8a2415c47b08c5 0x2ea40e648e5936a) (w 0x34c01c80ce9227 0x4840be807b15b6 0x28c04f883d053a 0x49438482a91226)) (q (w 0xe60e6822911ca 0x1934097883d0e6d 0x239455f81250072 0x1ec58440398452) (w 0x3f204fc1cd0246 0x2d8413585e50106 0x265c37e83010bb2 0x218418083970e36))) (q (q (w 0x3c43d8873b0fe2 0x20e06c80ef01c6 0x27c0418bc70cf1 0x1ba2041c039039a) (w 0x2bcc4d786d905fe 0x27e2ec862b057e 0x4940978bad0e75 0xe60e680390106)) (q (w 0x1f5a041c2ff0b9d 0x3f601c881b0c92 0x73607580ef0d5d 0x1c0441e8b0f0d5d) (w 0x49409781350e7e 0x1cb201cc03901fa 0x1cdc397873d0662 0x4ec51240fd88de)))) (q (q (q (w 0x1f241e386f7023a 0x269c4c180fd1086 0x13420f81128453 0xbd41798281094e) (w 0x260c234830d0b72 0x1f52026c9a70452 0x1da416a4229868a 0xcd42078a94872f)) (q (w 0x252c0c585e5880a 0x1da60048123115a 0x96c3b0404d809a 0x17861f085e091cb) (w 0xe429e804d1779 0x10a4114880e809b 0x2453642298ef6 0x17945304913809a))) (q (q (w 0x2a5629c80388bcb 0x244a584c8cf0e31 0x2c3c3d24913915a 0x2cb42dd47a58d82) (w 0x21a417d822312ca 0x1ac03a8b750762 0x235c11d87a50246 0x1b6c35081a30012)) (q (w 0x17bc303898308d2 0x4c04a88630cb6 0x113c06a47a58a8e 0x6fc1d889b905f6) (w 0xae44f040d588d2 0xbec4b2c9ed0dae 0x1b3c4d485b90c82 0x1d244a68a610f46))))) (q (q (q (q (w 0x218c43e80130f42 0x11a436e88331642 0x1b3e4c1846d08d6 0x1efc39c809f1611) (w 0x253411d80d50ebe 0x11ac237846d0d9e 0x4c36d86a11306 0x8ec06a46cf809a)) (q (w 0x1b3c3d6880b129a 0xe448987a51306 0x13400986db0d42 0x35654a80390a7a) (w 0x15a451a835d0499 0x218c33583e10efa 0x2982126c6dd0d7e 0x93404a86cf8eba))) (q (q (w 0x124c24b846b08da 0x1ea42ec867b051a 0x1ebc24e80930f42 0x9363d9874b0f5a) (w 0x4ec390809f0e05 0x4740918081142a 0x124c236846f08d6 0x19ac5a385d90cf6)) (q (w 0x13406a824d10c6 0x37c1bf8458813f 0x182c31f85c3069e 0x1dec3be801d06ba) (w 0x203c45d880b0126 0x2d1c04f875b0c9a 0x218c339866b012a 0x2c8424b80d5049a)))) (q (q (q (w 0x124c236846b0d96 0x27e02685d90cf6 0x35404f86cf1151 0x97c3ae8576813f) (w 0x68c06a824d9152 0xe204fca95013e 0x259204fc09f0a7a 0x101c17d8b650c82)) (q (w 0x148434985bb0f92 0xe6c0df849d0a16 0x210c3f786a108d2 0x1eec29c86db1306) (w 0x1fb43f587570fd2 0x4a06ac7f30f4e 0xe406a837f8a7a 0x18fe026809f01ab))) (q (q (w 0x165c28183150699 0x16ec2bc8521107e 0x176436582fb0b72 0xd360df86db0d42) (w 0xae415e821f1335 0x27b436b83b105ca 0x14e43f781bf069a 0x17bc4c185d708d2)) (q (w 0xdfc2ad87a70fd2 0x28321a6c7ed051a 0xe21bfc5d90c56 0x27c31f834d869a) (w 0x213c5dd404d809a 0x165e0a68760813f 0x118c23287651246 0x14e4026898308d2)))))))) (q (q (q (q (q (q (q (w 0x144091463f8072 0xe429e863e8d27 0x118c3ae8a6c8c7f 0x18fc026898308d2) (w 0xdfa31fc0390a7a 0x2c8c0a4814d0546 0x13431f846307fa 0x78c127404d941e)) (q (w 0x93e07788a883c7 0xa8e02680eb009a 0x179415180fd01a9 0x38c45440d59306) (w 0x254206ac04d01aa 0x3f6051853d0e9a 0x35231fc7530ded 0x356026803901fa))) (q (q (w 0x8ec1548a470539 0xc043158683063e 0x39c3a586870bb2 0x35402680d901e2) (w 0x35402680ed0546 0xa760788b5a81ab 0x1344c080a5049d 0x1ce2127c1a301aa)) (q (w 0x8ec07186c1163e 0x68c06c824d129a 0x1344c1846f0026 0x14f412780d5069a) (w 0x2942bb40d58072 0xa7406a424d8146 0x1b92026ca95009a 0x13206ac1350266)))) (q (q (q (w 0x4bc5df424f936a 0x253c45442a381de 0x1341278125157e 0x93e0978686809b) (w 0x1274552434d81ce 0xe429e804c8d07 0x122c3b48a9e809b 0x1e1c35785c10cb2)) (q (w 0x1da44d3448b809a 0x2e441e388808d0f 0x14e440b88eb0fae 0x1c04111848b0d0e) (w 0x1e1c35787f50072 0x11bc31b448b809a 0x2c3c09d873f0e3e 0x1abc3fa848b12aa))) (q (q (w 0x122e01c853d009a 0x844343c2a912fd 0xbe417d81b5063e 0x1d36004825b1776) (w 0x88c106853911d5 0x2c7439f47538f0e 0x1d343a987010272 0x17642f7862b0c0e)) (q (w 0x4743fa89b50072 0x1e1c245812300d6 0x2c94380448b809a 0x48c245807b0fae) (w 0xe0a245c9b5009a 0x2ee438047578d26 0x1d5c17d86d70446 0x1d4a3b4c7870d5e))))) (q (q (q (q (w 0x2ee43c387011722 0xe43b485ef0c0e 0x134357848b136a 0x1d323b4c0390a7a) (w 0x17642f7862b0c0e 0x1d363c3812300d6 0x1f145b28b171305 0x87c11085cf100e)) (q (w 0x1c7c3eb8b61135e 0x1c0409c813b0e7e 0x17bc31586070ea6 0xe43a687b50bb2) (w 0x22cc4da88070ed6 0x1da4091806b0916 0x210a245c04d0f0e 0x1ec38083c7136a))) (q (q (w 0x13424587d70246 0xc7c42982e28917 0x286a2ecc6330c46 0xac2184623800a) (w 0x1d4e0028a588e9b 0x97e12f83fb0aed 0xb923b4c62d05ad 0x14c4544787837e)) (q (w 0x2984091846507f2 0x3dc23247a5853a 0x279c0a74387870e 0xfe448b44a38946) (w 0x97407788a0907f 0x5cc304484394be 0x19960788664909f 0x5940af82cf118d)))) (q (q (q (w 0x228601484309103 0x22ee091843106b2 0x1bda463c1350de5 0x4d437d4913826a) (w 0x255606c89689247 0x2024b2c1330e31 0xf5c4c3497f9142 0x484071897e9337)) (q (w 0x279e09289a7823a 0x180a4d3c137134d 0x28fa301c02d02e6 0x228409049ed89f2) (w 0x1b221acc35901fe 0xd642184a0d80ea 0x2bb44a243599176 0x169c2668570928b))) (q (q (w 0xf143f8442d885a 0x1e0c39c44cd8f92 0x1b6c338802d130e 0x2cf42184571805a) (w 0xccc3c1c8bb01f2 0x14ec0d189930902 0x1c3a45dc2d90ca2 0x3644678a0f8c6e)) (q (w 0x1f2436d867108aa 0x1c4a523c02d08d2 0x259231bc02d0c6e 0x11a431b84bf130e) (w 0x46c50686fa94b3 0x19bc06c83c706aa 0x21f43fe8455092a 0x1b6c43189870ce2)))))) (q (q (q (q (q (w 0x269a54ac02d08d2 0x28324d3c137171e 0x19bc491811b06aa 0x261c22a87fd01b2) (w 0x254a506c02d08d2 0x1c40378221043e 0x5cc3018a790526 0x1fb43c881bf0562)) (q (w 0x28343f487f50fde 0x17bc3388619097e 0x10c44d38b190db6 0xf5c5238a59026e) (w 0x4c45d853b085e 0xb432884690a7a 0x1f245ab872c8bdf 0xf5c2b848bb805a))) (q (q (w 0x291e45d89a7885e 0x22ec5238a110fe1 0x4bc3984a11805a 0x22ec50889a7148f) (w 0x124a45dc5ef08d2 0x1d43a849a7805a 0x1c3c4b9811b06aa 0x269c09288c70266)) (q (w 0x19c443e845501b2 0x1f3433786db10c6 0x218e016847f08d2 0x1b6c54a86711419) (w 0x296409b8431005a 0xf5c45d865110c6 0x1d40444863885e 0x21ec3ac89130212)))) (q (q (q (w 0xd941b583550d1a 0x19bc4b983c5026e 0x1fac3e487f10c6e 0x17bc45d847f10c6) (w 0x42601684690ca2 0x149a2f7c0ab01a1 0x19443c145278666 0x42429f852705b2)) (q (w 0xd6629f83588eb3 0x1c1a431c2250639 0xdac1aa810301a2 0x279c5878431023a) (w 0xd643288133024a 0x4242a084bf0eb2 0x169c26784308213 0x149c32887830b06))) (q (q (w 0x19ba1acc10905b2 0x169c576835914fe 0x2a22084c1090b06 0x2da42b883d70a76) (w 0xb416c84691306 0xd644b3873086b3 0xd6601684690a72 0x2ae2267c92d0e1d)) (q (w 0x2594267898707ae 0xb42348983106e 0x230c4cd87fc8ae3 0x11fc23485710f9a) (w 0x18da2b8c3590212 0x14e42b887eb106e 0x424234835908fe 0x15c6097873a86b3))))) (q (q (q (q (w 0xb44c18b691362 0x19461ac863788d2 0x260c5bf89b1141d 0x26c44004759805a) (w 0x1d6441b87838f9a 0x11fc1ac810908d2 0x23fc19141098ca2 0x19461e28b7e86b3)) (q (w 0x1d364ac874d1295 0x1bb23acc8431151 0x1d823e6c6f902e6 0x6244ac47eb90da) (w 0x22ee07288ce90f7 0x1c3c099835113a9 0x230e01687d30f1a 0x9745618183053d))) (q (q (w 0x259e07288d4853f 0x52a4c1c86d05f1 0x2e9456b41d183a2 0x255e15889569337) (w 0x279e2088417085d 0x2836208841b1459 0x283e40681730f35 0x106c46d8979158d)) (q (w 0x4bc56b4a118822 0x11fc41b842e94b3 0x266c1eb8a590e52 0x1ebc3d58469130e) (w 0xabc5784a898f46 0x29cc386868505f6 0x11a420b843d0926 0x124e0168729025e)))) (q (q (q (w 0x2a260848a890f4d 0x8942a989570d65 0x14e43d883c509ba 0x1e8c2a0801302e6) (w 0x42429f87ad0f6a 0x4245448789005a 0x124c29c89448d67 0x1ec2249c5830a4e)) (q (w 0x13dc2908ba50d02 0x169c13782cb09b6 0x285c4bb8aad113a 0x124c23f866f167e) (w 0x160c3c487ab08d2 0x2a243598afd065e 0x1b72137c1090f46 0x2ecc3ba4493805a))) (q (q (w 0x133c5b48b410d1a 0x133e01687d70fa6 0x25a2340c5430025 0x11a436d86710386) (w 0x4bc39c46b3805a 0x1ace09286b30db7 0x255a3bac53b0c6d 0x277436e821d172e)) (q (w 0x1e343e78ad116d2 0xc8a36ec02d0fae 0xd4601682b106a2 0x165a4abc6b3097d) (w 0x276403b80750d9a 0x6c40ad897d11be 0x88c2ac892b0dee 0x1fd40978351043a))))))) (q (q (q (q (q (q (w 0x1b7413789570e62 0xeac293853d0026 0x68c4c98481074e 0xd46016877508d2) (w 0x11a41a88a590e4d 0x133e267878c86a3 0x133c56b86b3148d 0x18da1a8c46906a2)) (q (w 0x2be21a8c3510a72 0xd4413784bf024a 0x133e016883486a3 0x1ace08e8bb70245) (w 0x1aca0c7c1a7031d 0x264c53a8945087a 0x9bc29e85430346 0x1b361a885270b06))) (q (q (w 0x1b7c0aa8077027d 0xc2c0918a25023a 0x22c45258a7514e6 0x22042c188f713ce) (w 0x284236ec35104de 0x1dc0aa4731882e 0x6b404580750eeb 0x132c5568a970472)) (q (w 0x48c51287748473 0x8e44588a750dbe 0xc2c1848881027e 0x228a3bac58314e6) (w 0x20d6016893115b6 0xb42a280130472 0x8e453a811c8473 0x2b2436e85450eea)))) (q (q (q (w 0xc2417d86cd08d2 0xe9c2c18a730616 0x9bc3988481075a 0x2dc4539423986a2) (w 0x9bc0d189e71162 0x2e1a366c3510b06 0x29cc18586dd955a 0xb2c366842d0822)) (q (w 0x10f4576889d12f2 0xd442c1826f0472 0x45c03b89828473 0xb2e048897d00ea) (w 0xe9c23481b1106a 0x20d4009442d875a 0x6b4165802d05f6 0x63c28e842d152e))) (q (q (w 0x150400984690a72 0x12041d683a705f6 0xc2c5568979087a 0x14fc4f38a730612) (w 0x160c11c832f04de 0x169a11cc02d06a2 0xc343aa8a1714fe 0x1d54337847f0b06)) (q (w 0x9bc1a88239061a 0x9be2348a588473 0x132165c1090e52 0xd460168a130a76) (w 0x1ed41a8843b1335 0x284c271804c86a3 0x1eb2216c02d0f6a 0xafc33e887f0d02))))) (q (q (q (q (w 0x10b421d870d174a 0x1ed41a887b1078a 0x1e8c165866f005a 0x8e408484690f56) (w 0x2acc347893c86a3 0x27bc42e805503b6 0x14f447b896d0b62 0x27bc02a885c885b)) (q (w 0xd4443d875880ab 0x15445444e38472 0x15144b685130b62 0x10b412e84e30346) (w 0x2982216c23906a2 0xfec12f84a309a6 0x8e421680050012 0x9c2e2844684bf))) (q (q (w 0x25644a5874d0542 0x149c29f854104ba 0x8e41a8825f141a 0xc3407289ee84bf) (w 0x97e11c835104be 0x285c4bb83410855 0x160c23f8b3f0cde 0x42454482cb0f56)) (q (w 0x2ab2084c25f0472 0x154184830b053e 0xfec11b887b029e 0xa8214fc583145a) (w 0xa7c0d18adf1586 0x97c084823704ba 0x279c4c541098472 0x109211cc109085e)))) (q (q (q (w 0xb424b425f805a 0xb2e0168456853f 0x114a1a0c02d08a9 0xb424a4351805a) (w 0x10b60168490884b 0x109a214c02d0851 0xb422c4427805a 0xee601683b8888f)) (q (w 0xef21ddc02d0775 0xb445143bd805a 0x1156016896a88a7 0x170222bc02d10c9) (w 0xb44dc4459805a 0x65601681948923 0xd3a009c02d0025 0xb4426434f805a))) (q (q (w 0x125e0168a34892b 0x2a02251c02d1399 0xb434644d3805a 0x16c6016885089c7) (w 0x17522e0c02d105d 0xb44ee45c5805a 0xec601683b08bab 0x9aa33ec02d0dad)) (q (w 0xb4588426b805a 0x1a360168a788d03 0x1692347c02d111d 0xb43c045a5805a) (w 0x1b5e0168b608d9b 0x2992398c02d1681 0xb401f474d805a 0x1c260168708807f)))))) (q (q (q (q (q (w 0x2bba3acc02d173d 0xb436c4775805a 0x1b8601686e08db3 0xe5a026c02d0099) (w 0xb41144397805a 0xe601680388453 0x152a324c02d0c91 0xb442b454b805a)) (q (w 0x20be0168b1c8f03 0x122a1bfc02d06fd 0x19cc573402d805a 0x20d633584288917) (w 0x1712426c02b0549 0x12243f045c581b6 0xcf41dd448986f6 0xf04236842490a3))) (q (q (w 0x217623485bc90af 0x82a432ca7f09fd 0x22dc212487b8326 0x1b3e00286ce911f) (w 0x207a451c0e51429 0x67427648df837e 0x21ee43d8b0289db 0x251631a86071655)) (q (w 0x16bc1b481a50549 0x252e21e82c90862 0x255e08e80e10cc5 0xc724b5cb5f0c02) (w 0x172c0a982ab05fa 0x5ac0b881b7037a 0x18d4303820f041a 0x1dc03a866292db)))) (q (q (q (w 0x4d44b586fe92ef 0x4cc38e812f0e7a 0x21f4216496b824a 0x41c044497d95ce) (w 0x260e0778990820f 0x26a4c8c3c50fa9 0x6fc248499b843e 0x17d417d8bb49373)) (q (w 0x19fc31a88cb0642 0xf14112829f0d0a 0x105c20c87d512d6 0x276615f837e939b) (w 0x1b1c321836104ed 0x87c11082b90b9e 0x19f41bf86cb0736 0x25ac57b8b0b15ae))) (q (q (w 0x101c3b387c31006 0x106420b85b905f6 0x112c102850c84ef 0xd8412f8195098e) (w 0x278432f864106ba 0x14ec15b880f133e 0x1a94335839b063e 0x2b5c33e862b1096)) (q (w 0x2bdc22c8ae71616 0x10fc3f2871d0266 0xbec13b881d142e 0x20542da85b90a42) (w 0x20144e68819120e 0xcdc3b387c31006 0x65620b8419080e 0x233213bc12f105d))))) (q (q (q (q (w 0x101e07582a51566 0x24220cc3e1099d 0xe3232fc1f703f6 0x91c3d843a38746) (w 0x1fbc2b58b94919b 0x1c7c05e879e920f 0x16344c583fe939b 0x2534051812287ff)) (q (w 0x28e00480050102 0xd024a6c0ef1589 0x36c3c3434187c2 0x262e17d89ce8f0f) (w 0x28024eec2bf0e1d 0x232c22c4a01844a 0x28461168550941b 0xee2509c22500cd))) (q (q (w 0x137c57444898912 0x1162512c3e109bf 0xa1c1684947928e 0x2ac0864a2d8b46) (w 0x28d61418aa2821b 0x20ea525c6a508b1 0x1a9a532c89d1446 0x288c44e46a783de)) (q (w 0x2a06053826694f3 0xa7a544c46909c5 0x5845834a95878a 0x27fe09c89fe953f) (w 0x265618489950b6d 0x24fa4fbc19b13ed 0x196c5734aa3851e 0x16fe35385be957f)))) (q (q (q (w 0x2b0e1df81ef1615 0x2dcc563c6910925 0x160256dc7e50fc2 0x1b40da86f5132a) (w 0x8742ab868f0416 0x14ec3ef81730f8e 0x1f6454489fa8aaf 0x14241ba837b0766)) (q (w 0x6c2ab85590a42 0x125424e87c703de 0x136c3f281730fc2 0x1ddc29d87df15b6) (w 0x1a9435186070f1e 0x1a9c3f1853908b2 0x251a2abcac30b7e 0x2dbc448458186f6))) (q (q (w 0x155c35387e30552 0x265630c86a2928f 0x1e3c391823b0526 0x17244a3898b0036) (w 0x23dc3ef88c102e6 0x16fc3bb853b0a72 0x1a9c3f1878f03de 0x2aea2dfc01b0aae)) (q (w 0x17261798577049a 0x136c4a3c47d0ab1 0xb542cc821d0dea 0x183c31586cb0646) (w 0x5cc2e4823b0526 0x224429d88f70fbe 0x15e42c487770fce 0xd8c29e88f90b76))))))))) (q (q (q (q (q (q (q (q (w 0x7bc2df830b0a66 0x1a9c3f187dd0f1e 0x100200dc01b0aae 0xd8e208845d014a) (w 0x14e447b828b0e45 0x111a145c25902c2 0x1162200c3e106f6 0x2afc3694411910e)) (q (w 0x166609584d28aaf 0x16fe1a2883515cd 0x13222e4c8970239 0xe20bac4a102ea) (w 0x267404f46a78a86 0xc2c5b3409f830a 0x27e0be809f0612 0x28dc54c417d854a))) (q (q (w 0xba4457809f0c5a 0x94c4008aaf0ef2 0x27c4ac854102fa 0xc2c0fc861a85d3) (w 0x25642a082e90396 0x96c33c8253013e 0x87430d41f9915e 0x49454d42e980ce)) (q (w 0x2d9c0e582a905d2 0x94c0be81f9058e 0x27c457825b0cf2 0x143a04fc09f054e) (w 0xac43da417d9496 0x260c0ea874283f3 0xba62ad861484b7 0x82a248c2470921)))) (q (q (q (w 0x174c2fa420b844a 0x20540df868c8ba7 0x1d9441846158f66 0x2b8230dc00901ea) (w 0x4f449245d38ba6 0xc3407282f4827b 0x34c1b889388da7 0xc344ba4371819e)) (q (w 0x11860ea84608e87 0x1f1a07fc0ff020d 0x1f543e887cf0bc2 0x2a1421341078f92) (w 0x1dde249866915ae 0x2b9a113c2270e71 0x104c20247798cd6 0x1f7612b8b428f1f))) (q (q (w 0x258a276c36109d9 0x2a9a3efc1a111a6 0x2f421448018586 0x69626881a48853) (w 0x2562268c3d704bd 0x9c4ac48358056 0x1f7c556889e9123 0x68412e895b03e2)) (q (w 0xa8415389ef0506 0x243c13347df84ba 0x1d9442280590ec2 0x227e47a80f313f6) (w 0x1c92302c1610c09 0x3d447248d388f2 0xcd42c68098924b 0x204c4a386fa8133))))) (q (q (q (q (w 0x249249cc2250446 0xd1426849258012 0x251e07988d489a3 0x256e0c082c70549) (w 0x952145c53d0515 0x145d342558582 0x260e0708a1492eb 0x26250ac00514c5)) (q (w 0xc42140998672 0x3f600280fc9087 0x1a9a472c00911c9 0x1d5411846a78a7a) (w 0x28861c28a208463 0x27da4a7c005129d 0x3bc3ab49f7895e 0x96e004825a8eaf))) (q (q (w 0x24e20f3c1e711bd 0x167c1ff48df843a 0x1362c9804c87ff 0x2dda07ec53b01f9) (w 0xb0c48f4407880e 0x2c607b80b0923f 0xffa46fc7fd11bd 0x13d40d143ff8b06)) (q (w 0x292e07388ce9273 0x298e18583091559 0x12bc2624a858b72 0x201408485b49513) (w 0x1f6254cc4bb0972 0x122624483bb173a 0x1bf20d2c3690349 0xe841c5436980da)))) (q (q (q (w 0x1c3415f87b48717 0xad615a83b68743 0x9861fd82610aed 0x27021fdca17147d) (w 0x7f436f419f833e 0x270645880b51396 0x206a0fcc1f90f11 0x206a51fc79b0562)) (q (w 0x272a54dc7d70c92 0x17ba553c0b503fa 0x26ec3eb45ef906e 0x26ee3e787d30e1e) (w 0x27da2c5c58b1485 0xd1412f4a438dd2 0x2aee09c89f8955b 0x6a623281a908cd))) (q (q (w 0x1f4a098c1311615 0x19442164ac39706 0x2f438b4651934e 0x2b6e55684270f2e) (w 0x2bbe017813b01a1 0x194a578c8210cf9 0x240c40b465389ba 0x19641de49038f32)) (q (w 0xdec1dc4b0788b2 0x35c14280d09613 0x25e62c18978850b 0x1f42588c3010e59) (w 0x6fc3664b19837e 0x246c35a8a76963b 0x1b7235ac6bd0c3a 0x16044094a7792f2)))))) (q (q (q (q (q (w 0x29043894b1f8fe2 0xf245084a418fea 0x2c8e11285509423 0xf8420c8a0509bd) (w 0x7e00f84c2940b 0x1b3257dc2c915f5 0x1c02592c0db0602 0x1442a4b2b826a)) (q (w 0x2a34237863e90ab 0x1c0a31fcad71616 0x3142e34b2d857e 0x31615582ad133e) (w 0x2cf60de806f0c05 0x1422571c0bf15c5 0x13121cac395073a 0x1b720c9c19d0326))) (q (q (w 0x22744bc8aed0506 0x12941264283816a 0xfc421b842e894b 0xdb61b685aa8a13) (w 0x4cc576c12f0e05 0x2d411b83129683 0x1eb211bc55d154e 0x1e625a1c7af093a)) (q (w 0x6fc42d48fb91f6 0x2d4e1fb8a06968f 0x18e2141caa70505 0xf7455280470692) (w 0xef41ca835d07ce 0x2c244c3849d12d2 0x1164352865906f6 0x29921a4cae70ce6)))) (q (q (q (w 0x11a44be43958b06 0x4c61e3813087bb 0x154a1f3caf70cf5 0x193c1c04553941a) (w 0xe06258839903da 0x1f6a31cc4691115 0x12b43f488031556 0xb0c152464f8966)) (q (w 0x28360028a828fb7 0x16f2160c2c11669 0x7fe188811503fe 0xc4a370c2250dc1) (w 0x1f7a532c5b90c3e 0x9744c088d7014a 0x6360c684309303 0x2a0e1d383ab0ab1))) (q (q (w 0x2aae07180e10d5d 0x198a59ac43d085d 0x10441064b5781de 0x18045ab811e96b7) (w 0x15624bbc89b12ee 0xee0fe81fb0076 0x1e120fdc8b30cc5 0x7f615f81331426)) (q (w 0x7a420683611485 0x19c1db86d904f6 0x269c14f839b139e 0x4cc3e1876707ce) (w 0x290a0fec1fd057e 0x7a420683610782 0xedc36c8b0b04f6 0x1d9c4e78ad700ce))))) (q (q (q (q (w 0x1c7415f81330f86 0x7f60fe871c8cc7 0x1e72521c92d0e39 0x128c19186151652) (w 0x1e1435186350266 0x2ca618a809a8c2b 0x22fc3068aa907dd 0x1e744f68b29139e)) (q (w 0x1432306c2d91006 0x544e388d9008a 0x180c14b893f048a 0x183415781730526) (w 0x14ec2f3880f0d32 0x1d9c30a821f0442 0x186440e85471006 0x1a9424986910bae))) (q (q (w 0x20540df82d908b2 0x1e143518635135e 0xbec533460d8266 0xabc59448d9939e) (w 0x200c10f822111b2 0x20540df86a30bae 0x29c445f48d98f0a 0x10e446c832105f6)) (q (w 0x18d44028435142e 0x185221ac2d90d46 0x654504443985b2 0x10d421c88d90f0a) (w 0x656099881d0c1a 0x2ab43f283fb113d 0x15644d6853107ae 0x1f5458683ef09f2)))) (q (q (q (w 0x87429d880f1456 0x2b9c335881d100a 0xefc1cd81950f66 0x10d623481331616) (w 0x5a434681b50705 0x1e7417d82a9054a 0x10d425183210646 0x2c2c1cd81950f66)) (q (w 0x1c740998a4308d2 0x1e14351863503fa 0x17d43ea41958a72 0x1e1422c88cb08be) (w 0x1e140ca88190e9a 0x656521871d0266 0xa4c3ea82050b01 0x87c110830704e2))) (q (q (w 0x1a8c30c84a3139e 0x16ec290852b102a 0x200c3b382d9061a 0x2064237873d08d2) (w 0x4cc3c282af1426 0x19041e18b0a83fb 0x128c4e782fd13c2 0x1ecc3ea82af0266)) (q (w 0x1d9c235846d03fa 0x24b43c288030f86 0x7f60ca871d0fe6 0x10d629985a10ab1) (w 0x11f4271858d1489 0x87417d8435077e 0xb1c19184eb07de 0x4cc40282a90586))))))) (q (q (q (q (q (q (w 0x269a21ccaf70c56 0xfbc29985bb08d2 0x1c740998ae710fa 0x13bc1028a8e87df) (w 0xfec34c85810fca 0x156453385ed0a42 0x11a423583c3101e 0x2b5c585853b08fa)) (q (w 0x14e42d488150b1a 0x201440187c309f2 0x21f442b84930d22 0x87440e854715ce) (w 0xc1a1fdc7850442 0x2b5c40a846f05ba 0x9b42c789c71286 0x1d9c17d83fb07de))) (q (q (w 0x10e422c86a51006 0x215c2a38663103a 0x1f540998ae710fa 0x6543f981fd0f3a) (w 0x1e14110821f0e3a 0x2c2c235866084db 0xc7c15b89e115ae 0x200c3e1876704da)) (q (w 0x21f442b8af70c56 0x1c74099878515ce 0x9b63ea81950fe6 0x5b63c281e502d9) (w 0x2c2c23583c30c85 0x2b9c43e885715ae 0x87c0b6867c87df 0x5b622c88870f0a)))) (q (q (q (w 0x173c15b826d0645 0xfbc57b862b0ece 0x10e40b687c31006 0x151c331881d0fe6) (w 0x6540fe879d0faa 0x19a0b6c71d0266 0x20620cac2210576 0x1f540ca816d0c92)) (q (w 0x5b638e81330f0a 0x5b43ea81310dfd 0x223c1dc416d8e3a 0x119c231837508d2) (w 0x9b64b58b0a83fb 0x180409d8b0f12ad 0x24240fd42bb82da 0x7ee0b6813b0c02))) (q (q (w 0x1eca1fdc2230b31 0x175c4bb873d0f0e 0x2054351813b0576 0x5b411185390dfe) (w 0x25ac3a688190fe6 0x10e64b5867d0f0a 0x1bfc22fc2230cf9 0x25ac3c2843903f6)) (q (w 0x13e623489210873 0x7ee0fd8b8b04d9 0x4ec15d8977117d 0x2c220b6c43902da) (w 0x1fcc3ea8b8b15a6 0x1e14573865b02da 0x2c8a0fdc81503f6 0x2bdc27186b109f2))))) (q (q (q (q (w 0x7ec29c881907a2 0x1e144b5816d0dfe 0x7ee28c85ba82db 0x2a5215dc0e30be1) (w 0x112c41143d18cf6 0x13e615480668873 0x9aa28cc3c71615 0x264440c426b825e)) (q (w 0x5b6136816d0a7a 0x15a2136c595139d 0x170c31e824307be 0x14a44e386a90d56) (w 0x640f5819b0a92 0x844346835f008a 0x212c3518607150e 0xe6457486bd08b2))) (q (q (w 0x1302121c49d02fa 0x182a1efc2fb062a 0x10b2260c46b08da 0x5d41bb44398872) (w 0x18ec57283bd06f6 0xf0c1e0848f0c16 0x19cc43e884b0872 0xf641f08ae708b2)) (q (w 0x1ec0904175868a 0xf6609289f886ef 0x37c4b683190d99 0x10b206fc06f037a) (w 0x170c26083510766 0x109c12f801d067e 0x37c33d866b0ce6 0x37e3518af715ce)))) (q (q (q (w 0x38c07083d90e0d 0xf6606a8aed136a 0x37e06f80dd099d 0xeea197c32f02d9) (w 0x2f43cd442d8cba 0x183c2f1448f8e36 0x14a60c58122899f 0x2e02295c4bb1665)) (q (w 0x5b22c7cacf154a 0x156c27e45778aee 0x16661f0835089fb 0x15da2d0c95305c1) (w 0x15861eb849b0ac2 0x5b22f1c4690d69 0x4244e545ed90ea 0x183651089708be3))) (q (q (w 0x28f230ac64506a5 0x24a43fa463b8a42 0x2354436463d902e 0x1f9a32ec2f9115e) (w 0x1abc05385e10a52 0x19740b6881111aa 0x198611d84930d7e 0x205c33088310fe9)) (q (w 0x150446a86af014e 0x23543538a6a8cc3 0x197617c865d0cc2 0x1972330c07b0245) (w 0x7320e9c1d30a86 0x74e0e981cd80fe 0x198e41880a7124d 0x86433183c70c79)))))) (q (q (q (q (q (w 0x74c3eb81cd00d6 0x1c0403e807f0d5e 0x11a44aa41cd80f6 0x18f642a816c83a7) (w 0x2b42331c0bd07b1 0x1f4a34cc7cd00da 0x245456b436986d2 0xfdc0b642b5856a)) (q (w 0x9a62ad826887ef 0x5b212bc25702d9 0x15cc0b6425984b2 0x15d62ba816c8ae7) (w 0x5b2253c55b094d 0x15bc0b646a790da 0x99e2ad82668adf 0x5b2202c55b0809))) (q (q (w 0x16240b645838b06 0xfc61f8816c8b13 0x5b2201c55b0805 0x15b40b643fd87fa) (w 0x97612e816c8adb 0x12a22c2c58502d9 0x156c2c844a98ab6 0x1aa64e5816c8b23)) (q (w 0x280a35ac95902d9 0x264c0b646bd8ab6 0x1c1e420816c8dff 0x287238ec55b1411) (w 0x27ac0b6473d8ab6 0x1e162ad88ec8ecf 0x5b23c3c55b1465 0xcc0b643ed87da)))) (q (q (q (w 0x1c962ad87248067 0x286a3cec55b14d9 0x156c53547b38ab6 0x1f5653a816c8f87) (w 0x5b20ebc55b03ad 0x29240b646bb8d76 0x1f9e458816c8fcb 0x5b23f9c96f02d9)) (q (w 0x23e40b648039566 0x203e2ad8a90900b 0x1262196c32d02d9 0x2a5c0b644998ab6) (w 0x206646d816c902b 0x5b240eca5b02d9 0x1dc40b648239266 0x210652b816c8ee3))) (q (q (w 0x5b242ac8c102d9 0x156c51848579592 0x2d605a816c90db 0x5b243ac89d02d9) (w 0x15740b648839106 0x223e4e1816c8abb 0x5b244ec8d702d9 0x156c517489f95fa)) (q (w 0x22fe2ad8a929163 0x5b234fc55b0d3d 0x13ec0b648c193ca 0x2c62ad80b089f7) (w 0x234a114c55b0451 0x156c3a948d38ab6 0x235e2ad8bae8ea7 0x5b22f2c55b0bc9))))) (q (q (q (q (w 0x9340b648439086 0x426084816c849b 0x5b202ac05502d9 0x2b7c0b648d9967e) (w 0x1a26344816c91b7 0x5b23f5c7eb02d9 0x156c311418f831e 0x13662ad84d88c47)) (q (w 0x5b2476c55b13a5 0x27140b648f9934a 0x22e645c816c922b 0x5b2490c55b149d) (w 0x27bc0b6492994f2 0xa2e145816c925b 0x41a12dc55b04b5 0x1f7c0b641078ab6))) (q (q (w 0x21162ad88448fbf 0x5b2375c55b0dd5 0x156c3c748919122 0x2006400816c8f1f) (w 0x181241ac83502d9 0x156c0d446058ab6 0x24ce553816c8353 0x5b236ec6dd02d9)) (q (w 0x162c0b6493f94ee 0x250e4e0816c8b17 0x5b24aac97902d9 0xe540b6426184c2) (w 0x1296252816c872b 0x2832327c55b0c9d 0xa0c0b649578ab6 0x1426284816c8507)))) (q (q (q (w 0x5b22adc55b1501 0x8dc0b6436d86da 0x25664c0816c846f 0x5b24b5cb5302d9) (w 0x161c0b645f18be2 0x5b63ee816c8b0f 0x2a3eec8670f61 0x1f5454c856d0d72)) (q (w 0xfc410b84ab10aa 0x24dc375817f12ce 0x10c446a80f3000a 0x1914585417f8056) (w 0x484092853d042f 0xbbc3b446b980fe 0x1da6152851304fa 0x21523eac1790435))) (q (q (w 0x7d40038ab1080a 0x7d600280030eaa 0xbb40fa80310365 0x23fc3ea82130396) (w 0x49401e876905a6 0x15042a1853d0956 0x265c0bf88d501e6 0xf603f81210d72)) (q (w 0x7d62cf83ff085d 0x1e3c0d985a3085d 0x1429b87e703ea 0x1c219803106aa) (w 0x14dc3f38a9f0f1e 0x1410981cb05da 0x150c2a0853d0956 0x219451a80068367)))))))) (q (q (q (q (q (q (q (w 0x86c1788079045e 0x14f446a80f30366 0x1fc440817f0a86 0x6ce35c8997007a) (w 0x14ac003837d0b51 0x86c03c822f10ca 0x235444081b305de 0x265c0bf85430a7a)) (q (w 0xf601e807f0d72 0x144c15482ef0fa9 0x23540bf803d054a 0xf603f8121024a) (w 0x1e63f281d105e9 0x15dc1eb848b088d 0x22ac3a8837b01b2 0x5340a785410d92))) (q (q (w 0x5fe07580ef007a 0x3ac0bf80f30bc9 0x20c20bfc543007a 0x5fc41341b387ee) (w 0x23bc36a4213807a 0x5fc10981230432 0x22a4446403d807a 0xf6457803c82ff)) (q (w 0x522109c3bf0849 0x21620a4c8d5115a 0x1e3210dc459093a 0x1cda117c7990b02) (w 0x1eb2169c739092a 0x31a176c7af092a 0x13b42a740c7899e 0x57448f42ef8aa2)))) (q (q (q (w 0x1eb45b9878886fb 0xf3455b43ff8f5e 0x133e09983d8884b 0x2bd2276c6c115ad) (w 0x19243d145518d86 0x91c4dc45778f62 0x16a62bc83b68b03 0x121c1a145758aea)) (q (w 0xd0e573867310fa 0x1c9a243c1310dd9 0x14d4391426f84de 0x28ac41f82670b76) (w 0x14d63ca8a170f0e 0x14c435cc74d0f35 0x25743cd46c185f6 0x2c2c3a6867d077e))) (q (q (w 0xbec36085b50b3e 0x1e5450b80130a6a 0x14d441787908a6b 0x1c2c094803d04de) (w 0x1e3229ac727087a 0x14ec3cd459f8c92 0x1c9c097859f0d83 0x20dc47f837e8dab)) (q (w 0xf7a3b4c79f0f2a 0x16c43a686b10af2 0x1c943cd862f15ee 0x1b543cb812f0ed2) (w 0xf400985350f3e 0x1e42137c72704de 0x1d34592879b11a6 0x271a1efc7890602))))) (q (q (q (q (w 0x65410d82b7043e 0x14ec3cb89cf0dae 0x1e2418087450a8e 0x2b5409787990726) (w 0x2a543c645358026 0x1c2c29a86b88b63 0xc0409783df087a 0x9bc56a87890e4e)) (q (w 0x36c59743df8026 0x2a541ad879110fa 0x1e341ba83850f36 0xc4c0f8886d0a72) (w 0x4bc29689190b76 0x12fc3c487270602 0x1c9c00983df025e 0x234c3cd41f184de))) (q (q (w 0x11bc2388791084a 0x1b5c56b8b0b0572 0x1d143c9879f139e 0x4bc3c483010f16) (w 0x14f43cd435b8e4e 0x1b5c58582b7084a 0x1e2c3a28793139e 0x1e24238812f0602)) (q (w 0xd6c21e870b0e4e 0x1c9c0978ad704de 0x4bc4e741f183e2 0x285c41b88ff06b7) (w 0x1e2439383010f2a 0x2e220f8c1f104de 0x19243cd426f8666 0x25843c243858f1a)))) (q (q (q (w 0x15c207871c87bf 0x11a40f884430a72 0x14d6393846f0f22 0x14ec3cb88fb032d) (w 0x6c3c984930d22 0x1e342c9879b03e2 0x1e341e186410d36 0x11c4239878b0f26)) (q (w 0xa7c3cd85350a72 0x65e1f385b10e4e 0x180445989091119 0x4a4096870b0dda) (w 0x11bc3c88197024a 0x4a63938a590e4e 0xc82096c7790ef5 0xf3421286430106))) (q (q (w 0xbfc4ed80668107 0x15f413685950c86 0xecc28741978af6 0x136c00984c315aa) (w 0x1e5c29e879911f6 0x1e6c29d85390ab2 0x1a9424986910c92 0x7c658583bf08b2)) (q (w 0x2232136c1330e15 0x19bc582813d0156 0x40c09e43b38f2a 0x1e5433783b316a2) (w 0x2d4403b80fe8207 0xdc081882d0b92 0x4d437687950cde 0x494136812f0e4e)))))) (q (q (q (q (q (w 0x225c086888c81ff 0x47c042807500ee 0x2143008896810b 0x16e40d38a2c810b) (w 0x4040828aef019e 0x23c044811b112e 0x1dc2e44085810a 0x2cdc4fa4085810a)) (q (w 0xbc01a88970222 0xbe07f8125010a 0x9b4017812f0e4d 0xbc09a86ec805f) (w 0xcdc20e8370805f 0x8cc5a28ad6810b 0x3fe23d808f88d2 0x1a441df8b97098d))) (q (q (w 0x11a41a2849312fa 0x14cc29e801302e6 0x40e5b48ad68203 0x40c0808a590e6d) (w 0xa3400d80ff0a76 0xd6207fc47b08d2 0xfdc55c41019112 0x3fe23c816301fe)) (q (w 0x40e40e824d08c5 0x170a082c2b1076d 0x4bc18f80c500e2 0x1ed44708b3d15c6) (w 0x205c3eb881115ba 0x1f14403876b0e7e 0x18643038635051a 0x4c00d81050d46)))) (q (q (q (w 0x40c1fb828d0a7a 0xbec554853911ee 0xa34586861f0af2 0x14ec29980ff0b76) (w 0x13dc3bf855881ff 0x201423c81f708a2 0x58c07f89330b06 0xf5449740ff8a66)) (q (w 0x40c5a284be8207 0x14cc0b1889509ee 0xf5c35b411f88f6 0x91c01f856701b2) (w 0x13dc29e801307fe 0x15e40b1828d09b6 0x14e424986bf0d22 0x16ec17d861f0a76))) (q (q (w 0x3fc08f8b0d0a66 0xc841d888de827b 0x117c377424d848e 0x14f45a28013049a) (w 0x18d409e855908fa 0x7dc2c685390d46 0x2aa4586861f05f6 0x14cc0b1811f0b76)) (q (w 0x7e41ad411f81fe 0x213c405413d8e52 0x91c17083b111d6 0x1a8c30c85d7027a) (w 0xa3429e85390026 0xba4188830b05f6 0x3fe29d80ff023e 0xa340b082d101a5))))) (q (q (q (q (w 0x1dec520411f82b6 0x185c307866b0d96 0x47c5d286631582 0x47e146801b024a) (w 0x47a09ec3110a4d 0x4f435e411f81fe 0x4f619a853305d2 0x8cc495424d81fe)) (q (w 0xcec4d08b4507a6 0x58c0ad8161094e 0x4bc39f426d8a66 0x107c4d083b706b7) (w 0x14cc08f824d04da 0xefc1ee861e823f 0x26845a282331256 0x47c2bc853302b6))) (q (q (w 0xba208fc0ff027a 0xcec1b7855903ee 0x58c41684170886 0x47c2c8861f0a66) (w 0xc2c27e411f82c2 0x14cc08f813d82c2 0x14cc2d485b6823f 0x2be40ef424d9656)) (q (w 0x9b602f8201161e 0x120429383d31255 0x14cc29e826c86df 0x8cc1b782330a72) (w 0x3fc2dd85b70b12 0x47c126815b0a66 0xdc495424d824a 0x7dc0ad803b0cbe)))) (q (q (q (w 0x16d40428b40806f 0x2d1401b847d0b12 0x47c126831105a2 0x58c0ad8161051a) (w 0x10ba01dc1250a66 0x49441b80d3082a 0xdc1e98b4108fa 0x4942998163168a)) (q (w 0x56c0b082d10622 0x4242dd4037851a 0xec01b853305d2 0x4944db403781fe) (w 0x216071811c8077 0xd6a01dc03b02ad 0x80402f811f8562 0x8cc4cb853903be))) (q (q (w 0x239c44d80090a66 0x43a02fc125006e 0x2ac070806506e2 0xaa40b1805f168a) (w 0x17e092803711ce 0x11a446383c712f9 0xa345898b451552 0x17c01d8601006e)) (q (w 0x80201dc03711ce 0x8cc03a805d126a 0xc4408f405d8a66 0x1ca201bc03b006e) (w 0x5d406f403b825e 0x1c84399872b0e6e 0x6c02fca47025e 0xa3449985f108d2))))))) (q (q (q (q (q (w 0x1965b484590cb2 0x14e406fc3b1120d 0xec0328247007e 0x14f400986a30bae) (w 0x14ec17d80ff0a66 0x19601b830b0622 0x25942dd81d30239 0x2ba4338812514ba)) (q (w 0x226c3008156823f 0x6c41b823882eb 0xa34234852700be 0x80403185bb16d2) (w 0x4c0ba803b03be 0x1964092899700ba 0x2da429d811f08b2 0x58c5a282330a72))) (q (q (w 0x17629980ff00ca 0x2aa202fc4f70205 0x14cc0b1805f0cde 0xf84217801a8207) (w 0x16dc2bc84df07ae 0x91c554847f1446 0x4d409983d90dde 0x14cc4028163051a)) (q (w 0x40c489812515f2 0xdc07f805d00ca 0xdc25f8aa8806f 0x1ed45a3881080bb) (w 0x1a745518af480cb 0xab42f585cf0d86 0x81c1a441038556 0x14f43d18013154a)))) (q (q (q (w 0x273c17d85bb08d2 0x1ebc3d3810300ce 0x151c3d487a10e92 0x1a4401b853303c2) (w 0x116435284930d7e 0x884565411f81fe 0x5cc544817302eb 0x151c033853d0026)) (q (w 0x74e249869103c2 0x74c081828f1511 0x15e42b28145047e 0x151c08f830b0b6e) (w 0x1a4401b853303c2 0x7d208fc4930d7e 0x6c34688df09ee 0x5cc3028a05036a))) (q (q (w 0x11a42bc858d0026 0xc2c2dd85b70a7a 0x47c24e8b430fde 0x14e42c98533051a) (w 0x7e44c5411f81fe 0x4f629982e9027a 0x28142ac81f50035 0xe5c37c805f08fa)) (q (w 0x11a43f6816302f2 0x16dc2c685790b76 0x6a02fc30b0a66 0x261c1eb8613166a) (w 0xabc38b87cf0fda 0x14f4234801300be 0x1eb4405830b0b76 0xa3409e8539023e))))) (q (q (q (q (w 0x17e07f80370a66 0x2e8439b8301007d 0x14e40f98102807f 0xac406d81430fd2) (w 0xc04371891b05c2 0x91c01b81e10a8e 0x1a4435185d70c6a 0x17c01f84930d7e)) (q (w 0x1ce208fc0ff00ba 0x14e4113413d893a 0x5e629985b70af2 0x14e4158813d0205) (w 0x1ccc0bc82fb139e 0x1afc01f811f0e42 0x17c12384930d22 0x17401b81e10a8e))) (q (q (w 0x36c3fa403f81fe 0xfe29d803e80bf 0x24ca02fc05f0e7d 0xac44e740db897e) (w 0xdc07f80db00be 0x273a02fc03f00ba 0x4c29c8b1d11c6 0x36c02f80370a7a)) (q (w 0x2a0a02fc03f006e 0x1c1c2808481131a 0x7e44e7411f8a4e 0x14ec47b811f161a) (w 0xdc07f815b051a 0x36c02f803f00ba 0x24aa01bc03f006e 0x106c24083a7011e)))) (q (q (w 0x3fc293815b0b6e 0xbec402805d0b76 0xde01f8533006e 0xfe14a8b010525) (w 0x11d202ec12f0e6d 0x1e5c56d898f07b6 0x1e6c29d878b0f26 0x4a407d83c50786)) (w 0x285c00d8a230736 0x5f8f2a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(5,1026919682631073959),(6,1026919682631073939),(7,657604719695413264),(9,1425454),(13,14362787926),(15,59485062437019639940397353020015870024),(17,109962371203209),(22,1117019163707261062),(23,12214255649),(25,9003029041347177382002),(27,16174653495),(28,1117024664419754118),(29,102265050841121),(30,14429937839),(31,767611684168065468537604784168),(38,126456119214201),(42,846779546564911218),(43,1053963273782313164),(46,126454307012641),(47,56829547677124101814361508006836428854),(50,6125901788082387373775800200724527),(51,3758489632),(60,6936818041062712983666),(65,3568273056011801837118613910599738008440946720),(66,10738704523),(67,14698496157),(70,549957784193497929607120731413282958934050),(74,14362820694),(76,136903896244412),(77,52174511276858908223245567086349860904),(79,1080966727188471920),(81,1035928531287302288),(88,8080637777418975797363),(90,136903963148402),(92,32989308665882),(98,7870322672225898957079418149060642),(99,11474127033020337799188),(106,10201727009),(111,6369256037377222894484793686614043),(116,120409073991837),(126,132503433339027),(128,5030488237821161571976616226324502),(129,4126125166018348756271647798104106132606124066),(130,8121122871),(131,916146359718113035512695078962),(132,121510666362994),(134,66496823744058005826723980),(136,8117346603139205382289),(148,977381185167450166),(150,63228026216470),(152,5301805073),(164,96218475872402),(165,94018043199622),(166,98416089710726),(167,124804368777350),(169,14905419600110310195234),(170,92918531571846),(171,95117554827398),(172,99515601338502),(179,194621209362531),(182,100617461899378),(186,3991996744684384869592982791661288652735299618),(187,1630361895557636173),(189,10847144912192706764806),(190,58830449360938),(191,80273610948662),(197,126458267320463),(198,8486475169635084075175),(199,9187559539073642471538),(201,1612345298024603689),(202,25841274978329),(203,164716107881909672765056276547289361956896),(207,12282372265),(209,15705358563),(210,131957033328807),(212,8080637785666051260531),(213,1121528264047395029),(215,131957033476281),(217,8634062633022300176498),(225,1310747),(226,13318999609771288756258),(227,1062978719843696715),(228,10994736881380184383498),(230,1116995523670302840),(232,842269349062525062),(235,69520097640890996618289267),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(241,2312442299146564760276648040136722),(243,13429720619805338624043),(247,14362001441),(248,584363920308719109600925106208),(252,1116994974383554617),(253,120959903695019),(254,66196436950010233708871694),(255,9003001995006777204884),(261,1360149213027319846),(265,193528072994848),(267,16107307040),(269,517973337956999210),(276,12618608837559654735894),(279,8633895941007986835498),(280,129756399468732),(283,9187496483181703692402),(289,156548001685547136136507382776407676731426),(295,702641815480746017),(296,2312442300355490579888528234397714),(298,100617461899411),(299,100617462112370),(300,102816485367922),(301,8670811987839701573747),(302,102816619585650),(303,188022327492678),(304,1017931725836279922),(305,950361788171845811),(306,1666466566462398514),(307,819754100241612915),(308,837768498751094899),(309,6107562013),(311,136354006147224),(315,745501),(321,136903963377778),(322,972877036053012616),(325,132503701987442),(328,1085488471173906636),(333,465521978879489530049099808910),(334,120408805433478),(335,23622975520),(337,102814740168737),(345,11437526291494759424041),(346,846743254090383385),(349,96218006134923),(352,6752323570481717518472),(357,1558296054712582170),(361,70730646652354481600380956),(362,1441182670238515217),(366,109411771653779054783848495),(374,70730646787462470421659686),(375,61146921975065661993044060364001869858),(387,247606446115881701997610811420),(406,124256962101362),(407,1121525514999611506),(408,517970588104056911),(416,12765664863547799822362),(417,284756435575738609517805649926),(419,12619077196526933065735),(422,8080372042500636983329),(423,103375185313601849316196424),(424,1558296054712647754),(425,12322888959833724805134),(428,11807033199947459985440),(429,136349911810081),(433,121510397894811),(434,14430118089),(436,1080943082922696719),(438,75264635300050911911919730),(443,11745362065),(446,1121528264047124661),(447,120954399686688),(448,2211005499581924213504224828604426),(449,120409141239978),(450,131953609588768),(451,990912328303599755),(453,128657491894475),(456,134156190711981),(458,75264044981721456765763698),(459,30789479956497),(463,32947139713123221101887532),(464,1116994972370288697),(465,121510666264714),(466,1657386792527921199),(472,481918149437308975),(475,8121122872),(476,1504246261309063182),(477,1504246261309030414),(478,1504245711217672206),(488,226506979270688),(492,10200817688),(495,8117553800061971415155),(500,1116992773615460380),(501,136904701305001),(502,75264524628595319854661746),(503,15052993574142812373024),(504,118211795902578),(506,75264487762133718606119112),(507,120410953375858),(509,32438747373585),(510,120410684416114),(511,7261682063565781206096727329161263),(512,104576326629737570555781146),(513,963886882650996851),(514,981901281160478835),(515,968376736571383963),(520,303),(524,517964540790104090),(530,279804675123404140096965189666),(531,188022327492630),(532,1540278906014588953),(533,837768498281513018),(534,1945599024791339022),(538,75264524538506283131994285),(540,106397794961001806547247174),(547,1558295504352788506),(553,50581561802784),(554,193521630052369),(555,30790016974870),(556,424),(557,11745362055),(560,129205234262155),(570,247616118703174372530829410332),(577,1558295504352665629),(578,12322888959833657434129),(579,819734302320672793),(580,827014676889565655717609332750),(581,347),(582,34760565381070958293868591),(583,8855256894083166822423),(584,517946396431958042),(585,420),(586,517972787932479526),(587,63779392733266),(588,9150535423447419543667),(591,194620672491619),(592,194621209395299),(593,3691380761),(594,1058472916428152946),(596,15436898419),(597,1859759),(607,1810464),(608,14315123812294747291714),(614,131956025802833),(615,1245217),(616,1540347077950365775),(617,32438814507037),(620,1044962120431878259),(623,63779392602162),(625,6174670880),(629,175925887434777),(630,981886983817609248),(631,13282196226605859799080),(632,1121528813870317752),(636,12415533088),(637,75263971163203469512474738),(639,1080992019110232232),(641,13355929156955920621615),(644,118211795427442),(648,15906685155),(649,100617260753031),(650,12550561934),(652,5301862417),(660,126458267320474),(661,134702188298408),(667,1099010266178748588),(677,66528037240864),(678,13208413748962376736809),(680,120906233092572646318964786),(681,62129386946608),(683,3948067152569081397327),(685,950359589014364275),(686,124257096343666),(687,93696068076206599713513494),(688,97863179329587),(693,11585037196439035723823),(694,134704335839346),(695,124808731189362),(696,131951865233441),(697,134155586650226),(698,945853786403782712),(699,131953878056992),(703,1675403390463148084),(704,4243233054552609906714),(705,16712114290),(706,136905641074802),(707,1121515066619011186),(709,120958427046002),(711,896334481541386894354491916330),(712,1117027412326383731),(715,70729060313450381449445510),(716,12765664863547799822410),(718,206716307046455),(719,100063141871648),(720,427411269541433626037819477481425268195334),(722,255041945181199821217651351566),(726,1121523865061097589),(735,56630687948822),(736,100953939833753197487767566),(737,14351864145614343323654),(738,27808651491857247890653213),(739,14315123789751604543522),(741,14942159955973048975366),(742,15089733908562725388294),(743,15089887040847405711394),(744,3449143),(745,4169450592852850892832),(746,66524144861216),(747,3547451),(748,15791237118816493502490),(749,3186959),(751,3186967),(752,111829881547431942942285874),(753,1032476752812825342963425402906),(754,8486484176832459489395),(755,14499591230488700059682),(756,14647165183078376472610),(757,14794739135668052885538),(758,136903291977842),(759,564565645203929936007949082760),(760,1121526064218824818),(761,10884029392041627942946),(762,1657386792527716399),(763,3350823),(764,2150183023526277184971203076702218),(766,968389381021966478),(767,102816485359786),(768,10268844167),(769,463901001343385614),(770,842273197487636595),(771,3547439),(772,1396182408629731366),(773,14315123807345938333762),(774,1058470171944525996),(776,995415378779332754),(778,100954161023551893702041614),(780,3547447),(781,1053962721878720659),(782,3416379),(784,100616455323795),(785,837770147146031219),(786,12683968544),(787,108202661326189092844003375),(788,80273610948675),(790,833262149740863630),(792,11806461172968749006865),(794,3547457),(795,16107937948),(796,1876061),(797,120958896480365),(798,126458266804338),(799,119857237590048),(800,14942313105852063088706),(802,16107307089),(804,7583948832),(805,1163297),(806,1035908187906162790),(807,1666451723256750181),(808,1585399020431048783),(809,299615645461887276137289482254),(811,3210102807980673679430),(812,3481935),(813,3514703),(814,74961887160650264221007992),(816,11745312913),(817,684594975807381527),(818,129207382007947),(819,3383639),(820,3449175),(821,3514711),(823,125359158263965),(824,3416411),(825,3514715),(826,50031738880029),(827,127008090284167),(828,1080944184179867760),(830,4026925088),(832,517972787932512298),(833,109412029908202684592807978),(835,100617259786279),(836,9187537010630480781426),(838,26391433527334),(839,463901001410535438),(840,3449191),(841,11476877451),(843,532370438769445160685260710023),(844,8486322008206566809615),(847,1117027412192166003),(848,3416427),(849,432),(850,3481963),(851,842271545871089778),(852,136905037152370),(855,1116972981198831736),(857,96217737674904),(858,102816619479154),(859,1026941125658214554),(861,9187496480434736799858),(863,3449203),(864,127005807738934),(868,1053922586415644778),(870,32989308600346),(871,1035946124077547667),(872,10738679823),(873,12550750365),(875,3959816221),(876,8121024568),(877,128653330300961),(878,9187505468389987778674),(879,1026919683100868776),(880,508963937866604576),(881,1441184320109936669),(884,2454431560583041301546289728946210),(885,981904029939548275),(895,124259244089458),(899,124259646742642),(900,66528037625912),(904,1035907085978181711),(913,8633923006042299809964),(914,1117025213504659571),(920,544997681010171936),(926,1040433780785995891),(928,1121523315305160857),(929,12550815901),(931,6715335494645951447094),(933,837749804301860922),(934,62126433886240),(936,80273610948686),(937,981902925864427635),(938,1876156),(939,120409141239947),(940,103371644061172647355605014),(942,1035943925054292115),(944,8633918497494601515146),(946,1053958323832209555),(947,9187505489833484804210),(950,4169450593402606714912),(952,9187541523578440188018),(954,1504245711217238030),(955,986372986628210710),(956,343),(958,1540294300586926150),(960,544997684231667760),(961,16108003420),(974,69520097640890996618215539),(978,8486493186235368398982),(985,837770147146121331),(993,6899902034917157068915),(998,8486322008206566809616),(1005,136901480063142),(1006,1080966175620202557),(1007,102816619380850),(1011,136904365719666),(1013,70729060313450380912541810),(1017,120411020517490),(1020,1035926881885814886),(1024,136901480063090),(1025,102816686727282),(1026,136905036890226),(1028,9150404814659709632569),(1031,9039742366815723044979),(1034,136904768422002),(1036,1121511768487010418),(1039,1639370194860736556),(1040,131953073455153),(1041,986406527370879090),(1042,1504264403250921542),(1044,6973711533054328791094),(1045,120410617389210),(1047,6107168797),(1048,1053962723422060682),(1049,3449209),(1050,896319142465953906),(1051,1026940026482163865),(1052,3383599),(1053,9187577548526832779416),(1054,10738704531),(1056,1026941125993382002),(1057,102816619257970),(1058,6899902032168378056819),(1059,12987016784682498129949),(1060,594245071879327059109264850984),(1061,3481959),(1062,109413756493959),(1064,1504311682318065678),(1065,12281389107),(1067,9003065053099081228402),(1069,11142297321521979711530),(1070,134156257820765),(1071,1441214006924009504),(1072,1080983767806247005),(1073,1441214007192518703),(1075,1080949679992578107),(1076,11142315338119512449038),(1077,136901480013993),(1078,1062978718233084019),(1079,96217066496033),(1080,2629947),(1081,1121523864993988761),(1082,136903694680178),(1083,102816283861146),(1084,963850593868234838),(1085,411078048925822023393198867443441444667426),(1086,3514721),(1087,4169378535258544529440),(1089,9187505472788839506034),(1090,837755852756664378),(1091,3481903),(1093,1876188),(1094,819735405792378934),(1095,1121520564311597170),(1096,842273745229897842),(1097,127005875388591),(1098,125359158419656),(1099,819741454247182390),(1100,136901480038553),(1101,12550668435),(1102,8338910223695174844530),(1103,1121525515335155826),(1104,118761685377159),(1105,12550643857),(1106,14698373262),(1107,120411020517523),(1108,100615112966278),(1109,102814740168794),(1111,12550791307),(1112,6936818044912748806259),(1113,14698152083),(1114,3383631),(1115,2892111),(1116,136904768684146),(1117,12550643865),(1118,1035930179346415677),(1119,569508639911113083534869594227),(1120,828762947488817266),(1121,8855256894081824571439),(1122,2170465435547780508135207559380998),(1123,9664315425),(1124,102816686727315),(1125,3481969),(1126,8855274888140710928435),(1127,10537353369),(1128,8486484158686758821927),(1129,1117025213437550707),(1130,11745312903),(1131,950361788238839923),(1132,1121525511442636914),(1133,1058448729051603058),(1134,1693419988063002680),(1136,11142315338119445266446),(1137,1117021357562339383),(1138,8633918500243380584595),(1139,136349642858551),(1140,2213875027614258954266),(1142,70730241085215083955568755),(1144,100615113023631),(1145,783711007222612102),(1146,120960977617083),(1147,1974499),(1148,9187496482084272898162),(1149,8634112154473641828406),(1150,13208332681418425950255),(1151,136351656902713),(1152,1914091969341636678),(1153,96723216208173269390852128),(1154,9187577558970179969199),(1156,120407261847691),(1157,1026941125658230984),(1158,1058448728716075162),(1159,14765433011),(1160,1585329197416046624),(1161,119856431841313),(1162,136904365981810),(1163,990912328639144083),(1166,981863889644429391),(1168,1103481976277581939),(1169,128652524994593),(1170,8634062617631083839635),(1171,120409074057386),(1172,9187505481584932495474),(1174,846779546565034098),(1176,131951059410991),(1177,136903963025522),(1179,118211594215559),(1180,1121524965713928361),(1181,14698045582),(1182,136351858401432),(1183,9187505488181733982322),(1184,1121528264315543731),(1185,75264045004242751826755698),(1186,15975704552955713945614),(1187,120409074032775),(1188,1099010266179010764),(1189,9187559539076192723097),(1190,1026923531659968651),(1191,1035928531287408787),(1192,101167351947411),(1193,2028404386284037923462673126735878),(1194,136903694557298),(1195,837770147750010995),(1196,8338910223695779127410),(1197,136901479964807),(1199,15839469781),(1201,1026919682631098536),(1202,128653061865505),(1204,12765628834750780792858),(1205,986406525491798130),(1206,71946493676244855658828510660783128590),(1208,129207314784410),(1209,1026938926232289433),(1210,1035930730914758803),(1213,14430126281),(1215,7969961809429587419274),(1217,10537296017),(1218,12322934004626561294410),(1219,481935743771099215),(1220,360331405865566240),(1226,311),(1227,11745304721),(1228,136903694655641),(1229,427413596380028176164827685574127175155752),(1230,1080966725309087856),(1231,14315123789751940145186),(1233,1657386792527921231),(1235,23623073824),(1236,193519348686880),(1237,136904701567177),(1239,1441184319908610073),(1240,7584055375),(1241,100616656593031),(1242,1261601),(1244,481917599077490714),(1245,74962256289173871830360096),(1246,4169450600000951541792),(1247,13208413754460270772294),(1251,33853944681719847509622818),(1252,1085497268138287153),(1254,9150404799263056519191),(1255,4026990624),(1256,1121530461929537689),(1258,11806425144171730042905),(1259,130306826453197),(1260,120954399490073),(1262,83571004522553),(1263,828762946549137542),(1264,14905419600110645796898),(1265,981886983818403975),(1267,14832820437),(1268,127008023134343),(1270,1121528812863414441),(1272,102816485294234),(1273,15975709130772443422734),(1274,819754099772031030),(1275,277330306866150144393750085666),(1276,10738606215),(1277,120960977551547),(1278,819733752699076654),(1279,96217804783761),(1280,4169432579003828789280),(1283,118211594018951),(1285,32989040082969),(1287,8855473083357954695207),(1288,1657386792527716369),(1289,62126165450784),(1290,126458535796883),(1291,1121521666105204940),(1292,134156593627341),(1295,1035946125889568951),(1297,1121521666105114777),(1298,522480784801194034),(1299,1639371844329496620),(1300,129207381745837),(1301,136903963140277),(1302,1103501218134016168),(1307,102816619479187),(1308,981904030141407378),(1309,129207381631133),(1311,1117024661197946937),(1315,119857237147681),(1317,14698127513),(1318,846779546028318867),(1320,564549020739889268130908872841),(1321,127005942538415),(1322,1950085030084952078),(1327,102816619282566),(1328,126458267320454),(1329,124807254859944),(1330,1098999267841179804),(1332,3367548648892260790728930442054176270729756678),(1335,923340190273118349),(1336,8892357580804700209309),(1337,1098998170074448028),(1341,11437499272096421175334),(1342,119311374590104),(1343,15638126793),(1346,1099003118413635752),(1347,13208386729564038815782),(1349,8892357563211104788625),(1350,85771571306524),(1354,193521630437408),(1356,125908712874098),(1357,136355548954656),(1358,101167351988371),(1359,1121528264315601077),(1360,828762948495360138),(1362,13355924648408021327914),(1364,132505916514461),(1365,1116979029653635192),(1366,1540287703248683087),(1367,8412557571359201657000),(1368,1117010919316668568),(1370,68915671629080378624761991),(1373,10537279623),(1374,101167351849095),(1375,335),(1376,11437499272096421175318),(1377,1080990361923018823),(1378,8412557571358463312011),(1379,359),(1382,1067432284041068560),(1383,98967590600782),(1384,1035927975088218151),(1386,8633913996085943459883),(1387,753696),(1388,8043483057952845250653),(1389,103371643899063401735405647),(1390,9150620988537844391975),(1392,1441214007192444960),(1393,11437373171306787553299),(1395,428),(1396,416),(1397,4036587345214876296287292840751223722029154338),(1400,1080959577744703520),(1401,175929981108249),(1402,112443752355270242096021554),(1403,413),(1404,12550668445),(1405,1121523313090437255),(1407,503637843795665278203456558679590902759458),(1409,411078048925814595148352666896638757109794),(1411,43435675926542),(1413,655392),(1414,132505916629165),(1415,10537279627),(1416,85767141957691),(1417,1116992772810154000),(1418,96723215973965194959642656),(1419,15052993575241854238749),(1420,1053885197717987371),(1421,12322888959833657188366),(1422,481918149437284378),(1423,72544183234950545218854954),(1424,25233924197),(1427,12282282041),(1429,136349106503713),(1430,702645112874147868),(1432,132506923532476),(1435,8117382631936224346265),(1436,9187564034427402395801),(1437,1121528812796190873),(1438,3800385095994014294027),(1441,8634112156672665083962),(1442,10470162465),(1443,91277847448039477437923375),(1444,8634098644228005576842),(1445,981870490338172944),(1446,108202698242195238399959087),(1447,13208332681419566997542),(1448,87971266175111),(1450,136351656296505),(1452,1121530463137374361),(1453,26391433527310),(1454,103915124400186),(1457,129757070459037),(1460,10469621793),(1461,94902890714780953148211239),(1462,122407096840672632358789126),(1465,108203104088588605979025455),(1468,9150639005135377129515),(1469,8855491099955487432747),(1470,9187442422394056515736),(1471,131951596797985),(1474,1080949682677350433),(1478,1040432681274458250),(1479,100616052555921),(1480,1116971880478531599),(1481,100954161410866409457967121),(1484,109412029908191688335450154),(1485,1040432681274572938),(1489,842273747645841542),(1490,102264782405665),(1493,102814606057617),(1496,8855144300796162654320),(1500,10335953035),(1504,102814740168732),(1506,1080949132585992285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23e1ed840d092d 0x2c2c56b805f0f19 0x17e2498669005e 0x1e3401786490d81) (w 0x16e4487859081b7 0x11a409488290e86 0x92c06e82e681ff 0x177c0a980c30376)) (q (w 0xd743cc84c10c82 0x4b43be8539003a 0x20dc041801b0f36 0x23fc15f82bd0572) (w 0x1e543c587450f26 0x19a4236846b1616 0x18ac574861d0926 0x3fc3c4879f15ee))) (q (q (w 0x1e440178ad700be 0xedc1b081968107 0x1d143c980830db2 0x1e7c2368b0b0f16) (w 0x2b5c02f80ff0f12 0x11d2041c791005e 0x23fc46e86d906c2 0x4a407d878b0f26)) (q (w 0x2c2c1cd84931066 0x30e3cf802f15ae 0x36c3cb84d108c5 0x1e5441b801b0f1a) (w 0x19a40178ad708d2 0x20c09480e70926 0x20c224805f0186 0x67413a830680bf)))) (q (q (q (w 0x217c57086e103da 0x1a1431a83c50bea 0x20e54a867f1196 0x1832061c0db11f5) (w 0x158c24d80c31476 0x1e4c23a840d0812 0x11fc1c980fb0f16 0x2b5c224805f0252)) (q (w 0x30e24986bf005e 0x2c2c06183c30f19 0x22dc2e040c3805e 0x1e341e3806d053e) (w 0x1e6a06dc76f005e 0x18cc43e84550a72 0x16ec17d82230642 0x36c23f802f0a5a))) (q (q (w 0x8d40f840db8ede 0x14c42dd830f13ea 0xbc1e2879b1552 0x1e3402f812908fe) (w 0x30c3c880db0dda 0xbc585805f0252 0x1d143c980828187 0x1e6c3c682d9005e)) (q (w 0x1e54199833714e2 0x30c18680fb0ede 0x225a041c05f0252 0x9bc467813708b6) (w 0x1e3409c84868187 0x10f4385807f0242 0x4a402f80830186 0x2c2c4fe81228187))))) (q (q (q (q (w 0x225c0418203005e 0x48a061c1290186 0x2c2c22d89fd112e 0xbc0618445026e) (w 0x17c19b83330252 0x164202fc0830406 0x4d437740838b46 0x36e01783848187)) (q (w 0x1c6a06ec6bf0925 0x4d437e40ff8c92 0x2bdc315831c823f 0x4f625f837e8253) (w 0x3a0bcc0ef0f85 0xbfc57f400f826a 0x74e2bc84de832f 0x4a0efc2bf072d))) (q (q (w 0xac418f41f18a86 0x3b4078874a83e7 0x7de39e88a883eb 0x11ec57486a10b1d) (w 0x222c3fc8313093a 0x57c0b2853b0eaa 0x14e43fe81bf02c6 0x57e29e82d90026)) (q (w 0xc4c23d8a990065 0xb640af85b50eaa 0x58c25d84b502ca 0x138a019c4b90672) (w 0x12e425b867d1392 0x4bc445846905f6 0x1eac3aa830d0e6a 0xac42a540338066)))) (q (q (q (w 0x58e234891082bf 0x1e0a0b2c2c910e5 0xc82019c6390066 0x4dc15d42019042) (w 0x8e62028108844f 0x181c1dd8ad1041d 0x92e57386a30cb6 0x1a34351869914a9)) (q (w 0x9b6019833a849b 0x2252173c033106d 0xcc4b942e98066 0x36019800c8623) (w 0x285a003c033000d 0xcc1fa43138066 0xcee01987668673 0x288a1a4c03307d9))) (q (q (w 0xcc337436f8066 0xece01986de86e3 0x1ada1e9c0331215 0xcc55743d58066) (w 0xf9e0198ab487bb 0x21021f6c0330ee1 0xcc44143f58066 0x107e01989628837)) (q (w 0x2a2a221c0331589 0xcc4a644458066 0x1156019892888a3 0x1b72005c0330015) (w 0xcc49f445f8066 0x121e019894288fb 0xe52253c03314e1 0xcc52843958066)))))) (q (q (q (q (q (w 0xce01985ee896b 0x17b225bc4790729 0x19ac11d842707ae 0x12e605e8ae708ae) (w 0x58416183e70549 0x4c0df817c8587 0xf9e3d0832b064e 0x132225dc5390f7d)) (q (w 0x1dcc0b984c3958e 0xc9429d87bd0a7a 0xbec17844d18656 0x14060f285f889fb) (w 0x149e34a865b1049 0xc9c192890108b1 0x134429ac7c10f6e 0x149e29389be89a3))) (q (q (w 0x97a06ec0dd0ad1 0x150e19483250ef2 0xc9c19283c50cad 0xce22b3c7b90652) (w 0x29bc02b447788ee 0xefc045853905d2 0x4bc09f8989088a 0xa9c090827d0196)) (q (w 0xa4426872b0f6e 0x39c1b3802b004a 0x1fcc219829d01e6 0xc9c19283f707ea) (w 0x9629a84d10f16 0x9402bc5430f71 0x14f41f384ba804b 0xd9c12e887686cf)))) (q (q (q (w 0x111c23780d90e56 0xc9c573867306a2 0x1e2c01287bb0652 0x2864189435189a2) (w 0x26221b3c5830506 0x22641f3c3c5099e 0xd443e08327064a 0xc941f3444584ba)) (q (w 0xf9e1a887c1064e 0x1edc26884450f15 0x12ee26a86b4888b 0x18a4005830b00a9) (w 0x62425d82610aba 0x1ad412e82a10342 0x1ef202ac4d10f16 0xc9c19280550a4e))) (q (q (w 0x1f0422287c50656 0xd443e0856706a2 0x4dc08c40558f6e 0x36439583e70233) (w 0x195433884470906 0xca41938325104a 0x943dd80550f42 0x961a887c10f6e)) (q (w 0x1edc012806b160d 0x2622012c327064a 0x49409c86f1078e 0x1561938325023a) (w 0x24dc01586eb0861 0x38c07087b30c52 0x1e2c01280e701ca 0x1a8a02ac05509a2))))) (q (q (q (q (w 0x1543db4261928a 0xcac06e405580ae 0x9611d80250652 0x130a02bc53b0f81) (w 0x15a06ec32b064a 0x1ef444987731426 0xa9c154816901ba 0x1cac09780250542)) (q (w 0x96268878b00aa 0x156161895b083d 0x1a02bc10906cd 0x1dc09140dd92b6) (w 0x99a193c0f3064b 0x20f45c74329921e 0x105c558432b8272 0x24e440a4351885e))) (q (q (w 0x8844e3436789f6 0x23ca1f3c1eb044a 0x38400480051306 0x87c13885ce882f) (w 0xfbc22b89cf032a 0x9409982af0946 0x49e09386e2888b 0x2b5c585846f0999)) (q (w 0x2b8451f89ce8907 0x284a25dcaf70c56 0x1e02261c7d316aa 0x8943cf8797078a) (w 0x13343988a9a899b 0x1bc2e144cd8986 0x1ec2268c02500e2 0x8440da82db09fa)))) (q (q (q (w 0x25c138899f09a2 0xa5c14985d50476 0x1e6c507881b147e 0x130c26687ff0ec6) (w 0x116444384930ba2 0x6542e742118976 0x1d8c3ff802507de 0x402266cb7f0e36)) (q (w 0x1e6c247889f11ce 0x17dc0bd4101925a 0xfbc251868d0176 0x1d0c11d8101025a) (w 0x1ec439d8b1f01ca 0x87c18281e503da 0x1f8c3ff815105fe 0xbec25e84490e36))) (q (q (w 0x31c14a40bb804a 0x2894496879b091e 0x9ec39d87b101ca 0xc0c17e827104f2) (w 0x1f8c05d84cd056e 0x37205dc2fb0e36 0xc2c17a40c78586 0x4062bc857281bb)) (q (w 0x5040a38b4f0eb5 0x5ee2c3847c82a3 0x17fa138c6150fa5 0x19e213cc00707ba) (w 0x273a07ac0f501ee 0x66404d42958fba 0x18d42eb8321063e 0x1ac32281fc8137))))))) (q (q (q (q (q (q (w 0x22cc09181250276 0x6663e980a701da 0x19ec23184690ca1 0x1f4c05380ed15ee) (w 0x18dc48b41998332 0x104443441fd814e 0x11ec0fe42c39026 0x3b417980a7122e)) (q (w 0x2045d580b283fb 0x2294144841d0216 0x23d400480050152 0xefc10e80908153) (w 0x3b405481fc8167 0x243441840a98406 0x3b400480a90026 0x1bf4098871a8153))) (q (q (w 0x4c64518a4b0217 0x80c0f882711019 0x1f8c00480050102 0x1ac573865b07f2) (w 0x2122138c0a91276 0x87c15b835d032a 0xa7c1e0825f08e2 0x1c6c328820d09d6)) (q (w 0x9c43308bab0026 0x6d409281310e76 0x24ec493811d00d6 0x18ac33d866b110e) (w 0x1f8c57b8ae708b2 0x3b405483d707f2 0x6640fe82fb0fa6 0x47409d82168153)))) (q (q (q (w 0x2122098c0ed136a 0x11c4239821f0786 0x1cec32886d7053e 0x1f4c0098417032a) (w 0x22cc09289af0cf6 0x2a43d88af70c56 0xa7a054c1310e36 0x49405486610c8a)) (q (w 0x2bdc33d80ed1166 0x20428a87dc8153 0x49409d81370402 0x18ac08e8009000a) (w 0x218427140ed95ee 0x47409281370c8a 0x3b605480ed132e 0x3842b88ad7178a))) (q (q (w 0x2e144d340ed81da 0x49441e413190c2 0x1f9c19682d68333 0x3b44c1810a83fb) (w 0x19ec098410b8fa6 0x2a4085820195ee 0x94462410b81da 0xa2601285ca84e3)) (q (w 0x11d215bc0250b99 0x943204305804a 0xd76012860a865b 0x21eec0250b85) (w 0x943744001804a 0x10760128a688823 0xe7a224c02512a5 0x9458b439f804a))))) (q (q (q (q (w 0x11d60128b6c88e7 0x1092266c02512d9 0x941f74425804a 0x90e012824287df) (w 0x130226ac0250b41 0x186414b4025804a 0x1e6c0098a0f0d46 0x3d607a83f48983)) (q (w 0x3d607a896b1149 0x2dfa095c12b0e75 0x1cea1fac5711176 0x2c2c24186451146) (w 0x4a07ac3f501ea 0xa1c04143f5807a 0x8e611c86108107 0x118a01ec03d0d2d))) (q (q (w 0xf741ae428787ee 0x68c2b789e889d7 0x88c036820c89fb 0x14d65638a868a4f) (w 0x150e158855f0b35 0x1576170804705c5 0xbfc42586bf0205 0x11642498067093a)) (q (w 0x1ffc40985d50cfa 0xf742e3455f8ec6 0x2b0418b82e08acf 0x124c35185d10bae) (w 0x90c10d456f848e 0x15ee1a28b068487 0x10a638d8ac30851 0x4a2c4c8cd0f35)))) (q (q (q (w 0x11222c6c9e114a6 0xb8c36681b7037a 0x2662171c6a30bae 0x25ac084458f887a) (w 0x14fc3e645918102 0x111c1bd81351246 0x1ac1078a0707ae 0x181c57386731226)) (q (w 0x412223c8c70d46 0x16441888a190af2 0x24c43a980290006 0xbc0098b2b088e) (w 0x111e21e88a0820b 0x15b41f8823903fd 0x188c45080c9000e 0xa944d982a7140e))) (q (q (w 0x2d1452588bb020a 0x9c03b845b000a 0x49408e80d9088e 0x4541d785bc8193) (w 0xc3c1b880cf145a 0xb9c5a280ad0582 0x3240ae82850876 0x860108077024a)) (q (w 0x2b621886eb0865 0x482064c1350df1 0x352010c1250042 0x86010812513f2) (w 0x33e0998a4b07b1 0x2d1408d8075049d 0x4944598021019e 0x414078834c820b)))))) (q (q (q (q (q (w 0x41601081251166 0x23414481710c11 0x2c8453082b3097a 0x1b2c010843d06b6) (w 0x1afc351861915ee 0x6dc0de80130926 0x124412385810286 0x3e4052809301b2)) (q (w 0x83a046c013020a 0x196c30383bb0166 0x2c0318ae70d46 0x5a40c180cd067a) (w 0x188454e894f0866 0x494046802f04aa 0x1ac4cb80130076 0x29421782e716d2))) (q (q (w 0x133c5a2810501f2 0xef41bd86da8017 0x10cc19e8ae70cb6 0x2da4005863d094a) (w 0x291c07c80a500d6 0x4740928121020a 0x1d4090400b824a 0x4945a2800b00c7)) (q (w 0x4c2c085088017 0x4cc43786c907b2 0x48441e80d9110a 0xbc0108125023a) (w 0xe92046c00b0656 0x2bdc26d86790d62 0x14842f285a70a76 0x52c0ac851f05a2)))) (q (q (q (w 0xd41f98413029e 0x3440698013085e 0x265c2848437015e 0xe341958021024a) (w 0x41404684cf066e 0x2360058b0f0016 0xeda049c0e10219 0x53c3f386af1012)) (q (w 0x53c19581010042 0x5540ab814d02b2 0x2c3c09280610126 0x14fc36440af8042) (w 0x41405785e50b02 0x24c3a5832b005e 0x84587812500c2 0x4940e189970026))) (q (q (w 0x2be00584cf08fe 0x4943a580931749 0x3364bd826c8167 0xb42068c105080a) (w 0xb9c1b580d7090e 0xc44136815902aa 0x6640a784cf01a2 0x2c3c1958021024a)) (q (w 0x34e057800b011a 0x34407084b50065 0x2bc0698109099e 0x2340058105024a) (w 0x840cc800e8067 0x2c0198125010a 0xce29e80128017 0xa0a042c0a50809))))) (q (q (q (q (w 0xe2c044408d887a 0xa8c08e4035806a 0x2e0058021024a 0x6fc33c85390d91) (w 0x19343478603044a 0x8403581208043 0x19e2010c83d0e96 0x4c01086490a76)) (q (w 0x2c3c3a8888d0016 0xcac09c89f9107a 0x86451813906ee 0x1c3a044c2af052d) (w 0xaa4005887301fe 0x34629686a8815f 0x47407180e10d91 0x6dc5b540d38c02))) (q (q (w 0x133426885c7018a 0xc6c15682ab062e 0x34c39c40d78c0e 0x4944b28923025e) (w 0x15fc139845681a7 0x1252070c32d0d8a 0x5f200cc0170032 0x4a023c0470092)) (q (w 0x3dc22140498396 0x22e427982e881f3 0xcb42c640ff8506 0x41611d85608203) (w 0x1e343c883310f2d 0x45617f887a821b 0x109a0a6c5410025 0x20cc2e886690a86)))) (q (q (q (w 0x4b43ac87c8829f 0x43424980bd0cd2 0x4b60af87f0821b 0x20320aac3311239) (w 0x2c2a0abc7cf0c92 0xac409e4159879a 0x60e06d8a9b02bb 0x204440b83c50aad)) (q (w 0x6663eb87f51036 0xf1455683450871 0x1f5c3fa881b1022 0x19c4718798837b) (w 0x14b41f641c382fa 0xfa0e5c44106de 0x87c04d403f8be6 0x128415b868a83ff))) (q (q (w 0x93e59088068473 0x95627183b50595 0x152a093c2bf024d 0xcb2142c7b503f2) (w 0x153a159c15308d6 0x21ea15bc4af0962 0xa242fd42c1837e 0x61c593854a8597)) (q (w 0xfa168c7d70fa6 0xfe17f82fd0456 0xb9e25784b11345 0x26e201fc03f03e5) (w 0xf4c06c83751732 0xc3e1eb81bf07aa 0x15ca188c9f70db1 0x6fc04d431b8936)))))))) (q (q (q (q (q (q (q (w 0x82c3b1409b843e 0x10043eb434d8282 0xb402680d90fea 0x11bc18085c486d7) (w 0xe2e4ab803886ef 0x202c3fb875b0581 0xac4398803e8583 0x1d6c3cb82470baa)) (q (w 0x2bdc315880d0fee 0x5f201fc4930ba2 0x2bd416d850b144e 0xbfc2e786ad0d8e) (w 0xe3624986bf05fa 0x6ee0dd81eb0a15 0xe340cd81910a69 0x64624e89cf00ce))) (q (q (w 0x1ccc24e81bf15d5 0x7ae39c87370e42 0x2b9c339846f04a9 0xf5c556809484ab) (w 0xed623d882b050e 0xaca1e9c37b0af5 0xace4748453036e 0x232115c22b0645)) (q (w 0xab4115408d8212 0x34418982828457 0xfb643584868647 0x129a1f8c33b01fd) (w 0xfce17d88bd0132 0x100648a85410345 0xcee1fb833b085d 0xaa417d841b1621)))) (q (q (q (w 0x40a202ca130e9a 0x104e24e81910376 0x131415784db015d 0x5040a3875b14f6) (w 0x10de24986910ba2 0x16d2209c4130abd 0x15e41eb894913ae 0x274221cc5650ad2)) (q (w 0x21a4069443b8b0a 0x111e19e84d88887 0x9c20a3c1470471 0x92411f82430696) (w 0xffc14c82ed09c2 0x1eb43a487a902e6 0x1a442e887af0f12 0x42ee42398926))) (q (q (w 0x128600a800180e6 0x113c26f863b0a19 0x2ba43508469089a 0x3c41c481a8889b) (w 0x56400f444f8012 0x127426e846d08d6 0x1f2c3e487d30fae 0x7e24986910f9e)) (q (w 0x5663f382631229 0x1062131cac311f9 0x91c21c446b8bc6 0x129606081468873) (w 0x4a0e3c521038d 0x1fc0094185830a 0x206101808080ff 0x76a0ecc20303b1))))) (q (q (q (q (w 0x61c00941db8406 0x1f603e8012830f 0x4a03dc07b0025 0x85400942198432) (w 0x129e1018544842b 0x1d92255c4ab0025 0x80c3ae44b58406 0x1426101879c898b)) (q (w 0x1d82285c7c30025 0x80c0eb451f8406 0x116e22d801283af 0x4a01ec03d0025) (w 0x144c00945358c5a 0x14f655080128a27 0x4a2a0c9050025 0x80c42b4543949a))) (q (q (w 0x152e10188be8a8b 0x25d214dc29b0025 0x80c2cb45578406 0x161645780128ac3) (w 0x1faa2c6c6b30025 0x80c36745918406 0x28e10180a28b2f 0x1c8a2d0c20311c9)) (q (w 0x27c00945a78406 0x16a6101861a813f 0x4a2d8c9470025 0x235400945bd932e) (w 0x170e10189248b83 0x6322e2c20315e1 0xaec009418d8406 0x172632e80128577)))) (q (q (q (w 0x25fa0e6c1cd0025 0x74400945cb8406 0x89e113801283a3 0x4a0a4c1490025) (w 0x5e4009407980f2 0x1736437801282f3 0x4a20bc203082d 0x80c26045d193fe)) (q (w 0xe2e1c580128407 0x4a260c86b0025 0x100400943ed87da 0xb4616880128803) (w 0x7ba009c9570025 0x2cf425241ef8016 0x39c47644a58c4e 0x128602284a08bbb))) (q (q (w 0x177e3d687090f61 0x8440a645e38562 0x22cc00745ed851a 0x3e092845b0b7a) (w 0x3c0b980cf00b9 0x2c0f78663089e 0x182415884570bda 0x3e12386a30c32)) (q (w 0x26d446880d908d5 0x3c2f681ef029a 0x1a8c57486190c12 0x3e14685e3048e) (w 0x26141ba80870379 0x19ac54d81ef06b6 0x2bdc573867b0cb6 0x3c3eb881b1022)))))) (q (q (q (q (q (w 0x177c3da400f8a72 0xd3a0dec28d03f2 0x1b0c323857f0816 0xbf41a7c5eb0bce) (w 0x13a4431875b05fe 0x11ae257870909ce 0xe7a2bfc28d0421 0xbfc2fa89b1081a)) (q (w 0xe7e273886308d6 0x1f4c1018ae30949 0x1a441cf880d141e 0x19ac31586b10c32) (w 0x1a8c24986d9076e 0xa340de8ae715ee 0x5342f681ef0562 0x189a101c505001e))) (q (q (w 0x18643488ae3028e 0x1c403786a30926 0x8942bf81ef0b4a 0x206c4088add078a) (w 0x53410187b50fae 0x14e40078505051a 0x35e57180d6801f 0xb7c08d806b0c05)) (q (w 0xa5c06082e301b2 0x1a8c30c81730c12 0x51e15881290442 0x19e2101c83d1689) (w 0x99421742df88b6 0x23640bd42658b56 0xc8c19d810882f7 0x11a417d80b485c7)))) (q (q (q (w 0xdbc23f80d08647 0x30420e439f82f6 0x216c14c8ae30286 0x15fe16d84a582e6) (w 0x1a3c42d80430a01 0x2bfa280c7490f5a 0x91c17f84a50eb6 0x8ac50982750a02)) (q (w 0x2bdc31582250e9a 0x1afc35186190c0e 0xe5405a44a58926 0x1d3450982fb0552) (w 0x12cc2568564872b 0x1aac21b85e8895b 0x7b41ce881f0a02 0x136c2a9854f0962))) (q (q (w 0x181c57b86b1015e 0x2be13a82250d46 0x12bc3fb8b4d0f95 0x284c057801b094a) (w 0xa344ea874d0456 0x1a4457b862b0b26 0x10f413240af8926 0x99606083dc83db)) (q (w 0x1c6c0f6801b15c6 0x31459e82a9055e 0x1f4c2c48a7b0532 0x1ffc40687b1141e) (w 0x181c14680af0ec6 0x124c35f86a30c32 0xbec2968804815f 0x20320f6c74d072a))))) (q (q (q (q (w 0x6c0f6826384c6 0x2bc197849b05c6 0x124c3488505051a 0xb2a057c00f029a) (w 0x50c0f281c9012e 0xa4c14b8043002a 0x5cc347885b14f6 0xbf40b58afe8393)) (q (w 0x1d6c12382ff14f6 0x89443181c90f5a 0xb840db8afe83cb 0xaa425c83d883db) (w 0x7bc45c881506de 0x8940e488628597 0x17d40e389848393 0x9942e341c78f46))) (q (q (w 0x2b8c0db84ad0532 0xab415581c7048e 0x10c0a181b50392 0x14140b9868f10b6) (w 0x7b20e3c2250952 0x79418b82ad0556 0x1eb43ad87f7048e 0x3c2c98505038e)) (q (w 0x35c53d41c783de 0x1ffc3d88a0f0fa6 0x18ac14681c70ec6 0x18643038af70d62) (w 0x2b9c32d86a30bae 0x7bc0a684930d7e 0x4d400040d7815e 0x1d3c1a5804315c6)))) (q (q (q (w 0x23f4347885b0f46 0x186430381730c4e 0x7bc24986910d46 0x1aa422083708003) (w 0x17d41ec852102f6 0x402e87cf0266 0x126c57b86b1044a 0x98c007828d065e)) (q (w 0x7bc06b832f0936 0x5342498691015e 0xf72000c00f051a 0x1a3c5718299002a) (w 0x6dc57f85c702e6 0xaac2ae82e10286 0x8940f28317055a 0x3e12384ad03de))) (q (q (w 0x131c26f84db0b59 0x10c4217833d07ae 0x5621e84930d22 0x22142e840438036) (w 0xec09a845b0dde 0xab42bf40af824a 0x19f4033885b04ea 0x35e35186190c0e)) (q (w 0x29ec17f816f0b9d 0xfbc1578a0b135e 0x1a8c30c8af70c56 0x91c24986bf095a) (w 0x1eb431387a28267 0x629c800082df 0x2096c12d0fe9 0x16f426740018a7e))))))) (q (q (q (q (q (q (w 0xc6410484cc82f7 0x26d406c80b90922 0x2fc53d84ad0282 0x124c22b86190d7e) (w 0x6de12381ef0d46 0x71e06081710531 0x1d8c10f82fd0621 0xac450985d5139e)) (q (w 0x2c2c1b086d883db 0x26620f6c2b103da 0xaac0cb420986de 0x65e509874d0456) (w 0x11da131c169088d 0x19243e84265866a 0x1afc21c42ad9026 0xfc40843118926))) (q (q (w 0xc4625f8310866b 0x127440683d10f9d 0x41568af70622 0x2a5400f43118aee) (w 0x66200fcaf70cf6 0x212200fc01f02be 0x15342be89a90376 0x7c40d855f0fa6)) (q (w 0x2bdc33d89a702ee 0x102c57486a10d22 0xcd424e85650ad2 0x91c24986bf051a) (w 0x20f4364401f855a 0x1ce4113813708b6 0x1fbc09982770e32 0x4ce3af87d11016)))) (q (q (q (w 0x1cb458580210c89 0x1afc08387c904ee 0x2bdc33d8a950926 0x104c4064177848e) (w 0x2ba435086910ec6 0x124c35f8247095a 0x7c2c9813302ee 0x7e2bb80010622)) (q (w 0x49445985cd0241 0x1ec32284888267 0x196c083864b00d6 0x2c24986bf15ce) (w 0x7c0578133048e 0x9242a8401f8002 0x10a099c2710bd6 0x1c6425281730552))) (q (q (w 0xa34409880b03ca 0x12b430c8af70c56 0x7c2bb86bf048e 0x435186070926) (w 0x1cc44ea88170b26 0x7c57b862b1026 0xc5453d40438002 0x91c1d88173168e)) (q (w 0x11d45b188d082ef 0xbbc0a981710a42 0x894509822b0416 0x5dc406803f117a) (w 0xd3417d82fd05fe 0x10c0df85810762 0xa342bb8247095a 0x181c57b86b10c56))))) (q (q (q (q (w 0x124c35f86a30c32 0x9cc24b403f803e 0x82c21182710ad2 0x23f427080c1017e) (w 0x1ebc3d8823902e6 0x1ea43d68b4307fe 0x1a443518607051a 0x7c00084930d7e)) (q (w 0x3c15881c88087 0x2bdc31588131016 0x1a8c2eb86190c0e 0x7c00084930d7e) (w 0x3e01f81ef0086 0x6ee2c080d91369 0xfc0f78043001e 0x7e0f8800f803e))) (q (q (w 0x1ec09282030b99 0xd32021c64b007f 0x89448141438286 0x1ac08c41c99026) (w 0x21a41ac83e90233 0x2bdc315822510be 0x12ec18086a30c0e 0x7b440d41e5851a)) (q (w 0x7242c080d903ca 0x2bdc31584bd051a 0x18ac0cb881283cb 0x1afc12384ad15ee) (w 0x1a8c30381430926 0x2740e985b6832f 0x5c4020852107ba 0x82c43485c705de)))) (q (q (q (w 0x18ac112822b10be 0x1afc2568af70d62 0x1a8c30381430926 0xbf417d8581037e) (w 0x27612383b105fe 0x26604c84031055 0x1fc41bd844d0b31 0x1bf4010801b0132)) (q (w 0x1cec08587d30a4e 0x36417d8301013a 0x65c0df85810762 0x12f414681e50b26) (w 0x2b9c33986a30c0e 0x400f800f048e 0x2ac20140998aee 0x11ec415810f082a))) (q (q (w 0x14342fa84a0813b 0xc1c1388525041a 0x13a42be80c1017e 0x1674431859b029e) (w 0x124c14687b503f2 0x2bdc36586b10c56 0x2ba435086a30c0e 0x89400087af0f52)) (q (w 0x16c41580348157 0x10ac0ec840300ea 0x2cdc08880930166 0x2c19b847f00c2) (w 0x4945d28b510076 0x16e3008884806b 0x11a41f089870f45 0x10ac04e81110f4e)))))) (q (q (q (q (q (w 0x8241b7874116ba 0x1bbc055805b006a 0x2e9401d812f026a 0x1ebc0f7800b024a) (w 0x26400787b10002 0x7c35186070286 0x2fc0b58566801f 0x15bc10582fd05fe)) (q (w 0x6fc2c083b10082 0x12b430380d30886 0x91c0e384930d7e 0x7bc00086a30c32) (w 0x6ec4094035844a 0x181c0a1800f006a 0x264000801f0d46 0x1f9c4a08158801f))) (q (q (w 0x7e0078001051a 0x1ec414280358956 0x17543da4041851a 0x16e3d88041044a) (w 0x2d421d847914e5 0xbec386841b08aa 0x284c3a684a30552 0x1aa2030c583044a)) (q (w 0x18cc290887d02c6 0x26f2049cae10ba6 0x2d440284690a42 0x16a049c09305f6) (w 0x1043d8800f00c2 0x6f202dc0af0083 0x18600081a3003e 0xbec18381e10a6d)))) (q (q (q (w 0xedc274857904f6 0x1ed40fc859d0252 0x8943d48749051a 0x1b2c09787b100b6) (w 0x16e020800115ee 0xdc423f84f30595 0x160c5ac8b5d016a 0x2e9401d806100b6)) (q (w 0xee2020c041001e 0x284403683c90a0e 0x57c54d405b8a4e 0xe6c206841080c3) (w 0x269c14f859d076e 0x17540f981e905fa 0x1d8c406881b147e 0x18ac020828d00c2))) (q (q (w 0x18657b86cb0cf6 0xaec16f40998086 0x148442e409d8216 0x11ac17d85f51362) (w 0xac41db88630af2 0x3c11280650b3a 0x2bdc36586b10c56 0x2b9c33586a30c0e)) (q (w 0x34c020809903de 0x2d1a055c00100c2 0x203440d81470632 0x34c04c80ab0ffe) (w 0x181c030812503de 0x18600080410d46 0x11d41c0409983e2 0x59c4dc81c3008e))))) (q (q (q (q (w 0x54c3458171051e 0x173c1e8820b05de 0x201c5bc82ab05fe 0x284c3a681c90456) (w 0x181c0a182250e62 0x2bdc351862b0d62 0x3c000828d0132 0x11e03084bd0082)) (q (w 0x11c40d81ed03e1 0x11e03084bd0082 0xb7428683790609 0x2fc26840ab837e) (w 0x3841ae88690167 0x103405585230a92 0x181c36c83b709ce 0x2ae57486a10d46))) (q (q (w 0x93c1db84e7069d 0x19ac57b86cb0b3a 0x82c0b582b115ce 0xbf43518607037e) (w 0x18ac158886305fe 0x2ac4d840b595ee 0x2d457b86b105ce 0x50c15888630602)) (q (w 0x2bdc31581ef097a 0x2ae06986a30c0e 0x21c0398aa50fe9 0x59c2878375008a) (w 0x173c2e3868b0bb6 0x1dac40382fd05fe 0x218c147856a808b 0x21a40b58171008a)))) (q (q (q (w 0xd6c112820b026a 0x1a8404c81bf0156 0x2ba431586070bae 0x12f40208af70d46) (w 0x11c069800f00c2 0xcfc12f40458002 0x8f42ba89f707ae 0xc6410f856b0476)) (q (w 0x1a8c2eb86d903de 0x171c059845680e7 0xbf417f80998892 0x4a4038806f02d6) (w 0x1f4c03982c30d1a 0x2745738b7b0cd6 0x1ffc2b8881b147e 0x7bc06980450ec6))) (q (q (w 0x1040008047024a 0x3c1468061097a 0x101201ac035008b 0x21c31b40478126) (w 0x14843f883750d52 0x1f4c2818aa502fa 0x1a84023881316f6 0x126c007804115d2)) (q (w 0x401a8045003e 0xc74147868c80c3 0x15ac0a2823d07ce 0x14841cc880505f6) (w 0x18ac2eb86a10a06 0x2bdc3518ae902fa 0xd403080d3037e 0x4022801f0936))))))))) (q (q (q (q (q (q (q (q (w 0x4aa007c041001e 0x7e09286fd013a 0x3a01ac033001d 0xbf426a40418a76) (w 0x134459e8071133e 0x8400d8ae30fae 0xa3456e876b100e 0x1c04110821f1022)) (q (w 0x13445aa40458446 0x1b8c1d880c5048a 0x2384022873f0602 0x1ed4146806515ba) (w 0x2de43b58817100e 0x181c57b862b006a 0x57435185d70c32 0x5ba030c0410002))) (q (q (w 0x40f781b71686 0x9c410f868c80e3 0x9cc04b80c104a2 0xedc2728609052e) (w 0x1ea43d6859d02e6 0x2bdc36582b10e92 0x1f3a04bc6a30c32 0x494127814700e6)) (q (w 0x4a457b86cb03de 0x34c1d881450562 0x1bc0b5809880e7 0x1d6c3fb87cf002e) (w 0xbf45a388690d1a 0x7bc039831905fe 0x6fc35186070562 0x1a44038809701a6)))) (q (q (q (w 0x151c57384930cd6 0x18406981ef001e 0x10415880350002 0x140c11d831a802f) (w 0x16d417d85210762 0x11447040418b72 0x181c146806515ba 0x1ed435185d70c32)) (q (w 0xd6c29d800116f2 0x403080d3002e 0xc1a00bc035001e 0x7142774045847e) (w 0x7a4110804480c3 0x18644e780670526 0x87c42d40458d46 0xc0c0ba40658372))) (q (q (w 0x40c4e78067008a 0x164c00785471686 0x1a440b987a90e92 0x181c03284930d7e) (w 0x1ebc3d680170d46 0x12fc48740458002 0x68c02287e702b2 0x11600b8001051a)) (q (w 0x11202bc33b00ad 0x11600780350a76 0xfcc0438333071d 0x124423a87ed161e) (w 0x1cdc17e820513c2 0x5040b981710df2 0xe5c37189cf00ce 0x186457b862b14f6))))) (q (q (q (q (w 0x1afc12384ad0d46 0x11400780350926 0x1572039c001002e 0x2b8c06b83dd062a) (w 0x31400a801b0182 0x5dc14c875f0e32 0x1864303828d02e6 0x91c25686a30bae)) (q (w 0xabc15484930d7e 0x22f408c8868802b 0x26e41d880d9062a 0xabc00a880b0e2e) (w 0x181c000824700e6 0xd400b80450d46 0x20142aa8814802b 0x1f9c0ac827f04fa))) (q (q (w 0x414681a3002a 0x3c29d8017001e 0x1c40328102802b 0x1ea40578b430f5a) (w 0x164c00785470e92 0x1a8c303800101a6 0x5c24986bf0d22 0x1c40214035802a)) (q (w 0x11600a84930d22 0x11418b83b10085 0x40698035048e 0x12dc47c4035802a) (w 0xdb4207827d121e 0x160c48a87e702b2 0x414681a3006a 0x14ec00a800b002e)))) (q (q (q (w 0xcdc1324001801e 0xc9455d89e2801f 0x284c343820a802b 0x2aac417873e802f) (w 0xd6026802d0fea 0x2de438082230419 0x1abc4c1873e808b 0x196026812f1656)) (q (w 0xe942a9839d03cd 0x1ab424f85650b2a 0x2c0c2e782db0d16 0xaf435886070d7e) (w 0x1a8c24982fd05fe 0x8943a68a1315ee 0x181c17e811480e3 0x894351874d1426))) (q (q (w 0x25e55588ce80e7 0x26651c86110505 0xeea04ec2231289 0x36a055c20f04c6) (w 0x7c41c540af8002 0x1c2430089dc8167 0x2c2c3e780390c8a 0x192405787d705a2)) (q (w 0x2ce05980ae816b 0x2fe50a829d0291 0x294091807b042d 0x298446b80bf0bca) (w 0x2960f880af0026 0xcb4033819302a5 0x2b5c4d7808f084a 0x2b3c0f085bd0e1e)))))) (q (q (q (q (q (w 0x19141e683cb06fa 0x1f2c3e7849d1616 0x13043d187d10e9e 0x2bdc31580af03e2) (w 0x29404a84930d22 0x23e32480b3029a 0x1ecc0c380bf0bc9 0x5a43d940138026)) (q (w 0x2b0c0a68813092a 0x42c0098095101a 0x4e0f880af011e 0x5fa047c0010709) (w 0xf5423283f900a6 0xa74091805385d2 0x2c643d140a58002 0x2fe4a2842c8167))) (q (q (w 0x2c2c4dd86010c89 0x192404780390026 0x1cc0df80708183 0x1e8c3eb874f0f96) (w 0x30425e86490002 0x9a415040718026 0x1e8c588837d082e 0x4c3a68a130552)) (q (w 0x14fc059887a8183 0x1e8c06082ff097a 0x9d415b81430c92 0x284c3a686b10c0e) (w 0x8940388af70d46 0x1c604780130002 0x1ac47889311289 0x219c579871a8183)))) (q (q (q (w 0x402062cabb0c02 0x19f423882a90572 0x2c3c433873b052a 0xf0406286790072) (w 0x26a458589a70c8a 0x206c57b862b0cf6 0x1ec43ff8763011e 0x1c406bc7d30216)) (q (w 0x11c410f884881c3 0x219c39d83c30cfa 0x39c5858ad70726 0x26bc21880ad0626) (w 0xac091862b032a 0x14240eb8af70e36 0x1f4c3d880131296 0x384038810b0f66))) (q (q (w 0x21f41094101811e 0x36402585d90116 0xcac091886710c2 0x42c10e893111e2) (w 0x19141b480be8097 0x19d439d40bf8fa6 0x8c02580bf0656 0x2b419e81a502ca)) (q (w 0x26ac33c80a50fe2 0x4c3d981010e7a 0x384038810b0f62 0x41405c4023811e) (w 0x132443380d9155a 0x14240b48abb064a 0x2b0c5c986fd0f66 0x1f4c08587b1101a))))) (q (q (q (q (w 0x1a44573866b0cb6 0x1bf2025c0950926 0x3c45bd85271772 0x1a8c30387d3089e) (w 0x8c025873d0cf2 0x1c4085808f0026 0x233c05d85c4814b 0x20bc39d80e3161e)) (q (w 0x1cf433c80a50fe2 0x42c3e980230096 0x4e009808f00e2 0x24f416b81dd0a69) (w 0x144c29e8257007a 0xc03f85c1029a 0x8e0f8863d0072 0xf600980af0676))) (q (q (w 0x5341be81a307d9 0x8c01e804b8212 0x144a011c013015e 0x298435d814d09fa) (w 0xc7a01ec3f7143e 0xf4025407190e2 0x8e0f88022807b 0x1632025c0010b3d)) (q (w 0xb1c243847b08ba 0x2642c185410592 0x10040d18573014e 0x23e0a6858306fa) (w 0x2d402580230026 0xb8c253402383e2 0x180432286e0814b 0x1f5c4dd87cf09ba)))) (q (q (q (w 0x12c01180390c92 0x4c02387a28097 0x8c009804b0126 0x40598072808f) (w 0x14fc3e5874f0f46 0x8c0238649097a 0xafc58782948047 0x16f4062871b0cf2)) (q (w 0x2c2c35186450c6a 0x8c08587b11036 0x1e6c01e808e808f 0x8c02380130002) (w 0x8c06b403d83e2 0x11e009803d014a 0x78a025c0f11771 0x1b3405c867d016e))) (q (q (w 0x219c0ca89af0b7e 0xc9455d871b01b2 0x1ec43ff80130c02 0x18d400087d3101a) (w 0x19645c986fd0d46 0x11c04a803d08b2 0x4ec09840138046 0x1d4587804b0242)) (q (w 0x2e4c37e80130cf2 0x116457b86590cf6 0x8c0858047012a 0xda41304013807a) (w 0xf4000879b1262 0x1c417240478046 0x2aec15480d910ce 0x12c33c8b8d064a))))))) (q (q (q (q (q (q (w 0x42c3d8853f16f6 0xf400080230f36 0x2ec2038c0470026 0xdec1bb873b1576) (w 0x1fc429f881316f6 0x42c3d8804700e2 0x4c01e80230fa6 0x1f5c4ec870e8027)) (q (w 0x179401587b28047 0x1eba01ec597015a 0x11e3d186ef00b6 0xbc09289f90071) (w 0x194a038c0010026 0x484035803f044a 0x231c59580c90c8a 0x1c400981ef024a))) (q (q (w 0x5a4112820e807f 0x1ac02788a90c42 0xbc092811d0242 0x4c22c88870002) (w 0x260c58788a880e7 0x27e4039817a811f 0x11a039c013024a 0x232c44386590886)) (q (w 0x1ac49884590a7e 0x4c092812103e2 0x47a01fc073007e 0x19e2023c01300e2) (w 0x42c09289f900c6 0x24c429f82c280c7 0x11c031801f06d2 0x7e009803f0f62)))) (q (q (q (w 0x48454e804f13bd 0x133c01fc2c9023a 0x75a023c12513f2 0x48429e88c11736) (w 0x20f446780e30592 0x4940238b4501aa 0x7c031c001005e 0x7e29d80138026)) (q (w 0x4a038c5cf08e5 0x63415240738066 0x24e164843d1672 0x2963e885190df5) (w 0xf9a057c04d0d5d 0x1c9c37186d70572 0xe641ba8791010e 0x2b54281850f0d06))) (q (q (w 0x1a9429c88fb0f32 0x1e7c57b84590c56 0x1e243a2878d0f2e 0x2ba05ac0130002) (w 0x4ec300804b1166 0x2fe29c80128177 0x1ebc39c81270e31 0x35e1d0813c818b)) (q (w 0xc04381819503d5 0x26e458e824105fe 0xc9406c80c501ae 0x4c2a3804d1576) (w 0x11643528af70c56 0xde41f38320818b 0x6544d7850f071a 0x205c5bc849d0436))))) (q (q (q (q (w 0x1dac3eb88110e3e 0x151c06287b5100e 0x1a9457b862b0026 0x1bba062c0bb08b2) (w 0x1ce2070c7a30a32 0x1cb2078c6fb07f6 0xb82080c6f307f6 0x1b9c18086e310a6)) (q (w 0x3c40df81010a4e 0x175c3038af70c56 0xe3c04380e10d46 0x2d4062804d0006) (w 0x112070c01311a6 0x31407080459722 0x2d405f86a30c0e 0xdac40b40c580e6))) (q (q (w 0x2540098539009a 0x545738673007a 0x9c3d940e1816a 0x3c600281370242) (w 0x40638781df0de5 0x402081c1550e21 0x2c2c31f810301e2 0x38405f8045009a)) (q (w 0xf404a86a30c0e 0x14ec03980b5018a 0x22cc45440b58026 0xf4a025c13b0096) (w 0x1e9c3d687af00da 0x272062c7a30dde 0x1e8c377809d80da 0x324081835281c3)))) (q (q (q (w 0x1ac0268077118e 0x33c0f781250242 0x2b9c32d8001005e 0x2d40fb802e81e3) (w 0x1dc59541018002 0x3c40928121012e 0x133c46780e30202 0x25e05a8073082e)) (q (w 0x5a4470853901a5 0x1ac00981010c42 0x49408e8121009e 0x1a8c3038001005e) (w 0x25c05a803b00e6 0x474090804f00ca 0xbc0928b4513f2 0xee04b80b50002))) (q (q (w 0x1c3c3728b1b0e2d 0x1b41e3885080cb 0x25401086ed0862 0x233a04bc0010f1a) (w 0x19f205ac001112e 0xe34287839907ce 0x23ec3cc8ad50a06 0x1c2c0ca89af0a72)) (q (w 0x116431586a5016a 0x18c2c9854715ee 0xec3c987450f12 0x14ec03980010026) (w 0x2afc04b40b58026 0xb0204bc00100be 0x11a424284f11662 0xaa413a82fb05fe)))))) (q (q (q (q (q (w 0x19f427186070cb2 0x25c3518459072e 0x18043768223078e 0x4c01d878900c6) (w 0x1cc000878d00be 0xf1c1254097816a 0x1bb419e806d0446 0x25401086770862)) (q (w 0x3c6000878d00be 0x14ec08685390bb9 0x25c38580f10842 0x405a8003000a) (w 0x142204bc0730026 0x2d620b80130a76 0xf3c1cd83db0609 0x2b5c5858229084e))) (q (q (w 0x2b9c33587cb0de6 0x2d404b40f1812a 0x107415940b580e6 0x88c1e780b708da) (w 0x2b5c5858195135e 0x1c3c37980f10f92 0x181c31587a30e9e 0x193c04a8af70d46)) (q (w 0x1bda05bc4930d7e 0x2dc04e86f90662 0x39c01e86a3012a 0x484091813701b2) (w 0x2aec31181d702d2 0x105c05a80110e7a 0x3ec0318073012e 0x64439c40978076)))) (q (q (q (w 0x1e641878562813b 0x15e427b853911f6 0x20bc3c885ab0b5e 0x1164352805f0026) (w 0x273c15484930d7e 0x1e2404b87270602 0x4039802f0076 0x1cb441787c880bf)) (q (w 0xa84140854a816b 0x2de00989ed0b56 0x3c623384c50351 0xc4c50c8083101d) (w 0xac49b843108ba 0x75c28487b30246 0xec02f80130b2e 0x9041f3408380e6))) (q (q (w 0x140c1d886810732 0x1f4405986d7093a 0x1d3c3e7872d1622 0x2ce22c86a50f46) (w 0xdd403382050d01 0x7d415280f10552 0xd1417681690c46 0x3c604a87ad0f5e)) (q (w 0x1b8c399809d0e6d 0x11643528af70c56 0x1bc3fd84ea813b 0x15ec24a83e50812) (w 0x173a037c345155a 0xec4110821f0482 0x1cdc40584730cfa 0xd1c03787f7117a))))) (q (q (q (q (w 0xe6c1e183df06ea 0x196456b8b0b08d2 0x212c0a88ae70cd6 0xa940b4809508b2) (w 0x3c404e82a9016e 0x164c2a380b302a2 0x4c05f84591096 0xd14169406f812a)) (q (w 0x20c03740b38e6e 0xec04b807300be 0xaa404e84ec80df 0x5442c980130a8e) (w 0x25422c884b016a 0x8ec06f80b88107 0x13b405983010542 0x1a8c2eb82a502d2))) (q (q (w 0xf404a80b50106 0x1cc04b80bf00de 0xec031805f0076 0x1de41da401f803e) (w 0x7c000878d01ce 0xf628c86ec8077 0xf8c22584d10779 0xd144d3825f004a)) (q (w 0x26a401e8021012a 0x2b9c33d86590cd6 0x1d143c88af708b2 0xec000878d0f26) (w 0xae4038402580e6 0x273c56b8221043e 0xf0c01dc3010dae 0x1e343c987451616)))) (q (q (q (w 0x94393879f00e6 0x43cb80010f12 0x2ab43ba86f8804b 0x48c011813900d6) (w 0x2b9c32c866b023a 0xa1c1eb809508b2 0x21c23d882b06ea 0xf607388cf003e)) (q (w 0x17f41a8826f0521 0x1fcc1fb8a1f0316 0x17e00f80250026 0x294180809b0dad) (w 0x7c0008a8d01c2 0xec596406f8d46 0x1b2c12780d7027a 0xc044cd403b95ee))) (q (q (w 0x1cfc371819509a6 0xec3da871f16f2 0x2ec01181510786 0x2b5c585846900de) (w 0x18ac04a8001049e 0x1a8c2eb8af70d96 0xcc29c84591096 0x9401e805f0026)) (q (w 0x18040254023803e 0x10416a8acc8077 0xa9c2b682a90b6a 0x26cc0c08ab1054a) (w 0x38437f804d000e 0xcc55488f7008a 0x4c2a385390b16 0x1a8c3038af70c56)))))))) (q (q (q (q (q (q (w 0x8c08484590d4a 0x860108025003e 0x18fc01ac0150069 0x940118021007b) (w 0x1040c0852a8043 0x2940628aa9054a 0x4f400a84690552 0x2bdc33d804d134e)) (q (w 0x14e404a84590d4a 0xcc20b88f7113a 0x7c01280230026 0xd402240218042) (w 0x4c29c80330042 0x9435186070046 0x860128023007a 0x82011c015011d))) (q (q (w 0x33c010c0130a76 0x2d1401d84ce804b 0x4010802f004a 0x34c4dc80c2804b) (w 0x9c153823b017e 0x48406c80e31152 0x8c20b80d5119e 0x40178025024a)) (q (w 0x22a2011c02100e6 0x474090804f01fa 0x4c0118b45002a 0x840178025024a) (w 0x11ec02040158002 0x1e6422c86a50b06 0x540098033017e 0x860008789003e)))) (q (q (q (w 0x5400f80570025 0x201413f81588047 0x5f4290849b0fce 0xdec00f8015045e) (w 0x96000878d0f32 0x9e18f8323134d 0x1cc05f8ad50049 0x8600080210f22)) (q (w 0xc0435181ff0dad 0x4c05f803315aa 0xbc3c98789003e 0x600080210e4e) (w 0x861fb86bb143d 0x11ec24382c709f5 0x8407388cf111e 0x4009853b11ee))) (q (q (w 0x8da010c01f002a 0x447b8063097e 0x8400a8013003e 0x9604c89148043) (w 0x8429c81a30046 0x105c00f8013002a 0x8e009853b00e6 0x299447b870711f1)) (q (w 0x7c40080570b06 0x8c0008013002a 0x4e16c80018042 0xbe4285855b1061) (w 0x200ac00113e2 0x964000401f84a6 0x8e18480008043 0x201ac1cf0001))))) (q (q (q (q (w 0x1a9c000403b83aa 0x10607b8000807b 0x2022c0f30001 0xbac000404b81de) (w 0x13e0728000809b 0x202fc0eb0001 0xbd4000406385e2 0x1c617b800080df)) (q (w 0x2039c2f30001 0xbe40004083861a 0x25612e8000811f 0x2024c0490001) (w 0x226c00040978616 0x26e45580008133 0x2009c0130e8d 0x12d4000409d8d6a))) (q (q (w 0x2d651480008167 0x205bca2b0001 0xe0c00040b98a3e 0x2fe28a80008177) (w 0x2061c0e90001 0x297c00040c5946e 0x34e40c8000819f 0x206bc5430001)) (q (w 0xa6c00040df8a8a 0x2c6058800081c3 0x2071c5570001 0x2eac00040e58ac2) (w 0x3a61c3800081cf 0x2075c5850001 0x2f0400040ef9192 0x3ce4ce800081e3)))) (q (q (q (w 0x207bc5910001 0x27ec00040fb9162 0x406203800081fb 0x2081c5a10001) (w 0x1b4c000410588a2 0x4462d38000821f 0x204fc09f0001 0xa2c00041158b52)) (q (w 0x47e12d80008233 0x2093c4610001 0x16c4000412994c6 0x4be3ef80008257) (w 0x209ac8450001 0x224400041418e86 0x51e2e18000828b 0x20a4c8350001))) (q (q (w 0x2a14000414f8c0a 0x54e401800082a3 0x20aacb0d0001 0x210c000415992b2) (w 0x58e2e4800082bb 0x20b2c9f10001 0x236c0004167839a 0x5ae57c800082d3)) (q (w 0x20b7c9270001 0xa8c00041718eae 0x5de0e8800082eb 0x203cc0790001) (w 0x5e4000417b87ea 0x5f65d1800082f3 0x202ac0550001 0xc9c00040c7818e)))))) (q (q (q (q (w 0x61e45280008303 0x206ec0dd0001 0x3d4000418b84f2 0x607c800081eb) (w 0x20c043847b03f5 0x3e604b818a810f 0x63624186490e59 0x21621781ab0109)) (q (w 0x12410a87db083d 0x1540bb41918982 0x25c06b40498092 0x57c0b3400d801a) (w 0x23b406d80a91276 0x5340bc80450066 0x22cc476405582f6 0x5e40a68055024a))) (q (q (w 0x106202ac17b008a 0xcc43e940a988de 0x36c0af812d02ae 0x53400d80330332) (w 0x291a06bc05502f6 0x5ac02e8b690662 0x5ec06b801b024a 0x2d5409e405580aa)) (q (w 0x57c561405d8fae 0x118c1eb8a9b04be 0xcc06d89a708d2 0x19ec022817b0036) (w 0x35e2498af70cd2 0x49408d88b30b99 0x42a06bc04501ae 0x2c2c02e83c50066)))) (q (q (w 0x36a096c5c102ee 0xbec0f940db8066 0x1704096807902c6 0x36c57b862b00aa) (w 0x13c56c89a680ab 0x10a203cc05f0096 0x18fc019860102be 0x25a2096cae70cd6)) (q (w 0x1f5c39f815788de 0x1e409687f5102e 0x36c02a80d9009e 0x2bdc573867b0ce6) (w 0x53406b817b0036 0x558086 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,120408805539979),(3,98967590600839),(5,1761313),(6,98967321993262),(7,1121528264315855061),(9,819743102373773366),(10,70730240941108692509417518),(11,91280651690938339619586080),(12,517972787932028935),(13,14362787926),(15,12282405043),(16,12148170866),(17,1548469),(18,9187496482084272357490),(19,12987949116669131423776),(22,1117019163707261062),(23,12214255649),(25,1974318),(26,15772000427),(27,16174653495),(28,1117024664419754118),(29,15771984011),(30,98415552807026),(31,1121496923267866758),(32,14698111115),(33,376865),(34,1794203),(35,136901479768097),(36,1121496924006006830),(37,1269899),(38,12685041819),(39,1286299),(41,66196621624657239889461302),(42,136354878373934),(43,136905372655730),(45,911224825362320089969479507985),(46,136351656296480),(47,1269907),(48,2434166482744992814041768730624034),(49,12617924778),(50,100953792124721756517892110),(51,3758489632),(55,12617859226),(56,103366039781530),(57,12617924762),(61,9731956782),(62,9597706286),(63,9597673518),(64,648596970684858415),(65,1548445),(66,616566683599780432037092221043),(67,14698242205),(68,1396146123604959254),(70,1121516168412340338),(71,11946770586),(73,75264524637600318206713903),(74,12282388594),(75,1548461),(76,1310867),(77,10402971738),(78,12282282098),(79,131953677172782),(81,1035928529475338287),(82,128652524994592),(84,517963990765379610),(85,55501394686194538435812637581943103502),(86,981902929555505267),(87,9150620989089345781894),(88,986405975736017011),(89,128657021624367),(90,15772385453),(91,16711909557),(92,1053940179675463727),(93,14698381482),(95,1204366),(96,130875075234677994501300256),(97,14698234013),(98,12282282131),(99,136901479989383),(100,126453501706273),(102,118211728785612),(103,12282085510),(104,1121525514597146738),(105,136903292002418),(106,10201727009),(110,11611226266),(111,1099006961804787759),(112,56826339641450343987003438),(113,126456119320623),(114,8633769861112296161327),(115,10268860561),(116,120960977576075),(117,1138734),(118,131951664193648),(119,12349530259),(120,10402971676),(121,131951798304880),(122,131955824672880),(123,8633769856713981050927),(124,851280946296848519),(125,846776797584769139),(126,14765744330),(127,1121523315506872434),(128,118209849516187),(129,1053942928454606895),(130,12282298507),(131,916146359718113035512695078962),(132,121510666362994),(133,16107331696),(134,8486484158688436871193),(135,1392797),(136,1053945678844493871),(138,128657558495279),(140,16174719090),(143,1058445978326098035),(147,15772123275),(148,15235260584),(149,14697947182),(151,12282183794),(152,12987588811659330912368),(153,276877832720684736982283334288412518613609320615788550),(154,819748601005752435),(158,8120631328),(160,1458333),(161,166042362306595),(162,100614911615090),(163,1053962721610063919),(164,109413688991858),(165,94018043199622),(166,1925166),(167,100067169353843),(168,134155654103208),(169,12349530226),(170,16175038637),(171,12765628834200219263002),(172,1017933376915955826),(174,12282060914),(178,12148097178),(180,129204898603122),(181,1310877),(182,100617461899378),(183,14698299562),(184,14698381451),(186,10402971681),(187,94018043166766),(189,1761326),(190,100617327558790),(191,80273610948662),(192,14698029191),(193,136355549462560),(194,100616522227758),(195,1794190),(197,824253301218672775),(198,1080983767806255136),(199,9187559539073642471538),(200,1121496924005982254),(207,12282372265),(209,15705358563),(215,131957033476281),(217,8634062633022300176498),(228,792356587398950580700332810272),(229,9187537015030875889778),(237,1053936882281431087),(247,704545),(248,1892398),(254,8338761585115591278706),(256,1080983767806574704),(261,1360149213027319846),(264,9150666050926557913120),(268,11476787246),(280,129756399468732),(289,2332742054721878693805620354924578),(294,8486322008206633984042),(298,3357663223379833077775),(307,819754100241612915),(309,6107562013),(310,14228750536),(321,136903963377778),(324,1823976541990764550),(346,846743254090383385),(369,136904970002546),(372,14832853192),(393,136903762043084),(402,10335953031),(404,990891985593319539),(407,1121525514999611506),(412,9187559541275551695048),(416,12765664863547799822362),(417,284756435575738609517805649926),(420,9187564036628237844594),(424,1117014218052878488),(433,121510397894811),(434,14430118089),(435,75264266311108648865300594),(436,1080943082922696719),(439,136903761952921),(440,14832697501),(446,1121528264047124661),(447,120954399686688),(456,134156190711981),(463,1121525510368862322),(465,121510666264714),(466,1657386792527921199),(473,98968060395688),(501,136904701305001),(504,1121523315506864242),(510,120410684416114),(538,75264524538506283131994285),(546,247615513834305575259969101846),(553,50581561802784),(555,30790016974870),(556,424),(557,10738524206),(559,1121495274805854322),(574,1121515066552057970),(579,9187496483181502464114),(580,827014676889565655717609332750),(581,347),(582,34760565381070958293868591),(583,8855256894083166822423),(585,420),(586,517972787932479526),(588,9150535423447419543667),(595,131957100691503),(597,1859630),(608,136901479964718),(609,9150666024531299524640),(615,1245217),(620,1044962120431878259),(625,6174670880),(636,12415533088),(639,1080992019110232232),(648,15906685155),(659,1360130521329647633),(660,126458267320474),(667,1099010266178748588),(670,828762946549137454),(694,134704335839346),(705,16712114290),(707,1121515066619011186),(711,136903627546777),(722,255041945181199821217651351566),(736,10335871022),(738,1080943079433035808),(741,7969961792936845852719),(746,66524144861216),(752,111829881547431942942285874),(754,8486484176832459489395),(760,1121526064218824818),(766,968389381021966478),(768,10268844167),(769,463901001343385614),(771,3547439),(772,1396182408629731366),(780,3547447),(786,12683968544),(792,11806461172968749006865),(794,3547457),(799,119857237590048),(802,16107307089),(804,7583948832),(806,1035908187906162790),(808,1585399020431048783),(813,3514703),(818,129207382007947),(819,3383639),(825,3514715),(827,127008090284167),(828,1080944184179867760),(836,9187537010630480781426),(839,463901001410535438),(840,3449191),(841,11476877451),(847,1117027412192166003),(849,432),(852,136905037152370),(863,3449203),(868,1053922586415644778),(872,10738679823),(895,124259244089458),(914,1117025213504659571),(928,1121523315305160857),(934,62126433886240),(936,80273610948686),(937,981902925864427635),(950,4169450593402606714912),(955,986372986628210710),(978,8486493186235368398982),(1011,136904365719666),(1026,136905036890226),(1034,136904768422002),(1041,986406527370879090),(1048,1053962723422060682),(1052,3383599),(1053,9187577548526832779416),(1059,12987016784682498129949),(1071,1441214006924009504),(1072,1080983767806247005),(1078,1062978718233084019),(1082,136903694680178),(1084,963850593868234838),(1086,3514721),(1087,4169378535258544529440),(1091,3481903),(1103,1121525515335155826),(1107,120411020517523),(1108,100615112966278),(1114,3383631),(1116,136904768684146),(1121,8855256894081824571439),(1123,9664315425),(1128,8486484158686758821927),(1142,70730241085215083955568755),(1144,100615113023631),(1147,1974499),(1151,136351656902713),(1156,120407261847691),(1162,136904365981810),(1168,1103481976277581939),(1176,131951059410991),(1177,136903963025522),(1181,14698045582),(1186,15975704552955713945614),(1188,1099010266179010764),(1189,9187559539076192723097),(1192,101167351947411),(1194,136903694557298),(1199,15839469781),(1204,12765628834750780792858),(1208,129207314784410),(1226,311),(1237,136904701567177),(1242,1261601),(1254,9150404799263056519191),(1255,4026990624),(1264,14905419600110645796898),(1267,14832820437),(1273,15975709130772443422734),(1276,10738606215),(1280,4169432579003828789280),(1285,32989040082969),(1289,62126165450784),(1311,1117024661197946937),(1337,1098998170074448028),(1342,119311374590104),(1343,15638126793),(1354,193521630437408),(1359,1121528264315601077),(1374,101167351849095),(1384,1035927975088218151),(1387,753696),(1388,8043483057952845250653),(1389,103371643899063401735405647),(1390,9150620988537844391975),(1392,1441214007192444960),(1395,428),(1403,413),(1405,1121523313090437255),(1413,655392),(1417,1116992772810154000),(1418,96723215973965194959642656),(1437,1121528812796190873),(1442,10470162465),(1444,8634098644228005576842),(1445,981870490338172944),(1452,1121530463137374361),(1453,26391433527310),(1465,108203104088588605979025455),(1470,9187442422394056515736),(1478,1040432681274458250),(1500,10335953035)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x15409580330071 0xb62e0802c8073 0x1f643e381570e5d 0x2a439640798fc2) (w 0xcc04f40a98f92 0x1e458580a9078a 0x2740a68ae70ce6 0x12c02f80af030a)) (q (w 0x5ec01680d9009e 0xb602180550072 0x540bb82191275 0x5ba00ac14d008a) (w 0x20c401e83fd02ee 0x11400a818700fa 0x21c0614015829a 0x5609580148073))) (q (q (w 0x47400a81370c7d 0x19202ac12300f6 0x48c02a806b00f6 0x540868ae70cb6) (w 0x1f9a02ac17b0036 0xb402a80eb007a 0xf62e0814d0346 0x36404d8ad90681)) (q (w 0x15602f804b009e 0x1c4a032c6010c7d 0x1940988703108e 0xcc57b867b009e) (w 0x43402780d90152 0x6c573867300aa 0x189407d407982f6 0x2d2c43080b7045a)))) (q (q (q (w 0x1ee32284e308d2 0x9400a80790079 0x5ec016814d0346 0x10c01e805f002a) (w 0xf60c88186802b 0xf40b780eb02f9 0x3e40be403d8256 0x34024806f011e)) (q (w 0x1304082803306fa 0x14f2006c02d002a 0x15443c403381de 0x874070807f0087) (w 0x273c033867305f6 0x17c025817b15ce 0x12ac0ac40798552 0x17c019804900f2))) (q (q (w 0xf40bd800d0096 0x352006c02d002a 0x494023845b007e 0x360168015001a) (w 0x1ca00ac1b109fd 0x7c4006402d85f6 0x53c0b283b2801b 0xaac1494033811e)) (q (w 0x6e4030403d847e 0xfe34786030336 0x1252023c06b16b5 0x67409940498486) (w 0x6410385d500ce 0x124c3488b730d7e 0x5cc01e80490372 0xa2200cc6a30c32))))) (q (q (q (q (w 0x182414b8249003a 0x8944f0803f0562 0x181c01e8019041e 0x1240e086a30c32) (w 0x124c3488b7306be 0x2aa00cc173092a 0x18ac26d8839116a 0x76112885f1402)) (q (w 0xf61c4803b10d9 0x2d429783a310d9 0x1ba01fc0c7006a 0x1994020803d0b66) (w 0xd406e403d8076 0x31426b8432806b 0xd5c26c40418166 0xaa44f940498312))) (q (q (w 0x89454a801d0d0a 0x8e0118a9e803b 0x12bc25883a50ffd 0x18c0da801680c3) (w 0x5f4006874d05f6 0x18e0a58134802f 0x6c0c08313114e 0x16407e4079808a)) (q (w 0x604174813501ca 0x1660068045022a 0x3408d807501c9 0x9ac1e280f280fb) (w 0x1fe04d80f10ea2 0x2644fc807d0096 0x99c0168a0a810f 0x634085871b0f36)))) (q (q (q (w 0x26ac02c802d8046 0xd5c03f408f8a7e 0x23c025805f015a 0x14fc00d89ab00b2) (w 0x51c0c080e480b3 0x2b203fc00d008a 0x104454808f86ae 0x48c4a88b8c813f)) (q (w 0x7443f806b0552 0x1f6439783c508de 0x1fc04f87c70fc6 0x14fc00683eb020a) (w 0x16409d8086813f 0x5aa02cc53f013e 0xf403c40878272 0x42a01ec04512e2))) (q (q (w 0x29c03982fb0e9a 0xc9403140798a52 0x3408f8079013f 0x2be0c681308157) (w 0x1792059cae710fa 0x2ac02f80b30c02 0x3400d84a7007a 0xe4201ec08700b2)) (q (w 0x21406385a3012e 0x48c06781870202 0x1f8a055c0e311e2 0x2ac05ac7c70c92) (w 0x21c02c803d094e 0x3a4136403d801a 0x45400782e901ca 0x14fc4d5802d001a)))))) (q (q (q (q (q (w 0x2040288032801f 0x3c21e81230e82 0x3e00d803d001a 0xc00282670171) (w 0x8c006800f005b 0x9ac078400f8a7e 0x11402f808f0136 0xce41d785ba8067)) (q (w 0xdc413380a10226 0xcc00781410106 0xf4322801b1356 0x4fa007c53f0046) (w 0x40c08e80e515f6 0xfac082853f001a 0x1bd4036801c8067 0x7632287c70fc6))) (q (q (w 0x12433b81af1719 0x41400e80411152 0x3429f800f07d6 0x1e409a400f807a) (w 0x2cc21e8084803b 0x6d4087801d008a 0x76498801b049a 0xe401d87530295)) (q (w 0x48c08e813f021e 0x3425380a31296 0x4fc3a981208077 0x12c022804f1152) (w 0x28c05a894b0076 0x3401e800f003a 0x345dc80e4801f 0xbec0da80fa803b)))) (q (q (q (w 0x1ac112874d16b6 0x3400e810b0246 0x2ba016c00d005a 0xb402280550c02) (w 0x2b9c43e8673010e 0xee17d85c4805b 0x48a01ec26700e6 0x24002800d0102)) (q (w 0x2a201ec00d007a 0x6d45ad83690c92 0x13c2e282fb01f6 0x24c401e80d9008a) (w 0x392020c00d005a 0x1260068103064a 0x2bec154885f0261 0x12402f8055171a))) (q (q (w 0x14fc006808700fe 0x48a024c3eb020a 0x43c023c1b5008e 0x2e32019c00d0066) (w 0x24c4019805f09f2 0x1041f581050092 0x1a8c339887d0c6a 0x3429f802315ce)) (q (w 0x11c0374033801e 0x42c1128ae105f6 0x47c3518635013e 0x8c0164041801a) (w 0x954381402d801e 0x2d6c56888d1021a 0x89435186070416 0x6d45be80fa808f))))) (q (q (q (q (w 0x284c17d82a9008e 0x154300813115c2 0x1a8c339887d0c6a 0x10406c804515ce) (w 0x10840068087005a 0x18a016c033001e 0x1060068081017e 0x1409a81b50499)) (q (w 0x106006811f0082 0xcc02080230079 0xf6006802d1262 0x13c12681b500f5) (w 0xb4498803d008a 0x19e2016c033001a 0x181c00b810b002e 0x2ee419280178d46))) (q (q (w 0xfc02a403d805a 0x12c0228ae70ce6 0x5c01d8126807f 0x31a00bc00d094e) (w 0xfc01e8017006a 0x3c019802d094e 0x5840ed400f801a 0x5e05c813504ce)) (q (w 0x251406082250215 0xb6351812300d6 0x2b9c300867300a9 0x1140278b45099e) (w 0xce092811d03de 0x1a4c09a400f801e 0x1924261403580c6 0x39c04080be8077)))) (q (q (q (w 0xec085403d8012 0xfe007800d006a 0x1e6c31883250df9 0x1a8c01d86351036) (w 0xfe007800d007e 0x1fc443080110685 0xec26180610cf2 0x181c0a18af70d62)) (q (w 0x114027805f0d46 0x3401f80d90096 0xb4006400f801e 0x13c0c6402d801e) (w 0xd0a01fc02d008a 0x1ffc3b187f110c2 0x11406c803f0fa6 0x17c4548011009e))) (q (q (w 0xcc007802d0096 0x2b44044870e801f 0x29c29c80b88023 0xb6004853b0a52) (w 0x3c00685390229 0x123438c403f806a 0x434020c70b0e2e 0x6c24986bf020e)) (q (w 0x11c11d80b8808f 0xb401f85390a76 0x3401a8009007a 0x14ec0074009801e) (w 0xd629c800e805b 0x14001800d002e 0x29fc2ac40058012 0x14c0cf85b306ca))))))) (q (q (q (q (q (q (w 0x14ec14681230f4a 0x2405881228013 0x45407281710002 0x32c55e4001801a) (w 0x48c08e85cb027e 0x4001832511da 0x454002800f0072 0x18fa000c00d006a)) (q (w 0x48c03a8051021e 0x26006810301ca 0x1be437b85e10de9 0x1afc08380a5078e) (w 0x1afc08384890926 0x2b457384930cb6 0x48c11d806b0052 0x2400183250172))) (q (q (w 0x400681030a76 0x60078005006a 0x19cc29c89690d91 0x26c3a88ad915ce) (w 0x17c027804b01b2 0x127400c4003808a 0x1c5438c87170e0a 0xca44f38a72800b)) (q (w 0x282c17d81111242 0x1e62004c037000a 0x1e34393879102ae 0x2cec2c78006802f) (w 0xa4a004c0370012 0x44415a823b15ba 0x23fc00289cf05f6 0x13c03286a30c32)))) (q (q (q (w 0x17c0048037008a 0x2b9c33980170006 0x1606c8045009e 0x2a408680650081) (w 0xd401680050036 0x364007800d0006 0xe0008045009e 0x31c29982310869)) (q (w 0x16e42fe8350800b 0x4043a9869f0932 0xac153801f009a 0x12c0bf8045015a) (w 0x4fa004c05f051a 0x31c04980050466 0x13c007800d0012 0x1d4c09083550202))) (q (q (w 0x2b401582a7009a 0xa34025817f008a 0xb4001800100be 0x17c0258042800b) (w 0x8d40454009808a 0xefc31f80770062 0x62c39280691616 0x11a40aa80c703b6)) (q (w 0x2b9c339800915ae 0x340018035000a 0x114027804b001e 0x28fa000c0330002) (w 0x130c0338b1300b6 0x2b9c32d89310392 0x1ac435186070c6a 0xd8c038400395ee))))) (q (q (q (q (w 0x16dc01080d30a2e 0x25541418129059e 0x16197858310ea 0x20ec004c151090d) (w 0xfc2007c58306ce 0x417140178002 0x7e02789b48033 0x860008045025d)) (q (w 0x114233868902dd 0x257c354810f0902 0x146c288851d14fa 0x6444f832f000a) (w 0x84400640058002 0x16002853f099e 0x45c03a807701ed 0x6b40d380910116))) (q (q (w 0x1db427a8645102a 0xbec22f83af0752 0x14842dc89331292 0x8c00b85f10212) (w 0x3d4112800b0b06 0x129c002800d0002 0x194200bc005001a 0x11a431988c310fa)) (q (w 0x29f417d8949063e 0xb3c0ad89550a6e 0x160c011800f0552 0x5c2678001001a) (w 0x2c0334005800a 0x1447f800d044a 0x1dda00bc00101ea 0x11143f84019808a)))) (q (q (q (w 0x1ffc3b1848f0032 0x284c3e9879b0e36 0x23fc00b801b099e 0x15a002c00d000a) (w 0x19ec01340178002 0x2b6c33686670c6a 0x3c48a82a907ae 0x133c08c88f70036)) (q (w 0x429d80170a72 0x2654008400f800a 0x3c387878d017a 0x14ec00b801b001a) (w 0x208c0d9400f800a 0x12008c0450176 0x15b406640178a76 0x16ec2dc81110a62))) (q (q (w 0x400680370dfe 0xbec00881090346 0x66000800b139e 0x42400c837f0f3d) (w 0x2c4e782fb0022 0x1400b80010a72 0x12008c00f11fe 0x4f44e640178a72)) (q (w 0xbec088823b08ae 0x660068037139e 0x133c00c813d0f3d 0x23fc008801b002e) (w 0x84002c005001e 0x2d240d081fc801f 0x2e404e82a100be 0x1404a800d02ba)))))) (q (q (q (q (q (w 0x284c10040118002 0x5c1548152802f 0x1404a800d0282 0x16267800f0002) (w 0x1600285390021 0x11f4094852f1009 0x14000858712aa 0x419781cb001f)) (q (w 0xdcc00a4011800a 0x4007832e802b 0x14000839e801f 0x2d6423c8008802f) (w 0x8c07f858306de 0x22e2004c0050002 0x24541a4844109ee 0x22e200cc0050002))) (q (q (w 0x201426583ab06de 0x2344998097004a 0x8c5ac80df08be 0x1400680090b06) (w 0x2ee433c40098002 0x86076860101e6 0xa004c53f0011 0x14006803b0042)) (q (w 0xe29d80090a7e 0x2d1430081750039 0xc092809902d6 0x242001c53f000a) (w 0x24c422940098276 0x63c40a80150012 0x11a417d8129059a 0x3441d383ad14e6)))) (q (q (q (w 0x3c197836f087e 0x1400680170022 0x129c00085830006 0x1692004c003001a) (w 0x1d44009806b078a 0x345dc811b0c9a 0x1407386010276 0x4dc0b5400f8036)) (q (w 0x240c14011800a 0x4e01080048013 0x4c1128175001d 0x2c001800d0c02) (w 0x1b42005c0050012 0x231c32285a5009e 0x2c0648931168a 0x2409281ef005e))) (q (q (w 0x92004c003001a 0x3da005c0010032 0x400680451212 0x3e00286010276) (w 0x1d4456c848b12d1 0x364025809b0d92 0x180409d801100fa 0x14e4007800501ce)) (q (w 0x14e4004400f8012 0x160c06f800a8027 0x24000800d00ae 0x2600180130346) (w 0x149c18a813d0e01 0x2c5422c8887049a 0x2e00686a30c6a 0x2c0da80bb0c7d))))) (q (q (w 0x1a8c31a8b1505f6 0x34007801100ba 0x2d12001c0030012 0xe0078003003e) (w 0x10c40ac81690345 0x5240c481210196 0xb144548007028a 0x5b4025804500be)) (w 0x25404e812f0542 0x280010006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h44 h48 h55 h59 h61 h75 h79 h95 h96 h97 h103 h112 h119 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4146,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1126,(R Z2112 u97 97),Z3539⟩,⟨(R Z349 u103 103),(R u82 Z1323 82),(R Z2377 u112 112),Z3762⟩,⟨Z702,(R u32 Z1503 32),Z2697,Z3916⟩,⟨Z951,Z1874,(R Z2991 u62 62),Z4029⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1187 32),Z2170,Z3594⟩,⟨(R u65 Z440 65),(R (R (R Z1390 u75 75) u95 95) u123 123),Z2512,Z3803⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2753,Z3941⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),Z3112,Z4051⟩⟩,⟨⟨(R u1 Z205 1),Z1242,Z2269,Z3639⟩,⟨Z532,Z1423,Z2598,Z3841⟩,⟨(R u18 (R u1 Z833 1) 18),Z1752,(R u127 (R u119 Z2847 119) 127),Z3981⟩,⟨Z1039,(R u48 Z2013 48),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4095⟩⟩,⟨⟨Z288,Z1280,(R (R Z2323 u111 111) u125 125),Z3703⟩,⟨(R u79 Z645 79),(R (R Z1469 u31 31) u61 61),Z2654,Z3885⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),Z2932,Z4008⟩,⟨Z1076,Z2076,Z3428,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4150,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1141,(R u34 Z2122 34),Z3553⟩,⟨Z401,(R u82 Z1331 82),(R u63 Z2394 63),Z3773⟩,⟨Z715,(R u126 Z1533 126),(R (R Z2721 u55 55) u61 61),Z3922⟩,⟨Z963,Z1898,(R u126 Z2997 126),Z4034⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1197 32),(R (R Z2195 u44 44) u59 59),Z3613⟩,⟨(R Z455 u75 75),Z1394,(R Z2538 u97 97),Z3810⟩,⟨(R u48 Z790 48),(R u34 (R u1 Z1668 1) 34),(R Z2779 u62 62),Z3945⟩,⟨(R u82 Z1008 82),(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128),Z4057⟩⟩,⟨⟨(R u1 Z212 1),Z1251,Z2276,Z3649⟩,⟨Z607,Z1430,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R u82 (R u65 Z859 65) 82),Z1765,Z2872,Z3985⟩,⟨Z1048,Z2021,Z3324,(R Z4104 u103 103)⟩⟩,⟨⟨(R Z298 u66 66),Z1286,Z2329,Z3719⟩,⟨Z654,Z1478,Z2665,Z3899⟩,⟨Z917,(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61),Z4012⟩,⟨(R u18 Z1087 18),Z2086,Z3489,Z4125⟩⟩⟩,⟨⟨⟨⟨Z88,Z4156,Z88,Z88⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3574⟩,⟨Z405,Z1349,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3787⟩,⟨Z721,(R u126 Z1546 126),(R u119 Z2727 119),Z3929⟩,⟨(R u18 Z971 18),(R (R Z1904 u97 97) u103 103),Z3015,Z4040⟩⟩,⟨⟨Z173,Z1214,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3617⟩,⟨(R Z510 u66 66),(R u32 Z1401 32),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u48 Z795 48),(R u34 (R Z1729 u2 2) 34),(R u126 Z2793 126),Z3951⟩,⟨(R u82 Z1012 82),Z1955,(R u126 Z3222 126),Z4061⟩⟩,⟨⟨(R u65 Z232 65),Z1260,Z2294,Z3670⟩,⟨(R Z613 u75 75),(R Z1442 u96 96),Z2630,Z3866⟩,⟨(R u18 Z890 18),Z1770,(R (R Z2883 u55 55) u64 64),(R Z3994 u103 103)⟩,⟨Z1063,(R u48 Z2031 48),Z3333,(R Z4109 u103 103)⟩⟩,⟨⟨Z319,(R u18 Z1293 18),(R u48 Z2342 48),Z3735⟩,⟨(R u79 Z659 79),(R (R Z1495 u95 95) u125 125),Z2678,Z3904⟩,⟨Z934,(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),Z4018⟩,⟨(R u82 Z1107 82),Z2093,Z3496,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4162,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u119 Z1171 119),(R u98 Z2157 98),Z3579⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3794⟩,⟨(R (R u79 (R Z771 u75 75) 79) u95 95),(R u32 Z1620 32),Z2736,Z3935⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R (R Z3093 u59 59) u64 64),Z4045⟩⟩,⟨⟨(R Z190 u66 66),(R Z1230 u96 96),Z2257,Z3632⟩,⟨Z520,(R u32 Z1407 32),(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u79 Z805 79),(R u98 Z1742 98),(R u127 (R u119 Z2834 119) 127),Z3956⟩,⟨Z1027,(R Z1982 u55 55),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4081⟩⟩,⟨⟨(R u65 Z239 65),Z1268,(R Z2302 u61 61),Z3684⟩,⟨Z618,Z1447,(R Z2644 u123 123),Z3881⟩,⟨(R u82 Z903 82),(R (R Z1795 u97 97) u103 103),(R Z2911 u128 128),Z3998⟩,⟨Z1071,Z2065,Z3341,Z4114⟩⟩,⟨⟨Z332,(R u18 Z1305 18),(R u126 Z2363 126),Z3756⟩,⟨Z669,(R (R Z1499 u95 95) u125 125),Z2691,Z3912⟩,⟨Z940,Z1855,Z2965,Z4024⟩,⟨(R u82 Z1115 82),Z2103,Z3517,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4147,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1129,(R Z2114 u97 97),Z3540⟩,⟨Z369,(R u82 Z1325 82),(R u63 (R u48 Z2385 48) 63),Z3763⟩,⟨Z704,(R u32 Z1512 32),Z2699,Z3918⟩,⟨Z952,Z1877,(R u126 Z2992 126),Z4030⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1190 32),Z2185,Z3595⟩,⟨(R u65 Z449 65),(R (R Z1391 u75 75) u123 123),Z2513,Z3805⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2756,Z3942⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),Z3113,(R Z4053 u103 103)⟩⟩,⟨⟨(R u1 Z206 1),Z1245,(R Z2270 u112 112),Z3641⟩,⟨(R Z533 u15 15),Z1424,(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨(R u18 (R u1 Z836 1) 18),Z1754,(R u127 (R u119 Z2850 119) 127),Z3982⟩,⟨Z1043,(R u48 Z2016 48),Z3317,Z4097⟩⟩,⟨⟨Z289,Z1282,(R (R Z2325 u111 111) u125 125),Z3704⟩,⟨(R u79 Z646 79),(R (R Z1470 u31 31) u61 61),Z2655,Z3886⟩,⟨(R u82 Z912 82),(R Z1824 u44 44),(R (R Z2933 u59 59) u61 61),Z4009⟩,⟨(R u18 Z1077 18),Z2077,Z3432,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4153,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3559⟩,⟨Z402,(R u82 Z1332 82),(R u63 Z2396 63),Z3774⟩,⟨Z716,(R u126 Z1535 126),(R (R Z2722 u55 55) u61 61),Z3923⟩,⟨Z965,(R (R Z1899 u97 97) u103 103),(R u126 Z2998 126),Z4036⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1200 32),Z2198,Z3614⟩,⟨Z486,(R u32 Z1395 32),(R Z2539 u97 97),Z3813⟩,⟨(R u32 Z791 32),(R u34 (R u1 Z1669 1) 34),(R u126 Z2781 126),Z3947⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z225 65),Z1254,Z2281,Z3651⟩,⟨Z610,Z1436,(R u119 Z2621 119),Z3858⟩,⟨(R u82 (R u65 Z862 65) 82),Z1766,Z2878,Z3986⟩,⟨Z1051,(R u48 Z2025 48),Z3325,(R Z4106 u103 103)⟩⟩,⟨⟨Z300,Z1287,(R u48 Z2330 48),Z3722⟩,⟨(R u79 Z656 79),Z1479,Z2670,Z3900⟩,⟨Z922,(R u98 Z1829 98),Z2947,Z4013⟩,⟨(R u18 Z1089 18),Z2088,Z3491,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4158,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u119 Z1159 119),(R u98 Z2151 98),Z3575⟩,⟨Z406,(R (R Z1363 u31 31) u59 59),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3789⟩,⟨Z722,(R Z1547 u96 96),(R u119 Z2729 119),Z3930⟩,⟨(R u18 Z972 18),Z1905,Z3071,Z4042⟩⟩,⟨⟨Z174,Z1224,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3618⟩,⟨(R Z511 u66 66),Z1403,(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨(R u48 (R u32 Z796 32) 48),(R u98 Z1735 98),(R u126 Z2794 126),Z3953⟩,⟨Z1021,Z1959,(R u126 Z3223 126),Z4062⟩⟩,⟨⟨(R u65 Z233 65),Z1262,(R Z2297 u61 61),Z3680⟩,⟨(R Z614 u75 75),(R Z1443 u96 96),(R u119 Z2632 119),Z3868⟩,⟨(R u18 (R Z900 u2 2) 18),Z1780,(R (R Z2884 u55 55) u64 64),Z3995⟩,⟨Z1064,Z2053,Z3335,(R Z4110 u103 103)⟩⟩,⟨⟨(R Z322 u15 15),(R u18 Z1297 18),(R u48 Z2344 48),Z3739⟩,⟨(R u79 Z660 79),(R (R Z1496 u95 95) u125 125),Z2681,(R Z3906 u103 103)⟩,⟨Z935,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4020⟩,⟨(R u82 Z1108 82),Z2094,Z3498,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4163,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1176 u95 95),(R u98 Z2160 98),Z3589⟩,⟨(R u1 Z423 1),Z1369,Z2488,Z3799⟩,⟨(R (R u79 (R Z772 u75 75) 79) u111 111),(R u32 Z1623 32),(R u119 Z2738 119),Z3936⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4046⟩⟩,⟨⟨(R Z191 u66 66),Z1235,Z2258,Z3633⟩,⟨Z521,(R u32 Z1411 32),(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨(R u79 Z808 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 (R u119 Z2837 119) 127),Z3957⟩,⟨Z1032,(R Z1983 u55 55),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4083⟩⟩,⟨⟨Z244,Z1273,Z2307,Z3686⟩,⟨Z628,Z1452,Z2647,Z3882⟩,⟨(R u82 Z906 82),Z1799,Z2912,Z4005⟩,⟨Z1072,Z2067,Z3382,Z4116⟩⟩,⟨⟨(R u79 Z334 79),(R u18 Z1306 18),(R u126 Z2365 126),Z3758⟩,⟨Z671,Z1500,Z2693,Z3913⟩,⟨Z941,Z1866,Z2968,Z4026⟩,⟨(R u82 Z1119 82),Z2106,Z3524,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1130,(R Z2115 u97 97),Z3542⟩,⟨Z383,(R u82 Z1328 82),(R u63 (R u48 Z2388 48) 63),Z3764⟩,⟨Z705,(R u32 Z1514 32),Z2700,Z3920⟩,⟨Z960,Z1886,Z2994,Z4031⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1191 32),(R (R Z2191 u44 44) u59 59),Z3596⟩,⟨(R u65 Z450 65),(R (R (R Z1392 u75 75) u95 95) u123 123),Z2525,Z3806⟩,⟨Z777,(R u34 (R u1 Z1663 1) 34),Z2757,Z3943⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),Z3117,Z4054⟩⟩,⟨⟨(R u1 Z207 1),Z1247,(R Z2271 u112 112),Z3642⟩,⟨(R Z534 u15 15),Z1428,(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨(R u18 (R u1 Z838 1) 18),Z1763,(R u119 (R Z2855 u103 103) 119),Z3983⟩,⟨Z1044,(R u48 Z2019 48),Z3318,Z4099⟩⟩,⟨⟨Z293,Z1283,(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨(R u79 Z647 79),(R (R Z1471 u31 31) u61 61),Z2656,Z3895⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),Z4010⟩,⟨(R u18 Z1081 18),Z2080,Z3451,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4154,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),Z3561⟩,⟨Z403,Z1341,(R u63 Z2399 63),Z3784⟩,⟨Z719,(R u126 Z1536 126),(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨Z966,(R (R Z1900 u97 97) u103 103),(R u126 Z3003 126),(R Z4038 u103 103)⟩⟩,⟨⟨(R Z139 u75 75),(R u32 Z1202 32),(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨Z497,(R u32 Z1399 32),(R u34 (R u18 Z2551 18) 34),Z3817⟩,⟨(R u48 Z792 48),(R u34 Z1720 34),(R u126 Z2787 126),(R Z3949 u103 103)⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),(R Z3121 u123 123),Z4059⟩⟩,⟨⟨(R u65 Z226 65),Z1256,Z2283,Z3654⟩,⟨Z611,Z1440,Z2623,Z3860⟩,⟨(R u82 (R u65 Z864 65) 82),Z1768,(R (R Z2880 u55 55) u64 64),Z3991⟩,⟨Z1057,(R u48 Z2028 48),Z3327,(R Z4107 u103 103)⟩⟩,⟨⟨Z310,Z1288,(R u48 Z2331 48),Z3724⟩,⟨(R u79 Z657 79),Z1481,Z2671,Z3901⟩,⟨Z924,(R u98 Z1836 98),Z2948,Z4014⟩,⟨(R u18 Z1094 18),Z2089,Z3493,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4159,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1167,(R u98 Z2152 98),Z3577⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),(R (R u48 Z2459 48) u64 64),Z3791⟩,⟨Z723,(R u32 Z1617 32),(R u119 Z2730 119),Z3932⟩,⟨(R u18 Z973 18),(R u34 Z1906 34),Z3086,Z4043⟩⟩,⟨⟨Z184,Z1227,Z2252,Z3619⟩,⟨Z515,Z1404,(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u48 (R u32 Z797 32) 48),(R u98 Z1736 98),(R u126 Z2799 126),Z3954⟩,⟨Z1023,Z1962,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4063⟩⟩,⟨⟨(R u65 Z237 65),Z1264,(R Z2299 u61 61),Z3682⟩,⟨(R Z615 u75 75),(R Z1445 u96 96),(R u119 Z2633 119),Z3875⟩,⟨(R u82 Z901 82),Z1781,(R u119 Z2886 119),Z3996⟩,⟨Z1069,Z2056,Z3337,(R Z4111 u103 103)⟩⟩,⟨⟨(R u79 Z328 79),(R u18 Z1299 18),(R Z2354 u62 62),Z3745⟩,⟨Z663,(R (R Z1497 u95 95) u125 125),Z2682,Z3907⟩,⟨Z936,Z1852,(R (R Z2961 u123 123) u125 125),(R Z4022 u103 103)⟩,⟨(R u82 Z1109 82),Z2096,Z3503,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4165,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u98 Z2161 98),Z3591⟩,⟨(R u1 Z424 1),(R (R Z1388 u75 75) u95 95),Z2499,Z3800⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u119 Z2739 119),Z3937⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4047⟩⟩,⟨⟨(R Z193 u66 66),Z1236,Z2259,Z3635⟩,⟨Z522,(R u32 Z1412 32),Z2594,Z3835⟩,⟨Z814,Z1746,(R u127 (R u119 Z2841 119) 127),Z3958⟩,⟨Z1037,(R Z1984 u55 55),(R u126 (R Z3228 u125 125) 126),Z4091⟩⟩,⟨⟨Z276,Z1274,Z2309,Z3688⟩,⟨Z637,Z1455,Z2652,Z3883⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),Z2920,Z4006⟩,⟨Z1074,Z2070,Z3384,Z4117⟩⟩,⟨⟨(R u79 Z340 79),(R u82 Z1316 82),(R u126 Z2374 126),Z3760⟩,⟨Z695,(R u32 Z1501 32),Z2694,Z3914⟩,⟨Z948,Z1867,Z2969,Z4027⟩,⟨(R u82 Z1120 82),Z2109,Z3536,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1132,Z2117,Z3543⟩,⟨Z397,(R u82 Z1329 82),(R u63 (R u48 Z2390 48) 63),Z3765⟩,⟨Z706,(R Z1525 u62 62),Z2710,Z3921⟩,⟨Z961,Z1887,Z2995,Z4032⟩⟩,⟨⟨(R u65 Z126 65),Z1192,(R (R Z2193 u44 44) u59 59),Z3602⟩,⟨(R u65 Z452 65),(R (R (R Z1393 u75 75) u95 95) u123 123),(R Z2537 u97 97),Z3808⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1666 1) 34),(R Z2778 u62 62),Z3944⟩,⟨(R u82 Z1007 82),(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128),Z4055⟩⟩,⟨⟨(R u1 Z211 1),Z1248,(R Z2275 u112 112),Z3644⟩,⟨(R Z588 u44 44),Z1429,(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨(R u18 (R u1 Z840 1) 18),Z1764,Z2859,Z3984⟩,⟨Z1046,(R u48 Z2020 48),Z3319,(R Z4103 u103 103)⟩⟩,⟨⟨(R Z296 u66 66),Z1285,(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨(R u79 Z648 79),(R (R Z1473 u31 31) u61 61),Z2664,Z3896⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R (R Z2935 u59 59) u61 61),Z4011⟩,⟨(R u18 Z1083 18),Z2083,Z3488,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4155,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3572⟩,⟨Z404,Z1343,(R u48 Z2450 48),Z3786⟩,⟨Z720,(R u126 Z1545 126),(R (R Z2726 u55 55) u61 61),(R Z3928 u103 103)⟩,⟨Z970,(R (R Z1901 u97 97) u103 103),(R u126 Z3004 126),Z4039⟩⟩,⟨⟨Z172,Z1211,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3616⟩,⟨Z498,(R u32 Z1400 32),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u48 (R u32 Z793 32) 48),(R u34 Z1723 34),(R u126 Z2788 126),Z3950⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),(R (R Z3122 u123 123) u128 128),Z4060⟩⟩,⟨⟨(R u65 Z231 65),Z1259,Z2285,Z3665⟩,⟨(R Z612 u75 75),(R Z1441 u96 96),(R u119 Z2626 119),Z3861⟩,⟨(R u82 (R u65 Z866 65) 82),Z1769,(R (R Z2881 u55 55) u64 64),(R Z3993 u103 103)⟩,⟨Z1058,(R u48 Z2029 48),Z3328,(R Z4108 u103 103)⟩⟩,⟨⟨Z316,(R u18 Z1290 18),(R u48 Z2333 48),Z3733⟩,⟨(R u79 Z658 79),Z1490,Z2673,Z3902⟩,⟨Z926,(R u98 Z1839 98),Z2958,Z4017⟩,⟨(R u82 Z1103 82),Z2091,Z3495,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4160,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u119 Z1168 119),(R u98 Z2154 98),Z3578⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3792⟩,⟨(R u79 Z752 79),(R u32 Z1618 32),Z2733,Z3934⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4044⟩⟩,⟨⟨Z185,(R Z1229 u96 96),Z2253,Z3620⟩,⟨Z516,(R u32 Z1406 32),(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u79 Z804 79),(R u98 Z1739 98),Z2802,Z3955⟩,⟨Z1025,(R Z1979 u55 55),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z238 65),Z1265,(R Z2300 u61 61),Z3683⟩,⟨(R Z616 u75 75),(R Z1446 u96 96),(R u119 Z2639 119),Z3880⟩,⟨(R u82 Z902 82),Z1792,(R u119 Z2889 119),Z3997⟩,⟨Z1070,Z2064,Z3339,(R Z4112 u103 103)⟩⟩,⟨⟨(R u79 Z331 79),(R u18 Z1303 18),(R u126 Z2361 126),Z3749⟩,⟨Z664,(R Z1498 u125 125),Z2690,Z3908⟩,⟨Z938,Z1854,(R (R Z2964 u123 123) u125 125),Z4023⟩,⟨(R u82 Z1113 82),Z2102,Z3506,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1184 32),(R u98 Z2163 98),Z3593⟩,⟨(R u65 Z437 65),(R (R Z1389 u95 95) u123 123),Z2511,Z3801⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z2751 u125 125),Z3938⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),Z3111,Z4048⟩⟩,⟨⟨Z194,Z1239,Z2265,Z3637⟩,⟨Z528,(R u32 Z1413 32),Z2597,Z3837⟩,⟨(R (R Z829 u96 96) u112 112),Z1751,(R u127 (R u119 Z2843 119) 127),Z3959⟩,⟨Z1038,Z2011,(R (R u126 Z3229 126) u128 128),Z4093⟩⟩,⟨⟨Z287,Z1277,Z2320,Z3697⟩,⟨Z638,Z1464,Z2653,Z3884⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),Z2922,Z4007⟩,⟨Z1075,Z2074,Z3422,Z4118⟩⟩,⟨⟨(R u79 Z343 79),(R u82 Z1319 82),(R u126 Z2375 126),Z3761⟩,⟨Z701,(R u32 Z1502 32),Z2696,Z3915⟩,⟨Z949,Z1868,(R Z2990 u62 62),Z4028⟩,⟨(R u82 Z1121 82),(R Z2111 u97 97),Z3538,Z4145⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
