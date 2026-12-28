import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2577184 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101167352037526) (lf 1612345848116297766) (lf 3506547)) (node (lf 3691192343) (lf 581699) (lf 1695919) (lf 11678277678)) (node (lf 319523) (lf 52232104534087) (lf 1056863) (lf 128655343566906)) (node (lf 8633913990596238000266) (lf 51133398278219) (lf 3473729) (lf 15435874405))) (node (node (lf 13355835527) (lf 136902151184567) (lf 136904835915945) (lf 3359103)) (node (lf 3825410071) (lf 1876181) (lf 134706483585203) (lf 15704809578)) (node (lf 1876141) (lf 102158438002440724053245970) (lf 3350935) (lf 136352327729216)) (node (lf 106114751783081) (lf 68725718605909) (lf 3539279) (lf 138553901154406))) (node (node (lf 13624369291) (lf 12550824107) (lf 15906726091) (lf 10201096216)) (node (lf 85232590957988797898440714) (lf 8486466154191170060422) (lf 139104933028053) (lf 11677769774)) (node (lf 127005875298439) (lf 14832804051) (lf 3490079) (lf 16241942642)) (node (lf 100617462112403) (lf 16980353229) (lf 3473755) (lf 100617462112403))) (node (node (lf 5570453523) (lf 16980123821) (lf 139104396091597) (lf 100066027552796)) (node (lf 156136825397274) (lf 120410416439435) (lf 16712114361) (lf 15369420854)) (node (lf 32438747504683) (lf 1761493) (lf 3309875) (lf 14362124374)) (node (lf 1515701) (lf 106994141370980030466244642) (lf 3391851) (lf 1515701)))) (node (node (node (lf 1597575) (lf 66524279136309) (lf 15638257831) (lf 3424633)) (node (lf 5838659603) (lf 1630403) (lf 7584194665) (lf 12483584058)) (node (lf 1368227) (lf 113813011087502) (lf 8658067521) (lf 138550948364346)) (node (lf 1450157) (lf 12765570287955625000986) (lf 3178821) (lf 16107044965))) (node (node (lf 891803995751956615) (lf 136902151184565) (lf 136904835670185) (lf 3473791)) (node (lf 828750302635278484) (lf 47834057990151) (lf 133605831098546) (lf 16643981347)) (node (lf 30239724216359) (lf 118211795902611) (lf 3514795) (lf 14362001475)) (node (lf 1080961229026328744) (lf 68725718605853) (lf 3162451) (lf 138554169589866))) (node (node (lf 112161729912970) (lf 102816283967642) (lf 1062978719843958954) (lf 119856968712216)) (node (lf 120407060603019) (lf 50033081294923) (lf 9298262528114529304756) (lf 131953073193006)) (node (lf 8486322024707295297670) (lf 16443482325) (lf 3309861) (lf 16913031292)) (node (lf 133603213631667) (lf 6376087639) (lf 3318163) (lf 133603213631667))) (node (node (lf 14161207443) (lf 1135012671294636188) (lf 9298240007368016167084) (lf 13087506460)) (node (lf 6375563287) (lf 1679437) (lf 70926889558125) (lf 133053121708086)) (node (lf 58827831894059) (lf 1761433) (lf 3473719) (lf 131955757547606)) (node (lf 1499191) (lf 827491) (lf 3342701) (lf 1499191)))) (node (node (node (lf 1335443) (lf 66524279136281) (lf 1908841) (lf 3539321)) (node (lf 118209782161559) (lf 1459221260487196738) (lf 132506990739632) (lf 13825761358)) (node (lf 10773348927599370633250) (lf 184725470298188) (lf 14167680481138641338432) (lf 117660629778496)) (node (lf 166029410254886) (lf 121510733439131) (lf 3342661) (lf 16643981413))) (node (node (lf 5033385995) (lf 7084382990303170461848) (lf 1925227) (lf 3342721)) (node (lf 3959660571) (lf 118211393167559) (lf 66528306159669) (lf 100067235512366)) (node (lf 56628540203047) (lf 133605092909203) (lf 3424537) (lf 1876163)) (node (lf 63225878454323) (lf 14832853205) (lf 3408215) (lf 136355683172466))) (node (node (lf 113261375774854) (lf 16980123835) (lf 68726792478797) (lf 128653061865496)) (node (lf 837755303000948874) (lf 58829174300683) (lf 70926621024313) (lf 102266795671606)) (node (lf 11879653543) (lf 1540282755446358038) (lf 3359023) (lf 15369617486)) (node (lf 8929061901273753084066) (lf 778327) (lf 3342691) (lf 8929061901273753084066))) (node (node (lf 7748434236364146507923) (lf 175930450911288) (lf 1974503) (lf 15369207836)) (node (lf 19193905178) (lf 893005) (lf 1711438235534524508) (lf 12482797626)) (node (lf 102816082665643) (lf 1745049) (lf 3391803) (lf 14630559834)) (node (lf 1396146674501828630) (lf 1876195) (lf 3441009) (lf 1396146674501828630)))) (node (node (node (lf 4764917767) (lf 106115288719541) (lf 66528037642281) (lf 3391869)) (node (lf 963853893275631750) (lf 1745097) (lf 1666395641519816754) (lf 14631067738)) (node (lf 1417385) (lf 63228026216531) (lf 3260675) (lf 126456722931776)) (node (lf 11879702699) (lf 120960977617050) (lf 3342667) (lf 128658296356966))) (node (node (lf 11476770955) (lf 172627285393450) (lf 1630362445917470794) (lf 95667712540696)) (node (lf 6107127827) (lf 127008023044231) (lf 68727597867061) (lf 13087653934)) (node (lf 100616656707719) (lf 8929206032956583854226) (lf 3359007) (lf 15705071722)) (node (lf 92484965266054652776169490) (lf 139103053766861) (lf 3539287) (lf 92484965266054652776169490))) (node (node (lf 1812127763) (lf 16980074653) (lf 110016824881924623227781164) (lf 138548666662936)) (node (lf 1286173) (lf 113813212455051) (lf 1693419988130267192) (lf 113261912113206)) (node (lf 15637815465) (lf 14430134423) (lf 3506479) (lf 133054732320846)) (node (lf 7852171315) (lf 1859683) (lf 3457383) (lf 7852171315))) (node (node (lf 1237015) (lf 12953526433) (lf 1925327) (lf 133051376877596)) (node (lf 10805813401) (lf 15906611405) (lf 16980549869) (lf 119859250413626)) (node (lf 129205167022219) (lf 2039961) (lf 3522875) (lf 131956025983066)) (node (lf 101717107957911) (lf 1892455) (lf 3359091) (lf 101717107957911))))) (node (node (node (node (lf 1138823) (lf 100617260679318) (lf 1612345848116068390) (lf 3539315)) (node (lf 5838675991) (lf 614467) (lf 1080992568866095278) (lf 12214255651)) (node (lf 352291) (lf 1504253957890457670) (lf 25636634718) (lf 131953878499386)) (node (lf 1417261) (lf 51133398278171) (lf 3506497) (lf 15436914790))) (node (node (lf 11208417415) (lf 101717107875993) (lf 136905372803273) (lf 3383707)) (node (lf 1261038683667218452) (lf 1026937276964864194) (lf 134156727894226) (lf 16107044899)) (node (lf 1876149) (lf 102158438020455122562727954) (lf 3416479) (lf 138551351017536)) (node (lf 132504104607919) (lf 51133398294557) (lf 3178833) (lf 131957099724906))) (node (node (lf 13624500363) (lf 12550824091) (lf 130307900137643) (lf 13087473688)) (node (lf 102814874558611) (lf 1646791) (lf 139104933028021) (lf 15369355310)) (node (lf 8486322024707362447522) (lf 16443416787) (lf 3522847) (lf 16643981379)) (node (lf 133602945179827) (lf 14832738461) (lf 3490139) (lf 133602945179827))) (node (node (lf 12013707411) (lf 16980123805) (lf 139104396091565) (lf 102265050841116)) (node (lf 156136825397268) (lf 129207314768011) (lf 16712016057) (lf 126456051843126)) (node (lf 58827026571307) (lf 16711868629) (lf 3359031) (lf 15369683030)) (node (lf 16443187381) (lf 8634112179769926238370) (lf 3441003) (lf 16443187381)))) (node (node (node (lf 1204363) (lf 35737953558553) (lf 15504007367) (lf 3449251)) (node (lf 5838921751) (lf 1663171) (lf 1657395039200706664) (lf 12885426211)) (node (lf 1400995) (lf 647245) (lf 8658034801) (lf 12885450816)) (node (lf 1417357) (lf 12765570287955624935450) (lf 3195205) (lf 16108003440))) (node (node (lf 204807) (lf 106115288604825) (lf 8855486620552901755048) (lf 3506559)) (node (lf 1269787) (lf 56630151012359) (lf 2007157) (lf 16644333688)) (node (lf 56628003282983) (lf 133605361361107) (lf 3547567) (lf 14362894422)) (node (lf 1466419) (lf 68725718556701) (lf 3293523) (lf 133057014022256))) (node (node (lf 112161730035853) (lf 12953542837) (lf 1941613) (lf 10201374744)) (node (lf 120409073885339) (lf 58829979623499) (lf 9298276040562678857908) (lf 133052584837166)) (node (lf 1384489) (lf 1761367) (lf 3326245) (lf 117661569302606)) (node (lf 133602945163411) (lf 6376087631) (lf 3514795) (lf 133602945163411))) (node (node (lf 12013756563) (lf 1581121) (lf 8855504637150434525356) (lf 113260167282716)) (node (lf 19193348118) (lf 630859) (lf 70926889492573) (lf 136351656640566)) (node (lf 58827026554891) (lf 16711868617) (lf 3506487) (lf 133055269191766)) (node (lf 31339772796967) (lf 860261) (lf 3285391) (lf 31339772796967)))) (node (node (node (lf 1597587) (lf 35737953542169) (lf 66528037642343) (lf 3187075)) (node (lf 118209782145171) (lf 1679555) (lf 1990771) (lf 14362001443)) (node (lf 1384611) (lf 1728595) (lf 3162371) (lf 119859653066816)) (node (lf 20267261994) (lf 120410684874907) (lf 3211591) (lf 16644874360))) (node (node (lf 5033517067) (lf 9150449853405299277976) (lf 59930565173291) (lf 85772107743256)) (node (lf 6107144219) (lf 113812943986823) (lf 68727329415253) (lf 102266258800686)) (node (lf 56628003266567) (lf 133605361344659) (lf 3522841) (lf 15435874371)) (node (lf 32439284424723) (lf 14832853197) (lf 3424599) (lf 138554706460786))) (node (node (lf 1204243) (lf 16980074677) (lf 68726792478765) (lf 131951596797976)) (node (lf 981870491076804746) (lf 58829979607051) (lf 1693423836756607080) (lf 105565330604086)) (node (lf 12416524455) (lf 1540282755446259734) (lf 3408175) (lf 126457662455886)) (node (lf 8929043885775664726162) (lf 778319) (lf 3359079) (lf 8929043885775664726162))) (node (node (lf 15944596496403) (lf 21475885121) (lf 1974479) (lf 126454307012636)) (node (lf 19193905174) (lf 7315628109) (lf 1711438235534458972) (lf 13087752250)) (node (lf 129205167038635) (lf 16711852185) (lf 3440955) (lf 15369715802)) (node (lf 1396146674501730326) (lf 1908965) (lf 3457393) (lf 1396146674501730326)))) (node (node (node (lf 4765048839) (lf 136901614297269) (lf 13282196226605860028456) (lf 3416479)) (node (lf 963870386017198226) (lf 1876169) (lf 1666395641519685682) (lf 15435874339)) (node (lf 1482921) (lf 50033618214931) (lf 3285391) (lf 128655746220096)) (node (lf 11879702695) (lf 120960977551514) (lf 3440975) (lf 131956831289446))) (node (node (lf 10403045515) (lf 172627285393434) (lf 1630362445917470762) (lf 100065759117336)) (node (lf 3959644171) (lf 8486466157489772093634) (lf 139104933028083) (lf 113261375242286)) (node (lf 127005875314855) (lf 6241820755) (lf 3408159) (lf 16107044931)) (node (lf 92487031301390908245950482) (lf 121510733389981) (lf 3359067) (lf 92487031301390908245950482))) (node (node (lf 3422740499) (lf 12953493661) (lf 139104396091627) (lf 10469269532)) (node (lf 51129237069845) (lf 129207314784459) (lf 1693423836756508728) (lf 117659958689846)) (node (lf 15637881001) (lf 14430036119) (lf 3522863) (lf 136353267253326)) (node (lf 12416622771) (lf 63229100089443) (lf 3506535) (lf 12416622771))) (node (node (lf 1677910035) (lf 12953460897) (lf 1925295) (lf 136349911810076)) (node (lf 12953329821) (lf 1062970472097464460) (lf 16980549853) (lf 12483076154)) (node (lf 6862972516324592599178) (lf 16711753881) (lf 3350935) (lf 133055537627226)) (node (lf 100617327796375) (lf 57731273482279) (lf 3391859) (lf 100617327796375))))) (node (node (node (node (lf 1204359) (lf 1515577) (lf 1612345298024710182) (lf 3252619)) (node (lf 47830433718279) (lf 680003) (lf 1974385) (lf 12215148598)) (node (lf 417827) (lf 13893198023) (lf 8658067577) (lf 133053390143546)) (node (lf 7315234859) (lf 50033349713947) (lf 3522881) (lf 15704342629))) (node (node (lf 13355901063) (lf 136901614297257) (lf 136905372803241) (lf 3408255)) (node (lf 10805780631) (lf 1630279) (lf 134156727894194) (lf 16107462768)) (node (lf 1026919682631073954) (lf 120410953392339) (lf 3449251) (lf 13825065027)) (node (lf 132504104607917) (lf 68725718605901) (lf 3211601) (lf 133056611369066))) (node (node (lf 7453250302387237781643) (lf 12550758555) (lf 15772442827) (lf 113259898847256)) (node (lf 120407060603027) (lf 1908937) (lf 9298276040563618513108) (lf 126455514972206)) (node (lf 8486285992611741450374) (lf 1810645) (lf 3178789) (lf 16644595832)) (node (lf 133603213615283) (lf 16980353181) (lf 3539291) (lf 133603213615283))) (node (node (lf 10403111059) (lf 864793395117523100) (lf 132507057627309) (lf 105563585773596)) (node (lf 10805813403) (lf 8634058124478226456770) (lf 136905574121656) (lf 128655075131446)) (node (lf 58827831877675) (lf 1761481) (lf 3408183) (lf 126458199326806)) (node (lf 1482901) (lf 8929260084949279064226) (lf 3457387) (lf 1482901)))) (node (node (node (lf 1335435) (lf 66524816023607) (lf 15504007335) (lf 3473785)) (node (lf 118207768879251) (lf 1728707) (lf 16175177961) (lf 12886237248)) (node (lf 1466531) (lf 925775) (lf 8658034753) (lf 13087801408)) (node (lf 1941677) (lf 12765570287405265141786) (lf 3227973) (lf 16241279077))) (node (node (lf 1138699) (lf 136902151184553) (lf 9150634525732254580904) (lf 3539327)) (node (lf 1946378259) (lf 56630687883271) (lf 68727597867123) (lf 16912449571)) (node (lf 56628540153895) (lf 133605361377491) (lf 3383707) (lf 14630469699)) (node (lf 32439284441139) (lf 68725718491165) (lf 3342675) (lf 136355548954736))) (node (node (lf 113259295359110) (lf 12953542829) (lf 68727060930667) (lf 15369175064)) (node (lf 120409073868947) (lf 58829979639883) (lf 2039929) (lf 136351119769646)) (node (lf 3825541159) (lf 47834326425623) (lf 3244331) (lf 119860592590926)) (node (lf 133603213598867) (lf 778331) (lf 3162467) (lf 133603213598867))) (node (node (lf 14161240211) (lf 21475369016) (lf 9298226494919463764140) (lf 117658213859356)) (node (lf 157236471218198) (lf 6241755211) (lf 14020102025498824900700) (lf 138550679928886)) (node (lf 58827831861259) (lf 16711868569) (lf 3522871) (lf 136353804124246)) (node (lf 30239992635415) (lf 893029) (lf 3375473) (lf 30239992635415)))) (node (node (node (lf 873787397950750854) (lf 66524816023577) (lf 62129454243881) (lf 3219847)) (node (lf 118209782145159) (lf 1745091) (lf 63228563054643) (lf 14362632278)) (node (lf 1417379) (lf 50033618231379) (lf 3187075) (lf 12885729344)) (node (lf 20267261990) (lf 120960977617098) (lf 3244363) (lf 16912449637))) (node (node (lf 1197998185629564939) (lf 1531963) (lf 59930564976683) (lf 10200834072)) (node (lf 50031738724379) (lf 127008023060679) (lf 68727329415221) (lf 105564793733166)) (node (lf 56628540137479) (lf 8043744303020015894674) (lf 3326235) (lf 15436636262)) (node (lf 63225878470707) (lf 16980353243) (lf 3473751) (lf 138555109113976))) (node (node (lf 3422724115) (lf 12550774941) (lf 68727060930637) (lf 133051108442136)) (node (lf 981886983818403986) (lf 99739700883462732043010058) (lf 13872528070710125199416) (lf 12214362166)) (node (lf 15637749927) (lf 12617996332616565440534) (lf 3440943) (lf 128656685744206)) (node (lf 8929061900174174208146) (lf 1810593) (lf 3408231) (lf 8929061900174174208146))) (node (node (lf 46731190542357) (lf 175930450911288) (lf 1974447) (lf 128653330300956)) (node (lf 157236471218198) (lf 14832738507) (lf 1711436585663037532) (lf 113262180548666)) (node (lf 102816082649227) (lf 2040009) (lf 3473723) (lf 126458467762266)) (node (lf 1396146124410372118) (lf 1941733) (lf 3482023) (lf 1396146124410372118)))) (node (node (node (lf 10134610055) (lf 106115288719529) (lf 136905372803303) (lf 3441021)) (node (lf 963870386017198214) (lf 1745101) (lf 1666395090623021106) (lf 15436374118)) (node (lf 1876137) (lf 63227757748243) (lf 3293443) (lf 131954281152576)) (node (lf 792729753094504590) (lf 120410617757850) (lf 3457359) (lf 133056342933606))) (node (node (lf 11476787339) (lf 172627285327898) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 6107127819) (lf 7896134315035445444742) (lf 136905641320629) (lf 117659421818926)) (node (lf 100617059360903) (lf 7852499029) (lf 3440927) (lf 16107724912)) (node (lf 92487031319405306755432466) (lf 16980353237) (lf 3391835) (lf 92487031319405306755432466))) (node (node (lf 3422773267) (lf 16980123829) (lf 139104127639757) (lf 10940022812)) (node (lf 156132597514260) (lf 120410282221707) (lf 16712114409) (lf 119858981978166)) (node (lf 1044936280432255142) (lf 118211661586583) (lf 3162419) (lf 138552290541646)) (node (lf 1482931) (lf 106993846205060452603936802) (lf 3342697) (lf 1482931))) (node (node (lf 47830433718291) (lf 106115288670369) (lf 1892559) (lf 138548935098396)) (node (lf 12953329817) (lf 1695823) (lf 16980484317) (lf 15369453626)) (node (lf 8633913991695816810658) (lf 1117010369560772760) (lf 3375425) (lf 136354072559706)) (node (lf 101167352135846) (lf 56631493189671) (lf 3424627) (lf 101167352135846))))) (node (node (node (node (lf 1335431) (lf 31339772813337) (lf 15638257891) (lf 3375481)) (node (lf 47832447000599) (lf 811075) (lf 70926084186217) (lf 12482723875)) (node (lf 811043) (lf 13893197967) (lf 8658067569) (lf 136351925076026)) (node (lf 1417387) (lf 12765570287955625001034) (lf 3547567) (lf 15705350250))) (node (node (lf 13356032135) (lf 106115288703129) (lf 132506789159081) (lf 3441023)) (node (lf 12416458905) (lf 56630687948871) (lf 134156727763122) (lf 16241680498)) (node (lf 1368103) (lf 133605092925651) (lf 3482023) (lf 13826023502)) (node (lf 132504104607913) (lf 51133398229021) (lf 3293521) (lf 136355146301546))) (node (node (lf 112711552835723) (lf 102816351084699) (lf 15772442795) (lf 117657945423896)) (node (lf 102814874558603) (lf 1663051) (lf 9150688575524852891828) (lf 128654538260526)) (node (lf 8486322021408760414342) (lf 2007253) (lf 3260709) (lf 16912449603)) (node (lf 102816619585683) (lf 9298154428528259072156) (lf 3244381) (lf 102816619585683))) (node (node (lf 12013723795) (lf 1135009372759752860) (lf 139104127393965) (lf 10469531676)) (node (lf 8117288054694580748428) (lf 8634004080183119200394) (lf 2072701) (lf 131953610063926)) (node (lf 32438747488267) (lf 2040023) (lf 3424567) (lf 128657222615126)) (node (lf 2007221) (lf 8929278099347788546210) (lf 3539307) (lf 2007221)))) (node (node (node (lf 1597579) (lf 31339772715033) (lf 1044962122311188646) (lf 3506553)) (node (lf 100615582834823) (lf 1859779) (lf 16175145137) (lf 1597603)) (node (lf 1859747) (lf 925773) (lf 8657969217) (lf 113262583201856)) (node (lf 1433647) (lf 121510733439179) (lf 3293509) (lf 16242221170))) (node (node (lf 2885902347) (lf 136902151184537) (lf 9150666052578913616040) (lf 3309953)) (node (lf 1946378251) (lf 12027664488512300269574) (lf 66528306159701) (lf 16912769148)) (node (lf 30239724199943) (lf 120410953375891) (lf 3391755) (lf 14631329882)) (node (lf 63225610018867) (lf 12839352759550854397980) (lf 3359063) (lf 138554572243056))) (node (node (lf 113261375774858) (lf 12953542813) (lf 62129722712109) (lf 126454038577176)) (node (lf 120409073868939) (lf 50033081278475) (lf 70926621122665) (lf 138550143057966)) (node (lf 7046897705) (lf 1540282755446358086) (lf 3309867) (lf 13825253454)) (node (lf 6863008549520194945170) (lf 6376054863) (lf 3309923) (lf 6863008549520194945170))) (node (node (lf 14161436819) (lf 175930450911288) (lf 1974507) (lf 119857237147676)) (node (lf 157236471218198) (lf 761933) (lf 1711438235534524524) (lf 105565599039546)) (node (lf 90067113590792198824411146) (lf 2040021) (lf 3359035) (lf 138552827412566)) (node (lf 1396146674501828646) (lf 958565) (lf 3408241) (lf 1396146674501828646)))) (node (node (node (lf 1105927) (lf 66524279021593) (lf 66527500754985) (lf 3375485)) (node (lf 819738705199775878) (lf 1679561) (lf 1666395641519816786) (lf 14630469667)) (node (lf 1482915) (lf 63227757764691) (lf 3227907) (lf 15369502784)) (node (lf 166029410254886) (lf 990912328639266970) (lf 3293515) (lf 16913309820))) (node (node (lf 9597722763) (lf 32439015923739) (lf 58830516477995) (lf 10939990040)) (node (lf 3959644179) (lf 118211393151111) (lf 68727597867093) (lf 11677491246)) (node (lf 100617059377319) (lf 8929188018558074372242) (lf 3391773) (lf 15704342595)) (node (lf 63225610002451) (lf 14832853149) (lf 3490135) (lf 63225610002451))) (node (node (lf 5570207763) (lf 16980074669) (lf 68727060930605) (lf 136349643374616)) (node (lf 981886983818403978) (lf 120410416455883) (lf 1693423836756607032) (lf 13087719478)) (node (lf 12416589993) (lf 14430134471) (lf 3457327) (lf 131955220676686)) (node (lf 3825639475) (lf 1802400) (lf 3424615) (lf 3825639475))) (node (node (lf 86321931657363) (lf 12953526449) (lf 1925351) (lf 131951865233436)) (node (lf 106113677893785) (lf 15906480331) (lf 139104664527069) (lf 117660227125306)) (node (lf 129205167055019) (lf 1646745) (lf 3506491) (lf 128657491050586)) (node (lf 101717107957927) (lf 2007269) (lf 3539313) (lf 101717107957927)))) (node (node (node (lf 11208351879) (lf 106115288719513) (lf 132506789404841) (lf 3473789)) (node (lf 1253401) (lf 1876173) (lf 134706483716275) (lf 15704342563)) (node (lf 1482925) (lf 63228026183699) (lf 3326211) (lf 133053792796736)) (node (lf 106114751783085) (lf 1810525) (lf 3490127) (lf 136354877866086))) (node (node (lf 13624270987) (lf 1414162721943142426) (lf 1630361895557480490) (lf 105563317338136)) (node (lf 6107389979) (lf 8486430125394151096454) (lf 139104664576181) (lf 119858445107246)) (node (lf 127005875364007) (lf 1745107) (lf 3473695) (lf 16241279043)) (node (lf 102816619602099) (lf 14832803997) (lf 3440987) (lf 102816619602099))) (node (node (lf 5570256915) (lf 12953428125) (lf 130307900154029) (lf 95667980976156)) (node (lf 1279072873654468628) (lf 129207314800843) (lf 136905641238713) (lf 12214640694)) (node (lf 1400875) (lf 118211594469526) (lf 3277107) (lf 119861129461846)) (node (lf 16443154611) (lf 106994141352965631956762658) (lf 3359083) (lf 16443154611))) (node (node (lf 1677910023) (lf 106115221553312) (lf 1892527) (lf 11677319203)) (node (lf 105563922071704) (lf 5302214727) (lf 139104597410012) (lf 126456320278586)) (node (lf 8633859947400709554314) (lf 1794139) (lf 3440961) (lf 138553095848026)) (node (lf 101167352135830) (lf 1612345848116297798) (lf 3473779) (lf 101167352135830))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ede140828707fd 0x1ee608081070801 0x14e23ddc6230ba5 0x1ef62be85398c46) (w 0x175c3dfc60b0aa9 0x1f0e311857c8f83 0x3ba3e2c7bd04e5 0x14ac2c247c7817e)) (q (w 0x9d429485828b0b 0x182c30447c98a82 0x17c23e6c57f0f97 0x18423e7c6090c16) (w 0x1f462a184d70a56 0x181c3e9c6230aa1 0x1f5e20984d28fab 0x1f6629686210a05))) (q (q (w 0x15ba3edc6230c41 0x149c2ec47dd8c46 0x7fa3f0c4050fbf 0x1f6c30347e382a6) (w 0x1f5c3f2c5030fb7 0x1fa63e185508fcf 0x150a3f5c2df0729 0x4c40c847ed8a56)) (q (w 0x1fc63e985ec8fdf 0x1fce29685510325 0x18b23fac62b0a05 0x150e2a185030a56) (w 0x1fde2ab85f50a7d 0x7fa3fcc1310329 0x2fc07847fb80f2 0x1ffe0b481928ffb)))) (q (q (q (w 0x200608681cd0029 0x6ec2a286130ab9 0x8340f741bb8222 0x200e0f184ca8abb) (w 0x201626d87cf0915 0x201e282844d0826 0x15f2404c1db039d 0x9c411c880b8fba)) (q (w 0x1c4c1da8722901b 0x171c302858c901f 0x3ca1d7c3af0522 0x1c222e3c2730f7a) (w 0x1bba408c723049e 0x2046408826304b2 0x204e39586950029 0x167240ac52d0c2d))) (q (q (w 0x69c13f48178bea 0x167e2e5859e9033 0x5240dc5250acd 0x16ea062c0c50192) (w 0x14a42bb45bb8c46 0x207e30d8570903b 0x20742e148218a76 0x1a2406286f8903b)) (q (w 0x1a6400a48238de6 0x30c06386998e5e 0x185a411c8230196 0x1d2400a48258b76) (w 0x1a3400a48278d5e 0x1a2400a48298e1a 0x62413346898de6 0x14842c8482b84fe))))) (q (q (q (q (w 0x140a416c54b0522 0xf041eb46278c4e 0xddc1b882a3105f 0xf041de82a29063) (w 0xee416b839a9067 0x20de1da83d6906b 0x65441cc5270aad 0x48c132483b8b02)) (q (w 0x2c06a483d8242 0x120435a40d581ae 0xf443b740d78e1e 0x21061e8874a907f) (w 0x210e007801301a1 0x2102422c3d10e21 0xa341ca484187a6 0x188c2b148478516))) (q (q (w 0x212e3e684d69093 0x3aa426c8490af9 0x14a42b547d18fa2 0x21462a081f3109f) (w 0x214e1fa83f709fd 0x14f442ac60b0b65 0x16ba42cc35310af 0x2176303885b8c46)) (q (w 0x5242fc81b0a79 0x18a2342c6d70d0a 0x218628185570bea 0x14ac2ad4863832a) (w 0x16e4432c1950ab7 0x1b6c106876c90cf 0x186c30c48698e22 0x21b6294854090d7)))) (q (q (q (w 0x4922d7c7c30b5d 0x1abc367886f833e 0x216407648718f2e 0x654294855890e7) (w 0x146c2af45298a82 0x1b3a28dc547037a 0x4922a3c8710342 0xa4234ac7630d2a)) (q (w 0x1abc09248718b12 0x14842a546af8f2e 0x68443745218222 0x21be1fb84a48a97) (w 0x21d6084810d0405 0x21de144828d06bd 0x8ec43cc81f0ac9 0x12ec252487b83ea))) (q (q (w 0x21fe41d827290fb 0x16c4440c61b0b79 0x3aa442c3891107 0x1414390488790be) (w 0x14343b648898a12 0x1b3c0d187ae9117 0x142c2878720911b 0x224641983d6911f)) (q (w 0x16d2449c8170a7d 0x225e20188958fbe 0x6543dfc7bf0acd 0x141c329489983e6) (w 0x4340fe489b8cb2 0xf4435e489d8212 0xb0614482c0913f 0x3ca450c3d10ec5)))))) (q (q (q (q (q (w 0x155e2ab85270a7e 0x152c0cd81dd03f9 0x2164079454b913a 0x1aea44ec6bd10b3) (w 0xf343af48a387a6 0xb841ca48a587a2 0x22a61e8872a914f 0x140c13987c30c41)) (q (w 0x1f0e1e6877c8c43 0x1d6a455c4130805 0xf443b648ad87a6 0x1f263e480f2915f) (w 0x1a0634086b90029 0x21d643b88750029 0x1a4639386910029 0x22c61f883f70945))) (q (q (w 0x5122abc5570329 0x2c433948b38212 0x172c31548b58dfe 0x3ca2a0c5410c57) (w 0xfdc27248b78a86 0x149c2f948b987e6 0x177e31185de9177 0x5a411e48bd8c0e)) (q (w 0x230641d8274917f 0x1fc424548c38a02 0x17f630585fc8fe3 0x188c2fc48c58ae6) (w 0x231e15b80288c47 0x232636e81310ee9 0x15962fd861b0ac9 0x136a2fcc8150bf1)))) (q (q (q (w 0x15f413848158c0e 0x202e405823a9197 0x5a40cb87bf03dd 0x61c0bf47bf836a) (w 0x184c28948cd8492 0x4440008545119f 0x234e0b1816b11a3 0x181a46ac61b0bf5)) (q (w 0x21b407548d78c46 0x1e9c106871a91b3 0x1454289800091b7 0x145643585ee8a27) (w 0x154a46ec4ad0935 0x23862b888df8c36 0x238e105820d0cad 0x99a0a1c1090285))) (q (q (w 0x1b32472c1190236 0x1ad2473c70702d2 0x52474c6b1041a 0x8fa475c01d00ca) (w 0x14ac2bc48ed836a 0x15e625684f08a57 0xf92477c1310809 0x185a1f2c10f07e2)) (q (w 0x112c27748f18fba 0x23d6106827491e7 0x136a40ac4131029 0x149c2c048f78826) (w 0x23ee25584fe91f3 0x17ce13a88f90be5 0x13fa47cc87903dd 0x1f5426d48fd88b6))))) (q (q (q (q (w 0x23fe1a384c68fab 0x2136138884d03e1 0x844040888703e1 0x17ee46f85fa910f) (w 0xe6247dc44b11f5 0x17d42f24901819a 0x24160f384fe9207 0x10f2483c1b50475)) (q (w 0x186c2f0490982d2 0x24361ed843e9217 0x1782487c52b0471 0x4c40f745e191be) (w 0xa2c146839c91bf 0x162430985a89223 0x244e25584d68b53 0x245629185530325))) (q (q (w 0x233248bc4ad0eb9 0x246612488cd8216 0x13ca48dc50111ed 0x844390491d889a) (w 0xac41b082a2923f 0x54197892186be 0xf3438982e105ae 0x248e34687170e1a)) (q (w 0x20a41e682e10e25 0x248e42289230126 0x248c492c3d30e1d 0x249e1e687129247) (w 0xcfc1b282a305ae 0x8c422802706be 0x1c3c38b870d1246 0x7c184892387a6)))) (q (q (q (w 0xc3438e4929804e 0x24a649489249257 0x175a496c32d0739 0x1fc40ca45d78c16) (w 0x1f8e3f188b28fe3 0xecc497c3650545 0xc22498c3250736 0x20a4498803b06ae)) (q (w 0x1c3c38b870d065e 0xc2415882a29263 0xe74453803b0766 0x24ce1d982a28563) (w 0xe5c06280ff07ad 0x24c49083690766 0x24c41b082b1002a 0xf4c38783cd0e26))) (q (q (w 0x1c5c38689231252 0xd7a062c8450d1a 0xa8a158c023004e 0xecc1ca4923868a) (w 0x7c01383089253 0x24d61ea83989263 0x64420084330915 0x15442e985f1126f)) (q (w 0x181c304852d0a4a 0x1c8410884131236 0x1c6c1b483670c7e 0x11cc23c87190e3a) (w 0x140417e847d01ae 0x3143698845024e 0xd8449740c5924a 0x84410086d28ba7))))))) (q (q (q (q (q (q (w 0xadc1af45f1840a 0xcbc46388288c13 0x1c5c386892105c2 0xf4c38782d7018a) (w 0x24be1ba82a2918f 0x231e49388c71089 0x231a49cc8d709ad 0x24542b84307860e)) (q (w 0x245617a8398918f 0x126a183c3071249 0x249625684d711ae 0x32c0c981690ddd) (w 0x181c29680ff0aa2 0x17c438e871b1236 0x35c23984790736 0xf4c387847d0e32))) (q (q (w 0x1c8431f80c507ae 0x2114183836906ce 0x17c44034307924e 0xf0431f87210e46) (w 0x1c6c2e9836906ce 0x1c6423984790e3a 0x1c5c386870f08fa 0x174a062c307018a)) (q (w 0xf2c38985518766 0xc1c38b870d018a 0xfec21d40c5908a 0x154c2f2848b0322) (w 0x14b429185270bda 0x8f42b785710aea 0xc1e0b48501089a 0x1842291c3b11265)))) (q (q (q (w 0x1c5c2a8456f90ca 0x6ac12445718e1a 0x1c641ed871a8bcb 0x21e643c81f08be3) (w 0x942e982d70611 0x1c3447580651052 0x1a36387868d0e2e 0xe5c475c2d70ba5)) (q (w 0x1c341e9870f0d1a 0x1a362b880c50e2e 0x1c341cb82dd0ba5 0x24ce34685710e2e) (w 0x1a3449980410729 0xd6406245718ae2 0x176449b40c58ae2 0x149429385ed0aaa))) (q (q (w 0x158c2b385690a5a 0x1404108841303e6 0x31449345258262 0x149e481843c818b) (w 0x122a062c0c51089 0x20e40c943fb87f6 0x4c42b7891a8a5b 0x159e3f182028ac7)) (q (w 0x15a632186370029 0x15be47681b510f1 0x6a42b8c1e104fd 0x16222ecc11b023e) (w 0x16261488001119e 0x28c03a80730056 0x1a360ee81ce8c6f 0x211623f847b07c5))))) (q (q (q (q (w 0x21e60d681b311a1 0x233e27d81e70995 0x1292089c1130029 0xc343bc48ed87b2) (w 0x24ce0e48202924f 0x24de14b829d06f9 0x92249dc41109c9 0x5140fe493d8392)) (q (w 0x4420a2c11b0432 0x62413f482d905a 0x231e463823c927f 0xd1c27f494182d2) (w 0x251619f83949287 0x251e3af80b50cd9 0x252635e83c90d7d 0x252e27d81e704d1))) (q (q (w 0xaf21f1c3f107c5 0xc3436442bd8586 0x11bc4a7c6bb129b 0xd24251495188f2) (w 0x202e405827292a7 0xe7228dc51b0221 0x90c0684915922a 0x20c077495580d6)) (q (w 0x724254495787a2 0x256e30d853a92b3 0x8ec4aec82101e1 0x140c3ed84d692bf) (w 0x18924b0c4ad0fb7 0x258e28183871102 0x255c4b2c8210479 0x10417349678162)))) (q (q (q (w 0x3ca4b4c399072a 0x9c242fc1f110be 0x1284263496b8a12 0x212c138496d83be) (w 0xbe4236496f8a1a 0x10fc11b849c88db 0x25ce226843892e3 0x1f1c4adc95b0b79)) (q (w 0x16224bac0bf0716 0xa8a4bbc31b062a 0x9d24bcc37706e2 0xdbc497497b842a) (w 0xb34059838a925f 0x25fe05880ee92fb 0x1506281854101e1 0x170c24b85cb0c01))) (q (q (w 0x260e0e484a49303 0x7c4427c84f0b6d 0x182c2cd8302930b 0x215c079459b8b66) (w 0x150c07745b386a2 0x5e60bc893c930f 0x140a2c8c5910521 0x186430d89898c4a)) (q (w 0x16da4c6c4ef1317 0x1f1a315c5030c56 0x96432f498f8a86 0x4e411182009323) (w 0x186430d86249327 0x262e4c584ec8c33 0x16da4cac0fd1061 0x186427945b78b96)))))) (q (q (q (q (q (w 0x14ac31646198a06 0x17d42ce8302932f 0x16144b5459d8c52 0x15b62c3856c8beb) (w 0x266628181f10c5a 0x9fa4cdc0870422 0x1674281499d82b6 0x267e01188b28b3b)) (q (w 0x1aea4d0c1fd03fe 0x18a428149a3861a 0x7fc08d899e8c53 0x22c077499f83fa) (w 0x269e20983fe934b 0xd424d4c1570401 0x8740fe49ab90aa 0x16362c68290935b))) (q (q (w 0x18e24d7c08b03e1 0x1ac4474821101fa 0x26c625d84fe91d3 0x26c24d9c0bf047d) (w 0x1b0c28386cf1066 0xb6c49449b58d72 0x26de0aa842a9253 0x132a2c7c58f0521)) (q (w 0x26e625184a903be 0x1aca4ddc2730d69 0x264605f80b31322 0x170a2d4c5a90521) (w 0x33c1ce45c38b96 0x265e4cb85028b97 0x26f636287e70d91 0x13fa4dfc9970475)))) (q (q (q (w 0xd141eb49c1877a 0x271641984fe9387 0xe224e3c1270801 0x189430d85bd0166) (w 0x14ec07846258a06 0x16f62de861b1393 0x9d24e5c0b301e1 0x142c36649cd8416)) (q (w 0xa3c1f249b5936a 0xf8e08783e287cb 0x5220eac10d03a9 0xfdc26241498212) (w 0xcd61468334898b 0x1322263c3f7098d 0x43c1f344c987ee 0xaee14482ba87cf))) (q (q (w 0xce20e9c10d03a5 0x42c0bd4339851a 0x5f6085817c82f7 0x5fa0c0c10b0301) (w 0xa3419b417f8216 0x51e0848146866f 0x74215fc289057d 0x4340e741d1821a)) (q (w 0x200e1fb8802839f 0x11aa265c3f70995 0xa2c173446b87ea 0xb9614582e485cf) (w 0x10ba215c3f30855 0xfd4234442f87e6 0x10b61f9842c88d3 0x23fa404c10d1011))))) (q (q (q (q (w 0x43c42248ff87ee 0xaf614482bc908b 0x233a4b6c3f712d9 0x142c3eb48cf8692) (w 0xb5614182d48faf 0x6f220dc3eb0835 0x4140dc41bd820a 0x11661f684588373)) (q (w 0xc82191c2850645 0x40c0b74321850a 0xabe14082ae82df 0xf721efc10707bd) (w 0x41c1f043dd820e 0x1f1e1e687c687c3 0x1a324c9c08f1325 0x4140dd468d821a))) (q (q (w 0x51608b81448377 0x234a490c8771241 0xa144bb48d38206 0x273e284862092ef) (w 0x244ec89f1139 0x147c000451d8a3a 0x145e28b80008a3f 0xd2000c5190001)) (q (w 0x151408840358a5e 0x4462a481108a33 0x140a148c58b0521 0x18bc28845038c5a) (w 0x144631885108a5f 0xd229bc61b0a6d 0x182c29840358c36 0x14ce2c385328a63)))) (q (q (q (w 0xa422a2c6130b99 0x181428b42918c2a 0x1526302858c8a2f 0x165a000c5eb0001) (w 0x17242d345878b92 0x16362e485aa8b17 0x163a28ec5c90a39 0x15ec29a458f8b92)) (q (w 0x147e2bd851e8a6b 0x52084c1090029 0x43c00a4117822e 0x42e0858014821f) (w 0x52086c10d0029 0x1a7400a4115822a 0x165e35380148af7 0x522d3c6a50029))) (q (q (w 0x1aac00a45ab8cba 0x5635080148b93 0x492003c0070249 0x44092400d801a) (w 0x49634781248023 0xf721efc28707bd 0xa1c1f043dd850e 0xf7e1f483de87c3)) (q (w 0xf821eec3e907b9 0xa3c1f143e187d2 0xf9e1f883e68b9b 0x25b22f5c3f11089) (w 0xfdc46746058686 0x43e147810e8c17 0x15ea092c7310249 0x1d042cb457b8e6a)))))))) (q (q (q (q (q (q (q (w 0x169e39e85a68b2f 0x17222d5c6690b55 0x1ce400a45c98e8a 0x184e1e889a4802b) (w 0x25d22a5c2770a95 0x207c11d4615879a 0x18b605a823a8c37 0x254435c83e30945)) (q (w 0x1b0c15183470c5f 0x22ec24546318d72 0xa8c19f86308cbb 0x1292318c6b90d86) (w 0x1c086468f80de 0x1a3c19a469d801a 0x255a350c4a30d1f 0xf5c07c8639017e))) (q (q (w 0x207c316865f0786 0x1a963fa898910da 0x197c353c3c307ad 0x1aae4c4881f0c5a) (w 0x2662398c39f07ad 0x233e10888458102 0x1ac24b6c3cd0d7d 0x233e0d581c9119e)) (q (w 0x25b446786ab0d65 0x6ac35f83690c72 0x1aae14e806f066a 0x211635888e91089) (w 0x21140e487fd0d65 0xf340d587f510da 0xcd435583690c72 0x1ae41f184a500de)))) (q (q (q (w 0x1afc318829d12a2 0x2622355c6cd0c5e 0xb344b148459102 0x21c2b386b0919f) (w 0x1bc3fa85b706a2 0xcd431c800500d2 0xd9c1bc86bd1292 0xa74355862f0626)) (q (w 0x11844e2462f8c62 0x141428586cf0d92 0x217a355c6c30d72 0xd9c34749638102) (w 0x18bc25186ab0d9a 0x18c414e86b907c6 0xf344de462f92a2 0x9ec4dd468f8d7e))) (q (q (w 0x181c26984110922 0xf2c28187d90b0a 0x1a3c23084730d76 0x1b0c4dc83c107ae) (w 0x18c414e86b907c6 0x18bc36684ab12a2 0x105c41646ab8d7e 0xb4c229843892eb)) (q (w 0xff42c789770222 0xc540a68207026a 0xd444cc81f506a6 0x15b40e486b1010e) (w 0x140c359890b0b6e 0x18e435289890fea 0xd9c1bc86bd1292 0x1adc36084a90356))))) (q (q (q (q (w 0x1b1435c83e30cfe 0x1b1c35f863105d2 0x1aac25d86cf12a2 0xe7c278414d8c5e) (w 0x14034856687fb 0x2c03689188d4b 0x26663ec857c8d57 0x26963ec861709e1)) (q (w 0x135c10281ff11d1 0xf2c1ac87d90c0e 0x11cc35586bb066a 0x182c1eb868f0d7e) (w 0x1b340a684a1053a 0x18c44a8862f0956 0x1fd443687fc8d1f 0x1a3c35989d1879a))) (q (q (w 0x1a94358468f8d7e 0x1fd42db8351010e 0x1af44a483350c72 0x1284347836706f2) (w 0x18c414e814d0626 0x2fc4af414d8c5e 0x12a40d582510d66 0x141428686cf0d6a)) (q (w 0x254435c83e30d9a 0x69c34e468f8a02 0x13841ea8491127e 0x1b0c35c82f909ba) (w 0x18e4040889c9293 0xa9c4a483d701fa 0x11cc35d83670d7a 0x256425486b1039a)))) (q (q (q (w 0x254435c83e30d8a 0x13d24a4c631097a 0x21ac11e838b086a 0x20aa27ac81f1102) (w 0x1ad41e184e107aa 0x14ea4e9c6cf0a12 0x2fc4ab83a909ea 0x3f407d86390cbe)) (q (w 0x274c1b383d70d7a 0x1b2435a89490d66 0x12ec36785070a12 0x2544363868f097a) (w 0x1a3e28084ab0c62 0x2fc16685bd0719 0x11cc12886bb0d66 0x142c36786b50d92))) (q (q (w 0x140436685050a1a 0x1aac1b383348b7b 0x69c0084949853a 0xf542488335127e) (w 0xbe426e836709c2 0xd424e9c29d0d86 0x20c1d484f50b62 0x3ec31c865f017e)) (q (w 0xd9c1eb86bd01fa 0x1ad44a486b313a6 0x1b3c28385090d92 0x12842de84bd0976) (w 0x534280868f0626 0x2544363862f0956 0x3420a6c6bf0c62 0x1ac12184f581ca)))))) (q (q (q (q (q (w 0x255a317c4a90b7b 0xf5a347c7f510da 0x24541ca82dd0c5e 0x25261d986b907c6) (w 0x23a4045898506a1 0x6ac0e486b107ae 0x1af418986310766 0x274e366814d065a)) (q (w 0x22c26b885d06a1 0x2940ff86b111d2 0x12ac1eb837d014e 0x1ae41f189d3094a) (w 0x1af418983b3053a 0x25443188949065a 0xcb444f86cd029a 0x5344a886311292))) (q (q (w 0x2176058823a8d63 0xf5c1be80f90cbe 0x1ae41f184a50356 0x262440f83b3053a) (w 0x252419686b10d66 0x1ac60a689510c62 0x26f415384730d75 0x16dc35884ab069e)) (q (w 0xcb435e83130fea 0x18c40a689490d8a 0xcb444f89510d9a 0x5344a886311292) (w 0x274e04183508d63 0x18e444f862b8c56 0xcb435e86b106f2 0x5344a889490626)))) (q (q (q (w 0xb7431746b18c62 0xdf41968915072a 0x143435a83d701fa 0x254435c83e30d9a) (w 0x18c40a683b3053a 0x69c003462f8d62 0x1b2435a8491034a 0x1b3c08689b50a12)) (q (w 0x12ec26e82dd05ee 0x12a41ca806b097a 0x1b0c35c89150946 0x26d604180f29293) (w 0x274c2dc87ed0a02 0x1af431c89490626 0x1404317836706f2 0x254435c83e30d62))) (q (q (w 0x536318814d0766 0x184a30dc61b0a75 0xd044a9462f8166 0x12941a184a88c63) (w 0x2526045885e8d63 0x224e181889301e1 0x254607d865f0166 0x1b244b989030c51)) (q (w 0x63423549538d8e 0x2116422897c93a7 0x18e24eac3a912f9 0x3ec07c86b512f6) (w 0x11f4238894e93af 0x1a419a414d829a 0x276e04188b693b3 0x13ba2e8c51f0ba1))))) (q (q (q (q (w 0x266413a45158a2a 0x9d43e684da93bb 0x4400386808f9b 0xc4c2534681801a) (w 0x3c24f0c1ab13bf 0x2cc4ab49e390da 0x3ec31c865f13cb 0x6ac47649e781fa)) (q (w 0x1866226861891db 0x7f24d5c9ab0a79 0x233449e49e982a2 0xae41af48cd8392) (w 0x12b41cf89a493d7 0x189618c862493db 0xffc1c385c30bb5 0x25aa2edc2cd054e))) (q (q (w 0x8b4340496b9332 0x1ad24ccc6c30452 0x1b0c49149ef939e 0x16bc13a49f18d72) (w 0x18e410a808306a2 0x16be07d80f90d6a 0x1502076c85701d9 0x27d632f89f38166)) (q (w 0x22041c645af8b5e 0x279c04189aa93ef 0x3f431c83191357 0x1fee0d587fa93cf) (w 0xdc4315c62b0c71 0xa8c1b086bd0632 0x53436586b90d86 0x27ee04185b293f3)))) (q (q (q (w 0x25824fbc9f71311 0x3ec4fa49fd842a 0x10e448185b493eb 0xb3415383db069e) (w 0x8544ee49ff8632 0x1f5c45e89729403 0x21ca45ec4ad07b6 0x11344c64a03854e)) (q (w 0x281623886c4931b 0x3f431c80831406 0x3f44fd8638940f 0xe64055868e9413) (w 0x2ac50383d68d1f 0x854425897a940f 0x1b3c2568a070d6a 0x1ae435d896911fa))) (q (q (w 0x1a3c31c484b8732 0xd8419f83710d7a 0x1b0c15189f90d7e 0x227a1b8c9f10d72) (w 0x1b0c151837106c2 0x2c407843718d72 0x115c22a882c8d1f 0x9fc0c481a888ab)) (q (w 0x23f64e984fe88af 0x25ee16380ab0735 0x27c605983a90711 0x131a352c06f0d49) (w 0xc642d749f983ce 0x26064c083868b5f 0xd7a503c2a506bd 0x12b44d240218042))))))) (q (q (q (q (q (q (w 0x1b2c4f683d6934b 0x13fa4f6c6cd029a 0x20bc1b849f993f2 0x1a02417c9ed0d9e) (w 0x16a419046818d86 0xe061c084968643 0x250a2d4c5210bd1 0x250e4fc85e9868a)) (q (w 0x1292276c44d09d9 0xbdc17349ed897e 0x283604a89ea9417 0xbb617982ed0871) (w 0x13b2507c07901e5 0xb8c1cd4a11895a 0x95c0bf4a13819e 0x22c0794a158492))) (q (q (w 0x132c401899e942f 0x28660f384ca933f 0x92450dc1dd03a5 0xe6c0368336943b) (w 0xecc16d8929143f 0x212c31c4a21853a 0x282435a484b86ee 0xf5c1bb863913fa)) (q (w 0x27f618986bd0d9a 0x122a511c0fb07ad 0x3f44f74a258896 0xdc414e83d706fa) (w 0x1afc18c88ce93df 0x1b1c4f7839f0766 0x1b2c35e837108de 0xbf44fe884a93df)))) (q (q (q (w 0xa5c36586bd0d9a 0x1ad450086389097 0x1b341eb89e706ee 0x12b41fe884a93cf) (w 0xa6426286cd0d96 0x262443586cf13de 0x233c1cf89e687fb 0x1b1c1fe86bf0632)) (q (w 0x1af436789ef08de 0xa9c1a743fd8d96 0x212e189834e898b 0x1b141f182a71372) (w 0x1af436186b908e2 0x11bc31388550532 0x1aaa1fec3fd029a 0x279e19b86ab80de))) (q (q (w 0x26ea1fec3fd1299 0x20ba4ddc5030b0a 0xc4c24d482f86ca 0x7fc05581ab0732) (w 0x1e410288e901e2 0x22dc4b085fd10da 0x1b2c25686270fea 0x23a61eb86cd0d9e)) (q (w 0xf5c47489f50d7d 0xf5441748e99376 0xe6a417c3fd11d2 0xd940a648e9858e) (w 0x1af21fec3fd105e 0x197c35f862506ca 0xe7c41983c5076a 0xff436186b907ae))))) (q (q (q (q (w 0x2ac4f146258d96 0xbdc1cd882f8fea 0x26ee14e83fd13f2 0x197a4f1c46113f1) (w 0x21b42c289d71396 0x26ec35f87f50a06 0x26ee31286cd06e2 0x1b44e5c2e70735)) (q (w 0x275e4b483370016 0x27e44eb845b1299 0xa5c1fe82fd0d72 0x1afa4f7c9bb0532) (w 0x1b2c35e89ef0b5e 0x26ec1b286250d9a 0x197c1cf88448b5f 0x16bc1da86bf078a))) (q (q (w 0x11bc4a643fd87fa 0x7f21fec3fd0d8e 0x276c35e45af8392 0x5341bb863906ca) (w 0x13fa1fec3fd0c4b 0x76c0ea49bb88c2 0x13924f7c2030402 0xa9c18149f5840a)) (q (w 0xdac1b182a293fb 0xdec1b982a286c7 0xdee117827e86e7 0x22da500ca1f0729) (w 0x86c2724a1f80f2 0x11dc1f24a278986 0x28ae28f85989453 0x28b631385fd092d)))) (q (q (q (w 0x2ac517c3131229 0x18e404180ef06a2 0x1fd42db886d06f2 0x1afc35c86c3125e) (w 0x28c61fe83670d7a 0x1322519c1c70405 0xa741b84a3583ce 0xc6426243718532)) (q (w 0xc641bc862a898b 0x1b2c1fe83670d7a 0xccc254462b9462 0x28de04080ee9463) (w 0x28e617c82f70729 0xc0a51dc07906bd 0x212c2514a3d859a 0x28fe0e489a09097))) (q (q (w 0x532520c27d0921 0xff43158a4386ea 0x1fac19f8a0087fb 0x1fae0ac842a8c57) (w 0x22ca522c2d71401 0x27e2523c425083a 0xe62524c2a308ba 0xa442c948239046)) (q (w 0x98412e86808b27 0x105c09684009497 0x6ee0eb81ba949b 0x1a820ebc2f51245) (w 0x170c1c54a4f8956 0x69c3404a518fea 0x295604587c694a7 0x6e20e6c1cd0491)))))) (q (q (q (q (q (w 0xcfc19c455f8abe 0x29662db860094af 0xd424f1c29d13c5 0xc641a74a5b8632) (w 0x297e25689bc94bb 0x16ce04183190b65 0x8f240ac7d91029 0xecc522481d903a)) (q (w 0x12cc03e858894c3 0x297424b83510032 0xde435e86390632 0x19fc35b86c106ce) (w 0x16dc2fe82d30596 0xf6c3fa862712a6 0x1b1c23e86c50d96 0xff435d847308f2))) (q (q (w 0x19fe35f8a430d9e 0x12b4508838112a5 0x1afc23986c907b6 0x262443586270bfa) (w 0x11f4362867f0d9a 0xff435d84790d8e 0x293c4de43818d9e 0xf8c239837106ca)) (q (w 0x1aec23c86b908fa 0x53433f86cd07fa 0x28021c0c3810d96 0x19fe49783670766) (w 0x1ae433f8a5f0d99 0xb1c1c083710d86 0x1b1436583db12a6 0x1b3c23c86c708fa)))) (q (q (q (w 0x18941fe86bb08e6 0x19fe4198a488703 0x1fb41c0899101e1 0x6ac0fe46c18a06) (w 0x1b0636086be92a7 0x136a4c8c83313c5 0x274c4fc47e58fca 0x274e1da892f137b)) (q (w 0x11e44e9882f1069 0x1b0c1b883810d82 0x11cc1fe86bb0d72 0xdc631283fd0d76) (w 0x13921c0c4251495 0x69c4cc86810986 0x13e427243fd834a 0xff424884631332))) (q (q (w 0xf5c1ba883287fb 0x13a427589808987 0x1b2c18c89ff07b6 0xdd41b3814d0d7a) (w 0x1b1c16685050d9a 0x1b24238846f0d8a 0x1b2a275c3710a0e 0x53435e86390b66)) (q (w 0x18961ba836706f2 0xd942e9814d13c5 0xf5c4a882a70d7a 0x143435a86c30d72) (w 0xdc4366850b0d92 0x176c26789808d83 0x133e16683db0632 0x13dc24881a514a5))))) (q (q (q (q (w 0x133c36586a1097e 0x20cc1b282c50d7a 0xb34360839f077a 0x11bc36286c707c6) (w 0x142c35a86c908e2 0x1ae431286cd0a1a 0xdc427586cf0d86 0x8f21f1c6bf0d76)) (q (w 0x15b40f944bf8a56 0x13ae23986c8899f 0x1b3c1f184f78a0e 0x143c27545db86e2) (w 0xf5c18c89ab0d6a 0x20cc35e86390d96 0xdd41b38379029a 0x1afc1b886c30d72))) (q (q (w 0x13aa2edc5db07c6 0x176c275c6cd0a16 0xff21f1c3e306e2 0xcfc4b443818702) (w 0xff6230845b0546 0x20c44e82a71409 0xde435e863908b7 0x141436486cd06ce)) (q (w 0xe044a645db8a0e 0x143c22d86c88703 0x1af431c83810d6a 0x176c367836706f2) (w 0x250a1c0c3710d76 0x1b0c35c814d07fa 0xc4c50443fd876a 0xd9423789690d7a)))) (q (q (q (w 0x1ad436483fd052e 0xe04366850d0a16 0x1b3c1da86b907ae 0xf8c1b886bb0bb6) (w 0xed40a68a448703 0xdd4497836706de 0x1b0c35c84f70d9e 0x13ac1c083e306e2)) (q (w 0x13221b8c3710702 0xf8e2728381868e 0x6a608d811f0351 0xff625c84b708a9) (w 0x1b9a22dc0b50711 0xc3436c44eb861a 0x176e10a86ea89ef 0x64a312c1770491))) (q (q (w 0xefc15146b98fd2 0x77412443bf8786 0x4400686848d77 0x128a360c0070dc2) (w 0x22123f4c347067e 0x18aa417ca5d0632 0x1b41ca488585be 0x20c42c489d8736)) (q (w 0x253619f89d890b3 0x166e153859b0989 0x96c360c6e10d81 0x104c3e6495184be) (w 0x93412586c08f9b 0x26662ad81929303 0x126073818b0091 0x3c2073c0b5117d))))))))) (q (q (q (q (q (q (q (q (w 0x15da4d5c0b3079a 0x23c448e48d991b2 0x49c0ca48f1917e 0x15962b281f293a7) (w 0x125a4ecc3450731 0x197246bc7d711ae 0x17840c8465d8a02 0x187e32e861e8bc3)) (q (w 0x21324ecc9d90545 0x19c086484d8416 0x282622984ee940b 0xafe1af82c3057d) (w 0xcb42544a43865e 0x128c0ef84a8948b 0x73c2544a49865a 0x2872525c32d1492))) (q (q (w 0x24544ec4a4f82ea 0x294e19f860893b3 0x8e247cc8f90475 0x298e0c98a5f91c2) (w 0x46c0a981d503fd 0x2342532c9ef1166 0x125a533c1330256 0x6d424d4a6987b6)) (q (w 0x7d40af85e494d7 0x145424545e58322 0x29be45c879294db 0xabe1408593055d) (w 0xb522c9c8d50935 0x11bc2e64a2b9456 0x13ec51a4a7188e2 0x299400f89ee946b)))) (q (q (q (w 0x297e52f819694e7 0x21dc1af82b513b1 0x29d625d84a2856b 0x29de19b83410735) (w 0xe7c1cd4a798b96 0x8e4093895294f7 0x254e2ad852b0322 0xc4253ec2150c8d)) (q (w 0x1a8253fc2910b4a 0x13ba4e0c4bb1382 0xb0c1604a81889a 0x2a0e1ed84988583) (w 0x73a542c4bb1305 0xbd40ee84490482 0x112217ac45d09fe 0xe3e27f838f0482))) (q (q (w 0x110427e82430735 0x1a842728809071e 0xa341518363058a 0x1294251806f05ea) (w 0x8c217ac7e90976 0xe3c12886a106d2 0x4741fa8a6f039e 0x13343f482f50246)) (q (w 0x12ec25284a300de 0xe3e18686f485eb 0xe6a220c8610321 0x4c443148618766) (w 0x2a1e045835090c7 0x21824e6c50f1399 0x237c1b8486185b6 0x1bd4058866a91bf))))) (q (q (q (q (w 0x1c0c05886769513 0x2a3628787ae9517 0x2a3e3ab89fd0f35 0x1c1a487c90f0a05) (w 0x153a548c63d06f2 0x165a2a7c16f0a3a 0x2a4e3c7800d000e 0x2a560d0819f000d)) (q (w 0x2a5e0d0819f0d39 0x1bf400680070d11 0x67423f81469533 0x2a6e1868702828f) (w 0x20a254cc0111531 0xc343874a9d8022 0x1c0068a9c953f 0x23c1014a9d8e2e))) (q (q (w 0x1ac44014aa1827a 0xa9c3884aa3894a 0x1f2c4894aa58e32 0x2a9e18687ac9227) (w 0x54c0ce4aa98eb6 0xc342d34aab82ae 0x2abe2f584a4955b 0x1c0a558c2c50859)) (q (w 0xd944484ab3871e 0x2ad6240838e9123 0xb9a0a3caab028d 0x80a55bc39d122a) (w 0x8b40034ab9827a 0xca41514abb8452 0x245e48b87588653 0x1dea55ec4ad0f49)))) (q (q (q (w 0x11c42e64abf895a 0x2b0e15386d89583 0x25da562c3db0dc5 0x492164c2cf0592) (w 0xc343294ac78342 0x277e25589de9593 0x2b2e3bc830d0e99 0xf1a566c30d0ea1)) (q (w 0xf5c14cc2970532 0x2b46116827e959f 0x26de27282c5136d 0x104c24543818702) (w 0x2b561af884095a7 0x10b256bc04101a1 0x3fa56cc49108e2 0xb341c54adb84b2))) (q (q (w 0x56c162842e95bb 0x1ae4137442f89c6 0x1fce0b487f28d73 0x7f256fc1690875) (w 0x11f42154ae18442 0x1f843144ae388e6 0x2d452847e187b6 0x2b9618c845a94a3)) (q (w 0x2b9e0d0821d04fd 0x204a574c06f03a9 0x17e42774aeb90ea 0xecc16e83968bf3) (w 0x2bbe2ea840095db 0x8040fe806703a9 0x66e0cd81fc95e3 0xc6452d8a590939)))))) (q (q (q (q (q (w 0x69c0d286c094b3 0x2bd61db83d695e7 0x17aa1f3c28f07cd 0xd644a645eb851e) (w 0x28d61a48a34929b 0x75a236c3f508d9 0x142413941d78516 0x1a76008869c95ef)) (q (w 0x24722bcc5050af1 0xf44543491d8a0e 0x296e1e48a5a950f 0x25f255cc0951571) (w 0xf344f8497d8796 0x2be61e980f093e3 0x1ff24eac3cb13a9 0xf2c26247fd879a))) (q (q (w 0x285e1e88a16898b 0x25a2569c50b15a5 0x22c44dc4afb908e 0xc8614283209373) (w 0x153a478c50711e1 0x22e44db454f8206 0x1f9e28587e6936f 0x27ea4b0c50512c1)) (q (w 0xfb422a49fb87a2 0xff61f683fc88ab 0x299a2d9c3cd0b65 0xfac4ba4a678202) (w 0x21661e8885892eb 0x275a501c3cf1405 0x24444ec49d7908e 0x16761e9859c9223)))) (q (q (q (w 0x13e027800300a1 0x14604d80050139 0x297204dc1250d39 0x142c508409d8792) (w 0x28460058a4e8d3b 0x20ba467c3cb119d 0xf3c2cd482f8792 0x27fe1e789fe8b37)) (q (w 0x2a623e6c50f0f99 0x132c2524a4f8dfa 0x740104a5d8d62 0xc00280d08043) (w 0x2bf61ed84009533 0x7fa57fc2cd0b35 0x8643404b0183ba 0x144594b03843a))) (q (q (w 0xa9c3d04b0583aa 0x741004b078eba 0x2c2e09f89b69613 0xc343a94b0d8402) (w 0x2c46186875a961f 0x2c4e3d084130f69 0x2bc258ac40d0949 0x79c2724b1782a2)) (q (w 0x13940ef81fe9633 0x1e7420987b09637 0x1e6420987a6963b 0x34008857a963f) (w 0x2a560d0819f152a 0x1c00680110b91 0xb341c64b218f26 0x13c41fe84f29647))))) (q (q (q (q (w 0x1dac256876e964b 0x2ca6166843e964f 0x13c2595c13703f9 0x2a8a412c9f1104a) (w 0x4ec2e64b2d8392 0x7242d78b2f94ba 0x2cce1e185d29663 0x2cd651f81510b5d)) (q (w 0x1e4c3c784ad0f2d 0x209c2568a92966f 0x1c00680110b92 0xc343ac4b39966e) (w 0x1d7259ec7ab1677 0x440874b3f861a 0x2d061f88007001a 0x4225a1c1bf0135))) (q (q (w 0x4940068b458022 0x13261a184c8968f 0x2d263d784ad0f55 0x2d2e33d83a90ef9) (w 0x1baa5a6c2d7125d 0x2d463748b4f895a 0x296a5a9c47f0b99 0x11ec3724b558106)) (q (w 0x1b42544b57889a 0x2d6e19684a296b3 0x147e05780ad0a3d 0x7fa514ca290891) (w 0x2d760e485af0046 0x8c09c8b4303fd 0x21dc161892296bf 0x7c584492386be)))) (q (q (q (w 0xace15983089613 0x2d861b383790131 0x12625b1c0650491 0x24c0ff4b6591aa) (w 0x80409d8b4296cf 0x14144d24b6983fe 0xe244ef84f0934b 0x1f642e1861713bf)) (q (w 0x10941f14b6b8fea 0x2dbe04a820096db 0x107c0ae4b718272 0x2dce30b8b24883f) (w 0x2dd6116842107c5 0x12b4209861f09dd 0x9fa30fc44d0a0e 0x2de61158b7781fa))) (q (q (w 0x7c25bdc22d09c9 0x17e424c4b7d836a 0x2dec1148b408bf3 0x8945a04b7b89ca) (w 0xf443234b7f8436 0x19341d985d31703 0xf343244b838c86 0x19125c1cb83170b)) (q (w 0x442b44b8787a6 0x1934003864d001a 0x3400380148ad3 0x42a5c4c7870022) (w 0x29725c5c011000e 0x2e36110821d1682 0x4400680070d21 0x4c436c4b8f8ea2))))))) (q (q (q (q (q (q (w 0x156c3ff4b918ea6 0x2e5641c87fe9727 0x1ff45cbc0b10cdd 0x17ec0c84b9981e2) (w 0x5a452f45fb8932 0x15ec5c4813114bf 0x11d4238846f0d02 0x2a4c1288a4f036a)) (q (w 0x1c5a0809b10fa 0x13345378011001a 0x1b025cdc25d04c2 0x1c0848b9b03fa) (w 0x29bc006809b0022 0x9741308125099a 0x5a405886749737 0x2e7640f82390476))) (q (q (w 0x12425cfcb990a76 0x10942728ba189f2 0x13925cdcb9b034e 0x2bfc37b4ba38976) (w 0x1c0438286ff0df2 0x2e9e1ed8774974b 0x27125cbc0bf172d 0x12441f984df0846)) (q (w 0x8a41308277024a 0x24ba211cb9b045a 0xfd42318461024a 0x2e6c11682290846) (w 0x118e09887be8847 0x1efe04580810c8d 0x2e6e36881690dc9 0x1bda5d4c0b30cc5)))) (q (q (q (w 0x1b6a5d5c63d0106 0x2eb63df863b0106 0x2ebe0c987f70ff9 0x3400880070af5) (w 0x2a4a5d9c7831763 0x4c42ab4a938022 0x2ede29489aa976b 0x140a5dcc1ab1341)) (q (w 0x4c42204bbb9726 0x1bac098879e8883 0x2efe0b48bae977b 0x248c1cc4bc18f4a) (w 0x75a5e1c32d122a 0xcb41cc892d058a 0x224e1e9889283af 0x18a25e2c3d30a81))) (q (q (w 0x2c451b4bc78a0e 0x17ce2f98ad29793 0x157420084ab11d9 0x1f2c40d85d709aa) (w 0x2f2e5af820091db 0x27c2296c52d0a7d 0xc645354bcd92b6 0x1b94098879894d7)) (q (w 0x1eb25e7c1950ffe 0x26e25e8c50f0a1a 0x2f4e147828d052a 0x20961d485091049) (w 0x5fa5eac1c9094d 0xe2a0bfc5eb088e 0x240c21d481d903a 0x2f6603784a297af))))) (q (q (q (q (w 0x177c11e897b087d 0x2ec289497b8fba 0x2f6e23d87668177 0x1c425eec0b10cd9) (w 0x2f5c5e34bdf939e 0x12fc2814be1889a 0x2f8e07c83d6897f 0x12043b488411319)) (q (w 0x12044204be588ea 0x2fa64ba840097cf 0x3a65be80e90475 0x2df642082df1149) (w 0x1da25f5cbe713b9 0x12ac5f24bed88ea 0x1c4428485cd094a 0xde43234be58862))) (q (q (w 0x2f925f7c8690416 0x3a25edcbdb08fe 0x232c0da88490fba 0x1c4428480e993ba) (w 0x2f6c5f786db0ed6 0x232e37b87110db6 0x1d7c45280bf137d 0x12a4358833497b7)) (q (w 0x13cc21a838a866b 0xc4c16689f6886b 0x1da425487670a0e 0x1d2c23a85eb08f6) (w 0x277a4fbc0bf0902 0x1a524efc86b1102 0x22944fb4be584be 0x8ac34a49f78ebe)))) (q (q (q (w 0x3dc12d827f04be 0x2fce1db8a2297e3 0x3c45fac0b10cda 0x2fb25fbc5030fda) (w 0x232c4fb8bf70a0e 0x2f924fbcbe70dee 0x2f9607d857115a2 0x2eb45fbc0fd06f5)) (q (w 0x1da443681a30f8e 0x141428385770eda 0x1d7c05f8bdb0476 0x6840cf869497b7) (w 0x2f6a5f8cbf104b6 0x29825edc6db036a 0x2eb40754a61853a 0x2fd45f389be97f3))) (q (q (w 0x6d40d187690a0e 0x1bdc3b586db17b6 0x2ff6093819c97f7 0x14145d68bf70ed9) (w 0x15dc43689bf01de 0x2fec5fa8be70476 0x1dac36d8bdb036a 0x1cc448e4bdb8dee)) (q (w 0x232c4fb8bda97ef 0x8f441080f49197 0x2fc5fa875e93ef 0x2fd6186874a97b7) (w 0x202a5fdc8bb178d 0x30063368bff8162 0x1b6c3238bad1099 0x3e4600484d8a12)))))) (q (q (q (q (q (w 0x142446581ab109a 0x19b2426c6f70e22 0x2fc058875f15ea 0x9cc2be87dd0476) (w 0x1bdc28488cb0356 0x3ba426c711109a 0x2292600cbdb0c36 0x3ec5d68c0115ea)) (q (w 0x232c0d586f717e2 0x2c44af484d909a 0x6ac37b884d0cda 0x20c2426cbe71196) (w 0x1dbc465c72b0ec6 0x1d2a4afc0f9109a 0x7940544bf188fa 0x256c4be4c0183c2))) (q (q (w 0x2be4240874a9807 0x143c139857d0a72 0x19b405884750ed2 0x257e37b871112be) (w 0x122a602c0b10a81 0x23ee20984d511f6 0x1b6c323820b17d5 0x2fac2878bec97d7)) (q (w 0x2f8a4afc71112be 0xe6c3af4be3878a 0x24ba5f5c0ab017e 0x6d45ff4c0788c2) (w 0x2ffe38886db0ed6 0x2aba604c3b51149 0x97434a4c0b8976 0x1dbc606c19f0342)))) (q (q (q (w 0x23da607c95f109a 0x1d9423a87690a16 0x28dc29e847f0f96 0x98c33686f70162) (w 0x1a545bc86470422 0x21343b7825d04c2 0x1b6c3b6895f181e 0x1fb457c48f797ce)) (q (w 0x73c2f58bd897cf 0x241c3b584bb1816 0x23dc36d86f70e56 0x257c426876f04ba) (w 0x2f9433680b111b2 0x98434a8b79175a 0x1dbc47b8c0d04ba 0x21364af86f7109a))) (q (q (w 0x1a5247bc81f120d 0x2f7c3b7495f84c2 0x4c423e876497b3 0x2bdc2be87d3032a) (w 0x1af436d8bd91082 0x2f66388876f109a 0x217a20dc41b0801 0x1ffc3b34bdf975a)) (q (w 0x2de05b80ba97cb 0x2f6c42688c70d79 0x150205dc6f717b2 0x2102605cbdb0a0a) (w 0x1d9c6058c0d88f2 0x1af43b680bb02d2 0x1bdc4268bd90ede 0x231e5ed88c68177))))) (q (q (q (q (w 0x3d4605c3791759 0x4a443c4c0f90da 0x30460b08167025e 0x1a4c3b08729032a) (w 0x11bc3b44c138db6 0x30565ed89bf0a0e 0x30546098c0f0ab1 0x231c0b4876717b6)) (q (w 0x1bdc3b78bd90176 0x1d9c606884d0d7a 0x2f6435e88c702d2 0x243a05dc6f7109a) (w 0xecc49748c782d2 0x24ba5ecc3d7121f 0x257a607c3d70786 0x12c424c495f84ba))) (q (q (w 0xf762e7811107ba 0x1d9a258c42116f5 0x143446045cf88ee 0x2dea609c13116f7) (w 0x1af43b6871110d2 0x304435c4b7b909a 0x1a4c3b0872916f6 0x1db438888690a1a)) (q (w 0x1bdc36d884d0d7a 0x304c2e787648d73 0x173c0b4880c8b9f 0x1c44434850d0d72) (w 0x1b6c42686bd0eda 0x11dc3b245cf8dee 0x207c5ed823c8d73 0x2eb2406c1970aa6)))) (q (q (q (w 0x218c35c4b7b81fa 0x181c47d4c138db6 0x1f4c3fc48fb8bda 0x305460488fa982b) (w 0x1ae43b3846f0ed2 0x23ee36d87671826 0x8f2406c1691019 0x7b45ed88d991b2)) (q (w 0x1b6c47d8169101a 0x7b45ed89f691f7 0x11bc3b38169101a 0x23ec280850b0ed2) (w 0x26545d641ed8db6 0x7b60f6876c901b 0x84432380fd1195 0x1b6c37b81ed1197))) (q (q (w 0x1db405d884d0d7a 0x1d8c40641ed8b9e 0x15cc40d81f10e56 0x23e247dc6db0472) (w 0x1d9c5ed86b90262 0x232c36d88fb02d2 0x213435e86f70db6 0x7b42e7876d0176)) (q (w 0x5a4237876683db 0xf722e7c81f047e 0xbdc49743dd8a3a 0x19b41e289b117d6) (w 0x1ae639587630162 0x11f440f88411311 0x4c46088765047a 0x1a4c3b087291182)))))))) (q (q (q (q (q (q (q (w 0x7ca465c6b90db6 0x27dc4368c110ad6 0x14041bc8bad01de 0x1a4c3b087291196) (w 0x1b6a465c6b90db6 0x7c247dc71117de 0x8ec2b9881b1816 0x1b6c35c88fb1196)) (q (w 0x3a436d45738e22 0x2c45f1866c81d3 0x1b6c0da8bde8d73 0x1ae42e789c89197) (w 0x140428787691196 0x3a636d81b501d2 0x20c407c8bff0cd9 0x241a2e7c72b0ec6))) (q (q (w 0x1ae42e7850112ba 0x1dac074820b0c8e 0x1af436d86f70ae6 0x1c440f680bb109a) (w 0x15ce116895e81d3 0x1a842518333039d 0x257c21085cd10fa 0xdbc4e2845d04ba)) (q (w 0x15cc5d1892f06ea 0x2ec39587630976 0x2fe20f6c0e903da 0x241c2bb899510da) (w 0x2f6c36d872b0ec6 0x11dc1f3840e8ae7 0x7b42b9876a8aef 0x2ee05d86f701d2)))) (q (q (q (w 0x3a613987f30af9 0x6ea0f6c1690471 0x6ee11e823900ba 0x2f822b9c0790f8d) (w 0x77c1c045cf87b6 0x1fec11d46b9936e 0x20c61ed849c8fe7 0x1fae5d182c50fd5)) (q (w 0x213651382c50855 0x1162465c1c313d9 0x242c21f44598b52 0x7f22d4c3db1312) (w 0x3a247dc1dd03c2 0x72c51840e98a12 0x1cac3b18c0692bb 0x270656089c09393))) (q (q (w 0x2702484c2cd1211 0x4dc57849c188de 0x289e2c2827293ef 0x24ba2fbcad30bee) (w 0x1d8c4d88a3194c2 0x1d9a560c3b50e56 0x11d423786bd01d2 0x2fd2074c76f0e22)) (q (w 0x11e45fa4bdb8902 0x1af43ff876717bf 0x2bdc2be87d317b6 0x1bdc3b780e90ed2) (w 0x143431040e98e22 0x18825f0c7110eda 0x11d43b48beb8a1e 0x10fc5c985e697df))))) (q (q (q (q (w 0xb340b4876b07b6 0x1d2c3b287671382 0x11cc238846f1392 0x270637b875f01d2) (w 0x1da45ef8bbf0ecd 0x2f845f786bd1382 0x27063af87110dee 0xb1c4a985e7087d)) (q (w 0x13041ed8a0109c2 0x26c427f81690ed6 0x272435e87650ece 0x1bdc23a847108de) (w 0x1c42260c3b50176 0x2f84260876917d6 0x2102260c0e91382 0x2f7c3b449c188e6))) (q (q (w 0x4ac0dd49c99382 0x1f2c0c883db09aa 0x15fc3e987dd12f6 0x13fc25582730afa) (w 0x104c2fb844b089e 0x7a43b0847d0eca 0x1af40b485010176 0x1da445283b517b6)) (q (w 0x13044e487671382 0x210437b871101d2 0xfec0c8412b8982 0x16043e9897b1176) (w 0x112c0b482730afa 0x2b0435e87650ece 0xed4240847d08f2 0x2294095876d17ea)))) (q (q (q (w 0x1c4437b89c10ed2 0x3a6260850101d2 0x88420e81a31341 0x19e4256867c8257) (w 0x113e3f68a1687f7 0x9a2260ca1f0401 0x65a2c0c249030e 0x2f522fbc0f30fee)) (q (w 0x14d42d647618626 0x30602f83230182 0x14d6140828506a9 0x6f22d6c52d142d) (w 0x23ba0dec58f0ac2 0x1fb44d547f7854e 0x25ee18c89f091df 0x18a4100883913a5))) (q (q (w 0x18ea4e4c8b700f2 0x18fa2edc8e30bb6 0x2e2a471c8e3123e 0x1a8248fc125001a) (w 0x340694ac18976 0x21b44d54b8b8022 0x2f8642b8a1697bf 0x282a549c78f1525)) (q (w 0x7f2221c0430886 0x1c0068a0b8212 0x2fd6495870e97df 0x2fe633b80b30ef1) (w 0x9225ffcc031355 0x198a604c91f1716 0xdc24f9c6f913e6 0x6ac4df4c139392)))))) (q (q (q (q (q (w 0x1d3405a866a982b 0x306609d8af0982f 0x306e1f783eb09a5 0x9d409382050401) (w 0x22c36e4c1d832a 0x2e42c44c1f8ebe 0x30865a189a08173 0x308e001800501a5)) (q (w 0x1a42604c09b1811 0x26a612c0cf019a 0x26c5f74c2783be 0x282e0868a0a97df) (w 0x224a473c8e70f4d 0x26fa614c2810506 0x3c2615c9870ff6 0x156c60e4c2d8a5a))) (q (q (w 0x4c2bd4c1d8b0a 0x11343ab4c2f801e 0x8343ad4c318eaa 0x442d54c338db2) (w 0x19ca2d5c00d000e 0x442d34c35854e 0x20b261bc00d000e 0x1a5e3b886970e5a)) (q (w 0x1a8c3c4873b1059 0x1dc640886648e5b 0x1622408c4bd09c9 0x25dc1a84317862e) (w 0x1274462823e9873 0x26ce0b489b2847f 0x30ee05e82d30719 0x1be261ec13115f9)))) (q (q (q (w 0xe1424e4c3f9732 0x156c3ff8370870b 0x23bc2e24c418a06 0x26c008833491df) (w 0x98412e8b409887 0x98412e8b20988b 0x31260588c2c988f 0x22fa625c1e70949)) (q (w 0x1c1c33d8c4d8162 0x30fe4d58c3e989f 0x314637a87ff0ea9 0x314e38181690f45) (w 0x2fba62ac8ef13a9 0x2be25f7c1250022 0x23dc29d4c578162 0x2e6461f866291ef))) (q (q (w 0x1d7418687ae987f 0x2f765ee86f698b3 0x1de211fc3db047d 0x2ebe3818c53175e) (w 0x2722615c0b11855 0x8645904c5b8442 0x34003869898bb 0x2c44c34c5f8022)) (q (w 0x30de3c58c3698c3 0x1de2631cbdd01e1 0x317a632c7030ffa 0x26d432c4c5f8ee6) (w 0x1914544895698cf 0x31ae041897e98d3 0x5440ac85af07c5 0x1dba636c21d0236))))) (q (q (q (q (w 0x2cc3354c6798ce 0x31c64d5867c98df 0x1d7240cc21d1031 0x25845494c319862) (w 0x31d647d8af098e7 0x317a63bca6f0135 0x21f263cc25f04b6 0xb145714c7b8136)) (q (w 0x111c4664ae39746 0x1a9403281cd12b2 0x7fc09d80990016 0x31f60e485af16ba) (w 0x1dfa63fc2a710b1 0x29c45964c818b66 0x24ca641c471147e 0x9c15f4c85803a))) (q (q (w 0xe52643c20106be 0xd1c4014445888a 0x2bea644c32d094e 0xd26401829d0692) (w 0x7f42068c4b14b9 0x86404d8b8c9007 0x46c59789ac9917 0x2e3610c8b8c965f)) (q (w 0x884596840d0b99 0x32360e481ff1266 0x323e0498095021d 0x31ce3578c731641) (w 0xf8a627cc4f0f4d 0x1eaa58dc2211636 0x19ca648c7af12c2 0x1ea2649c3fb0fae)))) (q (q (q (w 0x1eb264ac70902d2 0x1e7c3d388e70b9e 0x30622e7c7b50f62 0x9346104c198236) (w 0x1eb2610c2211172 0x46c5b64c919922 0x6942484c97843a 0x26c00385669933)) (q (w 0x4940038b449937 0x25342514b45801a 0x12ec4db4c9d8976 0x1e8c5458940993f) (w 0x97c61b4ca18e06 0x4245704ca384b6 0xd6c15e4ca58022 0x231c52742bd804a))) (q (q (w 0x198c05986f8994f 0x265e4cb8c4e9953 0x313e29d881f117d 0x2bc2655cb1704fd) (w 0x1e62582c9a1160a 0x1e9a656c6ff118e 0x2a0a657c707118e 0x32c63d587a31692)) (q (w 0x2a0255ec44d1579 0x1e843ce8799095a 0x1841904cb38f36 0x1c1c602867a80c3) (w 0x21b45cc89f2980b 0x11344c54cb58fea 0x200e0e488029317 0x1e0a2d5c6710b55))))))) (q (q (q (q (q (q (w 0xac4694cb79506 0xa2c1708a0a9973 0x293c5dd8b889977 0x32fe48e8778997b) (w 0x19bc33a89090cd5 0x80c2068aa29983 0x172440a85a69987 0xfcc0eb4cc58af6)) (q (w 0x2a563c18a9483af 0x27f261dc3cd1875 0x46c5ba49fd879e 0x331e1e9855696eb) (w 0x4aa664c50f04e9 0x108c64b412b884a 0x2c060f08b00992f 0x30424a4c3d11291))) (q (q (w 0xf3c4da4c11820a 0x11661f68458879f 0x21e22f9c50f0be5 0xf4c45b4105820a) (w 0x332e11083e290f3 0x2cc21c0c8b90701 0x22e435c4b318236 0x30e61e48c388d73)) (q (w 0x23d21e5c3cb15b9 0xf2452c48f58a1a 0x2a4c59c8cb68793 0x29660d5809b1712) (w 0x1f5a56ec3090905 0x32de3ab8753122e 0x32c63d68cb10f35 0xcdc1a0829d1395)))) (q (q (q (w 0x2743944341956e 0x8204ec2810e7e 0x32ec1cd402194ae 0x7fc5748c869397) (w 0x11cc12e827915d3 0x2d433a4ccd84a2 0x1152667c8c7137e 0x122c25c84b7042e)) (q (w 0x7fa10bc4d309b6 0x1fb424c81ab141e 0x81431385fd0a06 0x12b44ed865888ab) (w 0x26d64da8652941f 0x1942668c9db0c65 0x2a046334cd393b6 0x1fb450789b519a6))) (q (q (w 0x319e3ec85030c2e 0x11dc66ac9db0c9d 0x283c3f689b50fce 0x2c1c42c49b58a06) (w 0x26d46334cd78cb2 0x319e4ed8654936b 0x2844b049b5936a 0x191c3b7876b116e)) (q (w 0x1db24dac9b519b3 0x26d44edc65713b6 0xf6c2388cd4936b 0x1f6c22a846f19a6) (w 0x336463389b5141e 0x276e07e845593b6 0x283e5c68c7d1341 0x724633c27903fd))))) (q (q (q (q (w 0x2c407980791756 0x1fd4668886d01e2 0x31f64ed80fb01fa 0x11dc0e4824d141d) (w 0x1bfc15386f4941f 0x318c5078c8c99a7 0x1fd445b886d00f2 0x3ec4ed8c7d031e)) (q (w 0xed43504a0f81fa 0x2c45d588b698fb 0x21b463180f119a2 0x9445074c638fea) (w 0x283e07d80fd18c6 0xe641ca81cb15ad 0x316c5074c638952 0x313e62780f0941f))) (q (q (w 0x128a62dc16912a5 0x306422b4cd1851a 0x33664e1837c99ab 0x2c5e22b81a9162d) (w 0x198a66dc0b50cf9 0x269266ec6f90752 0xb1466c4cdf8e62 0x2c4a66cc18d0922)) (q (w 0x1dfa670c7e512c2 0x21b466f8ce398e2 0x26ac33c4ce58fea 0x25ec3be4ce78ef6) (w 0x339c672876d0cf6 0x21b44c4888119c6 0x25ee507824f0fea 0x87c13f818f162d)))) (q (q (q (w 0x25ee4bd89b5141e 0x2c5e126824b1641 0x3396126824b1525 0x148c3a489a50e89) (w 0x4741bb83d7073e 0xf5a673c21f08ae 0x33ae1bb8ce98a46 0x26d4673878f0e82)) (q (w 0x25ee4bd8a0f031e 0x2c824dac25b1641 0x92c54986af19be 0x1d246748ce299cf) (w 0x1c144bf867899c7 0x300403c8ce319be 0x21b41bb82670246 0x9fc0c48ce70fea))) (q (q (w 0x25ec22a821f1032 0x337c3574ce3941e 0x624671825b1526 0x206422a821f04fe) (w 0x300266fca0f12f6 0x62466f8b21143e 0x206422a821f04fe 0x329222ac97b141e)) (q (w 0x49463b8007001a 0x22e4266824b18da 0x332a4bdc1890442 0x115a636c11b02b2) (w 0x88413f8c6d031e 0x1392652c455141e 0x8840ee81e70256 0x332c20e8b048257)))))) (q (q (q (q (q (w 0x25ec6368ca50256 0x63c22a822104fe 0x13f41eb441d941e 0x25ee153877488ab) (w 0x2e62652c35314b6 0x32aa66fc7f510da 0x283c20e825d04a2 0x338e1da89429957)) (q (w 0xc6422d839f1285 0x220422a8ce318be 0x293c54985ab1312 0x9841318cab12be) (w 0x283c20e825d04a2 0xcc081858888ab 0x1f404284bf074e 0x2d404e845b071a))) (q (q (w 0x189c42a831914b6 0x331204ec9891102 0x1c006801108ee 0xed4671885308d6) (w 0xfac257809d18be 0x16ac49b87e50fb6 0x257c5498569149e 0x9441308263188e)) (q (w 0x1154102821d043e 0x317a04ec41d04ba 0x5a425f80b5106e 0x11bc52785ab1712) (w 0x98440c825104c6 0x283c20e825d013a 0x2bc40a88b44813b 0x22e413f825104c2)))) (q (q (q (w 0x107412e809d0442 0x1e0c645409d941e 0x104c3ff8b8908ee 0x293c5e387e51072) (w 0x2743578b21186e 0xe3a1f5c219040a 0xc3c416441d88fa 0x115625c84b70832)) (q (w 0x1a1c38184d7042e 0x1c1c38486fb0de2 0x1f6430385ed0c7a 0x24de2268ad28d0f) (w 0x1e1426b84550fc9 0x1e9c3d4869f0e6e 0x11563ec86071776 0x1a1c22a8b930f45))) (q (q (w 0x104c58744558a06 0x2cd2343cb110fca 0x21ac5fb48039006 0x1c042268ad30bde) (w 0x181c10b45ef8e12 0x1cdc3288b938bda 0x231c3ec87a90d3e 0x32bc65684130bde)) (q (w 0x5444d681ab141e 0x63c04e82771006 0x1a7c39b8b728bdf 0xe3c46387d90f52) (w 0x17bc23e83d7073e 0x6ac5078caf0296 0x9dc4018151135a 0x1e8a2f7c18f013a))))) (q (q (q (q (w 0x3025b9c703118e 0xd4448e833b0706 0x2bb2060c6f70e02 0xd443bb89790626) (w 0x2f9405f8739002a 0xbc05580c1118e 0x21b40c980f5192a 0x1fd430b88551072)) (q (w 0x264c3ec86270c52 0x72c03c8b730bde 0x26b410080d90356 0x46c08e815104ce) (w 0x9dc40181890926 0x115a060c18f013a 0x63c13b80c1141e 0x36629a87288183))) (q (q (w 0x2c441eb839f1649 0x21544a9810301b2 0x1f6431385030c2e 0x2cfc507814b08f2) (w 0x2acc0a8820100f2 0x9dc40180c108f2 0xd4a06cc18f013a 0x1d5c153862710aa)) (q (w 0x1e406c87690f36 0x11e413b81510402 0x9dc22b80c108ee 0x2e32060ca0f031e) (w 0x115206cc1c9049a 0x8741f58183040a 0x9fc10f809d01b2 0x13ca07aca0f0182)))) (q (q (q (w 0x8143434383875a 0x11e450780c104fe 0x163a1f5c0f508ee 0x13cc22ac111075a) (w 0xc8c1678a508a6b 0x2142c683ad0a26 0x44428c872d00fa 0x12e425b8353069e)) (q (w 0x1f943ed8855082e 0x97c15386270cee 0x194c3cd87570306 0x1a8c3c48703186e) (w 0x1eb43d787690e76 0x3d423b847907d6 0x81410e821f01b2 0x283c060857104fe))) (q (q (w 0x268203ec09d0926 0x70c0f388fb162a 0x320c13f8189149e 0x27403e8a0f1032) (w 0x33645274085831e 0x21410c821f04ee 0x1f450788191906 0x23ea042c18f013a)) (q (w 0x254c0b48b8913a6 0x62431485031072 0x20642378a0f04fe 0x306042807d141e) (w 0x2e2446381ab1719 0x2742378cd90432 0x21403e8a0f1032 0x1f60608277043e)))))))))) (q (q (q (q (q (w 0xf5c1da860b0d41 0x2dca042c5cd0fd2 0x944042847d071e 0x9fc0a889ad0356) (w 0x27403e8a0f043a 0x231c6678776810b 0x98c04288370183 0x9fc0a889ad0356)) (q (w 0x216507807d043a 0x1c00680111989 0x129430583d681b3 0x2e2446381ab01eb) (w 0x9441308c45149e 0x1f4507825d010a 0x2d43ba4085813a 0xa9c1a941118ce6))) (q (q (w 0x21544a38c170222 0xf5c1da8627137e 0x8040d580791566 0x9fc1318151135a) (w 0x11e41288a0f043a 0x21603e808508ee 0xfdc1508c7d10a5 0xc8c04d80f48647)) (q (w 0x2740428261188a 0x216507807d04ba 0x26c00888370669 0x98440c8a710646) (w 0x283c03e825d010a 0x1f3c3eb407d813a 0x2cc076408595a6 0x3b60e3810c813b)))) (q (q (q (w 0x21207ac3db11ad 0xfae25683ad889a 0x2a52000c0010abd 0x338458e455f926e) (w 0xfac37f458d8fca 0x1c0438487050e06 0x17be058895687d7 0x1f9c2268b270cb2)) (q (w 0x2af43d4468795a6 0x32cc56987e70d0e 0x2a2c4ab46879926 0x1a1c396c7690ca6) (w 0x17b4303861710da 0xfae1f587d90fea 0x19ec343c08318c1 0x1db432b87070f9f))) (q (q (w 0xa9c23c86f49007 0x1f5c303885b06a6 0x1c0c37f8bab095a 0x1c1c37b87090e0a) (w 0xc3423c8cb691af 0x1d5a4a3c7d90c0e 0x2a2c0418a0308f2 0x251c3cd87690ca6)) (q (w 0x1db43e78656928f 0x2eca3e7c8d7128e 0x13bc30e87cb0fae 0x2ce43578c37089a) (w 0x235e125824d1712 0x251e3298c6b0ced 0x1c1a1f5c8d707d5 0x195c0418b1718c2))))) (q (q (q (w 0xfae1f5876d0cf6 0x92c126847b0d01 0xdc21f5c3eb0f9e 0x1f3e03e868188ea) (w 0x13cc27783a907f5 0x1dba1fdc4ef157e 0x1f41b8495399ae 0x113428a8ad29327)) (q (w 0x30dc54a847b1712 0x11fc0c4824b0342 0x264c0d08b171672 0x1f40c4824b0a8e) (w 0x11fc23d88d68a2b 0x93410e8b031642 0x1f428a857104fe 0x6841f5451593b6))) (q (q (w 0xfae03e837108fe 0x2c8446bcb390fcd 0xfac12d8a95186e 0xdc423f819f0342) (w 0x48c2a543eb80fa 0x264e0cf82670a97 0x96c65188d71529 0x11fc0cf81a11326)) (w 0x235e03e851506e2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(16,8929206034601488801927),(26,1878041729362509835),(36,66498447071048940483936394),(39,13825851535),(40,117659959230615),(48,34458075595187426402336819),(62,74961296891865898507026479),(66,544999334170427495),(77,1026919683100868776),(78,1544786355341729814),(91,14351864159359312551942),(92,2028466290842563395867442206031878),(93,117660227911766),(96,579421830598687629373501489199),(98,12885680192),(106,119859250954395),(107,105558351282222),(108,41210936217158601945515304564468465720),(115,11585037213481465929757),(116,117660630597718),(118,7158178974346951868550),(122,36574286205943719886905426),(130,2028404386284037923462673126735878),(132,873790146729820294),(133,873792345753075846),(134,873796743799586950),(135,124804368777350),(136,8486484144393913065499),(137,873791246241448070),(138,873793445264703622),(139,873797843311214726),(146,107214464712872),(149,9187564022332707479729),(161,1035927981531660455),(162,69520355895311878990446726),(163,55919534564749182701256838),(164,1035927981531652230),(166,133604085973038),(183,10994520702001000833034),(188,8966176068551893532811),(189,837765199746654346),(190,1053944579064430763),(191,124806113878154),(192,1053944578930204810),(205,828762948696940719),(212,131953543487662),(220,11289668611578937106450),(221,6368958896100904042723409526079528),(222,2312442308214393918660847725862930),(230,1094477525197996179),(231,837769598330101906),(232,1089973376620331187),(233,1089971177462849682),(234,1089973376486105234),(235,1094502817254269082),(246,1414189110826254383),(267,62481180045575623294736281732173283353),(287,284758551601710761349782781978),(328,1769969634775760962),(332,1135028616763613340),(343,30226318708691662163992582),(344,118211594215559),(345,932356187030143111),(346,69823878784448976383066262),(349,1035945575865450695),(350,13826056343),(351,8486470663288824971398),(352,126458200121478),(356,247615514129579598823825883142),(362,12175256455500821782538),(370,1053962173398221003),(371,1053955576194228362),(374,1630361895557636173),(378,9335174031210683580598),(387,309519165923816336765191839770),(395,19109680895795185690650148076645335046),(400,34458075595187426402336786),(401,1139544311757291734),(404,68916704768357243050016915),(410,8966135553199758000274),(411,1089988771796639890),(412,1089990970819895442),(416,599233709255209296722970951818),(420,623996742240606324399093170361),(433,1121521665970897090),(440,11677712430),(441,1121521665232617625),(445,1121502421899804825),(448,623997044361407791257462669479),(449,14020102025498287775773),(450,111829881506892948152139803),(455,113262180835386),(470,4612231017761558323303),(471,30226576990133590396780572),(479,1026942224498704541),(484,4243192539750297124886),(485,12765628834750780792858),(487,157236001890329),(494,276877924064535709366595629264373272119742924759056390),(495,194621209362531),(496,194621209395299),(497,9298280542513306992820),(498,16242229475),(499,16242262243),(501,343045836833112703550355464288438961832030),(509,7707939644315490162491626085097580),(510,309521584144435491191057088546),(525,891425031574052344718489354278),(526,127006076182586),(527,8892371076208808763558),(529,139104932995265),(533,1080992019110232232),(534,1117020816129196200),(535,16108036281),(538,63145347830456800377844449370605707290),(544,4722830405312002252842),(545,130305953980587),(546,1058470721767563474),(551,29058850871),(554,20771215905381912865661447488139444253),(555,8855306451275415355552),(556,307042983687456028022492430370),(557,104575551798932480008347677),(561,34760565381055563587575855),(564,1135039063399415980),(565,1080994218401956012),(566,1135037413930541228),(600,75264635322574957832405161),(607,576512433309696026),(608,828762947891232862),(609,1139547610224804000),(610,12618090917005437362255),(611,1117027414004367540),(612,1135041812513841332),(613,1135043461982617780),(615,1950089428668301334),(629,131953609793590),(630,114852675792886373922201692),(634,837758051780018314),(635,113261912399926),(641,28992077918),(648,15053124196676699816000),(649,14351864145614343323654),(650,41875712504042078070111753211198046302),(651,14647012050793696149510),(652,14315123789751604543522),(653,2312442300355490579888528234397714),(654,14942159955973048975366),(655,15089733908563463725062),(656,15089887040847405711394),(657,1026942225773822146),(658,2454451368833296749082463522988054),(659,1914089222441615402),(660,19260629030),(661,3547451),(662,19260629034),(663,14905550244087023403072),(664,3449113),(665,3547417),(666,4237315833064060099374982348622356666198016029),(667,3416349),(668,3383583),(672,8590704666),(673,19261292638),(674,3187043),(675,9298028306845622304814),(676,1787984033285242946),(677,869295345544601775),(679,163425616307353245215308726278),(680,1026942225773945026),(683,51680200933398),(685,3547439),(686,11437526296992653131814),(687,61149153238214233394747677820184305771),(689,36574175471426183073554479),(690,1670866251771330582),(691,8486326530506415587462),(692,810742502202212376),(694,3547447),(695,34758794281953105021190166),(696,106115020226720),(697,157240296955963),(699,1089998668676251814),(700,1711436585998639196),(701,1035908187906162790),(704,76169411027718040785748122),(706,3547457),(707,3318091),(708,247613398103490317664657686534),(709,3318097),(710,5111781311528204660937309094133816),(711,1824012830304206914),(712,1837523629186318402),(713,1878064824006098994),(715,1089951383434608754),(717,4243215057748434214986),(718,70374046384198),(719,3514703),(723,1080944184179867760),(724,38689869460746878073782314),(725,810742502202245148),(726,47832447180842),(727,1094477526137757862),(729,63228026216473),(731,3514711),(733,3383643),(734,98417096482954),(737,3514715),(739,70375052943382),(740,1116972981198831736),(741,986403780672577675),(742,15705358563),(743,41875712504042078808148148795432960094),(744,13097485548602093813766),(745,125358755643586),(747,3449191),(748,1080970025589129376),(749,1116992773347090489),(751,3383659),(752,199564514902054),(754,767614105156092543089858887702),(756,16980476117),(757,1859759),(759,1288077326143430681),(760,8634112159971199967296),(761,4464621031976145002552),(762,238052656554040),(763,423364206314962966),(764,38690238436167346920636466),(765,35063091961341453690814502),(766,3449203),(770,136355885244595),(772,968389382498336903),(773,16645005533),(777,157236001693722),(778,414381198463688726),(780,4722929494952654913628),(781,157783878418458),(783,37783396492999086157127775),(784,8590704705),(785,3383667),(786,1058448728716075162),(787,28186771550),(788,28455207006),(789,73148683047312037466726602),(790,1414180314733232157),(791,1288079527045947421),(792,133605831188693),(795,46525008281619256032265559588387078154),(814,1914091971288039519),(831,626472622208501129054197973186),(832,16174006318),(834,819735405792378934),(835,4722789869067333509145),(836,837749804301860922),(838,102266796662930),(839,157236471488541),(840,927821796849270862),(842,963869287847886934),(843,65889777961274711371776040),(844,981864992377716826),(846,114852565094406983399596124),(848,9003105606939157643476),(850,1035943925054292115),(851,13758627997),(853,1053958323832209555),(855,1135006073687965820),(856,133605831123122),(860,623997044361407791257462661287),(861,102816485294234),(864,819754099772031030),(918,86447051503473951885164656),(920,1310813),(944,1099011912292032595),(952,864759302471499804),(987,196819561537603),(988,196819561537571),(989,3383655),(990,2629919),(991,117657945169943),(992,2941231),(993,136354072559711),(994,19261292609),(995,157236270161942),(996,576512433712463894),(997,3449209),(998,544997684231544888),(999,74962293110626972246999134),(1000,4722911482199989764118),(1001,3383599),(1002,1364661063958462520),(1003,1693419988130340967),(1004,27717009502),(1005,576527280542302264),(1006,3383611),(1007,3481959),(1008,38689869460746878073749542),(1009,69519986937908557633470598),(1010,576527279736995896),(1011,544999334170386526),(1012,16309305557),(1013,76473745663680668939780273),(1014,3547423),(1015,1360143716006092842),(1016,4722875449008145686566),(1017,11585384041230308163607),(1018,28723642462),(1019,108202661326189092844003375),(1020,166033168457775),(1021,101167351095319),(1022,19193880635),(1023,166033436925999),(1024,8965991420966902775942),(1025,614082943879789439544110022750),(1026,4722911480554212622392),(1027,4612231016111888195640),(1028,837771247731761298),(1029,576496490391158810),(1030,76472970769799892694384663),(1031,995401079087382592),(1032,1121529913448792245),(1033,963850593868234838),(1034,4722911480553876996152),(1035,3481935),(1036,1085473625350676640),(1037,3449143),(1038,28413151371721600143802394),(1039,3416379),(1040,2580767),(1041,66499000698551131796357178),(1042,4612208486017445404701),(1043,1134987379708313724),(1044,864771402066083904),(1045,76169447916704787734986908),(1046,247613398103490327562007412770),(1047,4243165518152533065754),(1048,13651108587333000773682),(1049,1139536064882999490),(1050,1139531116141191322),(1051,16980336800),(1052,3481903),(1053,21542330406),(1054,125906967806108),(1055,138552827412575),(1056,14362984543),(1057,107214867234971),(1058,38689574254288856049901597),(1059,14765744323),(1060,3383607),(1061,103372160682657725272481862),(1062,76473745650164369345388712),(1063,2810167),(1064,1292563883072208918),(1065,16980418780),(1066,3449175),(1067,2810143),(1068,5839044633),(1069,3383639),(1070,172627285393437),(1071,423369154989801494),(1072,129207314784410),(1073,576517383460937775),(1074,29058523174),(1075,23018725414),(1076,9150548936445525671993),(1077,3416445),(1078,3514655),(1079,133606032556210),(1080,1747451636638908482),(1081,423386198426468374),(1082,7932924192900087103622),(1083,14430003350),(1084,8590581782),(1085,2176963526167573512214),(1086,1139547611231699122),(1087,70373106638886),(1088,3416411),(1089,2842967),(1090,8929282598548832698575),(1091,544965794837250073),(1092,136352327803005),(1093,1117010363989803073),(1094,9298028305192797995054),(1095,136352327802993),(1096,1139536064480297120),(1097,43435675926554),(1098,2941271),(1099,1544791853705510950),(1100,252231818856939542),(1101,1135039057694302232),(1102,120960977551507),(1103,117659421892654),(1104,15369683039),(1105,113261375381550),(1106,14631485535),(1107,990912328639307915),(1108,14362894431),(1109,13208413754460270542886),(1110,136353267253343),(1111,136353804124255),(1112,16309330130),(1113,1035923583082487942),(1114,1035930179346415643),(1115,8590704662),(1116,16711983288),(1117,3481969),(1118,37783396492999086157127754),(1119,1414189110826229786),(1120,576496490189807654),(1121,427877702486581286),(1122,3039547),(1123,4722848419710780194863),(1124,8486484158686758821927),(1125,1139544311555612853),(1126,73450877460088965743984778),(1127,4722848418613416312911),(1128,2028404384168011861222355525255174),(1129,2170465435547780508135207559380998),(1130,3416435),(1131,343045836833112703550355464288437351161950),(1132,32438411804694),(1133,9150639008432972570679),(1134,13651153631026661179442),(1135,93698170950993854387904562),(1136,2580783),(1137,1116998270905163831),(1138,138550948733084),(1139,9150639005139001606187),(1140,120960977158219),(1141,8412701704141342859458),(1142,69955552220664109067963232467118645286),(1143,23287521309),(1144,37783101309053561691562010),(1145,1711498159119638644),(1146,175929981149239),(1147,1292596318933803034),(1148,2176968032516785356826),(1149,12282405030),(1150,9335151511563212128460),(1151,136355885498548),(1152,990912328639144083),(1153,3481963),(1154,139104060407989),(1155,1414193508872806426),(1156,109411771653779054783848495),(1157,3416427),(1158,13355960682153647882282),(1159,1121521666373673154),(1160,1026941125658214554),(1161,1896150141888307256),(1162,120410617782426),(1163,9298248997517256466510),(1164,8633918497494601515146),(1165,13872496541113814605880),(1166,1711436585461702748),(1167,1026919682631098536),(1168,8412683686994054316182),(1169,8412710711340798935190),(1170,38690238458685343312314418),(1171,131956025802831),(1172,129207314825421),(1173,131954280882240),(1174,1094495120404332698),(1175,136904500150466),(1176,113813010833543),(1177,1094477526070509718),(1178,120410617421978),(1179,13577366654731688960103),(1180,1670905838619754552),(1181,136905573728361),(1182,1094477526070542490),(1183,106115221528736),(1184,58827831894042),(1185,1139547061408858332),(1186,120960977641674),(1187,708174243776483154712481947707),(1188,47832514355250),(1189,1103503417626951836),(1190,14631461015),(1191,131955221184558),(1192,869294794916208694),(1193,9298194958725479071868),(1194,98416760938634),(1195,157236001456153),(1196,1094498968359362743),(1197,2842911),(1198,1094498968963309715),(1199,1139528366422294614),(1200,563016481593081912),(1201,423369154989801497),(1202,157783878352922),(1203,391845605993062425),(1204,70730278001252019864174786),(1205,576529478088925240),(1206,119858445148206),(1207,66528238641208),(1208,7505387856700126030729720984199195),(1209,13356005721448725102666),(1210,2454431560583041301546289728946210),(1211,247615514129579597171806781446),(1212,125358017364121),(1213,8486484108109022879815),(1214,12765628834750780792861),(1215,1288081174434127894),(1216,869297544634892342),(1217,1099011914909311159),(1218,1544765462205054998),(1219,70375052623894),(1220,27918336094),(1221,38690238436166247341867100),(1222,4722929496602325114974),(1223,576512435457318934),(1224,626472622208528150651492434114),(1226,1139536063071002777),(1227,614088988508887499495306936367),(1228,29058523178),(1229,38690090763120168722120729),(1230,1049444827861950624),(1231,623996742240588306150480822446),(1232,8486331036855090659496),(1233,113261375529006),(1234,563016481593081948),(1235,13208413754460270772294),(1236,824256049930616982),(1237,19193880605),(1238,869295345343209638),(1239,1396163716999209010),(1240,1139547611231781084),(1241,11585037213481465954351),(1242,9150454349857295671416),(1243,9187577558973266985127),(1244,9298276039463033012434),(1245,1139544862318362829),(1246,626472622208523650351406678220),(1247,576512433309761562),(1248,16174989407),(1249,1745056),(1250,9335151509363786055874),(1251,1612380482799722594),(1252,828762945340817455),(1253,544759813611972031365770264710),(1254,1441214007528054809),(1255,8389378113),(1256,8590680123),(1258,12765709907790410670109),(1259,599233709292125307270466224332),(1260,8412701701392093954202),(1261,5111781311527614657895014249529438),(1262,70375052943416),(1263,8458366497383761163935109322858522),(1264,134156726722611),(1265,9335169527061703000269),(1266,1288079527045734425),(1267,73148646126798443791212718),(1268,828762948696940713),(1269,1040449725516660871),(1270,1139544311555596466),(1271,8929061901822569136274),(1272,1558314196654506013),(1273,8043618171438553088058),(1274,136905574121529),(1275,73146875104243433854066857),(1276,9335169527061367455956),(1277,5839142937),(1278,1504258906229694538),(1279,34760602292582301121044559),(1280,8929215044004330766538),(1282,873796744135131270),(1283,118211594076231),(1284,14020102025498824892461),(1285,7158165463545855164550),(1286,1040449725516931207),(1288,8929066404873044705419),(1289,1058466873409495179),(1290,76473192009122789901680778),(1291,19193847863),(1292,138555110105300),(1293,133053122240658),(1294,8929066404872709161106),(1295,10134487134),(1296,1090000317138518221),(1297,14765531293),(1298,1657454963591094376),(1299,29059186753),(1300,1090000867967975594),(1301,1825610005947136739023415943446534),(1302,4722888963654916227154),(1303,120410281820243),(1304,75264561522083467475148994),(1305,842273746773524627),(1306,16443654365),(1307,1288081174165667865),(1308,130306826453197),(1309,118211594469399),(1310,12322906978081263181894),(1311,73450729886136926427529384),(1312,8892393620596365664417),(1313,69521315270132641979064454),(1314,1094498968963571890),(1315,9187564044322335940742),(1316,1094498968963571893),(1317,73450582456316567458594962),(1318,13208413748962376736809),(1319,837768498281513018),(1321,968391031765778567),(1322,1288079527045980215),(1323,133055538421906),(1324,61481906586363887474495366038751117480),(1325,1540294300586926102),(1326,9298276039463032750258),(1327,481917599077490726),(1328,1089991520709894349),(1329,32438948847658),(1330,599232499111764944048062873734),(1331,2089335797133173826439968242941962),(1332,13651113095330943262802),(1333,111829918476942290041921591),(1334,4722929496602325123176),(1335,15369437304),(1336,1974499),(1337,599232499111764944048062873743),(1338,1139547611231699154),(1339,73148092724475682144600210),(1340,599229175598864247485581377675),(1341,120410080493661),(1342,7895891077217273782329),(1343,4132521078658400092226),(1344,14020102025498824941675),(1345,13651113095330943262770),(1346,9335174031210079281335),(1347,188022327492663),(1348,927843788289327131),(1349,1080966175620202523),(1350,1135039056150757441),(1351,827016490278240978391689519178),(1352,102262634922008),(1353,1089970077414260850),(1354,8486371567602402451558),(1355,564559297937638673671957897362),(1356,102265051635847),(1357,131953878229050),(1358,864790096045736000),(1359,113262583488576),(1360,824256600088977543),(1361,9298276039463032791218),(1362,8486466149785069477952),(1363,136355548954703),(1364,136355549659256),(1365,833262149740863630),(1366,1080944184179867727),(1367,1099011912761753775),(1368,136355080093864),(1369,131955221282874),(1370,102266326360122),(1371,8634062630277010899082),(1372,968374537145409671),(1373,9187505475537685807239),(1376,76473745663672971553325268),(1377,7600878270131204579382),(1378,8486321992267675230262),(1379,7195099482442733838508),(1380,131951596527640),(1381,131956026753114),(1382,15369617521),(1383,1135026966354985116),(1384,1121502421899878560),(1385,1657391190910009447),(1386,945869184734249055),(1387,914332989407846546),(1388,9150670557825929183400),(1389,1139516271391678616),(1390,72544183289043224811126926),(1391,13355929156955920621615),(1392,1121502422369714342),(1393,9335174031208804188328),(1394,856689267271199337875698573341),(1395,869295345141883040),(1396,4908912641489139218137072927146134),(1397,6752183951195412414550),(1399,1873554626503786534),(1400,8929061902373466046630),(1401,8892199938323725557814),(1402,14698152093),(1403,21475860545),(1404,19193782298),(1405,8634067138824709456076),(1406,13208386729564038815782),(1407,4243233078744281964623),(1408,12282405014),(1410,599232499111769452597506064552),(1411,9298194954321929101383),(1412,101167351849095),(1413,75264635363083714307678375),(1414,75264635363083714307678358),(1415,126457662546022),(1416,136353267253361),(1417,9298276032309361516649),(1418,1099011915244781735),(1419,1116998823010697336),(1420,136904768422069),(1421,76171514204269011489185942),(1423,9150639029324163661929),(1424,1116991675178483832),(1425,104576031423285595711594522),(1428,13355924648408021327914),(1429,828762948696924329),(1430,76171477315281164759933111),(1431,623996742166819333808791634089),(1432,623996742166819330510323900585),(1433,1026942225505337501),(1434,73450729886136926427553966),(1435,1135043461781430389),(1436,76171477310752275358351477),(1437,133054732320881),(1438,133057014775922),(1440,124806650757288),(1441,8412557571359201657000),(1442,1026919682631073959),(1443,8412526040113757872262),(1444,9298249016208954138736),(1445,9150566931049000927325),(1446,9187505489832813617346),(1447,9150404784419448447030),(1448,9150675031733708955702),(1449,15705333935),(1450,1540294300586926105),(1451,6715403041492127555638),(1452,1094498966211616915),(1453,1099011914909573335),(1454,1094477526137757831),(1455,68915671629080378624761991),(1456,136899332292742),(1457,842270998262898835),(1458,1878064824006230066),(1459,968375087236792467),(1460,69823878640316744065187990),(1461,601692661014597149105536589850),(1462,76171514204273958687506601),(1463,968375087236694151),(1464,968375087236718727),(1466,9298280542513239957673),(1467,106115221553305),(1468,106114684625049),(1469,963876435344498711),(1470,129206979223647),(1471,1121521114201645228),(1472,117657945497624),(1473,121506236194840),(1474,119856968753176),(1475,113259898986520),(1476,1053941280395296874),(1477,68916815309192502525001883),(1478,76171292622637906039029932),(1479,927840490828922958),(1480,8486430115490425069607),(1481,8356669707137941756003578053672985),(1482,233653402034223),(1483,119857236893723),(1484,1288149350665142331),(1485,8633913996085943459883),(1486,15385638485552437542959),(1487,70730203930485166960951343),(1488,1139545412074274992),(1489,1139547611231748280),(1490,599233709661055685143284015162),(1491,8486484121854260568154),(1492,837755298705260571),(1493,963872585039691799),(1494,117659959230487),(1495,8855491117552640065583),(1496,8486529193589024817254),(1497,1035926881885814886),(1498,463922442357039126),(1499,50030933491741),(1500,8486331036854822174771),(1501,576519582484226095),(1502,9150620988537844391975),(1503,58829979476015),(1504,8929278036666497851439),(1505,8966144560948835467414),(1506,8590581786),(1507,233104854622302),(1508,10551960980966120595481),(1509,68915671629080378624622727),(1510,1292601818639646749),(1511,11142887389289425362991),(1512,136355549028417),(1513,138555110088899),(1514,1099011913835569335),(1515,1914089222441812010),(1516,1121521666239250592),(1517,117659489149014),(1518,963872585308356635),(1519,28790448157),(1520,23019053111),(1521,16979828889),(1523,29058785306),(1524,487304456093550977346198510397108112375842),(1525,7584071745),(1526,117659489140822),(1527,8412544060560386654376),(1528,127007955009614),(1529,14698422429),(1530,131955221332032),(1531,1711455827720544363),(1532,1080983767806246939),(1533,202868284858462),(1534,792729753094307879),(1535,481935743771074589),(1536,99516540985494),(1537,10588913034053053702173),(1538,9150422815861126398046),(1539,9335174030111306186946),(1540,68916815340722098231640220),(1541,136903560445975),(1542,15772336223),(1543,1121521664561250461),(1544,247607957310063223079140941863),(1545,828762948428103774),(1546,806214708352213018),(1548,8929264565456276480169),(1549,206716776947813),(1550,15975704609036243050543),(1551,981902378725490711),(1552,75264118642582117221253288),(1553,119857237680263),(1554,8080601748622762098766),(1555,1103507265045233832),(1556,5302149146),(1557,6789226048231976689693),(1558,51680200966170),(1559,126456924520550),(1560,9298240005716868702286),(1561,9150512902143969075257),(1562,8486204883282321530908),(1563,1080962878159519856),(1564,6936831699963000833038843805515782),(1565,1558304301049856011),(1566,108203104088588605979025455),(1567,1288149352678916190),(1568,783696711088062523),(1569,601707776203323071159241900200),(1570,139103456207016),(1572,423370803720306717),(1573,133605830860978),(1574,1414189110826229789),(1575,481936841134956570),(1576,11142887376095554420783),(1577,8855491099955487432747),(1578,563008783400951837),(1579,157235464855581),(1580,138554572914812),(1581,15975709130776402944047),(1582,74960522092586008640290936),(1583,981883686357368922),(1584,576512433309589526),(1585,601707171519056836361146785948),(1586,1288161449454551152),(1587,869295345343144086),(1588,86445796998759657125896270),(1589,10551960996359551819801),(1590,76171514204247570341306537),(1591,927827291252834331),(1592,1288168042363060315),(1593,623996742129682639735615111224),(1594,1089973376754573478),(1595,6789212565475876470904),(1596,981890832914423898),(1597,626472924476817994559859818664),(1599,56630687948825),(1600,9298140866045819936793),(1602,8965959893569615552647),(1603,69521167673662056447795350),(1604,76171477315277318348284082),(1606,76171292807289889076207766),(1607,1022435325195247754),(1608,76171477310785256680046648),(1610,9298212957725321977899),(1611,9187568552321285021865),(1612,1085497268139204781),(1613,569521333595312034896233693334),(1614,9335174031210079535255),(1615,76473745663680668939780263),(1616,8855491099958440755247),(1618,846820508149126330985944309782),(1619,3772973896683362361710555829780527),(1620,981886983817609243),(1624,7505115550093248009750285254524978),(1625,7707939644316302170567715534610534),(1626,981886983818182750),(1628,2170465435547780508135207559438354),(1629,66196326490279354777616518),(1630,579412160077772626948327718959),(1631,114856808282398597606768730),(1632,7342811698354348181614135569932316),(1633,623996742166805818611863011478),(1635,43433863725078),(1636,175929444278328),(1637,76171514204269011489185972),(1638,5132048865549153843747054960255126),(1640,134156727894211),(1641,8486430117690052501562),(1642,4908937405125148588855171160064160),(1645,9297861642867312123931),(1646,8043618171438351753274),(1647,981870489264439355),(1650,1089977225246474354),(1653,1026941124584145049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577184,get4 s2577184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x300433d807918c1 0x235c5488b2104b6 0x6840cf83eb013e 0x1f428a837113b6) (w 0xfae2c68c90813f 0x185c23d8bf70f4d 0xfac3da87ad0fb2 0x9fc102807d06e2)) (q (w 0xdc423f89db013e 0x27e03e868100fa 0x17ac28ac24b14b9 0x66a46bc1c906e2) (w 0x1a1c2d5419b8386 0x66c52786950ad2 0x193c63586728337 0x1c0a343c7650dfe))) (q (q (w 0x19ea4a3c769128e 0x1db432b870718d6 0x85e10b863c9327 0x18ca4e9c7d91725) (w 0x17b410b89d30d1e 0x1fd443687d90c0e 0x175c20987b90f6e 0x31ac38442178c4e)) (q (w 0x1ede3b7867d0cb2 0x251c3db82171325 0x1fd443680fb0d0e 0x3f404f807d11ae) (w 0x85e03e837108fe 0x1e0c3dbc25f01b1 0x6840cf819a8f73 0x235c1b8821704fe)))) (q (q (q (w 0x11520cdc09f00fa 0xff406c84f30306 0x1a6c39987830ce6 0x205420c84b9096e) (w 0x86410e84db09ae 0x181c60d819b040a 0x13ca22ac7d90c2e 0x11543d3844d0e62)) (q (w 0x1f6430b821708f6 0x205222ac07d06e2 0x1e840cd8993840a 0x2e2222ac4550f6a) (w 0x6840cf825b0abe 0x8143dc455f84fe 0x81440a821d0432 0x17b403e83710abe))) (q (q (w 0x67c4da47b98fb2 0x1eda4dac27f0342 0x1ede1028219043a 0x151a4e9c793136a) (w 0x1f94102827f04b6 0x11544e987b91626 0x85c03e837108f6 0x25d4228838288ab)) (q (w 0x136c25c84b70306 0x86410e84d701b2 0x181c33b819b040a 0x1cec35187d90c2e) (w 0x1e8c3cd87af0f16 0x1eb403e837108f6 0x96c61b40d988aa 0x66e13f81a1033e))))) (q (q (q (q (w 0x11543c580d90f6e 0x36610b807d06e2 0xe0e10f854b04fd 0x99c5e388bb0abd) (w 0xe0c2a38c371642 0x87c13f81a1033e 0x11ec10b847f01b2 0x27c03e88d706e2)) (q (w 0x11d459789a0813f 0x11bc2e681c9165a 0x27e3e7809e81b3 0x304a10bc9c703f9) (w 0x8141f5438384fa 0xf5c2a8877c87d7 0x19ec3fa886d1356 0x27241f587930e8a))) (q (q (w 0x29b21c1c09f0706 0x1b1c209844d095a 0x1b3436786c50d96 0x93c1c144558d92) (w 0x166416a438388aa 0xc3c0b581330a3e 0x65407889ab12e6 0x242c41c886d0326)) (q (w 0x262431487f5061a 0x1e9c07d83db0cf6 0x1d0c3da87ad0f3e 0x27241f587b10d52) (w 0x2e2459c898c861f 0x93410e8c370d5e 0xe0c187857104fe 0x104c3c1430f86e2)))) (q (q (q (w 0x2c8459c8c9b09aa 0x3cc03c824d186e 0x1f643fa860710da 0x27241028219043a) (w 0xc3e1878479129e 0xe0e0e485cd0a29 0xea420989df15dd 0x1b2436686cf0d8a)) (q (w 0x33c2ab865f0d7e 0x5e406383d90156 0x424093807914ba 0x16bc5b381ff028a) (w 0xe0c1268b8d16ba 0x27c18781c917a6 0x247453d83fa828b 0xf6c2fc430f889a))) (q (q (w 0x24dc61b43fb895a 0x152e0d08a951712 0x2e2461b8b391501 0x185c12584c1026e) (w 0x13022afc24d0fb2 0x2c4c1ed8401024e 0x1ecc3d787a90f42 0x5142af86270bae)) (q (w 0x152e0cf854a8983 0x2ce426a84131765 0x86410e824d186e 0x1f6430384c1040a) (w 0x16403f85168abf 0x5bc2a680f101e6 0x60c4b9843b0066 0x1e9c59083db089a)))))) (q (q (q (q (q (w 0x1ed43d6879f0cae 0x157c3d886a90e86 0x242c2608219043a 0x8d428189890fda) (w 0x14520b7c145031e 0x11ec2e6816f0392 0x54422b4145828a 0x27c1b4814482df)) (q (w 0x2bc40a88b04828b 0x30dc5fd854a8983 0x67c0d0818f0a8e 0x12be25782ae8a2b) (w 0x1ea228bca1f03fd 0x281c201454787b6 0x75409381fb00de 0x145c0eac1dd15e2))) (q (q (w 0x7ee31385d70826 0x7f419d812717d1 0xf6c0d581b1145a 0x2694277845108a6) (w 0x2d243d18cb10e06 0x7ec3d586a30e76 0x185c46a85d71966 0x7ee3ec89890c4e)) (q (w 0x189c2eb81d5042d 0x1ea43d08b1307b6 0x20b20eac7b30f5e 0x31d40938401082a) (w 0x12d425982ed02ca 0x240c27784f30876 0x11341ed86170fbe 0x1c1c3d387d9178e)))) (q (q (q (w 0x1d0c3c887ad0f3e 0x7540fd87b10d52 0xfac0eac09f028a 0xcf425a882c83f7) (w 0x105427984ef05da 0x11343c887430d52 0x1f6430b818307b6 0x1d6a10bcbc71206)) (q (w 0x85c1ff82ff0902 0xf6c3ef89030872 0x173c5908bc7089a 0x1ed43d6879f0f4e) (w 0x86410e81fb0f62 0x1dfa0eac14503aa 0x70c52481ff0ae6 0x7ee38485cd0a2a))) (q (q (w 0x9fc61580fb0cf9 0x140c3f6870903f6 0x7fc2b9877683f7 0x173428a81c31492) (w 0x3ec33a42178e02 0x1c0410b827f1856 0x27241b881fb126e 0x140c3ec87ed0bda)) (q (w 0x7ee0ea8145013e 0x29240ff85730ee9 0x316c1b88a950386 0x3ec33942178fda) (w 0x12ac5ad87750752 0x85c13f891d09de 0x113428187d90c2e 0x7ec3d086ff0f32))))) (q (q (q (q (w 0x7540a285cd013e 0x85e2558b5a83f7 0x13cc1d484ef0eea 0xcf662d837085db) (w 0x1de220ac7f312fd 0x70c52481ff0ae6 0xcf438185cd0a2a 0x1c0c28187ed0f46)) (q (w 0x19dc545841488a3 0x1c0c281852b0fda 0x7ec228827f01f6 0x7ee0ea8145013e) (w 0x7ea20ac1ab1489 0x97c5d844519326 0x1f6430b82ed0ce6 0x1e843c18799089a))) (q (q (w 0x7542e6809f08a2 0xbb60fd821d0432 0x2d6c19684810691 0x6ac522877888a3) (w 0x12fa073c8c701ce 0x1de41d480b5086a 0x1ebc07386c908a2 0x185c281852b0f46)) (q (w 0x39e4c488810fb2 0x30dc073825f0ced 0x86410e82ed0e06 0x5142e6809f03f6) (w 0x85c5a540e783aa 0xcf20fdc4f309de 0x1c1c28180fb136a 0x87412f8b20842f)))) (q (q (q (w 0x185c0fd82170432 0x1e9c226809f0fb2 0x75407387b50f5a 0x1302073c1450b9a) (w 0x2a2c57c41a98352 0x24fc2ec826683ab 0x39c23d8c1283f7 0x12e41fe8534842f)) (q (w 0x1f943ed8419096e 0x2ecc0c187d90c2e 0x1a6c39987810ce6 0x278422d42ed902a) (w 0xcf63ee85bb0476 0xcb41fec9290ba5 0x86410282ec886b 0x75210bc217043a))) (q (q (w 0x85c3ab85030fda 0x31640a280e708f2 0x27da10bc0e708f2 0x1f9c5d942ed8236) (w 0x96c26081a11672 0x85c07d827f04be 0x8142c64451828a 0x96c260445188a2)) (q (w 0x3ec13f819b08b7 0x85c22883eb028a 0xfae35385d28337 0x8145e988150f06) (w 0x2f0a228c0fb013e 0x319457c80790156 0x1d5c28187ed10f2 0x85c60984510f16))))))) (q (q (q (q (q (q (w 0x66c23d809f08f2 0x9fa0a2c14501ce 0x2aa20cdc9b508b6 0x39e0a280e708f2) (w 0x39c23e89c91345 0x6ac633414584f2 0x2fe449a83130936 0x235403c8af90156)) (q (w 0x140c4c488b70fda 0x5143d58b490eae 0x39c23f80e708fa 0x3c41868a88828b) (w 0x2f1210bc5030fda 0x11f410b44518162 0x116e10e8c18842f 0x92c52e824d1681))) (q (q (w 0x12ce23b81c9165e 0x277a25fc32d0729 0x22fc0d587770752 0x14ec40f80b1173e) (w 0x113466044c19732 0x14ec48584c10cea 0x2a2c62744c19732 0x312228ac7030f46)) (q (w 0x145e384867d192a 0x7e4251840b06bd 0xd261968c890692 0x107423b847d0982) (w 0x51425983711826 0x11dc28a809f01ce 0x39c0a284b306e2 0x12cc23b83710a2e)))) (q (q (q (w 0x39c23f80e7028a 0x2da41ad840e828b 0x115c08e813b02b2 0x11dc1f3827f0312) (w 0x33540a2809f01ce 0x31ca20ec14501ce 0x87410c8205049a 0x85c6484515883a)) (q (w 0x145420e820501ce 0x3284260838e842f 0x11dc1a4441d98b2 0x7ec23e841d0693) (w 0x85c23b84b306e2 0x11fc0a280e7013e 0x2ab4348414581ce 0x85e127814483f7))) (q (q (w 0x58411b841907b9 0x64c07884d502ce 0x81403f807b0ffe 0x156c3f6860711aa) (w 0x1f644c489c9116e 0x51211bc4ad0a06 0x8dc32843dd81f6 0x1a7c39b87850f4a)) (q (w 0x8de1b8838f1776 0x8dc3d48bbb0e11 0xdc41fc847d1922 0xf7466a821f040a) (w 0x39c23b80e7042e 0x4745e983ea843f 0x2efc5c4423788ae 0xe3c12f8c7907d7))))) (q (q (q (q (w 0x87423e83490432 0x39c23b809f046e 0x11f41a48baf06e2 0x39c23b8371046e) (w 0x85c1ee821f013e 0x516073847f028a 0x514073847d1551 0x51613c8c1281cf)) (q (w 0x296210bc07910f1 0x31ca10fc9a10496 0x87c11bc2050432 0x2064126898911aa) (w 0x87e073846f028a 0x19e43828c4d0f49 0x304c10289610693 0xe3e1b885030a56))) (q (q (w 0x1a3c33e43dd81f6 0x3ec1ee84198e12 0x39c23787f510da 0x11bc1c743dd843e) (w 0x21b420c821f01ce 0x2c121c7c21f0fea 0x97c10f823704b6 0x39c1ee8819071e)) (q (w 0x28b425a81b8843f 0x1e9c18983db093a 0x14742378561126a 0x2ac05880af0efa) (w 0x3c44d5807b00fe 0x262443688d5116e 0x3f433d86570fea 0x1aa407381e901f6)))) (q (q (q (w 0x2c5a03fc7b50e86 0x11bc4cb41b99032 0x97c62e819a846f 0x1fc40c81b9046e) (w 0x87c3cf86cd0f62 0x1fe073847101ce 0x66e37c89ab0cc5 0xcb463186311371)) (q (w 0x11bc2e68cb50373 0x1fc07380d9013e 0x32f210fc0fb013f 0x206404f825f04b6) (w 0x11bc06c8371043e 0x39c23880e700fe 0xbb203fc0e708ea 0x94403f409f843a))) (q (q (w 0x39e13e81a881b3 0xf5c1da83c5187d 0x1fc07387f510da 0x1a3c2d540e781b2) (w 0x8743fa886d149e 0x97413f826304c2 0x36403f80e7028a 0x6a61ac839481cf)) (q (w 0x268210fc3b518c5 0xcb410f423793d2 0x119c02382fa843f 0x24844198875060a) (w 0x21dc1b2860906be 0x7e40e584a10136 0x2c3c3cd404787ee 0xed4222821e860b)))))) (q (q (q (q (q (w 0xe3e5598cdf065a 0x6ac10f80c113e5 0x1f413f8263046e 0x173403f80d906e2) (w 0x12a414688908183 0x2e221eec3f7008e 0x129413081ab194e 0x120c060821d07ba)) (q (w 0x3641b8807d0b9a 0x1fc0a2825d01ce 0xdc41c7807c8183 0xf761e283d6871f) (w 0x5140608479071e 0x30603f80d901ce 0x16ac5278c6b0ad1 0x984176825d12be))) (q (q (w 0x1fd443680fd01f6 0x9e406c80c100fe 0x216225808481cf 0x251a04ec09d14b5) (w 0x12ac42541458a86 0x1a1c63487e7054e 0x1fd443685b71006 0x1d2c5ee8bc485db)) (q (w 0x3ec2e6814505da 0x39c23d848101fa 0x317a073c0d90182 0x16ac1cf83b515ca) (w 0x1fd42e1826307ae 0x282a0a2ca4f1526 0x340088815040a 0x4940a28323000e)))) (q (q (q (w 0x9745738b410d2a 0x30dc5908bb304c2 0x39c12e826115ce 0x39e06080d900fe) (w 0x2e24549812715f9 0x98412e814595e2 0x189c40a85d7040a 0x1fc23d809f0826)) (q (w 0xbb445a854085db 0x301406c80c101f6 0x26fa176c0fb01b2 0x1294191c1ab172e) (w 0x2c4455a87e70956 0xbb410f8481161e 0x39c23d85cd01b2 0xbb607d807f0182))) (q (q (w 0x104c0a282050fc9 0xc8a0a2c6270bae 0x12ac2528b5b04c6 0x293c59081450fce) (w 0x9741308ae71766 0x11ec2e680d905da 0x39e03f80c101ce 0x27c12e8261186d)) (q (w 0xbb607d81d4828b 0xbb41308ae7186d 0x51446584810eae 0x173407387f510da) (w 0x36403f80c108f6 0x1f450f8ccc8183 0x3ec65a40e786e2 0xc8e3ff8798828b))))) (q (q (q (q (w 0x3ec073821f0289 0x1fc03e846f0b9a 0x1f606c83710182 0x206412e82611979) (w 0x1fc1b8846f00fa 0x30423a80c101b2 0x1d54228867480fb 0x11f455980c19882)) (q (w 0x36407d807d08ee 0x104647835e81b3 0x87c1cc83950816 0x302073c32d076a) (w 0x94423e8ab307ba 0x1fc03e847701b2 0x1f4238807d08fe 0x3660e38b668183))) (q (q (w 0x194a0a2c1cb16cd 0x8543e6438f8106 0x2abc0f38a5c8833 0x10765e981c90bd6) (w 0x11160e487e31265 0x1c6439189370e35 0x80c03789ee88a3 0x13063f18a328967)) (q (w 0x2e2c09b8aab0b5d 0x94c12b80cf0076 0x14560e481750492 0x145e0bb81c70491) (w 0x1c6c3898b230e1d 0x14d615387588a3b 0x150643c8c6f130d 0x20c2260c1c70981)))) (q (q (q (w 0x14d43ce45438632 0xafa29aca5b06a6 0xc8c37f454b94ae 0x72c35284a88647) (w 0x157e237871a8a9b 0x1ecc64a890d0f51 0x1a9453245618f42 0x1636552870e8ae7)) (q (w 0x2ca22ccc06b16b1 0x173e38785bb87b6 0x171218bc31d062d 0x21022ecc3cb17ce) (w 0x197e1b385f988fa 0x12a410183931261 0x1a3e32f84790b9a 0x3a234dc5011015))) (q (q (w 0x2a645f9869f87a2 0x1b1e17486368d8b 0xe4c00e80250611 0x17340e489590d1e) (w 0x197c362884108f2 0x2445088411462 0x197e1b388a506ce 0xe6a347c3d10ecd)) (q (w 0x23c43b446c5969a 0x20fc1e88bdd0dee 0x1b361cf83b5076e 0x210445080090d8a) (w 0x197c23c84730d1e 0x1b3e4208481113e 0x120423c88cd1461 0xc36788a11082)))))))) (q (q (q (q (q (q (q (w 0x22941b3865f0012 0xf341e9874c8cbf 0x197e1b3865e8d9f 0x19b405889410d1d) (w 0x227c5f983d10dee 0x1204420869f08f2 0x3ec1ee469f9082 0x197c12883828f03)) (q (w 0x1ede34f884108fa 0x1d943b5861f0ed1 0x1edc12883d1107e 0x1a3c32f88af08fa) (w 0x1ede420869f08e6 0xf5c15980a706f9 0x233435883910726 0xc5ae81c912b2))) (q (q (w 0x29e34f88410cbe 0x29844bc8a7d0f99 0x210432f88af018a 0x1d943b480091142) (w 0x11cc05382b387a2 0x29e2e687b71082 0x29a1c8cb2d16b9 0x29e420847d0902)) (q (w 0x24cc3db84730565 0x29c34f801f003a 0x11e4420847d1082 0x39454c40a79082) (w 0x132c55b88370567 0x2d6c304895906c2 0x197c001832d1492 0xc2234fc0a7012a)))) (q (q (q (w 0x174a3dbc2d714e6 0xacc1cd47b98012 0xa744fc82f707ae 0x197c1da88530f72) (w 0xace2e6869f014e 0x1f5c226865d0c19 0x1e2c3cb8b370826 0x174c3c987830f0e)) (q (w 0x2400287b70cbb 0xadc2e6869f0cbe 0x1ede24080a7012a 0x1d723e7c3d30ea1) (w 0x1d543ab8917075a 0xf4c3a947dd87a6 0x197c3ee88ac8fc7 0xacc3db87dd8fc6))) (q (q (w 0x3fa159c5cd0d3e 0xe6c065c0cb04a2 0x27e417b836907ae 0xed442987b9053a) (w 0x173434f80a70cbe 0x10cc24e42b38566 0x201c40281930f66 0x18442ad84130a02)) (q (w 0x1ede48d86070c46 0x1edc3d288dd0f51 0x1ede48d86070c46 0x14045a489391961) (w 0x115628084548fe7 0x1edc3ce89250f41 0x28aa3dbc5010fe6 0x3ac4b9816b00f6))))) (q (q (q (q (w 0x156c3f689030326 0xf6c24e86030bfe 0x1eb43d387b10cae 0x1aa43a1879f0f6a) (w 0x8140d584550f6e 0x24c40558b090406 0xecc16b839b0612 0x5c004865d05d2)) (q (w 0x173434f837f0cbe 0xc4c1b482fd0566 0x29c04a82b70c12 0xf4c3ab407b8902) (w 0xacc03d87dc856f 0xc2203dc5cd0d3e 0x23741a442b38726 0x207c48588d50ac2))) (q (q (w 0x6540ff85530356 0xb1c17b849104fa 0x22b407d8a990736 0x1ee41d989e307ae) (w 0x49c03d84730f9e 0xc4c32f81391562 0x173434f89ef0562 0xac60538005012a)) (q (w 0xac406282151185 0x11cc1b48b87115a 0x1a7c4f7812700f6 0x197c04a80050b9a) (w 0x1ec23988a3014e 0x2b642328c9a8563 0xd2614b827d043a 0x92c1a4824d1795)))) (q (q (q (w 0xfec3ae4349812a 0x112c1e987550eb2 0x8cc0ad81570922 0x80c10081ab037e) (w 0x22b41d989e30a02 0x11940c484908727 0x78411943fb96be 0xe4c09c8ab107f6)) (q (w 0x1a7c32f82b10692 0xf5c1b487e30b9a 0x29c04a87b90766 0x11d403d84730f9e) (w 0x10bc100407b80f6 0xcb41f3840f08e2 0x1ec0a08a0d0572 0x1ee203dc0a7012a))) (q (q (w 0x50619689291162 0x1f3c0bd82df0891 0x1a9a0bdc12107ea 0x1f540ca42b181f6) (w 0x2e1c15880c5042a 0x228c09383690826 0x27bc3f182b7115a 0x1ee44308a9908f2)) (q (w 0x14001850102f6 0x1ec0a083e50cbe 0x1f3a0bdc0a7012a 0x28a21a4c7b908f2) (w 0x2d7c123839388be 0xf9614f809503fe 0x20120b9c1730725 0x91c1028a290896)))))) (q (q (q (q (q (w 0xe4e28082030402 0x4e41f281e11935 0x22b420981730726 0xb6c23c87e3056e) (w 0x5ec1a4829f10c2 0x25403d81410cbe 0x11bc03d847b014e 0x1ee03d847700f6)) (q (w 0x2e5c18340a7914a 0x1de43bb86f90efe 0xf343ba4141879a 0xac4130814082e7) (w 0x8040e1821d1936 0x53403d81730406 0x29c04a87b9052e 0x232c1308c9a82f7))) (q (q (w 0xd261e6877e860f 0x4e415883070281 0x1ec0b985cd02f6 0x2543dc8297029a) (w 0x1064324417b814e 0x5ec06283cd0ef2 0x1ec0b9865f0f86 0x5ee24080a706d2)) (q (w 0xf5c61180fb0465 0x27b450a88330272 0x7241c889331572 0x197c001817b16ba) (w 0xce41b483650b9a 0x294c00480050c12 0x29c04a807b0d9e 0x5ee1e68772814f)))) (q (q (q (w 0x1dfa053c07b014e 0xac63bc8777100e 0x2712010c0050041 0x1b3a183c29708ba) (w 0x29c03d833988f2 0xe4e23986ce814f 0x1b3a053c0a700f6 0x29c03d83e588fa)) (q (w 0x148c05283d680f7 0x26445088a906ee 0x1734240854d00f6 0x209c2768014814f) (w 0xc221fdc5010b4e 0xb841cd803b0582 0x159c08686cd0583 0x1ec44f84450a9a))) (q (q (w 0x173434784811152 0x210423c8841014e 0xdae1b582a2814f 0xec41db89b91086) (w 0x24b41ca83b50766 0x22c403d81f91976 0xcb44ac84a912ba 0x4341d988a6885f)) (q (w 0x1ec21788771242 0xcb4254895d1162 0x117e1e98690885f 0xcb445889150ba5) (w 0xec41b581b889db 0x3241ca821f0766 0x117c00784ed0082 0x1ec4ae8959085e))))) (q (q (q (q (w 0x1d720dcc32d1162 0xff42e6421f87a6 0xcb445881b9051e 0xf3434c40a7814e) (w 0x29c4a684a886d7 0xf343bc442f8b9a 0xdc04282fa89db 0xb6425183090956)) (q (w 0x214c1ad85d3129a 0x2e5c4a04085801e 0x1ddc35f86f90ac3 0x120423c865f879a) (w 0x1f0c04283c50d9e 0x173421781c9193a 0xdac367817308f2 0x2294276807b0126))) (q (q (w 0x25344dc4085814e 0x1a6a217c36706c2 0x1a661e686f9172e 0x197a34dc3390b99) (w 0x1a64062469f81f6 0x2294042842e8d33 0x216053869b014e 0x98c217c4190189)) (q (w 0x502353c4ed0cbe 0x25b434f83d70786 0x1114353842f0283 0xda43e18b850902) (w 0x21dc19382a306ce 0x5cc276817b06ca 0x1ec05388a5010a 0x1f3410e80c4864f)))) (q (q (q (w 0x132c1008205008e 0x22ac09383610386 0x12ac3eb86070f76 0xd9c3e1835f054a) (w 0x11e419384a90946 0x2294042817309da 0x11e053869b014e 0x1b3a042c3cd0561)) (q (w 0x1daa023c0a7008e 0x1d943b480a7917a 0xb1c1da883f07a2 0x194034839d0732) (w 0x25e44978099115e 0x210453088a11152 0xf4440942b1914a 0x10be1e88764864f))) (q (q (w 0x1da2265c44d0be5 0x854265469b87a2 0xac434744cb818a 0xe62354c07b008e) (w 0x1a94260806b0d9a 0x229403d889f0ace 0x1aa442084810d1e 0x210423c807b064e)) (q (w 0x2c0678a78864f 0x12041588a648d53 0xb84354800b00f6 0x11c45283271082) (w 0xc9e2408a648563 0x1a3a366ca770739 0xac642084790562 0x11ac13180d11069))))))) (q (q (q (q (q (q (w 0x45c12888ff09fe 0x117c1da8847022a 0x8cc50547b780f6 0x1ec08981170122) (w 0xd2c02387b715d6 0x1ec1da88470562 0x2482089c2b106ce 0xcbc44e82bf05ae)) (q (w 0xed442981130126 0x197a089c2b100f6 0x1ec24084c104c6 0x45e15886cf0126) (w 0x2e1422582150be5 0x20cc0b983691286 0x1f0c0bd801306ca 0x4c19489208467))) (q (q (w 0x8cc062432986ca 0xac42768047022e 0x1ec089836b06ce 0x1f2c26941138562) (w 0x45e20985010c3a 0x2bac0d482c71179 0x12b408b83fb073e 0x542d388270696)) (q (w 0xd9c2e4423380f6 0x1ec2cb857b0466 0x8ce08982b1008e 0x1e1c3cb88bd0f25) (w 0xca43c1878b0f1e 0x19721fdc2c705ae 0xd9c1fd889d0766 0x4c049832f057e)))) (q (q (q (w 0xac4023807b0466 0x1a7c26542338226 0x12040b9807b0982 0x24c1eb8369170a) (w 0x13b415883490d9e 0x132e1e6877687f7 0x13040d581410d31 0xf0c0b984810ace)) (q (w 0x5ec19484cb07f6 0xac4049807b0d9e 0x8cc03d836b0226 0x44c1b387c28227) (w 0x117a089c2b10466 0x11e415f414188f2 0x1ec0a08093065e 0x44c19c81130562))) (q (q (w 0xe6c06783268227 0x1ec17081418352 0x250a0d4c3b50016 0x214c1ac85d31472) (w 0xc944de4233876a 0x8ca193c3b512d2 0xac4089800f06ce 0x97407f4329808e)) (q (w 0x15cc2598137001a 0x3241da83d700f6 0x119c1cd8369019e 0x3c19389f905ba) (w 0xafc19283b510a6 0x44c0d4807b0652 0xac41b382b1008e 0x11c03d81408193))))) (q (q (q (q (w 0x44c170800b0562 0x44c00785d28283 0x45c34e41a98562 0x1e5c59b8793022f) (w 0x1e0c3c5878f0f0e 0xe7c02381a9064f 0x5041d980c906ce 0xb741ca41418562)) (q (w 0x3c1ac85d30353 0xf0e1e987588653 0xac21fdc3d30ea9 0x5043e781130652) (w 0x22b425680f48b2f 0xafc18980f586ce 0xadc158807b0b2e 0x11c1e180c9043e))) (q (q (w 0x3260a087e307f6 0x154208bc4ad022d 0x3243e78113001e 0x15ca064c1410562) (w 0x284c1ca847b0652 0x11c3e782e300f6 0xac408980c908f2 0x32423c87cf0aa2)) (q (w 0x326089800f0562 0x1f0c07f82510d4d 0x106406280fb170a 0x5cc1b48b8507ae) (w 0xac4367848109da 0x3c41980c90f86 0x3241b2817b0226 0x11a417d41418562)))) (q (q (q (w 0xc3a01bc037049a 0x22ac2ea824310d6 0x2141028201024e 0xc24152835b0ace) (w 0x31407d869f006e 0xb6424083d70832 0x14041b485d3170a 0x3c158804700f6)) (q (w 0x13b436781730226 0xd243e184cb02f6 0x1dea01bc0c90282 0xe7c08b4085879a) (w 0x1f0c0a080370692 0x11c04284ed02e6 0xac41b380c90996 0xde06486cf08f2))) (q (q (w 0x11e007801306d5 0x3261da818d1285 0x250c064888508d5 0x2802064ca61076a) (w 0xda089c29d05ee 0xac6420814188e6 0xe6a16cc0931485 0x2994171c2dd019e)) (q (w 0x3c3e783290ba6 0x11d403d82d908be 0x1b3c01b8a710372 0x1f3c2a882b10282) (w 0x1b3c16c845f001e 0xde03d81410562 0x6e6420814188fa 0x2d32158c83b1991)))))) (q (q (q (q (q (w 0x39c661430f8516 0x24c066806b028a 0xe641ca804108be 0x6e401b807b065a) (w 0x250437a40e78282 0x5161fd83d31512 0x117c194c32f1201 0x3ec0a2435b85c6)) (q (w 0xdc23f88a308ee 0x211c2e9835b07ae 0x1ec0dc81410f9e 0x2c0409d800c86d7) (w 0xd6419684b308be 0xbdc51c8467113a 0x174c1ad803709fe 0x6e40a087cf108e))) (q (q (w 0x208c073441980f6 0x12b41e187ff065a 0x135c2558419043e 0x15f42bf87d30f96) (w 0xdac062821504ea 0x1ec2808369170e 0x228c456837f0372 0xdc23b83fb08fe)) (q (w 0x4c22f40378282 0xf4c37a40e7801e 0x6a60d48afa86d7 0x6e403d80e70aa1) (w 0xd9c01b81410f9e 0xde0a086cf0372 0x1ee335885d0de9 0x50601b83d30db1)))) (q (q (q (w 0x103a073c00901cd 0x65415c8411024e 0x3ec0a2835b0916 0x11fc45189cd018a) (w 0x18342c2855b1176 0x12b422684d70c22 0x39c2e98501043e 0xda45c382110f9e)) (q (w 0xfec0a088ad1082 0x2042b74145856e 0xdaa0dcc14102d2 0x11fc45181b90196) (w 0x27e417b839b0156 0xfec1f38471028a 0x174c1b083d70786 0x2e1c10887cf01ce))) (q (q (w 0x21041b388ad06d2 0x228a0a2c4770282 0x10fc23a83ed11a6 0xd6c16380170872) (w 0xc4c142836b072a 0x29a40d781b5036e 0x177c3118a4d1506 0x12b426b86070f76)) (q (w 0x174c28089e3043e 0x2e1c10887cf01ce 0x21041b388ad06d2 0xf0c1fd83db0282) (w 0x1d3c15741af8fc6 0x3d445e82ff0676 0x174c174834b022e 0x269c00d87cf01ce))))) (q (q (q (q (w 0x246c30387bb0802 0x21041b48b870422 0xfec1ed84130282 0xfbc25740f58786) (w 0xc4c21c8a690602 0x8cc4fc8ad50896 0xa9400d80f5043e 0x177c31189a70802)) (q (w 0x104c48d86070f76 0xfec1ed81af056e 0xba41b0834b0786 0x8443e780e70ba6) (w 0xd9c4568369170e 0x5143f181411082 0x4c404081f28037 0x18442b6847b1146))) (q (q (w 0x6c23782b71236 0x2e1c10881450fc6 0xd9c456814106d2 0x2314483401b9082) (w 0x45e07e80c481eb 0x504108820d170e 0x6be14588ea828b 0x1f420dcc0810ca1)) (q (w 0xb5c32e42338102 0x20429242af88fa 0x1c1c31e87030603 0xdc36886ff0e02) (w 0x844040856486b7 0x194c1ed8131092e 0x1e8c3d586e71692 0x1b8a1e1c0370f36)))) (q (q (q (w 0xeb63728b51075a 0x193c25682110465 0x3aa119c5010f3a 0x1fb43118a690372) (w 0x12b43eb86110c0e 0xc043d241b98466 0xeb411981b90caa 0x6e623e80370786)) (q (w 0x204075c52901d5 0xdc3758657177a 0x1e8418086588467 0xf0c0dc87a90dda) (w 0x2ac24084550466 0xabc1ca839b0626 0x11f41b48847006e 0x6e600d847306ce))) (q (q (w 0x1aca119c23509e9 0xec11980cb06b6 0xe6c1ab83090902 0xf5c0d7889d072a) (w 0xd9c23e81b910a6 0x11e400d847306d2 0xf4436d40cb8036 0xf4405341b9806e)) (q (w 0x11cc34d847d085e 0x211c49788af014f 0x1a3c41f88a114c2 0xe54163801b0196) (w 0x280416380a68467 0x24bc4578233067e 0x228400d8a61108e 0x29e065868f107e))))))))) (q (q (q (q (q (q (q (q (w 0x8ce00d8b7d0c55 0x8cc05384730191 0x22845308847125e 0x1aa200dc01b0196) (w 0xf3436e40a785c2 0x6c1c940c9806e 0x5cc30f84ec8197 0x1b3c065847d010a)) (q (w 0xce400d84cb0f86 0x2e12065c01b0692 0x324108820d022e 0x22941b380ca822f) (w 0x12044b640cb8036 0x181c3dd84010262 0x11cc276891b0826 0x45c23e817307b6))) (q (q (w 0x324367808507ae 0x21600d87c30996 0x212023c009008d 0x21600d88a506ce) (w 0xd9c1b083650cfd 0x5ec0658047010a 0x27aa00dc01b114a 0x1ac0f8845f00f2)) (q (w 0x135c25584a70356 0x179c2f1856d0f96 0xda45c382110a02 0x11c415b40858282) (w 0x104163808512e6 0x6c1968399072a 0xa744dc83d90b9a 0xfec456821f15f6)))) (q (q (q (w 0x22c40d7801b065a 0x21600d832d072a 0x83406280fd1701 0x17e2065c1b90422) (w 0x201c34d4117810a 0x32c08b842f08e6 0x22bc347884107ae 0x10fa042c085107e)) (q (w 0xf641b588a302d2 0x29142ef82510bd6 0x25bc4aa8607018a 0x51425580e509ae) (w 0x2bec51c83d709fe 0x21428083fb115a 0xe641ca8041058e 0xe540d7801b065a))) (q (q (w 0x21400d8853065a 0x227a062c9c1010b 0x11f4240842f0ac6 0x1a6c06581b91082) (w 0x21445783d7018a 0x210400182c0810b 0x13ba062c08506ce 0x122c20884e50956)) (q (w 0x154c3e9886b0bda 0x4c42808205032a 0x1a6c22681b9113e 0x227c09888990d1e) (w 0x32e01b81b9175a 0x32c41f85bd10f9 0x120421785cd018a 0x1b141bc847308fa))))) (q (q (q (q (w 0x2284423884107ae 0x216042801b06ce 0x211c19688b107f9 0x21460680850036) (w 0x642042c3e50037 0x4c42008ad30866 0x1eec45d848112da 0x1844303860d0ab6)) (q (w 0x2140b9891b0826 0x132c367847309da 0x1f0c1b48b850422 0x6c06488a506ce) (w 0x6e00d86cf08f2 0xecc07387cf0ba5 0x25c43b40858036 0xc9c2e980090026))) (q (q (w 0xecc1da839f006e 0x11e41b483670036 0xde042847308fa 0x21619688b10ba5) (w 0x21404bc36717a5 0x6c1d983b5006e 0x17e2042c9c1006f 0x4c43f840c5806e)) (q (w 0x10bc2098481113e 0x1404347844d018a 0x6c1da883f0372 0x21434d88af1082) (w 0xdc4208479006e 0x6c45083b3125e 0xe4c01bc0371152 0x2e0c1088804810b)))) (q (q (q (w 0x6c280844d06d2 0x13b420980c9114a 0x20ca062c0370f86 0x3141a480c986ca) (w 0x6c042847d02e6 0x2294023817b0d9e 0x1b3c23c80370996 0xdc4528367006e)) (q (w 0xde27b86e68037 0xd8442984350cfd 0x2160158512808f 0x22e2062c30d0f35) (w 0x32e091811d0462 0x39e37288bf0da1 0x45e3c5873d0545 0x1eba0a0c8e30da5))) (q (q (w 0x1dfa0a2c50b0a0a 0x5ce3d4875d0796 0x1dda0bdccdb0efd 0x2ed436941af997e) (w 0x1eb20dcc01b0e32 0x22da10fc5050a0e 0x6c3fa42318036 0x6c05a881c8467)) (q (w 0x198410887e4855f 0xade00d867b0c66 0x1de2157c2cd055d 0xb0600d821f0c32) (w 0xc0600d85070c31 0xc9e00d8c1516d5 0xce6281820d0be9 0x233a1a4c01b139d)))))) (q (q (q (q (q (w 0xb3440e43578626 0xdae0d38ad086b7 0x19d21c9c01b0881 0xc9a1d6c6770602) (w 0x2fc19343c3816a 0x48c1f88a5c864f 0x141c284871c879b 0xf4e00d87d887a3)) (q (w 0x19821f2c0fb181d 0x5143da43ed8102 0xd9c444832687f7 0x1c4c10a896a864f) (w 0xe7c193877d0c92 0x6c1b3888906d2 0x87c1e183ac864f 0x11c416043ad88e2))) (q (q (w 0xe7c23b83ad0eee 0x3040e742c186ce 0xf341988505075b 0x6c09188b10f26) (w 0x19ac28283c287fb 0x330220cc74d0eb6 0x25d41b8867508a6 0x12e425b847508de)) (q (w 0x84420984d70cee 0x198415b890b0c0e 0x19cc32d86670c66 0xf0c4c487d90cf6) (w 0x1e9a15bc01b0182 0x11bc473867b055e 0xadc10f850508ea 0x1dda15bc419046a)))) (q (q (q (w 0x1de434b846f08a6 0x205425c84b7082e 0x84427984f109b6 0x1f6436e886b0c0e) (w 0x1dd428280c11312 0xba415b877d0c92 0xff459985d30582 0xe7c1b38369064e)) (q (w 0x2b4215bc01b046a 0xb344b942c18342 0x15fc489833c864f 0x143410a82710afa) (w 0x5ec33e877f073e 0x325411e433d8036 0x5ec11a847506e2 0x5144c443c38036))) (q (q (w 0x1714440852b0786 0x6c0bd87b502e6 0x205410886ec82e7 0x1e840a287af0182) (w 0x1c8c0b9847708de 0x2ccc3da8659067a 0x1e5c1cf836706d2 0x26e20a2c01b056e)) (q (w 0x1ea42e6817386ae 0x1c3c286875a856f 0x239c05a835a867b 0x8d4286867b0f4e) (w 0x1434389435b8036 0x2f4438e43c38efa 0x176c13a43fd911e 0x106600d8cde882f))))) (q (q (q (q (w 0x10be00d885101dd 0x2072219c46f124d 0x1e1c05a82cd02d2 0x6c3b987510ce2) (w 0x129419883ac8883 0xfc445887930a16 0xef441981170246 0x1d5a198c01b0782)) (q (w 0x1e8a1d6c75b0a16 0x1de2229c7a70a16 0xa8a22ac77d0a16 0xef41e0833107ee) (w 0x1e7c285879a8663 0x11a600d898e88bf 0x1e1a235c4d10c6d 0xd5e3a888b106ae))) (q (q (w 0x51411a883d0191 0x322245c145078a 0xe7c23a83710882 0x5141e2801b028a) (w 0xcc61b283308883 0x51424582350882 0x110423783308883 0x5160a2848b046a)) (q (w 0x512198c4b10b99 0x13ec1e3414586ce 0x25a14ac293052a 0xa342518295078a) (w 0x18820a2c145051e 0xfb431942958036 0x1ed4286872287db 0x7244cf44419112)))) (q (q (q (w 0x2ffc331448b9306 0x1992257c6f50e02 0x6c387871b108a 0x1ea46018c708963) (w 0x19d2259c75d0cfa 0x122a25cc66b119e 0xa54258441d883a 0x1bba258c441073e)) (q (w 0x11040a2801b0c42 0x1c640a088148997 0x161420b87210e3a 0x105e00d84410a06) (w 0x24f44a68c230acd 0x122c4cf8447094e 0x11bc1b484170392 0x11dc1b084cb08f6))) (q (q (w 0xce436e44178962 0x11c42e68361083a 0x51437c877f0882 0x6c20b87130efa) (w 0x6c22089888673 0xe7c19c81af10d6 0x1d3421984170efe 0x27c425c4339882e)) (q (w 0x105e00d89891102 0x19ec20ec8ef13e1 0x10ce25984170a0a 0x111e56c899d0921) (w 0xd844dc83130865 0xfea219c39f14e2 0x6c2a0421f843e 0x19f44be87a887f7))))))) (q (q (q (q (q (q (w 0x28ec1fd44b18eba 0x105c18989b90816 0x87c4c488810962 0xfee1cf83610036) (w 0xc4c20b82b70eb9 0xfec2e683611372 0xade1cf8433043e 0x11c43ec8617035d)) (q (w 0x1dfc3be8505073e 0x1fe40a641af8036 0x1b740d787750532 0x1fc23a85030ab6) (w 0x1dfc3be85050672 0x1d34493801b056e 0x12dc0de41af856e 0x1f6c0f981d900b6))) (q (q (w 0x1b9c108813111be 0x1e2439d86530f36 0x6c281856d0f5a 0x1b64108881480b7) (w 0x6c3ad86450ea6 0x11ec249805b061a 0x1bb40598a3680b7 0xda402d867d0cb2)) (q (w 0xba40a285030fda 0xf1c23d8299029a 0xd8400d821f00fe 0x6bc23b833908de) (w 0x16e0d7846f1596 0x6c3878a3d0e35 0x1dfc284871280ff 0x6f64f8866a835f)))) (q (q (q (w 0x6c33280b31859 0x16e1b3805a8533 0x16c15bc3571665 0xce61b3839f0882) (w 0x6ac25284ab09e1 0x4c4435881b0aba 0x122c36e89890c4e 0xe7c3be84750d7e)) (q (w 0x1c4c37c877f0c62 0xd9c00d81af0eea 0x51423885cd0672 0x173431881728673) (w 0x1c24383850508e2 0x5141cf86f50e02 0xd9c02d8339049e 0xe0c43186dc82e7))) (q (q (w 0x11c43ba84750d7e 0x1be43bf877d0a0a 0x6c19c814502e6 0x182c4c1417386ce) (w 0x31c06186908673 0x87c1cf82b68187 0x2cca0b9c17300b6 0xd9c02d81730ee6)) (q (w 0xade07c8c0e82e7 0xe0e1e88a8d0e45 0x16a1e8c1750215 0x51437e83fb9666) (w 0x105e23d81728817 0x23b2219c46f02e5 0x15fc664448b841a 0x93c38b44b18916))))) (q (q (q (q (w 0x104c09886270916 0x1e0c37086c30f26 0x5cc23b83fb0f16 0x87c02d84170816) (w 0x2cca0b9c01b0866 0x16c0b981c9079a 0x6c4ee405b8816 0x16e1b3805a82e7)) (q (w 0xf3637a846f1535 0xe4e3cd83930dcd 0x16c1fdc6fd0191 0x14341ab440b828a) (w 0xd5e3b987930e2e 0x105e00d885101e5 0x322219cbff0f4d 0xd5e02d839f06ae))) (q (q (w 0x12c2259c01b0f91 0x1d4c20986d91722 0x1c3c3ad8c330eae 0x1fe43cd44b187fa) (w 0x122e209848a896f 0x26ac29f8839096d 0x12de00d83710cee 0x122a25cc9ab0ce5)) (q (w 0x15fc29c84b90262 0x12e61068cc90afa 0x12e433d8bbd176d 0x6c1b883fd096e) (w 0x3324245857e896f 0x1dd43bc820d0262 0xdc41fe84b70efa 0xd5c23b846f08f6)))) (q (q (q (w 0x20420b448b8036 0x12c4245892a882f 0x11dc237847b06e2 0x11bc01b801b06ae) (w 0x4c420b435786ae 0x16c1e28356882f 0xd5c128840a86af 0x55c3f5435780b6)) (q (w 0x122e5a08c7a8817 0x12ba1abc36706ad 0xf140a286f9073e 0xfc406444b180b6) (w 0xd5c19cc05b0672 0xf360a283cd0962 0x6c38787c501dd 0x12de00d85c68963))) (q (q (w 0xce61ab83390799 0x95c5bf894d03fd 0x12ec54281c917aa 0x16c1ab833907f6) (w 0x13ec2514145828a 0x514147828d012e 0x2ae4049810a812f 0x6c07741458406)) (q (w 0x3ce00d80f281df 0x3c219cc01b069d 0x6c1c540f18036 0xd5e00d8388869f) (w 0xd4a1c3c01b070d 0x6c1aa43538036 0xd4600d835086ab 0xc0a1c4c01b0719)))))) (q (q (q (q (q (w 0x6c2ab43038036 0xe3600d885e8717 0x25fa1e6c01b12c1 0x6c4cd43fb8036) (w 0x132e00d87da8973 0x189a268c01b0a05 0x6c4c444db8036 0x13ce00d862889db)) (q (w 0xdc227ac01b130d 0x6c54743718036 0x140e00d88de8a03 0x28b2292c01b0fc1) (w 0x6c3f345298036 0x155e00d8a368a83 0x26922aec01b1731 0x6c4df45638036))) (q (q (w 0x15be00d881c8acb 0x2e7a2cbc01b1791 0x6c46345bd8036 0x175600d89de8b8f) (w 0x218a2d4c01b0b51 0x6c4b145df8036 0x17ce00d8bea8bc7 0x20522fac01b1859)) (q (w 0x6c4c545f98036 0x17de00d85f68c1b 0x1a1a308c01b1949 0x6c34046198036) (w 0x30600d80c08c3b 0x1f228ec01b0a39 0x6c29a407d8036 0x27600d809c8a6b)))) (q (q (q (w 0x8ca00dc01b10e5 0xb34181461f97be 0x4c41c54621854e 0x6e041801a8c47) (w 0x46c212822d07c5 0x4c466343e38846 0x18a651a84e48c4f 0x1952315c0b51281)) (q (w 0xd9c1bc876b18fe 0x11c43ce84730eb2 0x196e60384908c6f 0xa8c32ec28f19a1) (w 0x214c4d884bb08c2 0x163442c863e8cbf 0xd4a333c9530a12 0x29c4251467f8b6e))) (q (q (w 0x1dbc28487108d03 0xfd452080ca8d0f 0x2aec23284908197 0x1fb4079427d84fa) (w 0x2eb41a8868f8b72 0x43413e86870d2f 0xf5c065892f05c6 0xd9c1bc84e31012)) (q (w 0x1bb428486d28197 0x1a664c2835084fb 0x1a6e31f85090cb1 0x77463b824d039d) (w 0x1e842848718839f 0x1a7e44b83388d3b 0x1a7c58385090b19 0x1a1c13e869d0262))))) (q (q (q (q (w 0x13942088425039e 0x11cc1b384cd0196 0x16e43f683ce8197 0x1d7434fc339039f) (w 0x1a9e2848659160e 0x163431f869f0e1d 0x1ea34fc6870d4e 0x16d429588170606)) (q (w 0x1ea353c3390b72 0x1fb42958619054e 0x1e6415387548c33 0x2eac100812714be) (w 0x18642dc835100f2 0x208407846198d4e 0x1d9c5ee81ed0d4f 0xbec16386190dee))) (q (q (w 0x123407d809b0316 0x139449783d7084a 0x70c34f82211172 0x11d40a680cb1306) (w 0x1bc238847308de 0x29c425286a10356 0xd9c32e86810626 0x32e1ba865f06f2)) (q (w 0x62e3cb85090e2d 0x70e3a485090e19 0x21c098886706a5 0x30bc63f8726891b) (w 0x11cc004872b0c86 0x11142a680988d03 0x12420a4c15d0292 0x93451c8007034e)))) (q (q (q (w 0x21744ea86ff0eea 0x57615387990ce6 0x2d7436c8b9103e9 0x326203dc15d00f6) (w 0x206c03d415d88ca 0x14ec29e881f1102 0x3154328407b81e6 0x216431986490c8a)) (q (w 0x2d7451c8bad00f6 0x69c47284910292 0xfdc0d584a10136 0x1ee0ae89530b9a) (w 0xd4403c8c8d1759 0x2ac078853d10aa 0x99c35583350736 0x57423a849105ee))) (q (q (w 0x31fc5d944658626 0x11940d38569171e 0x173425e807b0952 0x1ee0ae847308ea) (w 0x2d745d686270db5 0x1d2c0d388e50292 0x57403d87650d2a 0x11cc2e684bd01f6)) (q (w 0x1a1a03dc475029a 0x23840f641498cce 0x28bc19c414d8ffe 0x250442a80ab02f6) (w 0x325438481930aaa 0x1ec0a444658f52 0x11cc340892f07ae 0x197c1bc836708e2)))))))) (q (q (q (q (q (q (w 0x138426e83f706ea 0x1c3a03dc46f0196 0xd52065c75d0a12 0xdbc03d41498d1e) (w 0x7b4377407b8c6e 0x2cd413e41ed8e36 0xdc434e848d08ca 0x1a7406582a70a12)) (q (w 0x2cd40d581ec88cb 0x168413e852b046e 0x1244232807f091a 0xdc415384dd09c2) (w 0x29c423a80cb0d42 0x1a1c0d7847308de 0xde434d84710d3a 0x18dc1b78375077e))) (q (q (w 0x62c0e1892f05f2 0x11cc02d407f80f6 0x18dc03d81c300fe 0x55c236849080b7) (w 0x243c02d407f8232 0x16e03d81c30316 0xef41da8a710d41 0x1b8a065c3670976)) (q (w 0x16e20c5c7651292 0x12bc37c41af899e 0x138449f8c428387 0xdac35083f7097a) (w 0x18dc065805b14e2 0x1ec1ea836706de 0x138449f809a84fb 0xa3432e84a9097a)))) (q (q (q (w 0xef61ea83750a46 0x6ac57980870d31 0x124410282210626 0x22c43b1864d094a) (w 0xfdc1f983f51172 0x29c41b583bd0246 0xd9c1ea837904fa 0x18dc03d80cb00b6)) (q (w 0xa9c24686e080b7 0x1d8c32687511996 0x108c09183f30f06 0x138c0c6849080f7) (w 0x18a2065c1a5127e 0x4941148571091e 0xf5403d85230196 0x11c4239836706ea))) (q (q (w 0x16c249837907c6 0x124203dc47506e2 0x6ac30c40cb84f6 0x2eb41a68c211342) (w 0x241c669427d86e2 0xa9c5d940e781ce 0x39c126824b184a 0x26840a180510052)) (q (w 0xc4c48a80ab12aa 0x14f440f885506a2 0xf8c13e80f30a76 0xd4a073c3710926) (w 0x774582427d8d1e 0x9f21decc211342 0xf8c1de8bad01ce 0x279c48040e78926))))) (q (q (q (q (w 0xa407388130176 0x138c1de814300a2 0xf5c07d804f0196 0x275c16382f705ba) (w 0xd9c1ba8a010576 0xf8c1bc807b06de 0x11cc237847108ea 0xe2a014c05b0926)) (q (w 0xa9c13e40519722 0x1bfc4b3867280f7 0xc640de40cb8c9e 0x39e3a5875d0e9a) (w 0x1bdc31688211355 0x1d320a1c75f0cda 0x2154238861108e6 0x19242f780830a7a))) (q (q (w 0x3ec07e805b0cde 0x1f1c5d441bd8052 0x27c433942bb81de 0xd2c0738b07054e) (w 0x21541aa84730632 0xaec29d853d1102 0xa4211831908e2 0x1be2073c0fb00b6)) (q (w 0x18b20dec029037a 0x27c40d585c50a56 0x884319865903fe 0x1e45d68bab0106) (w 0xd2c0de831901ce 0x108c02d80fd01f6 0x23942388bb881cf 0xd9c05d81430442)))) (q (q (q (w 0xa421180fb031e 0x42073c61d01ce 0x2b845af80990496 0x325c45c8b4303fe) (w 0x1d920a1c221049a 0x2f320dec6db0c46 0x1abc2d5862f0632 0x92c4c0869518be)) (q (w 0xa421180fb07c6 0x16c24983670286 0x39e073824d01fa 0xaee61b85070d5d) (w 0x10721dec22d0452 0x1de433b87690632 0x9443ae43e38a0e 0xfce2408507061a))) (q (q (w 0x1da43cd8c7f0ead 0x120423f83f30ca6 0x3ca1f9c0fd01ce 0x1ef4078441d80f2) (w 0x7060e08b6688cb 0x3c2247c39f1239 0x14b407944a18162 0xc0058098895f)) (q (w 0xcec02f8588897b 0x1435282be80bf 0x133e5ba879c857f 0x89e11582271525) (w 0x7ca115c7ed09a1 0x30440ca452d9822 0x168643584ec8b13 0x3ca2f7c08b0715)))))) (q (q (q (q (w 0x14340b946198106 0xf260d583c88c4f 0x2ada314c1c716c5 0x33428b80cd00d2) (w 0x4f40e381088a2f 0x1c8a316c20103fe 0x12ac3b0462f895a 0x16d440b86208cbf)) (q (w 0x199e0c983708c43 0xb2e16582d312ed 0x1dc2340c84f06a5 0xd52347c0bf0166) (w 0x3d4535469997c2 0x526041814881eb 0x1a5234ec3db0f4d 0xe2234fc0e904a6))) (q (q (w 0x11c44a946a592b6 0x1104239837906ce 0x163442c46a98706 0x1aa428486b388e2) (w 0x1a1c1bc869b08e6 0xe0e1c1844106ce 0x11061b3847307f9 0x1426383850d0ddd)) (q (w 0x1a1e38f850d0f61 0x1a6e44080ab06ad 0x1aa63d5850f0e3d 0x1aa235fc1e1123d) (w 0x143c54e46c39582 0x161413646c5986e 0x1d3e1ba83fc8d9f 0x143438d475988e6)))) (w 0x143454e47618f4e 0x214c49747719642 0xb5c23983fd076a 0x3dbc3830516)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(13,47833453641753),(16,1089990971020664967),(20,1121528813064822913),(26,1878041729362509835),(27,131955221250102),(35,626472621950179153080252694722),(36,66498447071048940483936394),(39,13825851535),(40,8486430115490425069590),(45,136905371951218),(47,2028471242300489082484884508852230),(48,34458075595187426402336819),(61,56630687948822),(62,1117019164378587264),(63,76171219020335036996460713),(66,14351864145614813151242),(75,1094496220117393614),(77,1026919683100868776),(78,517963990765379606),(79,8929093428670369226921),(83,8929210537655454359691),(91,14351864159359312551942),(92,2028466290842563395867442206031878),(93,117660227911766),(96,136352395354240),(97,7600900817820719300686),(98,131956831207503),(100,1139536064883122370),(101,69520097519281709098131498),(106,119859250954395),(107,105558351282222),(108,968376736571383955),(115,1121528811319730305),(116,117660630597718),(117,25841073602582),(118,7158178974346951868550),(119,19193348118),(120,2342938),(121,2342934),(122,35063091929836598069747738),(130,2028404386284037923462673126735878),(132,873790146729820294),(133,873792345753075846),(134,873796743799586950),(135,124804368777350),(136,8486484144393913065499),(137,8929291605748087439565),(138,873793445264703622),(139,1080980472493310064),(146,107214464712872),(149,9187564022332707479729),(160,9150449851754151936057),(161,616567288468500581928517689496),(162,532372856547274895651708911754),(163,55919534564749182701256838),(164,47834259308569),(166,58827831918639),(174,1085495067304009901),(183,72542670448849852262834336),(185,8590467128),(188,8966176068551893532811),(189,9298140883638609731611),(190,1053944579064430763),(191,124806113878154),(192,1053944578930204810),(197,8486466144289054720050),(205,1288149352678916154),(212,8634067138824709456011),(215,1544765462204956694),(220,8486367065094702358550),(221,6368958896100904042723409526079528),(222,8486466144287980904470),(224,968375087236817043),(225,70730204155715732374257722),(230,1094477525197996179),(231,188572083281945),(232,1089973376620331187),(233,1089971177462849682),(234,10552618576337483726927),(235,1094502817254269082),(246,94909310780768273616486447),(253,1080977170065604742),(267,10134487119),(271,138555110064257),(275,8929093428119875035250),(277,2351232),(280,1048598),(281,3506304),(283,8486331036855090684078),(287,284758551601710761349782781978),(318,5839044630),(328,1769969634775760962),(330,1048641),(332,7084252335878412034090),(343,32342160285471893740666909),(344,508942495779250214),(345,8080624277618901082254),(346,69823878784448976383066262),(347,1121521664561225881),(349,9298239976027773534337),(350,13826056343),(351,69521167655635012883234963),(352,1121502421832769696),(356,247615514129579598823825883142),(357,264949394910261024775265861638),(362,12175256455500821782538),(364,69521315270132644193656966),(369,990912328303599755),(370,1053962173398221003),(371,1053955576194228362),(374,86447051408898360045600847),(378,9335174031210683580598),(384,68727060914268),(385,183623744045126),(386,131956832059494),(387,9335151508814030282946),(391,1121521666239357131),(395,2332724718724998253253191903821830),(400,34458075595187426402336786),(401,11142887389289694150703),(403,109412398870107956041179215),(404,990912328974688403),(408,75264635336085756714516649),(410,8966135553199758000274),(411,1089988771796639890),(412,188022327492678),(414,1117005970171502670),(416,599233709255209296722970951818),(420,1024065),(423,1558296054712582170),(424,188022327492630),(425,188022327394326),(426,1540278906820018198),(427,1558296054712647706),(429,41210814384029933088848880944063979579),(433,1121521665970897090),(437,1121528811319795872),(440,1425454),(441,1121521665232617625),(445,1121502421899804825),(448,623997044361407791257462669479),(449,16913006721),(450,111829881506892948152139803),(451,1558296054712647754),(452,1558295504352788506),(453,3154427926),(454,30790016974870),(455,1080947480969535511),(456,76171477315281164759916679),(457,72544035498877165318299690),(470,1117024662808698958),(471,30226576990133590396780572),(478,76171514195240371220742273),(479,1026942224498704541),(481,1117012567241269338),(484,6604452346227344465942),(485,12765628834750780792858),(486,68727597850680),(487,157236001890329),(488,7158178969948368552070),(489,3383424),(494,16979853469),(495,194621209362531),(496,194621209395299),(497,72543592921149978669195379),(498,1121521664561520797),(499,16242262243),(501,70728802050033843150741551),(502,819740904289173527),(505,75263528346771757978624129),(509,157234122432534),(510,136355549544577),(517,76473745663680668939722921),(522,1094498968963571763),(523,463901551636111385),(524,119857237459003),(525,891425031574052344718489354278),(526,2343063),(527,8892371076208808763558),(529,139104932995265),(533,1080992019110232232),(534,1117020816129196200),(535,252231818252861462),(537,74962034432816043828830237),(538,8966176091094298321090),(544,118211393093761),(545,130305953980587),(546,73450729886136376067539078),(547,74962293209710013011329184),(551,29058850871),(552,911200039874787763935364653120),(553,1117024664687747178),(554,1117024663614005338),(555,8855306451275415355552),(556,307042983687456028022492430370),(557,8929264569304701395113),(559,1117024664419311718),(561,34760565381055563587575855),(562,2629658),(564,70374851567638),(565,3122279933602321780928363545304890647091789834),(566,1135037413930541228),(581,76473745663674068514472104),(582,3800421130838347210777),(583,1711489362825191531),(592,19193618461),(599,3154460694),(600,7600923319870769283094),(601,70373106712598),(603,8590467094),(604,4722911466257004249113),(606,117657945956491),(607,1094495670428688586),(608,69520134534379144305860742),(609,1139547610224804000),(610,12618090917005437362255),(611,1117027414004367540),(612,1135041812513841332),(613,70376865300536),(615,76171514204247569401266278),(616,3539072),(621,3440768),(629,131953609793590),(630,3408000),(633,3473536),(634,8590147606),(635,113261912399926),(640,100954161410918088182521930),(641,11437765008663691845682),(644,1116998273187455034),(648,15053124196676699816000),(649,14351864145614343323654),(650,626471110534501579180253347979),(651,542280003786613252324896956554),(652,14315123789751604543522),(653,2312442300355490579888528234397714),(654,856725237389638869256136818714),(655,15089733908563463725062),(656,15089887040847405711394),(657,1026942225773822146),(658,4722884455657577693222),(659,1914089222441615402),(660,576524531696156754),(661,3547451),(662,51509613241051774149857492653679403030),(663,14905550244087023403072),(664,3449113),(665,3547417),(666,103372086837123639960854550),(667,3416349),(668,3383583),(672,66528239034471),(673,111829881547431942942285874),(674,3187043),(675,9298212923639857995875),(676,1787984033285242946),(677,599232500292500697545736077446),(678,8966153571994233585811),(679,163425616307353245215308726278),(680,1026942225773945026),(683,157233853972505),(685,3547439),(686,157244793782331),(687,132504036917312),(688,981870487854866479),(689,68727597850716),(690,70372704010266),(691,8486326530506415587462),(692,810742502202212376),(694,3547447),(695,3394610777814538207258),(696,106115020226720),(697,599232500034115663481835536518),(699,1089998668676251814),(700,1711436585998639196),(701,1035908187906162790),(704,76169411027718040785748122),(706,3547457),(707,3318091),(708,747746009309096012116107059243),(709,3318097),(710,8486466157489234174016),(711,1824012830304206914),(712,1837523629186318402),(713,1878064824006098994),(715,1288061932712206361),(716,133605830647955),(717,4243215057748434214986),(718,70374046384198),(719,3514703),(720,3121280),(723,1080944184179867760),(724,4722884455657577725994),(725,810742502202245148),(726,47832447180842),(727,1094477526137757862),(729,63228026216473),(731,3514711),(733,109412029908202684592807978),(734,8634058096980703723567),(737,3514715),(739,576519580135342127),(740,1116972981198831736),(741,986403780672577675),(742,15705358563),(743,7342742365850772844723108072390698),(744,13097485548602093813766),(745,125358755643586),(746,1032515441575166157706788298778),(747,3449191),(748,481935743771074586),(749,1116992773347090489),(751,70375656841263),(752,199564514902054),(753,30790016974873),(754,767614105156092543089858887702),(756,16980476117),(757,1859759),(759,47832447180838),(760,8634112159971199967296),(761,925761),(762,3154460698),(763,25841342136342),(764,576527280341049400),(765,35063091961341453690814502),(766,3449203),(770,136355885244595),(772,968389382498336903),(773,16645005533),(774,4722929496602325114972),(776,103371644061172647355605014),(777,157236001693722),(778,414381198463688726),(780,19193847833),(781,157783878418458),(782,1974318),(783,8590680093),(784,12654948376355837501519),(785,56628540203030),(786,1058448728716075162),(787,8120705080),(788,842273747041968275),(789,481935191867514909),(790,58639802162356030840946826),(791,9298023770806375309376),(792,133605831188693),(795,136905439977586),(813,76473745654669071504392368),(814,16376553667),(815,1094477526070108243),(819,20268302378),(831,235851083202582),(832,170979897163798),(834,819735405792378934),(835,1117025761380802674),(836,837749804301860922),(838,102266796662930),(839,864759304283488283),(840,927821796849270862),(842,963869287847886934),(843,963870386016673874),(844,391858252256043030),(845,1878086262939410514),(846,9150638968851158327395),(847,9335016377181950771286),(848,9003105606939157643476),(850,1292583126337929242),(851,2580506),(852,1090003064104951922),(853,1053958323832209555),(855,1135006073687965820),(856,133605831123122),(857,72845676766092037657722905),(860,623997044361407791257462661287),(861,102816485294234),(863,1026922431410167976),(864,819754099772031030),(865,42041886280968804956053522665626935410),(866,8855301945476630511745),(867,46527137994048761343358327244930072586),(870,8929210537655118545042),(871,29058670648),(918,86447051503473951885164656),(920,1310813),(935,131954885787777),(940,113812943929473),(944,1117021363334291562),(952,9150449850655983337601),(960,16980123805),(987,986402131472285825),(991,117657945169943),(992,2941231),(994,19261292609),(997,3449209),(1007,3481959),(1012,16309305557),(1014,3547423),(1015,1360143716006092842),(1019,108202661326189092844003375),(1021,101167351095319),(1022,19193880635),(1023,166033436925999),(1024,8965991420966902775942),(1030,76472970769799892694384663),(1031,995401079087382592),(1032,1121529913448792245),(1035,3481935),(1036,1085473625350676640),(1037,3449143),(1039,3416379),(1040,2580767),(1042,4612208486017445404701),(1043,1134987379708313724),(1044,864771402066083904),(1045,76169447916704787734986908),(1047,4243165518152533065754),(1049,1139536064882999490),(1050,1139531116141191322),(1051,16980336800),(1052,3481903),(1053,21542330406),(1059,14765744323),(1060,3383607),(1062,76473745650164369345388712),(1063,2810167),(1065,16980418780),(1066,3449175),(1067,2810143),(1068,5839044633),(1069,3383639),(1070,172627285393437),(1074,29058523174),(1076,9150548936445525671993),(1077,3416445),(1078,3514655),(1079,133606032556210),(1080,1747451636638908482),(1084,8590581782),(1085,2176963526167573512214),(1086,1139547611231699122),(1087,70373106638886),(1088,3416411),(1089,2842967),(1091,544965794837250073),(1093,1117010363989803073),(1094,9298028305192797995054),(1096,1139536064480297120),(1097,43435675926554),(1098,2941271),(1101,1135039057694302232),(1102,120960977551507),(1112,16309330130),(1113,1035923583082487942),(1114,1035930179346415643),(1116,16711983288),(1117,3481969),(1119,1414189110826229786),(1120,576496490189807654),(1124,8486484158686758821927),(1125,1139544311555612853),(1126,73450877460088965743984778),(1127,4722848418613416312911),(1128,2028404384168011861222355525255174),(1129,2170465435547780508135207559380998),(1130,3416435),(1132,32438411804694),(1133,9150639008432972570679),(1138,138550948733084),(1139,9150639005139001606187),(1140,120960977158219),(1145,1711498159119638644),(1146,175929981149239),(1147,1292596318933803034),(1148,2176968032516785356826),(1149,12282405030),(1150,9335151511563212128460),(1152,990912328639144083),(1153,3481963),(1154,139104060407989),(1155,1414193508872806426),(1156,109411771653779054783848495),(1157,3416427),(1160,1026941125658214554),(1162,120410617782426),(1164,8633918497494601515146),(1167,1026919682631098536),(1169,8412710711340798935190),(1172,129207314825421),(1173,131954280882240),(1175,136904500150466),(1177,1094477526070509718),(1181,136905573728361),(1182,1094477526070542490),(1183,106115221528736),(1184,58827831894042),(1185,1139547061408858332),(1186,120960977641674),(1189,1103503417626951836),(1192,869294794916208694),(1193,9298194958725479071868),(1195,157236001456153),(1196,1094498968359362743),(1198,1094498968963309715),(1202,157783878352922),(1207,66528238641208),(1208,7505387856700126030729720984199195),(1209,13356005721448725102666),(1210,2454431560583041301546289728946210),(1212,125358017364121),(1213,8486484108109022879815),(1216,869297544634892342),(1217,1099011914909311159),(1224,626472622208528150651492434114),(1226,1139536063071002777),(1228,29058523178),(1232,8486331036855090659496),(1236,824256049930616982),(1237,19193880605),(1238,869295345343209638),(1239,1396163716999209010),(1240,1139547611231781084),(1241,11585037213481465954351),(1243,9187577558973266985127),(1244,9298276039463033012434),(1245,1139544862318362829),(1249,1745056),(1250,9335151509363786055874),(1253,544759813611972031365770264710),(1256,8590680123),(1258,12765709907790410670109),(1259,599233709292125307270466224332),(1260,8412701701392093954202),(1265,9335169527061703000269),(1266,1288079527045734425),(1267,73148646126798443791212718),(1272,1558314196654506013),(1274,136905574121529),(1276,9335169527061367455956),(1277,5839142937),(1278,1504258906229694538),(1279,34760602292582301121044559),(1280,8929215044004330766538),(1282,873796744135131270),(1284,14020102025498824892461),(1285,7158165463545855164550),(1288,8929066404873044705419),(1291,19193847863),(1292,138555110105300),(1293,133053122240658),(1294,8929066404872709161106),(1296,1090000317138518221),(1297,14765531293),(1298,1657454963591094376),(1299,29059186753),(1306,16443654365),(1308,130306826453197),(1309,118211594469399),(1311,73450729886136926427529384),(1314,1094498968963571890),(1315,9187564044322335940742),(1316,1094498968963571893),(1317,73450582456316567458594962),(1319,837768498281513018),(1322,1288079527045980215),(1325,1540294300586926102),(1326,9298276039463032750258),(1327,481917599077490726),(1329,32438948847658),(1330,599232499111764944048062873734),(1331,2089335797133173826439968242941962),(1335,15369437304),(1336,1974499),(1338,1139547611231699154),(1343,4132521078658400092226),(1347,188022327492663),(1348,927843788289327131),(1349,1080966175620202523),(1355,564559297937638673671957897362),(1356,102265051635847),(1358,864790096045736000),(1359,113262583488576),(1360,824256600088977543),(1361,9298276039463032791218),(1363,136355548954703),(1366,1080944184179867727),(1367,1099011912761753775),(1369,131955221282874),(1371,8634062630277010899082),(1372,968374537145409671),(1376,76473745663672971553325268),(1377,7600878270131204579382),(1378,8486321992267675230262),(1379,7195099482442733838508),(1380,131951596527640),(1382,15369617521),(1383,1135026966354985116),(1384,1121502421899878560),(1385,1657391190910009447),(1387,914332989407846546),(1388,9150670557825929183400),(1389,1139516271391678616),(1390,72544183289043224811126926),(1391,13355929156955920621615),(1392,1121502422369714342),(1393,9335174031208804188328),(1396,4908912641489139218137072927146134),(1400,8929061902373466046630),(1401,8892199938323725557814),(1402,14698152093),(1403,21475860545),(1404,19193782298),(1405,8634067138824709456076),(1406,13208386729564038815782),(1407,4243233078744281964623),(1410,599232499111769452597506064552),(1412,101167351849095),(1413,75264635363083714307678375),(1414,75264635363083714307678358),(1418,1099011915244781735),(1419,1116998823010697336),(1420,136904768422069),(1421,76171514204269011489185942),(1423,9150639029324163661929),(1424,1116991675178483832),(1428,13355924648408021327914),(1429,828762948696924329),(1432,623996742166819330510323900585),(1433,1026942225505337501),(1434,73450729886136926427553966),(1437,133054732320881),(1438,133057014775922),(1440,124806650757288),(1441,8412557571359201657000),(1442,1026919682631073959),(1443,8412526040113757872262),(1444,9298249016208954138736),(1445,9150566931049000927325),(1447,9150404784419448447030),(1449,15705333935),(1450,1540294300586926105),(1451,6715403041492127555638),(1453,1099011914909573335),(1454,1094477526137757831),(1455,68915671629080378624761991),(1456,136899332292742),(1458,1878064824006230066),(1460,69823878640316744065187990),(1462,76171514204273958687506601),(1463,968375087236694151),(1464,968375087236718727),(1466,9298280542513239957673),(1467,106115221553305),(1468,106114684625049),(1469,963876435344498711),(1476,1053941280395296874),(1479,927840490828922958),(1482,233653402034223),(1483,119857236893723),(1485,8633913996085943459883),(1486,15385638485552437542959),(1488,1139545412074274992),(1489,1139547611231748280),(1490,599233709661055685143284015162),(1491,8486484121854260568154),(1493,963872585039691799),(1494,117659959230487),(1497,1035926881885814886),(1502,9150620988537844391975),(1503,58829979476015),(1504,8929278036666497851439),(1505,8966144560948835467414),(1506,8590581786),(1511,11142887389289425362991),(1515,1914089222441812010),(1516,1121521666239250592),(1517,117659489149014),(1518,963872585308356635),(1521,16979828889),(1526,117659489140822),(1527,8412544060560386654376),(1528,127007955009614),(1529,14698422429),(1530,131955221332032),(1532,1080983767806246939),(1534,792729753094307879),(1540,68916815340722098231640220),(1541,136903560445975),(1543,1121521664561250461),(1544,247607957310063223079140941863),(1550,15975704609036243050543),(1551,981902378725490711),(1553,119857237680263),(1554,8080601748622762098766),(1555,1103507265045233832),(1556,5302149146),(1559,126456924520550),(1560,9298240005716868702286),(1562,8486204883282321530908),(1563,1080962878159519856),(1564,6936831699963000833038843805515782),(1565,1558304301049856011),(1566,108203104088588605979025455),(1570,139103456207016),(1573,133605830860978),(1576,11142887376095554420783),(1577,8855491099955487432747),(1578,563008783400951837),(1579,157235464855581),(1583,981883686357368922),(1588,86445796998759657125896270),(1590,76171514204247570341306537),(1594,1089973376754573478),(1595,6789212565475876470904),(1599,56630687948825),(1600,9298140866045819936793),(1602,8965959893569615552647),(1603,69521167673662056447795350),(1610,9298212957725321977899),(1611,9187568552321285021865),(1614,9335174031210079535255),(1615,76473745663680668939780263),(1620,981886983817609243),(1628,2170465435547780508135207559438354),(1632,7342811698354348181614135569932316),(1635,43433863725078),(1637,76171514204269011489185972),(1646,8043618171438351753274),(1650,1089977225246474354),(1653,1026941124584145049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577184 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c1eb80e501fd 0xe0c1fe8379076a 0x20a207fc4730f6e 0xa8a2e4c5c90a1a) (w 0x45c28787170e1a 0x21c0d78350822f 0x1b1411286d30262 0x6be1fe820503c2)) (q (w 0x21c200889506a1 0x1e41e444018262 0x1004369820103fa 0x6bc4db84e50822) (w 0xf041fe84ff08ce 0x6be18c87190706 0x125c30085b716a9 0xc641ed81af0956))) (q (q (w 0x1c6c2e68ac10d52 0xbf423c871901ae 0x1d641b781170706 0x3fc38984410e22) (w 0xff41bc850f0c7e 0x1aa20d7c47d08e6 0x11e42e68ac10b66 0x1da43bc865308fa)) (q (w 0xff41b78379035e 0x3fc220838308e6 0x1c0c28786ee81ff 0x19dc2878664835f) (w 0x1c4c28787788793 0x194c287863e8803 0x1c4428787688883 0x16ce445871088cf)))) (q (q (q (w 0x17ee09881b50bf5 0x1c5e39c892f0ec1 0x3fc393892f0679 0x18de31b86868eb3) (w 0x14343cf8735125d 0x4c2e446878e32 0x1fa22e4c009001e 0x21c36947b794e2)) (q (w 0x21c37547b98c7e 0x1ee63dc850d0cae 0x27fc3ddc4710d0d 0x1c5c3ac89430896) (w 0xd842d987b70c6e 0xa842378afb0786 0x3fc1a2829d067e 0x502150c36f0706))) (q (q (w 0xed44eb41418bb6 0x250c1cf8386868b 0xc642d8844b1102 0xf0c16684c513fe) (w 0x174c34385b3068a 0x172407f833d0706 0x4843b846878ec2 0x278a3dbc123023a)) (q (w 0x143436947bd8782 0x11c434347c38dd6 0xe0c3db87bd08de 0x30ba343c6370542) (w 0x1cac238872f15fe 0x1d6449787170012 0x1d6634383670c6e 0x1e0c1c388830989))))) (q (q (q (q (w 0x11c41cf82cd0632 0x214c3b187870ee6 0xe0c1a287590ea2 0xd9c31b82a101fe) (w 0x82c13643878d0e 0x1c6432786e30eb3 0x19443ac86e48f8f 0x8dc3e383db0abe)) (q (w 0x235424b849b0356 0x157e2dc85b10b0a 0x54404382010db1 0x1d6603c8b8f0c8a) (w 0x54404382010dc5 0x1d642628bb30c9e 0xc642af853500f2 0x9b22afc47501fe))) (q (q (w 0x1d6610581311076 0x10e4109818508b1 0x156c481826d0326 0x126430185ff0b0a) (w 0x1d6436d82370356 0x1a4c166814b07b6 0x191c3b287110ece 0x139c2af874b0d3e)) (q (w 0xdc424280ff0706 0x2d942d8421388ea 0x1d7c3bb861107b6 0x90c03c89150e9a) (w 0x54463a820113ce 0xa7c11b81ab0136 0x2b6c1c144598312 0x11645d6827c8abf)))) (q (q (q (w 0xde417481890426 0xa7c14984dd0cb6 0x11d44dd84ab09c2 0x11c423083c1120a) (w 0x1a1c1b383870706 0xa9c07f82a10c6e 0x157c23186f48bff 0x1d5432286d90416)) (q (w 0x118e1b880ff0e1e 0x118a301c55f01d1 0x180c07f84590bfe 0x12ac27081890426) (w 0x196c31b82e908e2 0x241423a89bb09ba 0xa7c14984c308c2 0xde41c183870782))) (q (q (w 0x84e150868706ce 0x1b8c0da820b0315 0x5442af8af10dfe 0x84c5d987190c9e) (w 0x1374270865b0312 0x11844dd84c3120a 0xa7c14984710782 0xd9c31b8383070e)) (q (w 0x62e237868706f2 0x1baa109cbbf0a11 0x1f2c40d84d90a06 0x13641368720870f) (w 0x140c424860708b3 0x13fc25583870afe 0x16c3e181410706 0xbea1c3c18b0926)))))) (q (q (q (q (q (w 0x246412480390086 0x12a418983890156 0x10442e183870356 0xcf416685cd0546) (w 0x5540ad85af01fe 0xa8423a83710426 0xfe421687b70b92 0x124c02d8761058a)) (q (w 0x183c22c40398316 0x16bc0a080390b06 0x13fc25587610426 0x10b40aa815b0822) (w 0xb141fc847506e2 0xe0c0c5849300b6 0x90c07282648073 0xe41e18a4503ae))) (q (q (w 0x24141eb82a106fa 0x10b408c85cd0706 0x62c249805b07f2 0x22c03d4039858a) (w 0x2942d982010f86 0x56c0aa803906d2 0x3fc19e83f9085a 0xf5c0c5849300b6)) (q (w 0x143438c4039858a 0xe423880e58f3e 0xe60c5849300b6 0x8043e1808b0371) (w 0x6e61b480a50b66 0x3940a084170f85 0x5440ab81b90c7e 0xe0c48281890ee2)))) (q (q (q (w 0x11c4248847506e2 0x124c02d83d70072 0x5a425741b98316 0x2cd4100850900f2) (w 0x54423887610372 0x16c0c4877102ae 0xe0c0c589050926 0xe423a83710922)) (q (w 0x6ac0a685088373 0x5361b88237166a 0xda44368a170b65 0x1d640ca86570ab2) (w 0x14340a687c3177a 0xdc43b881570372 0x11c423a818901ca 0xe0c48280390922))) (q (q (w 0x62c249805b0ec2 0x216415387ba8073 0x174c2d980ff067a 0x17243db89790cae) (w 0x11840c5849300b6 0x1aca0a6c3830072 0x18fc2e985b301fe 0x11844bc814d0a1a)) (q (w 0x17243db83830072 0x11bc0c5849300b6 0x3fc310833c8073 0x5a41ad8298829b) (w 0xc4c3dc89590a12 0xdc40a6833906a6 0x173407282a708ea 0xf0c38b85b308e2))))) (q (q (q (q (w 0xf14064837708de 0xe7c41983b50782 0xcf42e487b70072 0xe0c0c5849300b6) (w 0x9641e4403981fe 0x18540d785d90166 0x11041b384670106 0xe0c01c83fd06f2)) (q (w 0x2d4c56040e5859a 0xe41fe836f06ce 0x5361bf84310706 0x62e38c850f0f35) (w 0x534354859b08fe 0xe41fe836708ce 0x20c220414d859a 0xff41b3846706f2))) (q (q (w 0x27d405141b98072 0x1b1425580db0842 0x96412b849b0792 0xde422082490356) (w 0x16c446a85b90a66 0x2ac1b3846706a2 0xe0c01c83fd04a6 0x3940af8169035e)) (q (w 0x22041c4814d06e2 0xc640dc83510b62 0xe41fe836708ce 0x16e42ad8193059a) (w 0x119c18c81b906a2 0xdc401c83fd06ce 0x101c27240a3829a 0x12ec38e826d040a)))) (q (q (q (w 0xc3401c83fd0706 0xf6421c85e70b0a 0x1aa44d88ac10896 0x45c1e083670146) (w 0xe43a783fd06de 0x28e166837f0706 0x17340c5859b0d85 0x119c1bf82cd0146)) (q (w 0xe41fe836f06ce 0x3ba051c4310706 0xc4c055835110ae 0x36e17b8a390736) (w 0x20c18981cf06a1 0xd9c23383790882 0xdc2072c03907fa 0x103c23f8127198e))) (q (q (w 0x6c15282a70316 0x137407289150156 0x36c4d884ff07ce 0x11041b384670106) (w 0xdbc08b83c106f2 0x1004218874f07fa 0x28e1c180390146 0x49c1b8816b0321)) (q (w 0x101c2e640db88fe 0x1c3c287875681cb 0x7f437340ff81fe 0x126c10581270356) (w 0x156c46a826d032a 0x143c2dc85b10b0a 0x131423b818a829b 0xc6423d8371029a))))))) (q (q (q (q (q (q (w 0x288425584e10802 0x11744d884ff0d52 0xd9c233850f0f46 0x45c1e083790882) (w 0xe0c3a783fd06de 0x28e01c80ff0146 0x28c01c892b01fd 0x28e2e686a08073)) (q (w 0x3c207fc46f0e71 0x1a943fe41178156 0x177c368414d817e 0x8c20c5cbcf0dfe) (w 0xc641aa41af8072 0x12642fe84da8373 0x75e01c8294839f 0x22ec27942138e1e))) (q (q (w 0x9b6041835084cb 0x1d7214cc86d01e1 0xdd421542a18a0e 0xcf61d485d485f7) (w 0x13ba1adc56d09a1 0xe411943838b42 0xa6614c8232870f 0x164c27643c38156)) (q (w 0xe2461d80b88793 0xaa444083a50742 0xb342ce84ed119e 0xfbc1f485288173) (w 0x40c083843e8743 0xe8414080b8820f 0x242c08383190b3a 0x155a05cc2cd09da)))) (q (q (q (w 0xe413a41078166 0xb7e16f839c84eb 0xf5a1d0c52709e5 0x3ba1d2c377077e) (w 0x78458c43bf8f8a 0x8a6114881087cf 0xfa6125824d0d29 0xe0a1f7c90309e5)) (q (w 0x2fc21c1c44d0a0e 0x15b42f243fd861a 0x3f467544018ab6 0x105e3b1872b080f) (w 0x105c01c887f0e21 0x156443689ab0ebe 0x6f45d68131032a 0x105e36d83f90d7a))) (q (q (w 0x1c4415882b710d1 0x2eb420b866d049e 0x1d8c39580bb037a 0x1af436d813107f2) (w 0x6f41fe8764837b 0x74e03781d2837b 0x7ba158c99909a1 0x6f20f7c13106b6)) (q (w 0x3e41d241bd97b6 0xd6e0de8bec856f 0x1af423885df0ec9 0xd6c0de87690db6) (w 0x39c1b583e886b7 0xe9601c85050eda 0xe41d282510edd 0x6f43b480bb06b6))))) (q (q (q (q (w 0x6f616683a08177 0x312a1adc86509a1 0xe220e2c1c514e2 0x1e0410f43a1859a) (w 0x2c42fa43a58072 0x3ec62b866087d3 0x105e058829887fb 0x75a16ac2eb05a9)) (q (w 0x19fc119442b84d6 0x4cc2024441854e 0x15143cd86c907c2 0x114c438847708f6) (w 0xf2c17583150592 0x1f7c440830306ae 0x20bc2da85b1102e 0x1e24351873b06a6))) (q (q (w 0xf7c0b58b288593 0x17421a9c5450a26 0x10e421e83df02d6 0xc6c1a9887105e2) (w 0x21541a88a5b062a 0x16fc3d186c91206 0xd3c23b847f0b82 0xaa415382ff0f36)) (q (w 0x87c1da84550592 0x1cec1b283750ed2 0xb261cf87890d46 0xc5418d835310e1) (w 0x240c42a835114b6 0x17042df87a30d92 0x1e6c1a7847708fe 0x1cec15482a705fe)))) (q (q (q (w 0x87a18ac7890d46 0x1e2c39e83c5181e 0xe3c164435387ae 0x6c32942c986ee) (w 0xb24419821f06f2 0x87a1efc78b0e7a 0x1cf41da852306ea 0xe3c18a43e18f16)) (q (w 0xa8c10f82e906f2 0x1cf416483df1066 0x2fe43bc839f0f16 0x32410f431587c2) (w 0xe3e3c5873d06ce 0xd3c1ab82ad0595 0x11e4440879b0f46 0x1d5c42c853b08fa))) (q (q (w 0x1e2435182c913ca 0x1da41f08779073e 0x19dc1bb8653071e 0x1cf41eb883306a6) (w 0xd4c33b80b30f16 0xb261eb83e10ef2 0xb4c18d82ad0a25 0xd5c3cd87a30b46)) (q (w 0x11f423c8311069e 0x216429d87571102 0x194c5fc89e5062a 0xf1c10f82e906f2) (w 0x1de41c787690592 0xe7c1a9867707c2 0x1a8c39d83d71386 0x1de45fc834e8593)))))) (q (q (q (q (q (w 0xe2165c39f076a 0xd940234315927e 0x6c1da8769008f 0xb4417f877908a6) (w 0xb3e10f873d059e 0xe6c44e825101a1 0x1e8c1698779076a 0xb1c167875708f2)) (q (w 0x2bc078853b006a 0x194c10f8677005a 0xb2401c80fb01fa 0x2fe41da839a81a3) (w 0x8f438142cf8156 0x3c429d881f04a2 0xb3e07d82c7059e 0x14dc169c07301b9))) (q (q (w 0x87a1a7c0f10a76 0xb3e1648039059e 0x10f43ab847908a5 0x372178c2f10616) (w 0x1e2439d887100ea 0xe3e2fa86c886af 0xac28982f106ad 0x14ec29b890b069e)) (q (w 0x19dc351873b01e2 0xe407d80fd0ca6 0xbc61288a8a8057 0xbc406882cf0055) (w 0xe416480fb043e 0xe5456b83988057 0x14042e9876881a3 0x1cf423b847908ba)))) (q (q (q (w 0x2cac37342cf8f16 0x224c0b282ab020a 0x11ec3ab879b0f46 0x1e2439d848108fe) (w 0x182082c1ab0296 0x1de4070814d0746 0x1da41858493008e 0xb3c28087571286)) (q (w 0x1b24629847708f2 0x1c0c61b823b020a 0x9e412e825104c2 0x19dc39e87890596) (w 0x14ec440881f0a6e 0xbc4078853f102e 0x11ac201404781f6 0x7fc0fe8079024e))) (q (q (w 0x204098842e80c3 0xbfc03086e70422 0x11dc23c879b0eae 0x1e24351873b18a6) (w 0x204235410585d6 0x10dc03083ff0dce 0x1d5c3cd87a305fe 0x1b24240847f08f6)) (q (w 0x1c0c11d81ab020a 0x1a8c39d827904a2 0x11c17580390f12 0x14c429d881f0cee) (w 0xbc4078853d0bae 0x87c07e86530f5a 0xac01c82c901f6 0x1b2423d8452808f))))) (q (q (q (q (w 0x944381816702da 0xe410f802b008e 0x1d419d80de8057 0xd44174858f008f) (w 0xd9c3b4892f0106 0x1e2439d84e70a5e 0x194c135878b0e7a 0x14dc01584cd01fa)) (q (w 0x3c429e88550a76 0xb2407d8677015e 0x11fc36440618072 0xc3c3d1850102d6) (w 0xea43bc83951252 0x20c1a8831301c2 0x1cf41b38769125e 0x14ec01a85370f16))) (q (q (w 0x14fc40b853d10aa 0x38201ac0af01e2 0x1843d78035073e 0x14dc01580fd0ca6) (w 0x19dc05780f10a76 0xd601c82c901f6 0x1e2c39e82e9125d 0x11e023835080c3)) (q (w 0x1da404180610b1e 0x1e2439d852f06ce 0x194c07d867704d6 0x14dc01584cd01fa) (w 0x3c429e88550a76 0x37a057c0390592 0x19dc06fc3ab00ea 0x14dc07e865301f6)))) (q (q (q (w 0x41601c80f10a76 0xac0a5c3670ed1 0xaa4169851282cb 0x1694188889302ca) (w 0x1a8c39d829110e2 0x194c07d86770f12 0x14ec29b803501fa 0x2bc082803901e2)) (q (w 0xbbc07040af8592 0x3c429d8537015e 0xe416480fb0cee 0x21604285a2815f) (w 0x16441d5807501c5 0xc0c154851f0a22 0x14dc40b80850622 0x20c079853b0a7e))) (q (q (w 0x9ac3c486a30e76 0xd426680fd0ca6 0xac0308677015a 0xe416480fb015e) (w 0xe6a01ac02b0296 0x3ec0558bf907aa 0xd416380390592 0xbfc00d814a80c3)) (q (w 0xd401580fd0ca6 0x1d601c82c900c2 0x214297831b13e1 0xe413583110b16) (w 0x1cec03a82d50296 0x194c07d86770d46 0xbac01584cd01fa 0x3c429d8881006a)))))))) (q (q (q (q (q (q (q (w 0x1d601c82c900c2 0x1e2439d80df0a91 0x3f432980fb0cee 0x14ec29b803505d6) (w 0x1654164806101e2 0xac26685870a5e 0xaa042c03904d6 0x11c53f40af86ce)) (q (w 0x1cec05787690106 0xbac07e86530f12 0x215429d8537006a 0x19dc03080f10a7a) (w 0x11e01c82c901f6 0xb443d1847b071d 0xd40198061008e 0x30da019c08500ea))) (q (q (w 0xd609b825304ae 0x2d0c61b81e103fd 0x1eba023c1370f16 0x11c126871d0692) (w 0x88410f4035806a 0xa5438e40478072 0xd410040618072 0x1d613a871c806b)) (q (w 0x15f403a82210181 0x11a03ac20507a6 0x11e03a803904a2 0x94410f4035806a) (w 0x5ca042c0c100eb 0x1e40d740af8072 0x1f2070c03501bf 0x1d623f806100ea)))) (q (q (q (w 0x30da03ec0790461 0x4dc071cb0b03ce 0xd439e8a0503fa 0x4160238075049a) (w 0x6fc54b82410339 0x14011801d03fa 0xd43c5873d020a 0x2c2a00ec0e1008e)) (q (w 0xe4276410583ce 0x6a44ea87788297 0x93c3d784c90cee 0x23542e1814b04a2) (w 0x1e8c1ed84990c02 0x1eac00e879b08f6 0x1d5c0fe81bf0356 0x11c2d78a350956))) (q (q (w 0x2941b384bc82cb 0x13940ac81af15a2 0x1e4240847f02ca 0x11c03a801d006a) (w 0x2d0c12681ae803b 0xd403c878b003a 0x38a00ec04703fa 0x7409b80e1049a)) (q (w 0x10fa00ec04700ea 0x13f4236403587de 0x2e542794047831a 0x296410885c80eb) (w 0x14143d5805b0f61 0x119413940e18a0e 0x596040846881c7 0x1e720b3c08101e5))))) (q (q (q (q (w 0x82c2f1417388fa 0x9d604586988353 0x2d820e7c3db039d 0xcfc19b4291838e) (w 0xb3e1f180e08597 0x1ecc3b78c810cb1 0x27641278231059e 0x332c16582430852)) (q (w 0x1334126825118ee 0x23c04a814300f2 0x6fc0fc80091172 0x50e0e48291038e) (w 0x37a0dcc2a70371 0xdcc04c40df8286 0x33c4e5414386c6 0x8945b641f98006))) (q (q (w 0xb2e5b486b88523 0x802167c0391839 0x26c11282910596 0xa4606f81bf0392) (w 0x2fba132c26515a5 0xb2e266822114de 0xb460a8840b15e1 0xe2a169c38b06e1)) (q (w 0x1b5c60742d580f2 0xbbe0a986be85d7 0x7fc12681371685 0xe0c3aa42f18402) (w 0x11ec24087570eba 0x12ac0ef8c7704c2 0x8040ff8b0d026e 0x1f40608221099a)))) (q (q (q (w 0x19dc1fd870283bf 0x49c1ad837085ff 0x29605283fa8617 0xc460ca8b9d0aa5) (w 0x19b218dcbab0715 0x80219bc6330c32 0x304110807d0616 0x5be0b7827e8617)) (q (w 0x12820efc1df0615 0x3ec3358a890c36 0xc2e37a822104fe 0xd3e61b850b1641) (w 0x3f41b383110635 0x7fc0d5812706e2 0xc2a0b7c20102de 0x6ac131816f08f2))) (q (q (w 0x8040ff813702a2 0x4dc169416f843a 0xb4e0b78079024e 0xa8c5b08a991069) (w 0x11e42e68c9d0fd2 0x108425d865d023a 0xb165d18263058a 0x19ac544861b07f5)) (q (w 0x19c13182c50dea 0xb4c5708af10356 0x87408d816f00f2 0x46407d826682df) (w 0x1d5a162c16f0236 0x1d241f242a18542 0xb1441583530a0e 0x47408d81df02de)))))) (q (q (q (q (q (w 0x28c578416f843a 0x32427d847d08f2 0x5444e183d7106e 0x1d1410e811b04fe) (w 0x64a051c11d043e 0x17d2162c37111ce 0x11e4240837111ce 0x28c07d867b0162)) (q (w 0x17d2051c50b0e0e 0xc2e13182d39516 0xc2a169c0fb05a5 0x1204229837102d2) (w 0x87c051870308f2 0x28e0ef816f075a 0x11e40b7cc5305a5 0x2efc41b845485a7))) (q (q (w 0x11e4229870305a6 0x19ea169c21f06e2 0x156443684a1074a 0xb4c2858707058a) (w 0x77c1d6848108f2 0x115c08288fa858b 0xdc40b78456820b 0x28c3ab848108f2)) (q (w 0x2c120b7c2c50442 0x88412e847d15c6 0xb4c1308b8e85a7 0xb4e16280a304ba) (w 0xc2e130825d171d 0xb4e05182d30902 0x2c42fa84791929 0xdc422b80fb0cfa)))) (q (q (q (w 0xb4c15087090902 0xb14110816f0a0e 0x1aba051c1df0146 0x77e590816f8a0a) (w 0x28a162c4a1066d 0x3843d942d388e6 0x3cc1628baa81c3 0x14fc41c8c50858b)) (q (w 0x11bc07d866b0942 0x1bd41b880a30623 0x2064185433785a6 0xc2e16980a3066e) (w 0x30419bc5050eb5 0x4ac0d28b8e86a7 0xc44110881904fe 0x28c185875d06a6))) (q (q (w 0xb4e16986f506e2 0xc2e27a87fb0ac9 0x28e051847505a5 0x4f4169c24b168d) (w 0xbc406f81fd026e 0xbc611088b9049a 0xbc406084810759 0x21405142f18146)) (q (w 0xc4606f8200810b 0x2c6a1abc22115c2 0xd6e11086b90812 0x2141ab80df04a2) (w 0xb540ff40df8146 0xbc41b880df05ab 0x2141ab81270442 0x72416a40df8146))))) (q (q (q (q (w 0x8841ab812701be 0x28c1788371010a 0x11c42a68b60810b 0x7fc5af847514e2) (w 0xd5c45c84230522 0x8840518085049a 0x37c64b82d281bf 0x22e41ab824d16be)) (q (w 0x37e04280a30442 0x5be125816f162d 0x21406f847306a5 0x37c239875c81bf) (w 0x2160518251010a 0x62424884df14b9 0x4644d0818d04ae 0x2972051c1c9094a))) (q (q (w 0x55c112815b1742 0x2d8459840df894a 0x8dc0aa849109f2 0x37c5ae85af03fe) (w 0x71423780a3171e 0x129423a84710a9a 0x28e23981c914e2 0x9601380251265)) (q (w 0x18a200fc01f1909 0x2d044374027830e 0x72449e818705de 0x14ea06fc1e102a6) (w 0x1c4c39180f1067a 0xe423282710cca 0x43c146895882af 0x5fc4ac41c58216)))) (q (q (q (w 0x2c3148069004e 0x7fc06f8202804f 0x103422240df8392 0x80c06f85990bd6) (w 0x9e0e48005004e 0x173423c88c10e1d 0xe42f5840d06e2 0x7fc1028127010a)) (q (w 0x2b720bfc1c90406 0x13841c842378892 0x78c1fb800704ae 0x80c0ff8153094a) (w 0xacc19a42d38392 0x209433542d592b2 0x95c3a6870f0eba 0x2d1c06380cf08fa))) (q (q (w 0x2141698109088a 0x80c0a980df004e 0x12ac4ac8313051a 0x5fc25281e307ee) (w 0x1d72084c1c903fe 0x19ac12b874d104a 0x35c5a380c3184a 0x4240c7813d0902)) (q (w 0xc4c25583f703c6 0x54c0bf8959094a 0x21410181ff01be 0x8145ae40c38392) (w 0x15f43a68271184a 0x3bc29d8539067a 0xe4387866b0eba 0x72412a85810156))))))) (q (q (q (q (q (q (w 0x426042811f04ae 0x9400f82b31845 0x55a09ec5cd12b2 0xa3409e8115019e) (w 0x17344d08959040a 0x424240847908fa 0x2ac08c8079004e 0x95c0e482550b02)) (q (w 0x22ca084c085023e 0x23ec32e8aaf162a 0x20a208ac11b03ce 0x1e40428039096e) (w 0x12dc387413d804e 0xcd42e6847902a7 0x21401c813d019e 0x7240618079004e))) (q (q (w 0x173423c84b0827b 0x145411b41578072 0x12941ae83f709f2 0xec134815712b2) (w 0x1e404280c70082 0x72408a80a30212 0x30c09e82450156 0xec1df88288077)) (q (w 0x9c04280390156 0xc2201dc0c300f2 0x50a04cc09906ba 0x7e4305894b0776) (w 0x2640488223066a 0x256425283f7123e 0x5e40ba85cd0906 0x71401e8043001e)))) (q (q (q (w 0x9c042803b127a 0x45405180c30212 0x11f40a9403b8392 0x1e404280390076) (w 0x197c136403b8186 0x1d6c2be885b12de 0x19143a5822504de 0x21401c870f171e)) (q (w 0xb54466403d840a 0xf423c847d0b9a 0x9400180270392 0x1d6a00fcb5d003e) (w 0x2e3c255822512de 0x63c2408aaf01ae 0x25410281e1003e 0xec0048b5d011e))) (q (q (w 0x30c0e480850212 0x1c7c2a18712803f 0x9638d87190e22 0x1c6c38c81cf0e3d) (w 0xee44f1403b8072 0x10e18881fc807b 0xe2047c139044a 0x1416c409181ce)) (q (w 0x28e1de80388133 0xc1a014c0290071 0xbe408940c3853e 0x39e00284c0818f) (w 0x5ba084c3a9055d 0x56c03f411384a2 0x4561f9803880ff 0xe209ec00b0a2d))))) (q (q (q (q (w 0x141c306414382de 0x276041809c82a7 0xc5a02fc28500bd 0x1b841754157850a) (w 0x9ac01c827282b7 0x3cc29c857d02df 0x80415e840e82f3 0x108409d847d044a)) (q (w 0x28e051821e8277 0xe2061c2930185 0x142c2fc41138226 0x71604982be82ff) (w 0x9d20e7c0f915e9 0x10842e641e3854e 0x88e2f0843c83f3 0xd1211bc4270921))) (q (q (w 0xf41da8afb067e 0x174c04282fd099a 0xf41da884710a6 0x2c44b24245899a) (w 0x32541f442558942 0xedc33e83710e12 0x9a606083b50a0a 0x8da137c50512a5)) (q (w 0x9343578271834e 0xa8c134824b008e 0xec428287970e92 0x3041da821f0766) (w 0x2c5c023827084d3 0xecc1d887930546 0xed410f82690e8a 0x239c12a42718182)))) (q (q (q (w 0x9a433d82710e0e 0xed410f8475076e 0x3f413742698182 0x87c237826884df) (w 0x8fa134c0c1076a 0x3840d580b10626 0x268438388e701a2 0x2c8410c824b1492)) (q (w 0x1db404c80fb0cf6 0x17343d3847505fa 0x195c3cf8c7f08de 0x11c4042826901fa) (w 0x282a11fc0c1043e 0x87447282e316e2 0x10b40ae823e84e3 0x1e4c2e9836504e2))) (q (q (w 0x1db404c80fb0e8a 0x3f432b879f18fe 0x30410f847104d2 0x9a41eb808505fa) (w 0x9ce13483d6847f 0x87a13ac7ff1119 0x382149c0c108e2 0x112c25f8adf07b6)) (q (w 0x174c1b28ad905ee 0xbf407d826f11ca 0x1e843a48797010a 0x1c24134821f0526) (w 0xf5c060823f0a0a 0x9a441c890304ea 0x1414384821f090a 0x14fc30e80c1047e)))))) (q (q (q (q (q (w 0x3ec33e80b101e2 0x9a410f83d70e12 0x9d6060823f0a0a 0x141413a846f0f51) (w 0x9d6060821f047e 0x10b4125815d03bd 0x2642e9836504e2 0x9d41eb80fb04de)) (q (w 0x14143cb87490526 0x21417e821f047e 0x94404cc2690182 0x8fe186802a82bb) (w 0x142c33d80b10e0d 0x8fc04242719516 0x278a149c0c104eb 0x3460688afb12ba))) (q (q (w 0x1e7c2e98c7f0ed9 0x214c122803d0cae 0x11bc23880fd108e 0x21413480990526) (w 0xce4153864e848b 0x22fc37b429f84da 0x215414f876717ba 0xb1429d853d103e)) (q (w 0x914196847506e2 0x11bc2e680d10626 0x3ec0ae829308e2 0x26404282fd01fa) (w 0x9ba04cc27304d2 0x2d2c21940d188e2 0x5763da867b0efa 0x9163be85050efd)))) (q (q (q (w 0x9a61d383a30b1d 0x144c15584710f41 0x2540498827005a 0x21c4189831f06be) (w 0xe8c44082a50712 0x176429d8893074e 0x1ea405989ab059a 0x1d1c35687950cfa)) (q (w 0x214237815d0a0a 0x304122821f01f6 0x15c06e402d8132 0x14dc44083890642) (w 0x14ec02bc3a70746 0x2cc4d582cd0bb2 0x14143ca867d0f52 0x214016846f02ba))) (q (q (w 0x304122821f01f6 0x572016c34b0132 0x87c07d850508de 0x57604280c10132) (w 0xb40ae80d10f69 0x21417e80c1043e 0x14fc41c8322805b 0xb3400d865081a3)) (q (w 0x1d9a00dc9fd054e 0x34400d86f71366 0x12a44ac83710356 0x214538847508e2) (w 0x205c29d881f0166 0x14d200dc9ab0a7e 0x1dac32a808308e2 0x21417e83130036))))) (q (q (q (q (w 0x6e4d5853d10aa 0xb343b389fb0ca1 0x14ec440801b0712 0x6e04280b31356) (w 0x18cc42c84711869 0x25ea041c0850cda 0x1d7c324885908e2 0x26404280830036)) (q (w 0x142c01580fb01fa 0x214237823e8037 0x26b200dc01b0107 0x317c24881ab02aa) (w 0x1be4130827b0b7a 0xdc42e9846104a2 0x11bc53884751196 0x1dcc39787790ef6))) (q (q (w 0x34601680fb0132 0x14ec16680b300ad 0x1c0433186fb0386 0x6ac03c85bd01e6) (w 0x12440aa89ad0402 0xd9413c827b15b2 0xb407d809904a2 0xdc428580d10696)) (q (w 0x6c04282fd08ea 0x3463a085d280af 0x3442e984f90cb9 0x6c016805708c2) (w 0x1e3c04b84fe80af 0x6c02b83f707ea 0x21417e8099005a 0x6e041850b0056)))) (q (q (q (w 0x1d9c328809d0eed 0x2e5c660823d02d2 0xbf44a18ba50896 0x55463a40578926) (w 0x242c02b84fd0922 0x214162853b103e 0x11c407d80fd0132 0x27c1b881a7043a)) (q (w 0x6c249802d04a2 0x5a42fb40578106 0x2543448127002a 0x2ba40e28c7500f2) (w 0x13c0be804500ae 0x94406a809f06e2 0xb94238811b043a 0x26404282fd0106))) (q (q (w 0x124c13087bd0096 0x11607d802d0036 0x97412882791609 0x114238802d08ea) (w 0x142c015801b0926 0x2cc13485d88037 0xac23787a68057 0x1df413a84850a5e)) (q (w 0x6c3a187910cf6 0x3ec04c808504d6 0x21200dc02d09ce 0x6c060402b861a) (w 0x97c56784468037 0xb60d2818d04c2 0x11638385050e11 0x2d40bd85050cf5))))))))) (q (q (q (q (q (q (q (q (w 0x264016404b848a 0x49c075402d8036 0x86447d81ff00f2 0x12c0ef81dd0c3a) (w 0x6c40c8143008a 0x12e04c80c1005a 0x944527846f07d5 0x264025825d18be)) (q (w 0x6c016861d1032 0x317c5df861c8097 0x206404c804b04b6 0x11bc5c4802d0036) (w 0x2064025825b149e 0x302027c02d0036 0x96c027825103be 0x6c40c802d0096))) (q (q (w 0x19ec28586768037 0x1c0c2858706805b 0x6c11f80c08097 0x884168401b810a) (w 0xdc2027c11b0036 0x2e8c22d4057826e 0x20e00d82210842 0x13a04cc2cb0035)) (q (w 0x674241404f8106 0xc58480c30302 0x12ec32e8b61125e 0x2b841008af100ce) (w 0x1334537808505fa 0x97404c80830442 0xca04ec01b04c2 0x37c1ad409f8056)))) (q (q (q (w 0x10c03c80ab03fe 0x88417680f301e2 0x19da060c0850036 0xb22061c67d0a0e) (w 0x41404c40d1861a 0x6c110827f0312 0x1da4220879a81ab 0x139424f813b0056)) (q (w 0x1e46368ae102b2 0x88413f81510402 0x27c00d80d506ce 0x2a2c18540d5810a) (w 0x6c110802b0e06 0xae06a80fb013e 0x1564436830d0181 0x4fc1b88127032a))) (q (q (w 0x6c110802b0086 0x2d82042c08501aa 0xa441c081ff004e 0x214126824b16be) (w 0x1334537802b0086 0x1f2015c01b0442 0x244420c407d813e 0x7fc532857300d6)) (q (w 0xdd41b3831b00fa 0x327c09b813906e2 0x98404e8099024e 0x1334537825d04a2) (w 0x98c1bc809f0442 0x26203ec01b0056 0x6c027884d04c2 0x13e015807d04a2))))) (q (q (q (q (w 0x94413080830131 0xae015804f04ba 0x3aa027c19f158d 0x11d4015407d8162) (w 0x62409580988107 0x6c110836b04fe 0x21b416240858056 0x3ec04883790466)) (q (w 0x26600d802b010a 0x1334537824d0521 0x6c01584230442 0x2741b38098813b) (w 0x9c13340998036 0x108c1f38ccb16c2 0x8c04280fb0056 0x88404c81ff03fa))) (q (q (w 0x11d452340858036 0x7f4011802b010a 0x6c110809903fe 0x46404189a08047) (w 0xac04c84710046 0xe1a00dc01b0442 0x20436e402390da 0x8441c6402b8c92)) (q (w 0x21605f83a08107 0x2665cb89650ab9 0x17da04ec55d0335 0x26a204fc1310102) (w 0xb340a640c182a2 0x14005804c81ab 0x416059866081d7 0x1342095c0810461)))) (q (q (q (w 0x8343d64137983a 0x18ea09cc6e70e3a 0x1bba09dc64f03de 0x4fe01c871313a2) (w 0xce2046c08d00e1 0x26ec2e94143854e 0x213c1aa414d90a6 0x22c371415183ea)) (q (w 0x3a400d80ba82ab 0x2a1c561815481d3 0x1baa0aac3510672 0x56637386e315a6) (w 0xeba0aecb5d0889 0x9ac057417b85e6 0x19c43348832815f 0x2e5c654417d878a))) (q (q (w 0x1c3c1e7863e831b 0x307c08280f08337 0x41605d80f30116 0x30a0f7c01b059d) (w 0x6c33242018122 0x18cc10882150cc2 0x1c041ed86fe8433 0x88656286e4843b)) (q (w 0x1bba134c0810715 0x9ae38d803900ea 0x6c17e80d70036 0x12d440740d788f2) (w 0x8c41a6852514ce 0xc7401c870b0e2a 0x5ac1cc837f0036 0xec2d4831302c6)))))) (q (q (q (q (q (w 0x1b340d582c7093a 0xe1c43681171232 0xf6c01c84ed11aa 0x7c38f847d0e32) (w 0xbf438880d706e2 0x45e00d84790e36 0x402e808901dd 0xc6429481d91876)) (q (w 0xf6c08b80250e26 0x170c46a847d0e32 0x1c7c1c384ed10da 0xe40f482fd003e) (w 0x20a400b868b0e16 0x1c6c38880d7046a 0x6240801b08f2 0x75a00bc44d0f41))) (q (q (w 0x1400180010036 0x6c01c813680bb 0x3cc03c8c1c8113 0xe411984d110da) (w 0xd9c02e40d78036 0x4de04a8608822f 0xcd4036806901bd 0x992034c1c912b2)) (q (w 0x158c33d406d889a 0x3f414a866483b3 0x19ec0ec87310a16 0x76410c83cc83b3) (w 0x11d455341d98cf6 0x177c0b941e98eb6 0x86604084ae82e7 0x5cc28382510f65)))) (q (q (q (w 0x1b2c59d801b0dd2 0x21b402d823282e7 0x178c10880f30f62 0x1ba407e86550102) (w 0x5cc3d581ab0036 0x339409884ce82e7 0x14f440d81f504a2 0x178c10880f30f62)) (q (w 0x99600d86e90102 0x1954054824d044d 0x6ac365817304ca 0x6c50d806300ce) (w 0x4c423b879c82e7 0x155c29e881b03ea 0x89e00d86e90102 0x9443d9850509a1))) (q (q (w 0x99607887ed0f62 0x57c3d885050561 0x9443d986cb0492 0x5ce0b982650156) (w 0xdb409885ef0ed5 0x9446728b750f3a 0x1b2c0b9801b0dd2 0x6c09586e882e7)) (q (w 0x382095c1730caa 0x1582095c12b04a2 0x5ce38280e10f02 0x1b2c0b9846f0f49) (w 0x20403e41738256 0x1c1403ec01b0dd2 0x4ac23b879d0262 0x19e400d86e90d96))))) (q (q (q (q (w 0xde432a426584c6 0x142c3d88bc104ca 0x1b2c07081730f56 0x5ce3bd812b0e0a) (w 0x5cc38289d10ef5 0x1d0420341738256 0x14b415842658f1e 0x174c3b580870972)) (q (w 0x15b43c6873f0766 0x1c1441b80e109a2 0x1ec4108878f0e82 0xf5c32a801b0dd2) (w 0x1b2c095817304ca 0x5cc3a0878f17b2 0x304411387a481c3 0x1cfc03e81930ffe))) (q (q (w 0x2c400d86e90f1a 0x19e4250853f1072 0x16241f4407d81f6 0x89e250853f1072) (w 0x99432a807d01c1 0x5cc09587050d96 0x1f40eb871e80fb 0x1f2070c47500fb)) (q (w 0x854313407d8902 0x38403e8b3c8257 0x6c23f86b480fb 0x5ce163897081c3) (w 0x25cc163848f0735 0x99623c864483af 0x12ac2f68a251389 0x142c1b2854107a6)))) (q (q (q (w 0x191423986530826 0xd9c32b86430c9a 0x1414036426f8c9e 0x1b61b386570ca2) (w 0x191403684730ca5 0x11f413786590c9e 0xc34036c2650c8a 0x994237865284cb)) (q (w 0x1b42388ac884df 0x3ec62a863284e7 0x996132865284eb 0x13c2148c4ad0705) (w 0x12640d889750676 0x185c2fe84d31412 0xf4c26d85290c0e 0x264432c8505095a))) (q (q (w 0x190431a807d07b6 0x193c17486430c9a 0x5a430e41b18cae 0x1414504820d0376) (w 0xf5c07d86328377 0x13c2106c39f0756 0x25d2149c6570a0a 0xa4c31d820d0412)) (q (w 0x53c0dd863f0036 0x18d426584d31412 0x124c174864b0c82 0x190c2e982650362) (w 0x134429583650c9a 0x14141e986170c0e 0x193c13786510c7a 0x53e1b3865704e6))))))) (q (q (q (q (q (q (w 0xf5c13a8af70c7d 0x12ac5ad8649012e 0x14142688585029e 0x195c2e682fd0cb2) (w 0x9cc132863d0362 0x174c137865100da 0xd9c1b2864d0c86 0x7fc13d8140829f)) (q (w 0x12a420883590922 0x181c0d5820509a6 0x6ee1e985c70996 0x4c404c841514bd) (w 0xe400d80fb0c76 0x18e425581690376 0x11841eb8475029a 0x18f40d8814f1066))) (q (q (w 0x173432885d306ca 0x195c139864f04de 0x1934321826506ce 0x25641ac815c829f) (w 0x18fc26585db040a 0x53412884ab0072 0xd94419899108ea 0x9cc13785cd0ba6)) (q (w 0x190c13283670cae 0x28fa0a6c14f0c9a 0x85c643415d9662 0x1f41ed85290626) (w 0xbf4265820502ba 0x196428286510c9e 0x132a0aec4750cae 0x1964282815d0282)))) (q (q (q (w 0x177c31c415d8cae 0x6c600d863b0346 0x10440d888f30921 0xf4c303861709a6) (w 0x9cc327806d02ba 0x1414137814f04ca 0xd9c32b814d0cb2 0x4ec13a814082bb)) (q (w 0x25c0d5863907ae 0x2d6c25284750c92 0x12ac256807d1306 0x53432c850502ba) (w 0x9cc2e68265029e 0x1b417e826f0ca2 0xc9a036c3670cae 0xb342b7413b87b6))) (q (q (w 0x291403e414d82d2 0x57623986d8829f 0x2c4108852d110d 0x2dc30d80ee8363) (w 0x4a40b081030a32 0x1cdc3c28c11025e 0xdc411a8b9b02d2 0x2ea05bc0390036)) (q (w 0x2d41b3887b010e 0x1e640988c0f0cea 0xde43bb84710ca2 0x16c04881b517b2) (w 0x1ce401c801b0dca 0x6c2077c7a30f0e 0x165c040853d1036 0x6c37280fb0cea))))) (q (q (q (q (w 0x58639b87850072 0x4c4153868103e5 0x2ec04384710f32 0x58423988910eaa) (w 0xe400d86e50422 0x19420b0c7870e72 0x141464a8161132a 0xe438080ef11ce)) (q (w 0x1e8c3c38739031e 0x6c6128803882c3 0xdac126824b1711 0x1ea428287a70122) (w 0xe43d181610362 0x178c10380b682c3 0x19d404082270716 0x63c07e80fb0ca2))) (q (q (w 0x1cdc3c2801b0dca 0x141c3d482510e02 0x1ea4261803902c2 0x584242850708a6) (w 0x70a05bc7390f0e 0xf5c1cf83b5078a 0x2dc0b4804b08e6 0x5a437986fd0986)) (q (w 0x58601c8251016e 0x1d1204bc09707ad 0x77a0ddc7490a0a 0x44a104c123023a) (w 0xf5c17c8447034e 0x9340dd82090ba6 0xe41b38365043e 0x92c01c420d82c2)))) (q (q (q (w 0x69c03f827e842f 0x87c126821703be 0x1a6c200407f8072 0xc6452d85b90b62) (w 0x21c098802918be 0x2bcc23885691766 0xe400d805b06d6 0x141c1644217873e)) (q (w 0x155442a8c38844f 0x21c2468195055a 0x2ec3ca87a10262 0x99601c801b0dda) (w 0x9be23e830d0541 0x148c174877f04ca 0x1d243d78659125e 0x85c15d811d044e))) (q (q (w 0x5ac081827f062a 0xe400d80bb016e 0x83403f837506f2 0x9dc01c420d82c2) (w 0x12440514217841a 0x138c10b824d008e 0x58403f8039041a 0x1fe1eb80390496)) (q (w 0x1b9a106c3370eb9 0xe400d86ed0a0e 0x15ac2db8a5a842f 0x83c0db8cb8844f) (w 0x89c0f981f5040e 0x5a437886fb010e 0xde431e41b78262 0x1bf45ec86f9036e)))))) (q (q (q (q (q (w 0x1bfc022805b0de6 0xd9c05d41b782d2 0x1c0c23881b7044f 0x2e6c64a80450a0e) (w 0xe400d816100fe 0x1cf203fc0b702d2 0x3720b0c7490a0e 0x234c03980ad815a)) (q (w 0x141c3ca4073840e 0x20403640dd8f12 0x1e82132cbad036f 0xcc283826f0c46) (w 0x6c0d8821704ca 0xce03f803901fa 0x6c373850b0dd5 0x1cc2f141b18072))) (q (q (w 0x14dc1c5812f0252 0x1ce04080f30a76 0x1cc0f586c7125d 0x3cc1c5853d0a62) (w 0x3ec31e86630102 0x1bf4378804b01fa 0xcc5cd86fb0de6 0x5a408180390036)) (q (w 0xce03f80b702d6 0x4c4039c4710dfd 0x14f440d81f30253 0x18f4473821101e6) (w 0x63c01c80fd0122 0xcc03f80b702d2 0x2ef428287a0825f 0x4c4128809108e2)))) (q (q (q (w 0x4bc019801b03e6 0x3cc29e881b0072 0x154056416b80fe 0x11c45de81f50a36) (w 0x14dc0b4801b0926 0x3cc29e881b0a76 0x2dc0b181030066 0x1fc01c80fb0cf6)) (q (w 0x1e7c1ed841a80ab 0x11c401c801b177a 0x175c242805500fa 0xcc10880f30a7a) (w 0x58c10385210bba 0x40c0b5820f016e 0x156019807f0122 0xe428282510f29))) (q (q (w 0x2b40488790815b 0x4bc03f803300aa 0xcc048807e80ab 0x19642828656815b) (w 0x1b2081c03901fa 0x944081416381fa 0x4bc03f8055015a 0x94437640558072)) (q (w 0x6c04886eb0a0a 0x6c36880ad8072 0x2040b1412f8072 0x4bc02a808b0176) (w 0x2dc0b4807f0066 0x30f2019c0390036 0x24ec02ac7ef0f82 0x2de1fb8c2680ff))))) (q (q (q (q (w 0x58e37685050dd5 0x24408184af0102 0x2ea0b4c0390036 0x206c4d781f1036e) (w 0xe400d81930aaa 0xff412886d082d7 0x58a0f5c0390036 0xe400d81030bc6)) (q (w 0x2440b5821683e3 0x5ae01c80fd03e2 0x7c63d085070f35 0xe400d85ad0175) (w 0xd9c10f4207842e 0x83e0198207840e 0x7e65d181f914e9 0x12c13886a70471))) (q (q (w 0xcc13c81f904df 0x7740e882630356 0x6c128868d00de 0x2b4413742718072) (w 0x1bc458809b04e2 0x98c130868d03a2 0xe400d820f04a2 0x9be0ee81ab0066)) (q (w 0x7e401683e90095 0x74403788b10136 0x6c12882630d1a 0xe413b81dd0066) (w 0xcc103826f0312 0x4c4059842e840f 0x2ecc62f8265040a 0x9fc01489810b56)))) (q (q (q (w 0x93c126836b06f6 0x16c24981d108e2 0x77401c801b0122 0xd1c4dc40b3840e) (w 0x1bc23885cd0946 0x77c126868d03a2 0x81c0ee80390036 0xa74024426f8166)) (q (w 0x18c07d89b90c62 0x99c005806b00de 0x4640ee801b0d1a 0x12601c84710b9a) (w 0x2041088bbd0bed 0x6c0b58103015a 0x6c0b140ad8072 0x9941c641198072))) (q (q (w 0x6c056827f040a 0x2b601c8b790232 0x11c40d580330092 0x126059820704de) (w 0x11c402480ad03a1 0xe400d80b304de 0x81c0ee81ab0066 0x11c403f8bb28093)) (q (w 0x77c5c480b700b6 0x9dc0c481a715e6 0xcc01c801b0092 0xe62024c20703ba) (w 0xcc2fa407f876a 0x98c037807f031a 0x124128868d00d6 0x1fba024c0390036)))))))) (q (q (q (q (q (w 0x6d411c85751072 0x2b4551807c815b 0x173402480330232 0x4240ae40b387f2) (w 0x25445ec86610dba 0x2b437086d70dda 0x2cc02d822d01de 0x9e424280330036)) (q (w 0x11cc0e140ad8072 0x2f64527825f19ba 0x1bcc38486fd045a 0x9e40f080ad008a) (w 0x27c08c40458072 0x9fa04fc0910206 0xcc04f8039008a 0x6c13285f6808b))) (q (q (w 0x8b44c081310072 0x11413f801b045e 0x2b601c8033013e 0x155440d826503e5) (w 0x44c0988b79032e 0x9fc10280ad0232 0x6c04f8045049a 0x1e7a022c0330072)) (q (w 0x11c404fc7a10a0a 0xdac2388bb2815b 0x93412580ad0122 0x15c401c40b38072) (w 0x10945d940b78122 0x19cc225825f0922 0x11cc3a981091212 0x8e42ba8903016e)))) (q (q (q (w 0x1e645ec81b50eea 0x1e8437f86e30e6a 0x24402d84710f06 0x2cc01980390036) (w 0x11602280ad008a 0x1bfc12d81111281 0x6940d38bb30f32 0x1140b4873517b2)) (q (w 0xe423887830066 0x69c056cbb30496 0xe40228471034a 0x1b4431586608167) (w 0x2f64464824b04b6 0x1b8436b86e515e6 0x1140b480b30262 0xe400d84710066))) (q (q (w 0x1b74166815c8167 0x1b941108bd9087e 0xe400d86e10dae 0x92c38040b780b6) (w 0x3be01c8b8901de 0x92c5c78b2918bd 0x17ea014c0390052 0xf9c3578a4f09d2)) (q (w 0x10ec20884730052 0x242c02d83db00aa 0x3bc05681910aa6 0x6442a9890b016e) (w 0x69c24284710166 0xe40228169034a 0x14143d340298066 0x25c05d40558f52))))) (q (q (q (w 0xc0c1ed82a700fa 0x6c1bf82cd1652 0x12a403e405b8072 0x1fdc18983db012f) (w 0xecc2e980bb0286 0x83402d824507ae 0x21542eb859f08e6 0x154c2aa85591216)) (q (w 0x6c2e6809f0fde 0x6ec01981690092 0x1140d282090232 0x11c401480550072) (w 0x11623987268053 0x191400d82190db1 0x1141e0803912f2 0x116014803308e6))) (q (q (w 0x11602284730ea1 0xf5c07e82190c89 0xe4019801b0db2 0x532022c473008a) (w 0x19a412886f3016a 0xa401c87390e5e 0x21b404e4055808a 0x954527405b8ab2)) (w 0x98c130825d0b56 0xe4014803304a2 0x13b 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7896138809285666750528),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(11,9298194903193631940710),(13,1581239),(14,1080966727188471920),(15,133603213631566),(16,1089990971020664967),(17,2351296),(18,7505090787060779112545626662371378),(19,133603213631635),(20,1135039612953042991),(21,981884784526180375),(22,1117024659453255708),(25,128651517878315),(26,576519582752784426),(27,131955221250102),(28,1572993),(29,73148646198845036336513074),(30,9335169527061702992077),(33,1121499123901980838),(34,1085496161714421807),(35,15906717917),(36,128654873993263),(37,1117024661466521658),(39,878308042290372783),(40,8486430115490425069590),(42,596757829139659452143364702255),(43,100616656707630),(45,166590642864284),(46,117661637206151),(47,247616118444883903609112182790),(48,16107700336),(52,8966135553199758074039),(54,14429650968),(57,132503634231354),(58,70375925309487),(61,56630687948822),(62,1982578),(63,139102919475354),(65,544965794837241878),(66,12765628834200420999227),(68,100615380803631),(70,64987511238522682488291475),(71,1121499123834757255),(72,136905372213377),(75,124258908258418),(76,119857236893738),(77,1026919683100868776),(78,1085496164332085295),(81,1135039059909247105),(82,32438948700182),(83,8929210537655454359691),(87,532536),(92,38690238431659348105814095),(93,14362787926),(96,100617193595030),(97,1135039057962737692),(98,131956831207503),(99,1090001416650145997),(100,1139536064883122370),(101,69520097519281709098131498),(104,131952133808207),(106,481935193411280955),(107,12281454639),(108,968376736571383955),(109,1360214092266954763),(110,138554572284005),(111,1094477526070411414),(112,127005874454574),(113,8590467098),(114,15705383139),(115,8486344547653704138899),(116,14362820694),(117,13825630351),(118,7158178974346951868550),(120,2342938),(121,2342934),(122,35063091929836598069747738),(127,16174833770),(130,1288149354558177436),(131,1288079524898250777),(133,873792345753075846),(134,873796743799586950),(135,124804368777350),(138,9187442421843696558209),(139,136903090692231),(146,107214464712872),(148,8892168344948223369255),(149,8120705049),(151,1085456029539844150),(155,968389382498607239),(156,9150666030035837517881),(157,896306371617738378730550288463),(158,66196289524733063027941523),(159,119859653853248),(160,1116998272919207993),(162,532372856547274895651708911754),(163,55919534564749182701256838),(164,47834259308569),(165,3408064),(167,1017933926738837618),(168,26297162157928486757777430),(169,563013732679901276),(170,12618608887593540706386),(171,284756435391235138334423597062),(172,111230326070596810631381046),(173,1121496373512085558),(176,138554572824705),(178,576510784042360857),(179,19193585689),(183,2621505),(185,7505387883296789250697935456788507),(188,532502),(189,32946918352197635927457820),(190,139103053611036),(191,66528037625912),(192,1053944578930204810),(197,91282533493061179851931695),(198,119859250954267),(205,10552465457248419373120),(212,35737819299865),(215,1572886),(216,136355549028406),(219,118207700983831),(220,103367400792108542871592982),(222,4722852930459380867114),(224,968375087236817043),(226,8486470661088258408595),(230,1094477525197996179),(231,14698127513),(232,1089973376620331187),(233,1089987120515678387),(234,10552618576337483726927),(235,940943845723931660218104897634),(236,9150287690829002579996),(241,463918595878543415),(244,136353267703928),(245,10552677109386931986486),(246,94909310780768273616486447),(247,1950159254032228399),(248,1135039062928793702),(252,76473745663677369062719657),(253,1080977170065604742),(256,9298280497977985343516),(263,1135039063197229103),(265,13825998926),(267,138554572283958),(270,8634112156672665083962),(271,138555110064257),(272,8634112154473641828406),(273,3984978645766476480550),(275,16711598166),(276,1121529913448865973),(277,2351232),(280,1048598),(281,3506304),(283,1085497266058690729),(287,136355549028431),(298,3959767069),(306,100065759125527),(308,30239724191769),(309,1053947878403735599),(310,188022327492633),(318,5839044630),(328,563016481593237611),(332,1048602),(336,1135039061318180942),(346,69823878784448976383066262),(347,125357345972377),(349,9298239976027773534337),(352,1121502421832769696),(367,1058466323049865370),(369,990912328303599755),(371,1053955576194228362),(378,9335174031210683580598),(381,1121528264248836264),(383,10552618576337483726870),(384,68727060914268),(385,183623744045126),(386,131956832059494),(391,1121521666239357131),(404,990912328974688403),(408,75264635336085756714516649),(412,188022327492678),(416,599233709255209296722970951818),(420,1024065),(423,9150666023438097121409),(424,188022327492630),(426,1540278906820018198),(440,1425454),(445,1121502421899804825),(448,623997044361407791257462669479),(450,111829881506892948152139803),(451,3506368),(456,76171477315281164759916679),(457,72544035498877165318299690),(470,1117024662808698958),(481,1269888),(484,576524531696025650),(485,12765628834750780792858),(486,68727597850680),(487,157236001890329),(488,7158178969948368552070),(489,3383424),(494,16979853469),(502,819740904289173527),(509,157234122432534),(523,8590417949),(526,2343063),(527,8892371076208808763558),(529,139104932995265),(533,65),(535,252231818252861462),(538,8966176091094298321090),(545,130305953980587),(551,29058850871),(552,911200039874787763935364653120),(559,1117024664419311718),(581,76473745663674068514472104),(592,19193618461),(601,70373106712598),(607,1094495670428688586),(609,1139547610224804000),(611,1117027414004367540),(616,3539072),(621,3440768),(629,131953609793590),(630,3408000),(633,3473536),(634,8590147606),(635,113261912399926),(654,856725237389638869256136818714),(657,1026942225773822146),(658,4722884455657577693222),(660,576524531696156754),(661,3547451),(672,66528239034471),(675,9298212923639857995875),(677,599232500292500697545736077446),(679,163425616307353245215308726278),(680,1026942225773945026),(685,3547439),(686,157244793782331),(688,981870487854866479),(689,68727597850716),(690,70372704010266),(691,8486326530506415587462),(699,1089998668676251814),(700,1711436585998639196),(701,1035908187906162790),(704,76169411027718040785748122),(710,8486466157489234174016),(715,1288061932712206361),(716,133605830647955),(718,70374046384198),(719,3514703),(723,1080944184179867760),(725,810742502202245148),(731,3514711),(733,109412029908202684592807978),(737,3514715),(741,986403780672577675),(742,15705358563),(743,7342742365850772844723108072390698),(745,125358755643586),(747,3449191),(749,1116992773347090489),(751,70375656841263),(756,16980476117),(757,1859759),(760,8634112159971199967296),(761,925761),(763,25841342136342),(766,3449203),(770,136355885244595),(777,157236001693722),(782,1974318),(783,8590680093),(785,56628540203030),(786,1058448728716075162),(787,8120705080),(790,58639802162356030840946826),(791,9298023770806375309376),(819,20268302378),(834,819735405792378934),(838,102266796662930),(839,864759304283488283),(840,927821796849270862),(843,963870386016673874),(846,9150638968851158327395),(853,1053958323832209555),(856,133605831123122),(860,623997044361407791257462661287),(861,102816485294234),(864,819754099772031030),(870,8929210537655118545042),(871,29058670648),(918,86447051503473951885164656),(990,1139547061408899277),(991,117657945169943),(1007,3481959),(1014,3547423),(1019,108202661326189092844003375),(1024,8965991420966902775942),(1030,76472970769799892694384663),(1031,995401079087382592),(1037,3449143),(1039,3416379),(1044,864771402066083904),(1049,1139536064882999490),(1051,16980336800),(1052,3481903),(1059,14765744323),(1062,76473745650164369345388712),(1065,16980418780),(1066,3449175),(1069,3383639),(1077,3416445),(1078,3514655),(1084,8590581782),(1086,1139547611231699122),(1088,3416411),(1097,43435675926554),(1101,1135039057694302232),(1114,1035930179346415643),(1116,16711983288),(1124,8486484158686758821927),(1128,2028404384168011861222355525255174),(1132,32438411804694),(1133,9150639008432972570679),(1140,120960977158219),(1146,175929981149239),(1147,1292596318933803034),(1148,2176968032516785356826),(1150,9335151511563212128460),(1152,990912328639144083),(1153,3481963),(1155,1414193508872806426),(1157,3416427),(1162,120410617782426),(1164,8633918497494601515146),(1167,1026919682631098536),(1169,8412710711340798935190),(1175,136904500150466),(1182,1094477526070542490),(1185,1139547061408858332),(1186,120960977641674),(1195,157236001456153),(1198,1094498968963309715),(1209,13356005721448725102666),(1212,125358017364121),(1226,1139536063071002777),(1243,9187577558973266985127),(1245,1139544862318362829),(1256,8590680123),(1258,12765709907790410670109),(1259,599233709292125307270466224332),(1267,73148646126798443791212718),(1272,1558314196654506013),(1276,9335169527061367455956),(1278,1504258906229694538),(1280,8929215044004330766538),(1282,873796744135131270),(1288,8929066404873044705419),(1291,19193847863),(1292,138555110105300),(1294,8929066404872709161106),(1297,14765531293),(1299,29059186753),(1309,118211594469399),(1314,1094498968963571890),(1317,73450582456316567458594962),(1319,837768498281513018),(1322,1288079527045980215),(1325,1540294300586926102),(1326,9298276039463032750258),(1329,32438948847658),(1330,599232499111764944048062873734),(1331,2089335797133173826439968242941962),(1347,188022327492663),(1348,927843788289327131),(1349,1080966175620202523),(1355,564559297937638673671957897362),(1358,864790096045736000),(1359,113262583488576),(1360,824256600088977543),(1366,1080944184179867727),(1367,1099011912761753775),(1369,131955221282874),(1371,8634062630277010899082),(1372,968374537145409671),(1382,15369617521),(1384,1121502421899878560),(1385,1657391190910009447),(1401,8892199938323725557814),(1402,14698152093),(1404,19193782298),(1406,13208386729564038815782),(1423,9150639029324163661929),(1428,13355924648408021327914),(1433,1026942225505337501),(1441,8412557571359201657000),(1442,1026919682631073959),(1444,9298249016208954138736),(1447,9150404784419448447030),(1451,6715403041492127555638),(1455,68915671629080378624761991),(1463,968375087236694151),(1467,106115221553305),(1468,106114684625049),(1469,963876435344498711),(1476,1053941280395296874),(1479,927840490828922958),(1483,119857236893723),(1489,1139547611231748280),(1491,8486484121854260568154),(1494,117659959230487),(1497,1035926881885814886),(1505,8966144560948835467414),(1506,8590581786),(1515,1914089222441812010),(1516,1121521666239250592),(1521,16979828889),(1529,14698422429),(1530,131955221332032),(1532,1080983767806246939),(1534,792729753094307879),(1540,68916815340722098231640220),(1541,136903560445975),(1556,5302149146),(1560,9298240005716868702286),(1566,108203104088588605979025455),(1570,139103456207016),(1577,8855491099955487432747),(1578,563008783400951837),(1579,157235464855581),(1583,981883686357368922),(1588,86445796998759657125896270),(1653,1026941124584145049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577184 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c02a82371065 0x69c08e839f076a 0xe40148263013a 0xb340948222808f) (w 0x6c38086d10df2 0x26402280330072 0xe413182510066 0xa402384ff0896)) (q (w 0x1b9406a812e80ab 0xe400d81311192 0x158437f4099808a 0x16c0cb80990f32) (w 0x27e41eb84a90626 0x173421180490066 0x98c02a84f908e2 0xa4023803904a2))) (q (q (w 0xa402a84f90bd2 0x1b40b381ea808f 0x17dc2ac8bad10da 0xe407e801b032e) (w 0x236423888b480ab 0x16e036808100e6 0x16c05d841f0195 0xe40d3801b0262)) (q (w 0x954330405b824e 0x9e402a805b025e 0x98c023883701fa 0xcc01c801b04a2) (w 0xa604e8029008a 0xeb2022c3b5108d 0x141c3d14047847e 0x141c3bc40558f52)))) (q (q (q (w 0xf6424a809680b7 0xa410740738626 0x21f40728ba28133 0x1f40da8a62813b) (w 0x6d40588660813f 0xe400d823d0472 0x207c55980ad80fa 0x8b404e81930aa6)) (q (w 0x94401480490066 0x11f401c809904c6 0x1b0443e809e813b 0x6c04e8a4f188a) (w 0x98412880490066 0x27601c809904ba 0x30f204fc0330325 0x87437f843b090e))) (q (q (w 0x2b438187010da2 0x155440f890b0bae 0x21f403e809f0aa6 0xcc00d809d0b9a) (w 0x98c12880290092 0x952024c0390132 0x12c131802d0066 0x12401c809904a2)) (q (w 0xcc424540298052 0xd3a016c87d0976 0xce091811d0242 0xe4130825d069d) (w 0x26606882a08093 0x48c08e81210575 0x1c0c2838708813b 0xa9c18c8150813f))))) (q (q (q (q (w 0x4c43978227010e 0x1cd43938045036a 0x11dc23c816100fa 0x1bcc346846f0952) (w 0x4c146828f0052 0x21e01c801b0dae 0x21c237825102c1 0x21e32180290072)) (q (w 0x26202dc05b0efd 0x130a04cc02908f2 0xe400d82f507e2 0x26404384c2815b) (w 0x23e410288b88167 0x293c09881b5016a 0x1dcc3c1817d04a2 0x47409086e110a6))) (q (q (w 0x1f405981230536 0x6c04c8477015a 0x26604380290072 0xfd404e83b509fd) (w 0x21c04c8bd907ee 0xa2043c02908de 0x188c182409988ee 0x11e401c801b175a)) (q (w 0x21c04880990052 0x11e427b409986ce 0x1b9c01c801b0052 0x24401c801b0132) (w 0x11bc0144087810e 0x11bc13481b08123 0x142c32940998052 0xa404c865708de)))) (q (q (q (w 0x3fc39e4099810e 0x27621887450a16 0x6c4098847708bd 0x21c04880290132) (w 0x87c4ca8038810f 0xa404e80870066 0xa604383790122 0x11a019c0b111ed)) (q (w 0xdc4023c48108ea 0xa430e40878052 0x2660db87be8123 0xa404ec48106e1) (w 0x2b6381830d0dea 0x2ce27584810db1 0x19240c688f70b2d 0x6c36e866f0df2))) (q (q (w 0x11ec1b840b78072 0x130a068c0290197 0x9dc02780491172 0xdc40d181a104f6) (w 0x12601c825d0052 0x8ec03e81ab155d 0xf2c2e2852b120e 0x13ec1da8c5f016a)) (q (w 0x49413185ab073e 0x12045c780d11712 0x98412e802906e2 0x1340ce404f8072) (w 0x247c5a2800d000e 0xdc4240804f10a6 0x97413080490052 0x3d405b400d8072)))))) (q (q (q (q (q (w 0xe41288263172e 0xbfc1868c68809f 0xe4128826311ee 0xc4c5fe8150816b) (w 0xd0448a82a701d6 0x2d405588b51512 0x28044eb82dd0302 0x98400d80bb175a)) (q (w 0x108c068825104c6 0xde41ea848108fe 0xa41b8804915a2 0x6d401c800d06de) (w 0x2de25d836700fa 0x1f405b804f044d 0xde400d84ab0976 0x2e5c05a404f8072))) (q (q (w 0x1204131807d018e 0x13fc21180d111fa 0xd9c5d680bb07aa 0x6c0248ad1009e) (w 0xa41b8800d06f2 0x1bc34640498072 0x8b402481f9005a 0x98400d800d023a)) (q (w 0x34401c825104ba 0x360148371008e 0x6c00680910165 0x3601c802906e2) (w 0x94400684230159 0x11d4025402d8072 0xdc4128800d005a 0x1f2006c0390052)))) (q (q (q (w 0x264079402d94ba 0x126252807c808f 0x4d40b68c2911a1 0x7c402a82a1025a) (w 0x6cc23f847b0902 0x40411e823b035a 0x2c429d842f103e 0x934061809f0b2e)) (q (w 0x226c04c818304be 0x9fc1bd82050146 0x21c01c802906e2 0x3404880dd042e) (w 0x16c52280ba8097 0x12a4189808503c6 0x23dc11d807d0356 0x3ec100801b0162))) (q (q (w 0x1542f581f1010e 0x14ec440881f08f6 0xdc424082a101e6 0x3f410b80990052) (w 0x3404880390096 0x27c1b38114809f 0x2440258087009e 0x11fc0148371001a)) (q (w 0xaea025c02906e2 0x244006819f04b6 0xdc401c804b0342 0x11fc1b8404f8052) (w 0x8a202dc02900ab 0x67c15d808705f6 0x12c0d08091001a 0x16c01483710072))))) (q (q (q (q (w 0x27c01984a080b7 0x67c15d82170496 0x16c03e804f0186 0xe402581a1001a) (w 0x36048802906e2 0x341e140298456 0xe624081e88067 0x204025c00d0461)) (q (w 0x16e0068298809f 0x12a040c1cd00f9 0xa4438e40858116 0x187a043c7230e36) (w 0x2c7c3d14091801a 0x3a403480ba813f 0x2b6196807c8147 0x1f2059c4a300f9))) (q (q (w 0x124c26340b5894e 0x30e400807c816f 0x134a068c00d09ad 0x3426a40d5801a) (w 0x396195807c81bb 0x13ba075c33300f9 0x3427840ef801a 0x3fe0e4807c81eb)) (q (w 0x1f2080c49303a1 0x3425941038396 0x44624989f88213 0xf4a089c00d0b39) (w 0x342684115801a 0x49600684da8233 0x8ca094c00d09d9 0x34279412d801a)))) (q (q (q (w 0x4d6358807c825f 0x28020a1c00d09e9 0x124c4a1414d8926 0x576525807c82a3) (w 0x28420b0c49314c9 0x3429241638926 0x5ae249838082d3 0x2d220b6c00d0a51)) (q (w 0x342b2417d8926 0x65e5e1807c8323 0x2f120d1c4930d71 0x342ef41a5801a) (w 0x6b60068878834f 0x1f20d8c43500f9 0x124c06341b392ba 0xf6249803c818f))) (q (q (w 0x152a010c4930041 0xe4403e41b78926 0x29e24980a68377 0x1f20e1c59900f9) (w 0x341c941c9897e 0x73624989e68397 0x289a0e8c4930f79 0x124c2bb41dd801a)) (q (w 0x78649e807c83bf 0x62a0f1c4930681 0x340b2418b801a 0x2e600680b882cb) (w 0x6f201ac00d0069 0x3420b41bd801a 0x7e00f807c83d3 0xea012c4930049))))))) (q (q (q (q (q (q (w 0x37c03e403b8926 0x7ae2498a1c81bf 0xf22013c02700f9 0x3407141f1801a) (w 0x7ce24986cc81c7 0x74a0fcc00d13a1 0x1a403e41d38926 0x36006807480d3)) (q (w 0x1c4a03ac0a300f9 0x2ba03ec7190b9e 0x2b455b40a38416 0x37625680dc8403) (w 0x2f5a103c1bd0db1 0x1d54104c12f07b6 0x2e9c21d420d8ea6 0x6f60978903037a))) (q (q (w 0x262103c2070dc9 0x104c57e420f81fa 0x46e08d884c8423 0x32636b86e10191) (w 0x1bac06485630dd9 0x1b9a064c39f06ce 0x1bb4372829108ea 0x85e375825108f6)) (q (w 0x1b4c1b485db0c4d 0x85e1b386eb042e 0x1b7419482e30d09 0x57c0f542198122) (w 0x16c2ad80ab0326 0x86400283710232 0x198436b86e10ba6 0x189a064c2170192)))) (q (q (q (w 0x7a433041938282 0x532064c0c90da2 0xee40a64217928a 0x1b620a6c29d05b6) (w 0x112c0ac830d08fa 0x20cc0e881510dce 0x1b841bc837712f2 0x56608a85ed0dae)) (q (w 0x56431d80a1015d 0x1b7409685b714b6 0x1b4a050c0c90176 0x16dc52d80a1101a) (w 0x1b5c37086dd025a 0x18ea050c0c90176 0x54409580c712f2 0x32436b86e10dd6))) (q (q (w 0x302a0acc0a1076a 0x25e45d641d18192 0x1b840e88151018e 0x32405083b50dae) (w 0x9441fd86d083a3 0x4b40ac886d0da6 0x55a0acc1d10cc2 0xaa41a881df01b6)) (q (w 0x1b8c2db855b054a 0x1374096811904fa 0x1b6427f86e500f6 0xc3c17480c7029a) (w 0x85c0e88159125e 0x1a0c36f80a1076a 0x32405d86d70dc2 0xe64055814280f7))))) (q (q (q (q (w 0x24bc1d983510626 0x296c36e86e10dae 0x32405d812d0b6e 0x1b72050c0c91816) (w 0x1b842bc83a919d6 0xd2436980fd0dae 0x45430b8661175a 0x1bb405086eb0192)) (q (w 0xada03dc04b00f6 0x28603d86d70dc2 0x12b42bc817b01dd 0x2bcc24486e6818f) (w 0x3ec12d80ef04fe 0x185c06a80a10282 0xf3408a82050c0e 0x28603d84cd095a))) (q (q (w 0xde4064cbad0095 0x28605086eb06ce 0x1b4a06ac3670191 0xf141eb80fb0326) (w 0x28437680d50dd6 0x2843768be300f6 0x2154092407b80f6 0x2f605e80f08143)) (q (w 0x2ba059c3130165 0x288a06ac6d30282 0x32406a80db9666 0x1b4a06ac6d70dc2) (w 0x53607d81418856 0x3520abc3b711d1 0x56c36b86e1056e 0x1f7c09740d5829a)))) (q (q (q (w 0x70c0338196829b 0x2452033c15d029e 0x53c05685d30486 0x1b8403386d702b3) (w 0x57644986d882b7 0xd7c15c81b10b99 0x56c05686e10dae 0x5ee03c814282b7)) (q (w 0x2b41cc80ab02b6 0xa8c16b815c82b7 0x2d415282c3068e 0x1a14032806b06be) (w 0xb1c055804102b6 0x1b8436b81c90732 0x1b842a84041815a 0x1982020c0410dae))) (q (q (w 0x1e40f740658942 0x56e186878a80d7 0x1c820aec8f50dd9 0x21ac0944193810e) (w 0x72622682088387 0x48c08e842b1539 0x81405741d18242 0x7be0d386e083bf)) (q (w 0x48c23e81a71765 0x6c3708121023a 0xdc208ec09d03a2 0x474566412183de) (w 0x6c09041238f16 0x11c40ad412183a2 0x4743a881210f06 0x12a08ec12308ea)))))) (q (q (q (q (q (w 0x156c0c5412180f2 0x56e08e82a28247 0x174a0c5c11d1065 0x47449741a7823a) (w 0x4608e801083a3 0x26a003c11d000d 0x47415a409b823a 0x82608e8a9683df)) (q (w 0x2d7a10cc11d1685 0x474491421d823a 0x65e08e8196843f 0x247a111c11d1811) (w 0x4740d84227823a 0x8a608e85228363 0x33aa115c11d056d 0x47406d422d823a))) (q (q (w 0x19e08e806681b7 0x15420acc11d02b1 0x21405d411d823a 0x86c10e8042845f) (w 0xa04089411f823e 0x101210ec7250506 0x4c41408287029a 0x1ccc23a86b7029b)) (q (w 0x11f410e423188e2 0x53635b814d0e66 0x53210ec30d0e49 0x8c439d821d0902) (w 0xa040508338829b 0x4ac32040a1850a 0x1ca41b383690e86 0x1b5400d870b0142)))) (q (q (q (w 0x23c11340a1829a 0x22c0d7414d823e 0x23c00341af8da6 0x19144ab874a811f) (w 0xcbc04981ee843b 0x47c0474093838a 0x47e2218110811f 0x169a05cc0b90f41)) (q (w 0x4720e2c0cd019e 0x8c601983990026 0x2143b4423381d6 0x3d2119c6e70466) (w 0x50a07ac4ab0386 0x3d405a41c39516 0xed43d780eb0206 0x8cc0198399073e))) (q (q (w 0x285c37340b581d6 0x1c0c545819081eb 0x81407c80a88207 0x4c5028063015e) (w 0x6c38e80050016 0x5e20c8c1ab0206 0x40c07b871d0116 0x19da054c6e70152)) (q (w 0x6ac05440a5814a 0x2c0098a0500c6 0x2d408081db000a 0x1cb2031c7690322) (w 0x4b44368399076e 0x18e031806f0066 0x18a054c915034d 0xe62031c06f0462))))) (q (q (q (q (w 0x4c5028915043e 0x1bc01980050016 0x4bc41c866680df 0x71c04286e681ef) (w 0x18e03780630ed2 0x1aaa037c00d0f45 0xdc2080c48108f2 0x1c0c240847900de)) (q (w 0x314c07b406f8202 0xcc03782df06e2 0x18c48c41018902 0xb7c24081010016) (w 0x72a037c03300de 0x7bc049824902be 0x24e0c7806f0066 0x1dc2c083b51201))) (q (q (w 0xf3c37386530036 0x79404987690116 0x21b40d6807900e2 0xcc0378757025a) (w 0xdc43128ab680e3 0xcc037800b00e2 0x18400d80f480e3 0x21b4038832f0ed2)) (q (w 0x182038c063025a 0x73c05240618036 0x1c72049c0710e06 0x6d457a80fb0352) (w 0x24c32981c30dce 0x18437381b50116 0x1da405a80710e06 0x21b40b386528127)))) (q (q (q (w 0x752052c6e7025a 0x184052808d00ee 0x1d5c019812d10da 0xcbc031807100de) (w 0x28c38e40638126 0x594381406f849e 0x1be031877900de 0x194c04283690ed1)) (q (w 0x7e4381406f80de 0x1b9c0318779004e 0x2954381406f80de 0x4e406840718ef2) (w 0x1c41ee817d049e 0x16e442d87ed0c0e 0x1da43d68319150e 0x18c3bc836906f2))) (q (q (w 0x3e403780610dce 0x1c604c804a80df 0x18603780610149 0x18433b80910ef1) (w 0x2842a7406180c6 0x1de0508a6680df 0x65a046c0a1018d 0x93c33b4093838a)) (q (w 0x1b9c1b48653020e 0x286096886d0ef2 0x24e00d81210126 0xae40d885cd02b1) (w 0x24c056873d06be 0x1400180d302f6 0x36a049c0ab0126 0x282049c0930e7a)))))))) (q (q (q (q (q (q (q (w 0x2b405440a18036 0x1cf404980a10147 0x194c09587ac8127 0xd9c049871d06d2) (w 0x28600d8b7a8127 0x1c72052c045034d 0x2a6055801b01c6 0x159c0d585f303d9)) (q (w 0x4a440f847d08f2 0xbf400f80030152 0x12041b8801b0242 0x7a433240a988e6) (w 0x11e438d40b58dde 0xe7c1bf880f0602 0x6c38e82e10736 0x2a6054842b08e6))) (q (q (w 0x2c001812102c1 0xe240847d0152 0x33c170811d0735 0x3c0548003014e) (w 0x2e170839a8007 0xc4c05d83770d2d 0x2a60458140814f 0x2c1148003014d)) (q (w 0x48c08c40a7801e 0xb8405385cb05be 0x11f4001848106e2 0xcc007800b023a) (w 0x10e40c2806e8007 0x222005c2cd1652 0x2ca037c1ad00f2 0x11c40fd40898956)))) (q (q (q (w 0x90404b40a788fa 0x2ce085810f051a 0x1cba063c15f01ed 0xd43a482cd008a) (w 0x1a442d383db0392 0x11ec2408475002a 0x42c0af80b3018e 0x60200ac0a70af6)) (q (w 0x3dc00a847b030e 0xa9c089401582be 0x2ae40098014808b 0x13c36c4015828a) (w 0x2ce1558302814f 0x31e38980bf0ddd 0x33e33e81d90ced 0xd2068c19d06e1))) (q (q (w 0xdc2017c02f0062 0x6ac039403182e2 0xd609887f703ea 0x3ca031c0630b4d) (w 0x285c06a406b80d6 0x2ec096886d020a 0x34e04280e880e7 0x1bbc38d800d01c1)) (q (w 0x1c2006c4770856 0x1c3462b86650456 0x21b4369870f0dde 0x11f4215800d025a) (w 0x3860de820c801b 0x31a071c31302e5 0x31c1da80ab0736 0x3d4071807e81eb))))) (q (q (q (q (w 0x17f437780ab018e 0x3c40a5890b024a 0x21b423785f10e36 0x10ac391800d025a) (w 0x1c84569871c81c7 0x38c08a85ed0e32 0x442071c42b001a 0x1fc1da84ff0686)) (q (w 0x112c07880ab018e 0x4b4436872301c6 0x150438e40c78856 0x31c256871908de) (w 0x38e006842b0e42 0x2c42b1833b0119 0x17c40b680f1017e 0x45430b84ad01c6))) (q (q (w 0x1c543778721018e 0x34215812d10da 0x31e1bb815a811b 0x53a071c2f711f9) (w 0xc0568137021a 0x10ac09f40f58366 0x3a42c6814881ef 0xe640d8863f0626)) (q (w 0x2c433283b70456 0x2be4377870d0156 0x11e4096886d0e1e 0x3dc046842b001a) (w 0x19e07a806681f3 0x3d636981b30001 0x2c41cc83b70cc9 0x2b402d81018156)))) (q (q (q (w 0x55c33240ad8dde 0x3c405580b1008a 0x1bbc38780ad01d2 0x2b6096886d0e32) (w 0xe6c31f82d7018d 0xc4c07283b704da 0x2ac05881010cca 0x184c07a40c78e1a)) (q (w 0xc03380e9018e 0x4b443685b7015a 0x1bbc07b80f90b9a 0x34046842b0e1a) (w 0x19e10d81c0801b 0x8b2046c2050d9d 0xda404c40ad81fa 0x2641b480e8818f))) (q (q (w 0x6c368808b8116 0x3d6063804a81cb 0x6c36880d381a6 0x21b4069806481ef) (w 0x2fcc07b801b025a 0x21b42ae80e480cb 0x34e0c6812d0286 0x3cc00d808b01a9)) (q (w 0x194069812d10da 0x19a41db839680cb 0x2ac05f80b10e5e 0x33a045c28b051a) (w 0x5dc1b840b18456 0x34e0ba8370817f 0xdc2072c1a106e1 0x67c1b840f78332)))))) (q (q (q (q (q (w 0x3f62f5837081f3 0xdc2080c18f0acd 0x8241b8410382c6 0x41e0a38370820b) (w 0xdc2085caa106e1 0x2d5c1b8410d9572 0x39e0c780e6821f 0xdc2088c18f1231)) (q (w 0x63c0e64015802a 0x47631683708227 0xdc2090c13d06e1 0xe41b8401d803a) (w 0x48e1e883708073 0x32095c2c106e1 0x4ec38d400d80ca 0x1c8c38e870f0e26))) (q (q (w 0x19413541318e32 0xf601e80a4826f 0x296390862f0075 0x25ca02fc2f300bd) (w 0x4ee38d87230be2 0x10ac0c9413d8e3a 0x11e409b809c827f 0xc03141378856)) (q (w 0x10ac03280b480c7 0xd9c00640b58456 0x4dc032819a801b 0x1941c3886d0856) (w 0x3600680e9016a 0x1c9c379808b0349 0x8d4006c137001a 0x1e7c0e487b480cb)))) (q (q (q (w 0x27c46d80dc8117 0x181c37287a70f52 0x22c3d6409f822a 0xa440ae80868117) (w 0x2d6128800c810f 0x92408181d3156d 0x3206ec00d0d76 0x92c00640e9837e)) (q (w 0x2fe05f800c826f 0x32061c0c30019 0x91c00640cd819a 0x50e12c800c8283) (w 0x320a2c2490019 0xc400640ff81fe 0x34e069800c8063 0x320a3c24d0019))) (q (q (w 0x9040064149838e 0x55e12b800c8297 0x32040c0810019 0x86400641038206) (w 0x56e127800c82b3 0x320aec2530019 0x39c00640d981b2 0x5860dd800c81cf)) (q (w 0x32088c1110019 0x78400641138226 0x47608e800c82c7 0x320b2c2230019) (w 0x7400641218242 0x7e00f800c803b 0x32021c0430019 0x7ac00640df81be))))) (q (q (q (q (w 0x1a6034800c82cf 0x320b8c6bb0019 0x3b400641238246 0x5360a6800c81db) (w 0x32047c08f0019 0x24c0064027804e 0x2e032800a801b 0x48c06180eb012d)) (q (w 0x1c7409c80ae80cb 0x53c0a082008127 0x89402b80428187 0x1bb45a7849681d7) (w 0x1a743cf41398442 0x12b42a387a08283 0x23d437341418282 0x7243764087810e))) (q (q (w 0x184c03a414f8dc6 0x1d5a03ac6e7001a 0x5ce3cd87790b76 0x832054c0a90095) (w 0x1a3c07841759862 0x48a0bcc4e702ef 0x2a0a6c031029a 0x2f416683db0166)) (q (w 0x48c1978ab68017 0x32c06e40b3817e 0x5ee08180b3017b 0x4b418985b702a9) (w 0x2ec08180bf156e 0x27405e809d02f6 0xed408f839a817b 0x21e0438192823f)))) (q (q (q (w 0x4542be809f0116 0x1c5bc80468117 0x22c07b8007826e 0x17f408f81390c3a) (w 0x494189832510da 0xc455b81e3025a 0x140b3815f017e 0x11e081809d017a)) (q (w 0xda032c0d300c9 0x2ec096886d142e 0x11c04e80a30c3a 0x13fc071839a808f) (w 0x1c6a045c3b50c3a 0x2d40b7807d80fa 0x4bc48181150afa 0x11c04e80cb02be))) (q (q (w 0x3cc048802a817b 0x1dda015c12d10da 0x38e3ba877f0392 0x36c067c091019d) (w 0xc6450b813881b7 0x17f4096886d0176 0x2c404c4139824a 0x27c0a780f30122)) (q (w 0x38c096886d01b6 0x38c09c815f00c2 0x2f40af812300c2 0x33a030c0470196) (w 0x32c0af80e302b6 0x5e2dd80168133 0x1de2030c61d00c1 0x1c37340b181c6))))))) (q (q (q (q (q (q (w 0x4b443680310132 0x5c0b9400781ee 0x2c4003809f01c2 0x4bc481815f02ea) (w 0xac1f640078196 0x3ec096886d01e6 0x18430e8006802f 0x1e02380bd013a)) (q (w 0x41c13f8b77002d 0x59c0b88010802f 0x4600b80f901ca 0x4600881030099) (w 0x274008800502cd 0x1c4a003c047000e 0x27a008c16f02f2 0x4542be8039010e))) (q (q (w 0x21b408a857d0022 0x1c02380cb025a 0x3540488660800f 0x187400340118dba) (w 0x5e0878206800f 0x4dc05a814b0059 0xae05f85cd000e 0x1c4c189868f0a39)) (q (w 0x139c0a5842b012e 0x2742e6812d0b86 0x1c02380bf0056 0x1b7400b86ec805b) (w 0x52c50c8048802f 0x3407a80168093 0x2fc016809d02be 0x5a026c047000e)))) (q (q (q (w 0x57c0268093045e 0x11c04e802d0056 0x2a7a00bc61d017e 0x2fe403a402b8856) (w 0x173405a81430056 0x20a015c12d10da 0x275436c402d818e 0x13637286610dda)) (q (w 0x2de4036802d0dba 0x5c40ad814702ca 0x4b42e181450356 0x15f447a8450805b) (w 0x132030c1150bda 0x182026c6dd01aa 0x113c05d800d005a 0x4b42e1804d0232))) (q (q (w 0x414030871c805b 0x20402688f5005a 0x4542be809d02e2 0xac0a2812d0b86) (w 0x27401c80470196 0x1e30e8007002e 0x5e372814f0dcd 0x89a003c033000d)) (q (w 0xae01881370256 0x5c015820f0095 0x1c0af80b50c3a 0x27406e40178196) (w 0x1ca00bc0cb002e 0x5e003801706ce 0xb606180a10095 0x4b42e180710099))))) (q (q (q (q (w 0x34c015802d008f 0xae07e80cb013a 0x12c03c81970141 0x4dc0a3809b15a2) (w 0x5140828047028a 0x2d41bc802b0102 0x5c09b80cb013a 0x1f200bc033000e)) (q (w 0x10ac012402b8856 0x6e405c8798804b 0x2a2016c0b102ea 0x1c1b380bb002e) (w 0xf6c18c816c800f 0x5e3a9874d0eaa 0x512023c1f70345 0x5040f8404d82b2))) (q (q (w 0x43418981ab093a 0x34c059811f156e 0x28c09285fd06c2 0xda40364061800e) (w 0x22c05280af042a 0x5c40a280b70356 0x28c1b080610072 0xdf201cc0070036)) (q (w 0xa5c0a580650216 0x110c173833f02a2 0x173400383b50736 0x1860698ab70072) (w 0x184003801b027d 0x32c04e85cd00ca 0x140f1816080cb 0x1c069806100ca)))) (q (q (q (w 0x32c04e80390b9a 0x1fc302808a800b 0x140b18145027e 0x1600380cb0036) (w 0x1a409789030055 0x5741138057002a 0x1c2e6801b0296 0x57c00280cb013a)) (q (w 0x47200ac0d30062 0xae003809503be 0xac09181df01b1 0x6c097890300fa) (w 0x57c00280cb013a 0x122015c00701a6 0x1c01580ff026a 0xae00a80cb0b9a))) (q (q (w 0x5d201cc08d03f9 0x540158069061a 0x32c04e85cd02be 0x560028007003a) (w 0x6dc060802101a1 0x5640128057083a 0x55c0a281ab0292 0x4643f680050036)) (q (w 0x540b181250bfa 0x76065809d000e 0x4bc481842b0261 0x5400e801b02c6) (w 0x1c065809d000a 0x1d9c0058764800b 0x16dc481802d0162 0x1e4090886d0b3e)))))) (q (q (q (q (q (w 0x7fc0ba812d025e 0x9c10d811b00ce 0x534113815900a6 0x3ac065815f0062) (w 0x11c068400b800e 0xd9c0f981e3007e 0x5240ac81570312 0x560b180eb028a)) (q (w 0x5aa00ec1570099 0xe410289b703ce 0x860b18119015e 0x840ef81a30085) (w 0x7409789030262 0x3ac0058163002a 0x274003801b000a 0x154019861d0196))) (q (q (w 0x1b7462a8660800b 0x1e37286ed0db2 0x3ba005c2c7042d 0x5a200ac56300be) (w 0xbc00a81330032 0x4b4436804b01e2 0xd5200ac1150c2e 0x31c05d4019806a)) (q (w 0x12c096886d142e 0x6c5fa401d80f6 0x27f2010c42b003a 0x1fb4035400b8016) (w 0x5600a816c804b 0x10a013c4710041 0x3a404d8127044a 0x156c03c8101032a)))) (q (q (q (w 0xae0478119035a 0x5a016c00502ae 0x26ec055807f0956 0x1d2c10e81130316) (w 0xdd41bc836f03a2 0x4b4436802d06ce 0x14010801d08de 0x6ac01d4017804e)) (q (w 0x49c03b8203096a 0x1e40178059032a 0x4640d6805b0ab6 0x17c4391802b0306) (w 0x6c38a871b0e32 0x84c002846f00de 0x7400d8027002e 0x2c38840178042))) (q (q (w 0x2e387803d076a 0x2c015c68f0e25 0x1c8c096805b0b3e 0x52005c01b0e32) (w 0x12b4237871b0be2 0x1c5438c87210016 0x8400e801b0d16 0x10ac00b8027000a)) (q (w 0xaa00ac4790017 0x1e407388290006 0x45c00d804b01e2 0x11f4273812d10da) (w 0x35c005801d000a 0x44200bc01d000a 0xc41480ed019a 0x1c4a001c01b000a))))) (q (q (q (q (w 0x4040eb81ab070a 0x12c07880790156 0x185c096886d0036 0x242c09285fd022a) (w 0x4f42f880218252 0x45c002871d08fa 0x1c6c39181291216 0x2c00a84730036)) (q (w 0x1200ac017003a 0x5400e8119004a 0x5e23e800a802b 0xe00185f300c5) (w 0x4b4436801b02ed 0x8409d402589ce 0x1c4c2f880250e46 0x242c00d871b0e3a))) (q (q (w 0xc002842b0252 0x74005801708f2 0x49c1028b6e8007 0x1c6438e821102fe) (w 0x10ac00d87210e36 0x175c23c800300ba 0x740058017024a 0xe0058473002a)) (q (w 0x37a005c2a70031 0x3cc07880790156 0x5e01480158006 0x66322820b0db1) (w 0x10433080910db9 0x21436c401d81aa 0x9940d64021835a 0x9e369870f004b)))) (q (q (q (w 0x7600180250039 0x1b6400c82650211 0x1a00cc027003a 0x2ea003c04101aa) (w 0x5c00c8bad0042 0x18fc02786d2802f 0xc00b82fd003e 0x6605a80178856)) (q (w 0x4200ec0030361 0x6c036801d009e 0x11bc0624011802e 0x2e0058004803b) (w 0x206c42a85d7003a 0x14200ec3cf0a7a 0x175c005401f8036 0x14f4327881b10aa))) (q (q (w 0x1400f8a17003a 0x6c0088bad0176 0x11bc01b801708ee 0x12a002c0170036) (w 0x2e00b801b04ca 0x2c0d680071759 0x6c00280190006 0x29c3224005802e)) (q (w 0x1600b801b000a 0x2240a9400788fa 0x1b7400683a913e2 0x32400d804108e6) (w 0x198423c85cd0dca 0x1bb4094888101aa 0x1400380190016 0xe00b801b0006))))))))) (q (q (q (w 0x52002c1af0175 0x77400240078046 0xda400140058232 0xa002c007000a) (w 0xda40398005015a 0xe00280030036 0xa3400140058012 0x261448002800f)) (q (w 0xa005c00f0005 0xa2c001400d8026 0x345568726801f 0x160058003000a) (w 0x12a008c0330739 0x24003872b1476 0x1c00840098006 0x11c40024007801e))) (q (q (w 0x1cbc16680450e6a 0x11bc39c8009000e 0x160018727000a 0x285c21580010dad) (w 0x24096886d0696 0xc002800b001a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h6 h7 h8 h15 h16 h24 h31 h55 h59 h61 h79 h94 h95 h108 h111 h112 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577184 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1392 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3840⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1663 1) 34),(R u127 (R u119 Z2852 119) 127),Z3982⟩,⟨(R u18 (R u1 Z833 1) 18),Z1969,(R u63 Z3235 63),Z4060⟩,⟨Z1074,Z2281,Z3617,Z4141⟩⟩,⟨⟨(R u65 Z127 65),Z1427,Z2682,Z3880⟩,⟨(R u4 Z573 4),(R u98 Z1742 98),Z2948,Z4008⟩,⟨(R u82 Z912 82),Z2088,Z3328,Z4077⟩,⟨Z1213,Z2335,Z3688,Z4157⟩⟩,⟨⟨(R u65 Z238 65),(R u94 Z1478 94),(R u119 Z2729 119),Z3926⟩,⟨Z643,Z1796,Z3003,Z4026⟩,⟨Z963,(R u98 Z2148 98),Z3465,Z4098⟩,⟨Z1264,(R u112 Z2369 112),Z3738,Z1264⟩⟩,⟨⟨(R u1 Z426 1),(R u94 Z1541 94),Z2793,Z3944⟩,⟨(R (R (R Z695 u6 6) u16 16) u30 30),Z1893,(R u108 Z3113 108),Z4043⟩,⟨Z1025,(R u112 (R u108 Z2250 108) 112),Z3560,Z4116⟩,⟨(R u94 (R u82 Z1325 82) 94),Z2513,Z3803,(R u94 (R u82 Z1325 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1398,(R u119 Z2627 119),Z3860⟩,⟨(R u15 Z525 15),(R u98 (R u65 Z1689 65) 98),(R u40 Z2871 40),Z3986⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2006 u104 104) u111 111),(R u63 Z3268 63),Z4064⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z2299 u61 61),Z3632,Z4145⟩⟩,⟨⟨(R Z139 u68 68),Z1433,Z2693,Z3884⟩,⟨(R Z612 u68 68),Z1764,(R (R Z2964 u123 123) u125 125),Z4013⟩,⟨Z922,Z2094,Z3337,Z4081⟩,⟨(R Z1231 u72 72),Z2339,Z3697,Z4161⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1499 u95 95) u125 125),(R Z2751 u125 125),Z3930⟩,⟨Z653,Z1854,Z3016,Z4030⟩,⟨Z969,(R u98 Z2160 98),Z3495,Z4102⟩,⟨Z1274,(R u63 Z2394 63),Z3756,Z1274⟩⟩,⟨⟨(R u65 Z447 65),(R u94 Z1552 94),Z2801,Z3948⟩,⟨(R u15 Z737 15),Z1905,Z3188,Z4047⟩,⟨Z1038,(R u112 (R u108 Z2256 108) 112),Z3577,Z4120⟩,⟨Z1341,(R u34 (R u18 Z2551 18) 34),Z3817,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1404,Z2647,Z3864⟩,⟨Z548,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z2911 u104 104) u128 128),Z3994⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R u40 (R Z2032 u36 36) 40) u48 48),(R Z3290 u48 48),Z4068⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2309,Z3641,Z4149⟩⟩,⟨⟨(R u1 Z212 1),Z1441,Z2700,Z3892⟩,⟨(R u15 Z621 15),Z1777,Z2969,Z4017⟩,⟨Z935,Z2106,Z3434,Z4090⟩,⟨Z1242,(R u112 Z2356 112),Z3718,Z4165⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R u94 Z1530 94),Z2761,Z3935⟩,⟨(R Z665 u79 79),Z1868,Z3089,Z4034⟩,⟨(R u82 Z997 82),(R (R Z2193 u44 44) u59 59),Z3536,Z4107⟩,⟨Z1283,(R u63 (R u15 Z2401 15) 63),Z3774,Z1283⟩⟩,⟨⟨Z455,(R (R (R Z1629 u16 16) u30 30) u31 31),(R u127 (R u119 Z2837 119) 127),Z3954⟩,⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31),(R u40 (R u34 Z1917 34) 40),(R (R Z3200 u30 30) u61 61),Z4051⟩,⟨Z1051,(R u112 (R u108 Z2262 108) 112),Z3591,Z4125⟩,⟨(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3828,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1421,Z2665,Z3874⟩,⟨(R Z560 u79 79),(R u98 Z1736 98),(R (R Z2934 u59 59) u61 61),Z3998⟩,⟨(R u82 Z906 82),Z2076,Z3323,Z4073⟩,⟨(R u119 Z1159 119),(R (R Z2325 u111 111) u125 125),Z3670,Z4153⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2721 u55 55) u61 61),Z3922⟩,⟨(R u15 Z631 15),Z1792,Z2978,Z4021⟩,⟨Z951,Z2115,Z3460,Z4094⟩,⟨Z1256,Z2363,Z3724,Z1256⟩⟩,⟨⟨(R u1 Z417 1),(R u94 Z1536 94),Z2779,Z3939⟩,⟨Z671,Z1882,(R (R Z3095 u44 44) u59 59),Z4038⟩,⟨(R u82 Z1009 82),(R u108 Z2200 108),Z3542,Z4111⟩,⟨(R u18 Z1297 18),Z2488,Z3789,(R u18 Z1297 18)⟩⟩,⟨⟨Z512,(R u94 Z1644 94),(R u127 (R u119 Z2846 119) 127),Z3958⟩,⟨(R u112 Z816 112),(R u98 Z1948 98),(R u94 Z3221 94),Z4055⟩,⟨Z1069,(R u112 (R u108 Z2268 108) 112),Z3596,Z4129⟩,⟨Z1370,Z2594,Z3833,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1393 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R u15 Z519 15),(R u34 (R u1 Z1666 1) 34),(R u119 Z2855 119),Z3983⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1984 u7 7) u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4061⟩,⟨Z1076,Z2283,Z3618,Z4142⟩⟩,⟨⟨(R u65 Z128 65),Z1428,Z2690,Z3881⟩,⟨(R (R Z588 u16 16) u44 44),(R u98 (R Z1745 u66 66) 98),(R (R Z2959 u123 123) u125 125),Z4009⟩,⟨(R u82 Z914 82),Z2089,Z3331,Z4078⟩,⟨Z1217,Z2336,Z3689,Z4158⟩⟩,⟨⟨(R u65 Z239 65),(R u94 Z1479 94),Z2736,Z3927⟩,⟨Z650,(R u108 (R u98 Z1827 98) 108),Z3004,Z4027⟩,⟨Z965,(R u98 Z2151 98),Z3467,Z4099⟩,⟨Z1265,(R u112 Z2370 112),Z3739,Z1265⟩⟩,⟨⟨(R u65 Z440 65),(R u94 Z1542 94),Z2794,Z3945⟩,⟨(R (R (R Z697 u6 6) u16 16) u30 30),Z1898,(R u108 Z3117 108),Z4044⟩,⟨Z1027,(R u108 Z2252 108),Z3572,Z4117⟩,⟨(R u82 Z1329 82),Z2537,Z3805,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1400,(R u119 Z2632 119),Z3861⟩,⟨(R u15 Z531 15),(R u98 (R u65 Z1692 65) 98),(R (R Z2881 u24 24) u55 55),Z3987⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 (R u8 Z2015 8) 40),(R u63 Z3269 63),Z4065⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2300 u61 61),Z3633,Z4146⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1437,Z2696,Z3885⟩,⟨Z618,Z1765,Z2965,Z4014⟩,⟨Z924,Z2096,Z3339,Z4082⟩,⟨Z1235,Z2348,Z3704,Z4162⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),(R u94 Z1527 94),Z2753,Z3932⟩,⟨Z654,Z1860,Z3017,Z4031⟩,⟨Z970,Z2170,Z3496,Z4103⟩,⟨Z1277,(R u63 Z2396 63),Z3763,Z1277⟩⟩,⟨⟨(R u65 Z449 65),Z1606,Z2802,Z3949⟩,⟨(R (R (R u15 (R Z745 u7 7) 15) u16 16) u31 31),(R u40 (R u34 Z1906 34) 40),Z3191,Z4048⟩,⟨Z1039,(R u108 Z2257 108),Z3578,Z4121⟩,⟨Z1343,(R u34 (R u18 Z2557 18) 34),Z3823,Z1343⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1406,Z2652,Z3866⟩,⟨Z554,(R u98 Z1731 98),Z2912,Z3995⟩,⟨(R u82 Z901 82),Z2064,Z3317,Z4069⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2320,Z3644,Z4150⟩⟩,⟨⟨(R u1 Z213 1),Z1446,Z2707,Z3918⟩,⟨(R u15 Z622 15),Z1779,Z2971,Z4018⟩,⟨Z936,Z2109,Z3439,Z4091⟩,⟨Z1247,(R u112 Z2357 112),Z3719,Z4166⟩⟩,⟨⟨Z406,(R u94 Z1533 94),Z2762,Z3936⟩,⟨(R Z666 u79 79),Z1872,(R (R Z3092 u44 44) u59 59),Z4035⟩,⟨(R u82 Z998 82),(R (R Z2195 u44 44) u59 59),Z3538,Z4108⟩,⟨Z1285,(R u63 (R u15 Z2402 15) 63),Z3784,Z1285⟩⟩,⟨⟨Z460,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31),(R u127 (R u119 Z2840 119) 127),Z3955⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31),(R u34 Z1922 34),(R (R Z3201 u30 30) u61 61),Z4052⟩,⟨Z1058,(R u108 Z2265 108),Z3593,Z4126⟩,⟨(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3829,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1424,(R Z2673 u36 36),Z3875⟩,⟨(R Z561 u79 79),(R u98 Z1737 98),(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨(R u82 Z907 82),Z2077,Z3324,Z4074⟩,⟨(R u119 Z1162 119),(R (R Z2326 u111 111) u125 125),Z3683,Z4154⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2722 u55 55) u61 61),Z3923⟩,⟨(R u15 Z632 15),Z1793,Z2992,Z4022⟩,⟨Z952,(R u34 Z2122 34),Z3462,Z4095⟩,⟨Z1259,Z2364,Z3733,Z1259⟩⟩,⟨⟨(R u1 Z420 1),(R u94 Z1538 94),Z2781,Z3941⟩,⟨Z678,Z1886,(R (R Z3096 u44 44) u59 59),Z4039⟩,⟨(R u82 Z1011 82),(R u108 Z2205 108),Z3543,Z4112⟩,⟨(R u82 Z1316 82),Z2499,Z3791,(R u82 Z1316 82)⟩⟩,⟨⟨(R u15 Z513 15),(R u94 Z1646 94),(R u127 (R u119 Z2847 119) 127),Z3959⟩,⟨(R u112 Z819 112),(R Z1955 u104 104),(R u94 Z3222 94),Z4057⟩,⟨Z1070,(R u108 Z2269 108),Z3613,Z4130⟩,⟨Z1381,Z2598,Z3835,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1394,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z521,(R u34 (R u1 Z1668 1) 34),Z2859,Z3984⟩,⟨(R u18 (R u1 Z838 1) 18),(R u119 Z1996 119),(R u63 Z3265 63),Z4062⟩,⟨(R u18 Z1083 18),Z2294,Z3619,Z4143⟩⟩,⟨⟨(R u65 Z129 65),Z1429,Z2691,Z3882⟩,⟨(R u108 Z598 108),Z1746,(R (R Z2960 u123 123) u125 125),Z4010⟩,⟨(R u82 (R Z916 u66 66) 82),Z2091,Z3333,Z4079⟩,⟨Z1223,Z2337,Z3690,Z4159⟩⟩,⟨⟨Z244,(R u94 Z1481 94),(R u119 Z2738 119),Z3928⟩,⟨Z651,(R u108 (R u98 Z1839 98) 108),Z3012,Z4028⟩,⟨Z966,(R u108 (R u98 Z2154 98) 108),Z3488,Z4100⟩,⟨Z1268,(R u112 Z2371 112),Z3741,Z1268⟩⟩,⟨⟨(R u65 Z443 65),(R u94 Z1547 94),Z2795,Z3946⟩,⟨(R u94 Z700 94),Z1899,(R (R Z3119 u123 123) u128 128),Z4045⟩,⟨Z1032,(R u112 (R u108 Z2254 108) 112),Z3574,Z4118⟩,⟨(R u94 (R u82 Z1331 82) 94),Z2538,Z3806,(R u94 (R u82 Z1331 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1401,(R u119 Z2633 119),Z3862⟩,⟨Z542,(R u98 (R u65 Z1694 65) 98),(R u119 Z2886 119),Z3988⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u8 Z2021 8) 40),(R u63 Z3271 63),Z4066⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2302 u61 61),Z3635,Z4147⟩⟩,⟨⟨Z194,Z1438,Z2697,Z3886⟩,⟨(R u15 Z619 15),Z1766,Z2966,Z4015⟩,⟨Z926,Z2102,Z3341,Z4083⟩,⟨Z1236,Z2349,Z3706,Z4163⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u94 Z1528 94),Z2755,Z3933⟩,⟨Z663,Z1866,Z3071,Z4032⟩,⟨(R u18 Z972 18),Z2185,Z3521,Z4104⟩,⟨Z1280,(R u63 (R u15 Z2398 15) 63),Z3765,Z1280⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),Z2804,Z3950⟩,⟨(R (R u15 (R Z746 u7 7) 15) u16 16),(R u34 Z1910 34),(R Z3198 u61 61),Z4049⟩,⟨Z1043,(R u108 Z2259 108),Z3579,Z4122⟩,⟨Z1355,(R u34 (R u18 Z2560 18) 34),Z3826,Z1355⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1413,Z2654,Z3868⟩,⟨Z558,(R u98 Z1732 98),Z2932,Z3996⟩,⟨(R u82 Z902 82),Z2065,Z3318,Z4071⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R Z2323 u111 111) u125 125),Z3665,Z4151⟩⟩,⟨⟨(R (R Z218 u6 6) u7 7),Z1447,Z2710,Z3920⟩,⟨Z628,Z1780,Z2972,Z4019⟩,⟨Z937,Z2112,Z3449,Z4092⟩,⟨Z1248,(R u112 Z2358 112),Z3721,Z4167⟩⟩,⟨⟨(R u1 Z414 1),(R u94 Z1534 94),Z2767,Z3937⟩,⟨(R Z667 u79 79),Z1874,(R Z3093 u59 59),Z4036⟩,⟨(R u82 Z1000 82),(R Z2196 u59 59),Z3539,Z4109⟩,⟨Z1286,(R u112 (R u108 Z2474 108) 112),Z3786,Z1286⟩⟩,⟨⟨Z472,(R (R (R Z1631 u16 16) u24 24) u31 31),(R u127 (R u119 Z2841 119) 127),Z3956⟩,⟨(R (R u15 (R Z750 u7 7) 15) u31 31),(R u98 Z1936 98),(R (R Z3202 u30 30) u61 61),Z4053⟩,⟨Z1063,(R u112 (R u108 Z2266 108) 112),Z3594,Z4127⟩,⟨(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3830,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1425,Z2678,Z3876⟩,⟨(R Z563 u79 79),(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),Z4006⟩,⟨(R u82 Z909 82),Z2080,Z3325,Z4075⟩,⟨(R Z1176 u95 95),(R (R Z2328 u111 111) u125 125),Z3684,Z4155⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨(R u15 Z633 15),Z1794,Z2995,Z4023⟩,⟨Z960,(R u34 Z2134 34),Z3463,Z4096⟩,⟨Z1260,(R u112 Z2367 112),Z3735,Z1260⟩⟩,⟨⟨(R u1 Z423 1),(R u94 Z1539 94),Z2787,Z3942⟩,⟨(R (R (R Z692 u6 6) u16 16) u30 30),Z1887,(R u108 Z3111 108),Z4040⟩,⟨(R Z1021 u68 68),Z2211,Z3553,Z4113⟩,⟨(R u94 (R u82 Z1319 82) 94),Z2511,Z3800,(R u94 (R u82 Z1319 82) 94)⟩⟩,⟨⟨Z516,Z1649,(R u127 (R u119 Z2849 119) 127),Z3960⟩,⟨(R u112 Z822 112),Z1958,(R u94 Z3223 94),Z4058⟩,⟨Z1071,(R u108 Z2273 108),Z3614,Z4131⟩,⟨(R (R Z1389 u95 95) u123 123),Z2610,Z3837,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1397,(R u119 Z2621 119),Z3858⟩,⟨Z522,(R u34 (R u1 Z1669 1) 34),Z2870,Z3985⟩,⟨(R u18 (R u1 Z840 1) 18),(R u119 Z2000 119),(R u63 Z3266 63),Z4063⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2297 u61 61),Z3620,Z4144⟩⟩,⟨⟨(R u65 Z130 65),Z1432,Z2692,Z3883⟩,⟨(R u108 Z610 108),Z1763,(R (R Z2961 u123 123) u125 125),Z4012⟩,⟨Z917,Z2093,Z3335,Z4080⟩,⟨Z1226,Z2338,Z3694,Z4160⟩⟩,⟨⟨Z283,Z1490,(R u119 Z2739 119),Z3929⟩,⟨Z652,Z1852,Z3015,Z4029⟩,⟨Z967,(R u108 (R u98 Z2157 98) 108),Z3493,Z4101⟩,⟨Z1273,Z2380,Z3745,Z1273⟩⟩,⟨⟨(R u65 Z446 65),(R u94 Z1551 94),Z2799,Z3947⟩,⟨Z719,Z1901,Z3177,Z4046⟩,⟨Z1037,(R u112 (R u108 Z2255 108) 112),Z3575,Z4119⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2539,Z3809,(R u94 (R u82 Z1332 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1402,(R Z2644 u123 123),Z3863⟩,⟨Z546,(R u98 (R u65 Z1695 65) 98),(R u119 Z2892 119),Z3992⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u8 Z2027 8) 40),(R u63 Z3273 63),Z4067⟩,⟨Z1129,Z2307,Z3639,Z4148⟩⟩,⟨⟨(R u1 Z211 1),Z1439,Z2699,Z3891⟩,⟨(R u15 Z620 15),(R Z1768 u36 36),Z2968,Z4016⟩,⟨Z934,Z2103,Z3363,Z4084⟩,⟨Z1239,(R Z2351 u48 48),Z3716,Z4164⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R u94 Z1529 94),Z2757,Z3934⟩,⟨Z664,Z1867,Z3082,Z4033⟩,⟨(R u18 Z985 18),(R (R Z2191 u44 44) u59 59),Z3524,Z4106⟩,⟨Z1282,(R u63 Z2399 63),Z3773,Z1282⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z1628 u24 24) u30 30) u31 31),(R u127 (R u119 Z2834 119) 127),Z3951⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R u40 (R u34 Z1916 34) 40),(R (R Z3199 u30 30) u61 61),Z4050⟩,⟨Z1044,(R u112 (R u108 Z2261 108) 112),Z3589,Z4123⟩,⟨(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3827,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z1414,Z2656,Z3873⟩,⟨(R Z559 u79 79),(R u98 Z1735 98),(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨(R u82 Z903 82),Z2067,Z3321,Z4072⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2324 u111 111),Z3668,Z4152⟩⟩,⟨⟨(R u65 Z221 65),Z1464,Z2719,Z3921⟩,⟨(R u15 Z630 15),Z1790,Z2977,Z4020⟩,⟨Z948,Z2114,Z3452,Z4093⟩,⟨Z1251,(R u112 Z2359 112),Z3722,Z1251⟩⟩,⟨⟨(R u1 Z415 1),(R u94 Z1535 94),Z2768,Z3938⟩,⟨(R Z668 u79 79),Z1880,(R (R Z3094 u44 44) u59 59),Z4037⟩,⟨(R u82 Z1007 82),(R u108 Z2198 108),Z3540,Z4110⟩,⟨(R u18 Z1290 18),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3787,(R u18 Z1290 18)⟩⟩,⟨⟨Z486,(R u94 Z1643 94),(R u127 (R u119 Z2843 119) 127),Z3957⟩,⟨Z815,(R u98 Z1937 98),Z3220,Z4054⟩,⟨Z1064,(R u112 (R u108 Z2267 108) 112),Z3595,Z4128⟩,⟨Z1369,(R u98 (R u82 Z2587 82) 98),Z3832,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1426,Z2680,Z3877⟩,⟨Z565,(R u98 Z1740 98),Z2947,Z4007⟩,⟨(R u82 Z910 82),Z2083,Z3327,Z4076⟩,⟨Z1210,Z2329,Z3686,Z4156⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1473 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z3925⟩,⟨(R u15 Z634 15),Z1795,Z2998,Z4024⟩,⟨Z961,(R u108 (R u98 Z2145 98) 108),Z3464,Z4097⟩,⟨Z1262,(R u112 Z2368 112),Z3737,Z1262⟩⟩,⟨⟨(R u1 Z424 1),(R u94 Z1540 94),Z2789,Z3943⟩,⟨(R (R Z693 u6 6) u16 16),Z1892,Z3112,Z4042⟩,⟨Z1023,(R (R Z2222 u111 111) u123 123),Z3559,Z4114⟩,⟨(R u82 Z1323 82),Z2512,Z3801,(R u82 Z1323 82)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z1657 u95 95) u128 128),(R u127 (R u119 Z2850 119) 127),Z3981⟩,⟨(R (R Z824 u72 72) u79 79),(R u40 Z1959 40),(R (R Z3224 u125 125) u128 128),Z4059⟩,⟨Z1072,Z2276,Z3616,Z4132⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3839,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
