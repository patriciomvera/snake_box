import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2569732 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115557073053) (lf 3162371) (lf 141838208024582)) (node (lf 963870385950048390) (lf 63227757764691) (lf 3391869) (lf 963870385950048390)) (node (lf 1908905) (lf 8389369933) (lf 136352327729216) (lf 1908905)) (node (lf 1482805) (lf 16040943847) (lf 1482805) (lf 1482805))) (node (node (lf 900812294115631238) (lf 1745097) (lf 3457327) (lf 900812294115631238)) (node (lf 12550643867) (lf 14295916693) (lf 136349106503696) (lf 12550643867)) (node (lf 129204361715851) (lf 133606435250403) (lf 129204361715851) (lf 129204361715851)) (node (lf 12282380454) (lf 68727597867123) (lf 12282380454) (lf 12282380454))) (node (node (lf 79174434898054) (lf 14564270279) (lf 3359055) (lf 79174434898054)) (node (lf 106113677893785) (lf 5973401685) (lf 105563585773596) (lf 106113677893785)) (node (lf 1360112928808026126) (lf 1621361843598065704) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1414163272303001642) (lf 2039929) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 99516339658901) (lf 5167996941) (lf 3457383) (lf 99516339658901)) (node (lf 100616656707719) (lf 136903761928345) (lf 117659958689846) (lf 100616656707719)) (node (lf 32439284424723) (lf 1071986469458690218) (lf 32439284424723) (lf 32439284424723)) (node (lf 68723570860061) (lf 139104664527069) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 9799024774) (lf 139100905906333) (lf 3482023) (lf 9799024774)) (node (lf 119307817394325) (lf 133605092925651) (lf 3408255) (lf 119307817394325)) (node (lf 58827026571307) (lf 16980353229) (lf 136353804124246) (lf 58827026571307)) (node (lf 16443154611) (lf 1990771) (lf 16443154611) (lf 16443154611))) (node (node (lf 11476770955) (lf 5839069255) (lf 3359031) (lf 11476770955)) (node (lf 1286173) (lf 14832803989) (lf 100065759117336) (lf 1286173)) (node (lf 1053944578930204810) (lf 57731273482311) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 35737953558581) (lf 136905641320661) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 1812127763) (lf 15638077641) (lf 3359063) (lf 1812127763)) (node (lf 105563922071696) (lf 66526426882073) (lf 136349911810076) (lf 105563922071696)) (node (lf 1071952929991475342) (lf 136904835915977) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103916399648923) (lf 13872528070710125199448) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 47832447000599) (lf 15906611405) (lf 3342701) (lf 47832447000599)) (node (lf 127005875364007) (lf 14832787611) (lf 136351656640566) (lf 127005875364007)) (node (lf 102816619602099) (lf 1639378441399271468) (lf 102816619602099) (lf 102816619602099)) (node (lf 68723839311901) (lf 139104597409980) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 10134610055) (lf 1441222253865304120) (lf 3293453) (lf 10134610055)) (node (lf 972865490711134344) (lf 133605092909203) (lf 3539327) (lf 972865490711134344)) (node (lf 58827026554891) (lf 1135028616360984732) (lf 136354877866086) (lf 58827026554891)) (node (lf 1499191) (lf 1666395641519685682) (lf 1499191) (lf 1499191))) (node (node (lf 13624369291) (lf 127008023060679) (lf 3375425) (lf 13624369291)) (node (lf 121508719763613) (lf 1540279456911474710) (lf 126454038577176) (lf 121508719763613)) (node (lf 12684992683) (lf 1612345298024710182) (lf 12684992683) (lf 12684992683)) (node (lf 66524279136281) (lf 139104933028053) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 12013707411) (lf 7181279307) (lf 3375457) (lf 12013707411)) (node (lf 1482925) (lf 5973286937) (lf 1523770) (lf 1482925)) (node (lf 1433745) (lf 136904835670185) (lf 1433745) (lf 1433745)) (node (lf 103366643761306) (lf 16712106200) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 118207768879251) (lf 183623811153990) (lf 3309941) (lf 118207768879251)) (node (lf 1035927981128999046) (lf 122060556353738) (lf 128655343566906) (lf 1035927981128999046)) (node (lf 133602810945683) (lf 139104127639757) (lf 133602810945683) (lf 133602810945683)) (node (lf 139101174472891) (lf 1958111) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 84122371432583) (lf 12953559201) (lf 3195173) (lf 84122371432583)) (node (lf 1270030489893355530) (lf 7852433491) (lf 105562780467216) (lf 1270030489893355530)) (node (lf 129205167038635) (lf 193522637144144) (lf 136355683172466) (lf 129205167038635)) (node (lf 1396146674501828630) (lf 134156727894194) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 918828891648401546) (lf 117661167575174) (lf 3547567) (lf 918828891648401546)) (node (lf 8117414157133615939732) (lf 999917878962176150) (lf 138548666662936) (lf 8117414157133615939732)) (node (lf 1941677) (lf 1071984270166769830) (lf 1941677) (lf 1941677)) (node (lf 66524816023593) (lf 1135043461982863540) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 12013756563) (lf 128656552321162) (lf 3514795) (lf 12013756563)) (node (lf 56628540203047) (lf 136903762043081) (lf 1917034) (lf 56628540203047)) (node (lf 1384593) (lf 1630361895557480490) (lf 1384593) (lf 1384593)) (node (lf 35738222026797) (lf 68727329235005) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 118209782145171) (lf 663629) (lf 3449251) (lf 118209782145171)) (node (lf 7046897705) (lf 122059885199514) (lf 117660629778496) (lf 7046897705)) (node (lf 133603213598867) (lf 139104127393965) (lf 133603213598867) (lf 133603213598867)) (node (lf 139100906021037) (lf 8658067521) (lf 139100906021037) (lf 139100906021037))))) (node (node (node (node (lf 1138823) (lf 139101174472877) (lf 3187075) (lf 1138823)) (node (lf 1253401) (lf 63227757748243) (lf 3416479) (lf 1253401)) (node (lf 15637749897) (lf 6241755165) (lf 138551351017536) (lf 15637749897)) (node (lf 3825639475) (lf 16040943791) (lf 3825639475) (lf 3825639475))) (node (node (lf 1138699) (lf 1745101) (lf 3506479) (lf 1138699)) (node (lf 12550627475) (lf 14832836821) (lf 138548129792016) (lf 12550627475)) (node (lf 129205167022219) (lf 15705358563) (lf 129205167022219) (lf 129205167022219)) (node (lf 12282380438) (lf 68727329415221) (lf 12282380438) (lf 12282380438))) (node (node (lf 1225023080250851340) (lf 15638012103) (lf 3457359) (lf 1225023080250851340)) (node (lf 106113677893777) (lf 5973401673) (lf 117658213859356) (lf 106113677893777)) (node (lf 166029410254886) (lf 16712016103) (lf 166029410254886) (lf 166029410254886)) (node (lf 1414163272303001626) (lf 66528306077785) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 117108525703317) (lf 6241787981) (lf 3211625) (lf 117108525703317)) (node (lf 127005875314855) (lf 977398781112287384) (lf 126456051843126) (lf 127005875314855)) (node (lf 63225878470707) (lf 1071986469458493610) (lf 63225878470707) (lf 63225878470707)) (node (lf 68723839311925) (lf 139104664527037) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 4764852231) (lf 7084401006900703232156) (lf 3514795) (lf 4764852231)) (node (lf 720660063086346376) (lf 16309199059) (lf 3441023) (lf 720660063086346376)) (node (lf 58827831877675) (lf 16980353181) (lf 138552827412566) (lf 58827831877675)) (node (lf 12685058197) (lf 64329148424243) (lf 12685058197) (lf 12685058197))) (node (node (lf 11476787339) (lf 6912811079) (lf 3522871) (lf 11476787339)) (node (lf 51129237069837) (lf 1761367) (lf 102264782405656) (lf 51129237069837)) (node (lf 1417261) (lf 1612345848116297798) (lf 1417261) (lf 1417261)) (node (lf 35737953558569) (lf 136905641320629) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 5570224147) (lf 15638143177) (lf 3424599) (lf 5570224147)) (node (lf 160532187676712) (lf 8120901717) (lf 138548935098396) (lf 160532187676712)) (node (lf 1433773) (lf 136904835915945) (lf 1433773) (lf 1433773)) (node (lf 102816351084699) (lf 13872528070710125068344) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 47832446984211) (lf 14832738445) (lf 3482023) (lf 47832446984211)) (node (lf 127005338427527) (lf 14832722075) (lf 138550679928886) (lf 127005338427527)) (node (lf 100617462112403) (lf 16980484331) (lf 100617462112403) (lf 100617462112403)) (node (lf 106115557187765) (lf 139104597278908) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 11208417415) (lf 1441222253865304120) (lf 3522833) (lf 11208417415)) (node (lf 972865490711117960) (lf 16309182611) (lf 85771570872336) (lf 972865490711117960)) (node (lf 102816082665643) (lf 1827031) (lf 138553901154406) (lf 102816082665643)) (node (lf 31339772796967) (lf 1666395090623021106) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 13624500363) (lf 118210990497927) (lf 3440961) (lf 13624500363)) (node (lf 121508719730837) (lf 1540279456911376406) (lf 128653061865496) (lf 121508719730837)) (node (lf 11611234445) (lf 1071984270166999238) (lf 11611234445) (lf 11611234445)) (node (lf 35737953542169) (lf 139104933028021) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 10403111059) (lf 15772262603) (lf 3408225) (lf 10403111059)) (node (lf 12081004712) (lf 8120901657) (lf 1572928) (lf 12081004712)) (node (lf 1581229) (lf 1630362445917470794) (lf 1581229) (lf 1581229)) (node (lf 102816283967642) (lf 16712007896) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 100615582834823) (lf 183623811153934) (lf 3342709) (lf 100615582834823)) (node (lf 1384489) (lf 122060556353690) (lf 133053390143546) (lf 1384489)) (node (lf 102816619585683) (lf 139104127639725) (lf 102816619585683) (lf 102816619585683)) (node (lf 103916399665309) (lf 1949918) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 92919001391241) (lf 12953551008) (lf 3309861) (lf 92919001391241)) (node (lf 10537361555) (lf 14564368595) (lf 117657408552976) (lf 10537361555)) (node (lf 129204227498123) (lf 1859683) (lf 138554706460786) (lf 129204227498123)) (node (lf 1396146124410372118) (lf 134156727763122) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 1140973579) (lf 126457260597382) (lf 3178821) (lf 1140973579)) (node (lf 8117414155484147122316) (lf 999917878962077846) (lf 1277980) (lf 8117414155484147122316)) (node (lf 15906349229) (lf 1071983720075411622) (lf 15906349229) (lf 15906349229)) (node (lf 66524816023577) (lf 1117027414004367540) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 14161240211) (lf 1679437) (lf 3539297) (lf 14161240211)) (node (lf 56628003266567) (lf 119311441666201) (lf 1982578) (lf 56628003266567)) (node (lf 1581201) (lf 130307900334251) (lf 1581201) (lf 1581201)) (node (lf 35738222026781) (lf 14020102025498824900700) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 118209782145159) (lf 663625) (lf 3187075) (lf 118209782145159)) (node (lf 1384615) (lf 1810525) (lf 126456722931776) (lf 1384615)) (node (lf 837769598330101906) (lf 1958123) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 139100906021021) (lf 1056889) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1204359) (lf 139101174472861) (lf 3326211) (lf 1204359)) (node (lf 119307280507029) (lf 1522279351851835410) (lf 3359103) (lf 119307280507029)) (node (lf 1400875) (lf 8389369885) (lf 126458199326806) (lf 1400875)) (node (lf 12685058227) (lf 1941737) (lf 12685058227) (lf 12685058227))) (node (node (lf 5033517067) (lf 14228750536) (lf 3522863) (lf 5033517067)) (node (lf 12550627467) (lf 16443449557) (lf 85772107743256) (lf 12550627467)) (node (lf 837765199746654346) (lf 16242229475) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12282282134) (lf 13724936103172250435636) (lf 12282282134) (lf 12282282134))) (node (node (lf 1225023080250851336) (lf 13490512009) (lf 3490127) (lf 1225023080250851336)) (node (lf 106113677861009) (lf 8120901719) (lf 126454307012636) (lf 106113677861009)) (node (lf 166029410254862) (lf 15638257865) (lf 166029410254862) (lf 166029410254862)) (node (lf 1414163272302936090) (lf 66528306077753) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 954862087519248530) (lf 14832738507) (lf 3391851) (lf 954862087519248530)) (node (lf 127004935774343) (lf 14967087307) (lf 128655075131446) (lf 127004935774343)) (node (lf 63225878437907) (lf 1071985919098699946) (lf 63225878437907) (lf 63225878437907)) (node (lf 35738221912093) (lf 139104664395965) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 9597689991) (lf 9298010295745849426076) (lf 3547567) (lf 9597689991)) (node (lf 972865490711134356) (lf 16309215443) (lf 3473791) (lf 972865490711134356)) (node (lf 32438747488267) (lf 139103053717661) (lf 128658296356966) (lf 32438747488267)) (node (lf 16443220149) (lf 1666395641519816786) (lf 16443220149) (lf 16443220149))) (node (node (lf 13624270987) (lf 56630687899719) (lf 3522875) (lf 13624270987)) (node (lf 51131384569869) (lf 47834326425623) (lf 105563317338136) (lf 51131384569869)) (node (lf 3020251149) (lf 1612345848116297766) (lf 3020251149) (lf 3020251149)) (node (lf 35737953558553) (lf 139104664576181) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 5570256915) (lf 15638012041) (lf 3490135) (lf 5570256915)) (node (lf 1417385) (lf 5973385241) (lf 1425454) (lf 1417385)) (node (lf 1433769) (lf 16712016073) (lf 1433769) (lf 1433769)) (node (lf 103366643826858) (lf 136905641238745) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 47832446984199) (lf 15906480269) (lf 3391859) (lf 47832446984199)) (node (lf 819750800968704134) (lf 14966939803) (lf 105565599039546) (lf 819750800968704134)) (node (lf 133602945179827) (lf 15906726093) (lf 133602945179827) (lf 133602945179827)) (node (lf 106115557187757) (lf 139104060407996) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 13355901063) (lf 175930450911292) (lf 3162395) (lf 13355901063)) (node (lf 1269787) (lf 1089988771796639890) (lf 1179664) (lf 1269787)) (node (lf 129204361732267) (lf 193522637176920) (lf 136355146301546) (lf 129204361732267)) (node (lf 31339772698647) (lf 134706483585203) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 9887797121271134789642) (lf 127007083520135) (lf 3506497) (lf 9887797121271134789642)) (node (lf 6936696433977169445004) (lf 122610110881943) (lf 133051108442136) (lf 6936696433977169445004)) (node (lf 15906218155) (lf 1071984270166999206) (lf 15906218155) (lf 15906218155)) (node (lf 66524816023605) (lf 136905641074869) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 12013723795) (lf 13758980235) (lf 3440993) (lf 12013723795)) (node (lf 1368103) (lf 136903762043093) (lf 1753174) (lf 1368103)) (node (lf 1417361) (lf 1630362445917470762) (lf 1417361) (lf 1417361)) (node (lf 1548349) (lf 136905574121688) (lf 1548349) (lf 1548349))) (node (node (lf 118207768879239) (lf 183623811121166) (lf 3375481) (lf 118207768879239)) (node (lf 3825541159) (lf 122060556288154) (lf 136351925076026) (lf 3825541159)) (node (lf 133603213631667) (lf 16980484301) (lf 133603213631667) (lf 133603213631667)) (node (lf 139100906021045) (lf 8658067577) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 110511187435657) (lf 178126521466952) (lf 3326245) (lf 110511187435657)) (node (lf 102814874558603) (lf 14832804051) (lf 126453501706256) (lf 102814874558603)) (node (lf 102816082649227) (lf 63229100089443) (lf 138555109113976) (lf 102816082649227)) (node (lf 100617327796375) (lf 133605831098546) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 1140973575) (lf 7047028807) (lf 3293509) (lf 1140973575)) (node (lf 8117414157133615890572) (lf 999917328870719638) (lf 100066027552796) (lf 8117414157133615890572)) (node (lf 1433647) (lf 1908841) (lf 1433647) (lf 1433647)) (node (lf 1531963) (lf 1135041812513849524) (lf 1531963) (lf 1531963))) (node (node (lf 14161436819) (lf 6241755211) (lf 3162467) (lf 14161436819)) (node (lf 100617059377319) (lf 136903762043033) (lf 2031736) (lf 100617059377319)) (node (lf 1466419) (lf 130307900137643) (lf 1466419) (lf 1466419)) (node (lf 68723839311931) (lf 14020102025498824900668) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 819738705199775878) (lf 663569) (lf 3219847) (lf 819738705199775878)) (node (lf 11342766217) (lf 8389369941) (lf 128655746220096) (lf 11342766217)) (node (lf 1089971177462849682) (lf 1958119) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 106115557138589) (lf 8658034753) (lf 106115557138589) (lf 106115557138589))))) (node (node (node (node (lf 1204363) (lf 139100905971869) (lf 3350935) (lf 1204363)) (node (lf 119307817394327) (lf 14430150867) (lf 3383707) (lf 119307817394327)) (node (lf 32438747504683) (lf 16980353237) (lf 133055269191766) (lf 32438747504683)) (node (lf 12148170901) (lf 130857723298000) (lf 12148170901) (lf 12148170901))) (node (node (lf 10403029131) (lf 1630279) (lf 3162419) (lf 10403029131)) (node (lf 837755303000948874) (lf 16443482325) (lf 1245208) (lf 837755303000948874)) (node (lf 1053937981860438154) (lf 16242262243) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100617260679318) (lf 139104933028083) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 7674566190327676371080) (lf 14564335817) (lf 3162451) (lf 7674566190327676371080)) (node (lf 88521156264080) (lf 5973401625) (lf 128653330300956) (lf 88521156264080)) (node (lf 166029410222094) (lf 15638257833) (lf 166029410222094) (lf 166029410222094)) (node (lf 103916399648939) (lf 66528305946681) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1237015) (lf 15906480331) (lf 3457387) (lf 1237015)) (node (lf 100617059360903) (lf 14967087259) (lf 133053121708086) (lf 100617059360903)) (node (lf 11289668611578937106450) (lf 1941613) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 68723839311917) (lf 139104597410012) (lf 68723839311917) (lf 68723839311917)))) (node (node (node (lf 11208302727) (lf 1581121) (lf 3383707) (lf 11208302727)) (node (lf 972861642219094152) (lf 14430134419) (lf 3506559) (lf 972861642219094152)) (node (lf 58827831894059) (lf 139103053652125) (lf 133056342933606) (lf 58827831894059)) (node (lf 16443154581) (lf 1666395641519816754) (lf 16443154581) (lf 16443154581))) (node (node (lf 11476885643) (lf 6912925767) (lf 3350935) (lf 11476885643)) (node (lf 121506840682651) (lf 1540279456911474758) (lf 117657945423896) (lf 121506840682651)) (node (lf 1417387) (lf 1612345848116068390) (lf 1417387) (lf 1417387)) (node (lf 66524816023607) (lf 134706483601589) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 5570453523) (lf 1663051) (lf 3318163) (lf 5570453523)) (node (lf 1482921) (lf 8120901705) (lf 1490998) (lf 1482921)) (node (lf 1581231) (lf 16712016041) (lf 1581231) (lf 1581231)) (node (lf 103366643826842) (lf 16712106216) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 100615582834835) (lf 5436432399) (lf 3424627) (lf 100615582834835)) (node (lf 1035923583082487942) (lf 14161633435) (lf 126456320278586) (lf 1035923583082487942)) (node (lf 133603213615283) (lf 15906726061) (lf 133603213615283) (lf 133603213615283)) (node (lf 106115557187741) (lf 3129472) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 13356032135) (lf 175930450911288) (lf 3178789) (lf 13356032135)) (node (lf 32437539397651) (lf 1744981) (lf 100065222246416) (lf 32437539397651)) (node (lf 102815948431499) (lf 193522637176912) (lf 138554169589866) (lf 102815948431499)) (node (lf 1396146674501828646) (lf 134156727894226) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 112710479093899) (lf 127008023044231) (lf 3522881) (lf 112710479093899)) (node (lf 8117288054694580748428) (lf 999917878962176198) (lf 136349643374616) (lf 8117288054694580748428)) (node (lf 1548461) (lf 1044962122311188646) (lf 1548461) (lf 1548461)) (node (lf 35737953443865) (lf 139104664330421) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 14161207443) (lf 15772246155) (lf 3490145) (lf 14161207443)) (node (lf 56628003282983) (lf 119311441764505) (lf 1884262) (lf 56628003282983)) (node (lf 1581225) (lf 1630362445917274154) (lf 1581225) (lf 1581225)) (node (lf 35738222026805) (lf 2072701) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 118209782161559) (lf 1712209) (lf 3424633) (lf 118209782161559)) (node (lf 2751782921) (lf 120960373571738) (lf 138550948364346) (lf 2751782921)) (node (lf 133602945163411) (lf 16980484269) (lf 133602945163411) (lf 133602945163411)) (node (lf 103916399599773) (lf 1056893) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 110512261243017) (lf 1679561) (lf 3359023) (lf 110512261243017)) (node (lf 10537361547) (lf 16443416787) (lf 133050571571216) (lf 10537361547)) (node (lf 129205167055019) (lf 194620672491619) (lf 129205167055019) (lf 129205167055019)) (node (lf 100617260679318) (lf 2007157) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 3154255887) (lf 14027399367) (lf 3342661) (lf 3154255887)) (node (lf 88521223381137) (lf 1777753) (lf 102265050841116) (lf 88521223381137)) (node (lf 25841409253391) (lf 66527500755017) (lf 25841409253391) (lf 25841409253391)) (node (lf 33539064487979) (lf 1135043461982617780) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 86321931657363) (lf 7315497035) (lf 3424615) (lf 86321931657363)) (node (lf 127005338443943) (lf 136903762026649) (lf 2064508) (lf 127005338443943)) (node (lf 63225878454323) (lf 1071986469458690250) (lf 63225878454323) (lf 63225878454323)) (node (lf 33539064504349) (lf 14020102025498824769596) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 963853893275631750) (lf 1728595) (lf 3375485) (lf 963853893275631750)) (node (lf 15637749927) (lf 6241820701) (lf 133053792796736) (lf 15637749927)) (node (lf 1089973376486105234) (lf 1958063) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 139101174472885) (lf 1056833) (lf 139101174472885) (lf 139101174472885))))))
set_option maxRecDepth 65536 in
private def p2569732 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c228fc28d056d 0x121c218452185a6 0x10de20684368a47 0x14842884525842e) (w 0x149e23c84768a43 0x892294c3210665 0x11e422a42db85b6 0x12141f7445588ee)) (q (w 0x121c242440f881e 0x14ae1f7845108ef 0x1024230452d8632 0x11d2297c33108c3) (w 0x148c20f447788ee 0x14c608f8148883f 0x692299c0d90285 0x73229ac07301ce))) (q (q (w 0x123c1f7453782ea 0x1d603a82ba8a73 0x134429dc10f0289 0x5e4004453d899a) (w 0x109e23d842682f3 0xe1a108c1dd0421 0xb741e9453f86d6 0x150e22c84568a83)) (q (w 0x11ac2214545886a 0x151e1ff84d28887 0x108c222c4590889 0x26c04f80088a93) (w 0x874203843e8a97 0x122c1f7454d883a 0xb5e16b82da8917 0x108216dc5450429)))) (q (q (q (w 0x121c21444098812 0x11e422544298862 0x112624384488897 0xfbc210846b0919) (w 0x10342124421828e 0x15161848224884b 0x11422a7c2c509b9 0x120c24044498892)) (q (w 0x154e16e83d08aa3 0xc5a2aac0ff01a5 0x1072205c40b08ae 0xf42203c0cb080e) (w 0x4bc0e6441d874e 0xbc0e6445783da 0xa3c15c4557839e 0x156e19083608ab3))) (q (q (w 0x1372220c4870881 0xfec280448787f6 0x2cc032455d87fe 0x132a059c18b0552) (w 0x12120c5c1dd03b6 0xaa61f782150a46 0xc7426c448583d2 0x192291c4db0997)) (q (w 0x11642474187830e 0x7ac0b481cc891f 0x1bc0b981a28abf 0x11be23c846e8ac3) (w 0x105c2b1c47b0801 0x4442b2c0cb0002 0xe8426e41118212 0x11b6241846c8acf))))) (q (q (q (q (w 0x67a2b3c56709bd 0x1004000419f82ba 0xe7c1ee44018806 0x100e097812887bb) (w 0x15a60d681af096d 0xd92206c40d0859 0xd92216c02f0062 0x85a015c02b005a)) (q (w 0xdac1b0456b835e 0x15be1cf83e68adb 0x15c61cf81d507d5 0x134a2b9c36b07cd) (w 0xc1c2a24575835e 0x10a621481988a8b 0x15be1c683670add 0x15de17d839f07d5))) (q (q (w 0x70a233c46b08cd 0x120c232446b82c6 0x15e614f829488cb 0x7022bdc31d06b1) (w 0xd141c341c1881a 0x15fe15383ec8afb 0x111e21d847b088d 0x117a2c0c28d05f1)) (q (w 0xa8c112445f88f2 0x160e133825888f3 0xd4a2c2c03104b1 0xcf41e943538ade) (w 0x40608083d28adf 0x87400085630875 0xf940c683be8877 0x158e0ba81d287cb)))) (q (q (q (w 0x140a2a6c54d0195 0x8e22c3c3f707fe 0xb6c18a45898482 0x1d616b807485b7) (w 0x156a16bc2a7072d 0x994179455b8702 0x5d41ce458b85f2 0x5ae0b581a28b1b)) (q (w 0x11de1f784770795 0x14ac18a458f8742 0x92411f83388b23 0xbcc2c282f08493) (w 0x6241ca83ba8b0b 0xcf41cf83c88b27 0xacc22483188b2b 0x165e060821a8893))) (q (q (w 0x7322ccc1bb042d 0xd922cdc189031a 0xd1c19a459d84ae 0x168613d83188b3f) (w 0x3ba2d1c2fb0b21 0x123c22645a581f6 0xfba247c2b307de 0xc142c845a78912)) (q (w 0x16ae07081a48b53 0x12220f7c1ef0b2d 0x12061f784810906 0x68221fc43f0439) (w 0x3942cf44838026 0x116422640e581a6 0x11660918178889b 0xada244c40d0921)))))) (q (q (q (q (q (w 0x10e4215459f8476 0xfbc0cc84910857 0xadc00a82b88333 0x3ba2cfc59f0b5b) (w 0x16be0d081a30026 0xf4a02bc0570345 0x38c19a45b18696 0x5c11c45b38696)) (q (w 0xf9a2dac333066a 0x16e62a285b7874e 0xe6a2ddc39f07bd 0x8722dec3ab02da) (w 0x6241df443d887a 0xf221dfc397073a 0x12341f745bf88aa 0x876223821c891b))) (q (q (w 0xf42223c37b07e5 0x29417c45c185be 0x70c24483ee8b87 0x5640aa80d28913) (w 0x171e09780d28b8b 0xe1a2e4c2530449 0x120c0d145cb8686 0x14602881868907)) (q (w 0xf920c3c3130b01 0x1cc2d543e5854e 0xb6e1ff82da8b03 0x2242c3f90909) (w 0x105c0654001880a 0x105e20c80ca880b 0xfba065c41b0195 0x10e420943ef8922)))) (q (q (q (w 0x106623d845c8827 0x105a20ac47b0829 0x113c208441788fa 0x106e227843c8823) (w 0x164a000c42f0001 0xfe4108442f853e 0x10e601781268423 0x74c0e78131024d)) (q (w 0x10c221ec00700b6 0xa7416b444f881e 0xe6414f839c85af 0x11ee1be83f288bb) (w 0x85a23ec1e7080d 0x113c1094491889e 0x15e02e80568b27 0xeea2d5c18d07d9))) (q (q (w 0x17361f383ed031a 0xc36186830f0449 0x73a2e7c40708d1 0x96c20d45d18312) (w 0x14a61c085288ba7 0xe042eac32106bd 0x17661d683988baf 0x9c6131825d04e1)) (q (w 0xabc159804b0509 0xa1607d80d28097 0xd7a025c21d0095 0x14fa10ec36d04a6) (w 0xa3c004453f86f6 0x177618983f28bb7 0x14e216bc2d7077d 0x144047440b8816))))) (q (q (q (q (w 0xcec12183348bbf 0x7440c2817c8bc3 0x2740e845e383a6 0x774154409d8246) (w 0x10f602e843c8bcb 0x7b42f3c11903a1 0x57413f83908bd3 0x16c12c82f48bd7)) (q (w 0x17b62c28295000e 0x84a2f7c1750341 0x3b22b8c4770ae2 0x93c1a945f1802e) (w 0xd4e17982f504fe 0x17c619a85f10665 0x16442f9c2bf07a1 0x17de1a683d28beb))) (q (q (w 0xb5616c82d50449 0x16d216cc34307a5 0x8922fcc3330482 0x8922fdc2e105be) (w 0x77410a45fd86e2 0x15be2b7832a8bff 0xfaa300c3b3079d 0x5f2301c3b303ea)) (q (w 0xe32302c1d100b2 0xc74303c48b08de 0x7cc0b481ce8c13 0x18360c683bc8c17) (w 0xdce1b9820907d9 0x1622307c3b301a5 0xeac1e84589802a 0x184e09d83ea8c23)))) (q (q (q (w 0x9a6134826705e1 0xb5230ac3090b6d 0x9a6146831304d2 0x185230bc175039d) (w 0xf3a134c2d504d2 0x78c10946158686 0x186e1bb83e88c33 0x89230ec1350249)) (q (w 0xe841ef461f8762 0x115622a83148c43 0x80c311c1ff01a5 0x189e113832a8c4b) (w 0xe5a314c1f10435 0xa2c1cb462b8752 0x1496292845a8c5b 0xc62317c2c50631))) (q (q (w 0xdd42e645bf8b7e 0xecc1e845cd8446 0x71620681c48c63 0xdd41f383cd070d) (w 0x18d615283bc8c67 0xc1416d4637879e 0x6ec27442db83d2 0x18ee01780088c73)) (q (w 0x1642108c44f0421 0x6d430c444f85a6 0x7440c281d28c33 0x18fe05081d08c7b) (w 0xa6e152829b072d 0x522152c11f03a1 0x7f410d44038806 0x8040fe80d28c83))))))) (q (q (q (q (q (q (w 0x191612582248c87 0x191e0b783ab0731 0x19260f681eb01a5 0x192e21280d5028d) (w 0x193611282a305e5 0x5ea327c0550011 0x19461ce83970312 0xaf415c82410475)) (q (w 0x1956146839c8ca7 0x3b2326c58b0c99 0xcce199833b01fe 0xd7a32bc1db0429) (w 0x68a30ec3650c3a 0x69407780cf02fe 0x36c06b856481df 0x159618e838c81b7))) (q (q (w 0x50a32cc46d0721 0x107c0a1465b884a 0x19761bd861c883f 0xaf415c82310c99) (w 0xa5414e82f48463 0x3540cf42958b86 0x193632283ce833f 0x99e1b0826706c9)) (q (w 0x9d232fc03f0929 0x8743264661845e 0xd82326c29b06f6 0xf421b7c37b06de) (w 0xa341cb464d8c9a 0x7060e083ee8cc7 0x28425d466583ba 0xfa415383ba8ccf)))) (q (q (q (w 0x1cc0d3466987da 0x11541e541a781ce 0x19ae2f0823888ab 0x19b627d822f09f1) (w 0xf9a1ddc57f0775 0x10bc174857f8c26 0x44c09b81d085d3 0xee61dd83b88c27)) (q (w 0xeee26482d30949 0x96617c858b04b1 0xce2252c27d0631 0xdf4191466f8702) (w 0xe9c1f4467186f6 0x14c61c185308ce7 0x34a33ac11f06c9 0x4541b74677826a))) (q (q (w 0x19ee0ac80d28cf3 0x15ca31fc1fb0c7d 0x15f22d5c36b0b56 0xc2c063457d86fa) (w 0x29e01880a68cfb 0x19fe1d981f507d1 0xecc1e7834d0a89 0xffc2c846818c06)) (q (w 0x9f41ff852c8d07 0x17140ab849509a6 0x1242342c101057e 0x7541544687835a) (w 0x1a1634280d28d13 0x18c406946818d02 0x8b42a6468b8202 0x84c195810b036e))))) (q (q (q (q (w 0x1194218846106aa 0x103c246859104c6 0x134c1ff852d0b4e 0xa6c0ea81ff0a46) (w 0x1354253829707d6 0xdd416a85fb044a 0xcf415f83e706ce 0x1364191834d0302)) (q (w 0xd0c26b83cd0ae6 0xd3c1a680d30a8a 0x42e345868109a2 0x42e08586010d09) (w 0xfaa0ffc0a105e5 0x43c1aa422d840e 0x5ec003861c84c7 0x116406980e301be))) (q (q (w 0xe041cb839d0756 0x1c32e42978642 0xcd407180df02f6 0x4d422c80d3068e) (w 0xc841c085d706ca 0x8e418982308537 0x49406f85e10463 0xcc190838101a6)) (q (w 0x17c4121823081bf 0x15406f80cd022a 0x1740b8817700b2 0x37e1908381000a) (w 0xe5c1d781a502f5 0x5412982250516 0x37c0048235002e 0x16d206fc0330642)))) (q (q (q (w 0x8dc11a80d3068e 0x37c0b781790232 0x37e01983210702 0x45611b82910011) (w 0x172411a82930011 0xcc06f839d08ba 0x95c00440df8642 0x51a148c29302e3)) (q (w 0xdac1df43478a92 0xd8411082350522 0xf36190838101be 0x1402c80550461) (w 0x241b780e48463 0xa2c1cb83af0462 0xf34112845d04ae 0xc841c080df04ce))) (q (q (w 0xe5c1d7829a81bf 0x8c6190845d0512 0x45411885fd077d 0x37c2eb8321046e) (w 0xe5c1d780e48463 0x87411240e58516 0x175c09a823901ca 0xc841c080df06ca)) (q (w 0x61c017823081cb 0xe0406f836501ca 0xfd424640e58642 0x5b41cc83ad09be) (w 0x102407d80d30be2 0x137409084cd0286 0xd9408285d7026a 0x178406a824301be)))))) (q (q (q (q (q (w 0x8c6190838101ca 0xefc02c83e105ed 0x241498397073a 0x39411082350462) (w 0x37e19080df0bae 0x4d4072c5b101a5 0x8d414885d706ca 0xeac19083810482)) (q (w 0xd2c33b422181be 0x17242da82670bae 0xe0408a8221044a 0x37c1d583a90642) (w 0xcd400b8296822b 0x175c09a80d30696 0x88606f83210702 0x17c400b81770011))) (q (q (w 0x94c1104231866a 0xea41c0822504ce 0x88619080df0756 0xe0406686790461) (w 0x9041a480e50642 0xeac08a839d0442 0xc8432680df0642 0xe042ce40e581be)) (q (w 0x34c19080e50236 0xe0406f816d0b66 0x4e406941158642 0x99c11282410b62) (w 0xeac0bd845906c2 0xc19083810752 0x45406f80e5000e 0x45606f83210c9a)))) (q (q (q (w 0xc1c0829106c9 0xc8408a839d01ca 0xd2c07d833482f7 0xeac0bd811b01a6) (w 0x37c07281150732 0x89206fc3210702 0x1174072c36d068a 0x175c19980d302da)) (q (w 0xc01981210236 0xc841c0833b01fe 0x2208ac0df0a52 0xe64092805d01d6) (w 0x46e1d58647072e 0x5bc00480eb0249 0x5ee1cb839900ba 0x34c0bd83af01c9))) (q (q (w 0xe0419d80ff026a 0x45406f85290642 0x49417781ce8443 0xefc0c682210baa) (w 0x5ec0c483ad075e 0xcec08a80d10236 0x8c6190838101be 0xefc11880eb0521)) (q (w 0x46c0bd83af075a 0x37c190833b01a2 0xe0411085d5022a 0xe0419d80ff0b8e) (w 0x3ae06f85290642 0x39406983af0c59 0x14a419d80ff06de 0xc84075836101be))))) (q (q (q (q (w 0xf4c26e40df8702 0x1472072c2bf058a 0x1a1a075c3f707f6 0x14bc246411587fe) (w 0xb1c25b411b863a 0xb4c257417b858a 0x8c616984a68443 0x6241ca805d02fd)) (q (w 0x5ec1108508846b 0x8860c481a082f7 0x6940d0805502fd 0x8e616284d4846f) (w 0xe2129c07709a9 0x2f41f6802704da 0x54c06940278172 0xed411240bd82ae))) (q (q (w 0x9b6030809284cf 0x9b2148c3b70449 0x88c171426d8bf6 0xc4c28f4223843e) (w 0x8761bd821c8527 0x190214bc37d0b95 0xfe42ff429b8182 0xcce1fa862085df)) (q (w 0x163a19ac3f50c31 0xfec2df434587ea 0xdf61fe859886db 0x19921cac3f90bc9) (w 0x76c15443af87f2 0x9f401f827483b7 0xc741964275845e 0xede13e84a2876b)))) (q (q (q (w 0x12521dfc27d0925 0x8bc19743cd84fa 0xd7c019812487c3 0x6240d143e786c2) (w 0x82c1f54459879e 0xcee335833a88bb 0x73a249c053039d 0x3442af84398872)) (q (w 0x1dc0d144a383d6 0x94e12984a6895f 0x186a25bc37707d9 0x7321dcc3770772) (w 0x5a40694509826a 0x14a614685ac8a3f 0x74a270c31309c1 0x7dc0e8452f814a))) (q (q (w 0x68a2a4c1d30a3e 0x157e0ba85ef0026 0x3842c7c51f0345 0x90423c40e18026) (w 0xef2120c2b9057a 0x5221dec17502d2 0x1e40d1447981ce 0x16b6071833a8b33)) (q (w 0xfd61fa84810665 0xd3c240c63707a5 0x16d60ab80d28b67 0x73a0f6c1ed03d6) (w 0xcc0c345bf83ea 0x3740d24187805e 0x17ec33e83ea8b93 0xfa41ba838507aa)))))))) (q (q (q (q (q (q (q (w 0x55c307815b0436 0xf3a1c2c62502a6 0x55c1c243d5874e 0x15b61bd856c870b) (w 0x113e25a83fb089d 0xfba2e5c3fb0a59 0x36428845d58cb6 0x90417945d789d2)) (q (w 0x1786189828d0b16 0x90e121824b0525 0x8fe11f82470525 0x12602481610335) (w 0x91e18a839f0be5 0x1242108c3f90421 0x78c23e45e5835e 0xc0417e843e88fb))) (q (q (w 0x168616785a08be3 0xd522f9c389046d 0x7141f745fd88ce 0x17fe0a580d2838b) (w 0x9f42054601829a 0x130e26183050c1f 0x76a30cc37f07e5 0xffc154461d87fe)) (q (w 0x18b614c83a48c43 0xdd41a785fb07a5 0x190618485fa8c6f 0xf72323c3a707d5) (w 0xf762ad864d06ce 0xcb4198823d0681 0x5840248488847b 0x50a024c3ef0856)))) (q (q (q (w 0xfbc21282110326 0xf720a1c3af07f2 0x36421041618642 0x70608781c08327) (w 0xc861c7862d0725 0xd641aa825f06d1 0xd06185864684bf 0xcde3378327066d)) (q (w 0xd56097813906c5 0x17d21d7c16d0b5d 0x103c23f83ff0b76 0x221fcc3ff07bb) (w 0x5b42ec442180de 0x16ee06a832e8ab7 0x1a221b4c5cf06d1 0x17e41e945cf87fe))) (q (q (w 0xd2417083d28bb3 0x169c23283588693 0x37411b45f9863a 0xd0c0a785ae8c5b) (w 0x196e13e852c8c9b 0x153c32d46658b0e 0x4bc2a4466b8b0e 0x19ae33584948cdf)) (q (w 0x7dc2a481330175 0x130416285a88267 0x12ea2a4c5030a02 0x19de16285870b52) (w 0x137a33ec13503a1 0x121426446778cee 0x132605f86770a3a 0x1476117811b0a29))))) (q (q (q (q (w 0x2fc2c384c90a91 0x6ac10b45498cd6 0x17c423e82148cd7 0x9f4296840b0586) (w 0x19ae20784310cd6 0x2fc33bc4950b0e 0x147a340c4df099e 0x2240d280ff0266)) (q (w 0x2261e883cf010e 0x4ce2c0813301a5 0x1a160e880290175 0x1a140fb834f0a3d) (w 0x18c1e981330012 0x5a404483bd0c6a 0xf4a031c56102ea 0x7cc0fb80870aaa))) (q (q (w 0x18c0e781a30342 0x18e34085490142 0x23a044c1e907b9 0x161c1ee41338036) (w 0x7de25d81e9060a 0x18e031854909be 0x2262c380890975 0x11221eec3050975)) (q (w 0x8a611482c304f6 0x134a224c0a50011 0xfdc307406380c6 0x152626f83dd092a) (w 0x1522010c24d0041 0x1272340c0c50182 0xafc1e9834304fa 0x18a342c317062a)))) (q (q (q (w 0x5a405e40638d02 0x1a2e2d980d28d0f 0x137a335c66b0929 0x22233bc4d30cee) (w 0x18c17d8677017e 0x22626784d309be 0x6bc292c5250629 0x133c04484dd058a)) (q (w 0x161c03182fb09a6 0x2c405781ce8113 0xef615383bc8cef 0xef42c382fb0be9) (w 0x12521dec0630112 0x7a425d80bf0cca 0xc5422985510666 0x136c1de84dd058a))) (q (q (w 0x2242c382fb02ea 0x22603184d309be 0x19dc06481f70991 0x18c26f84d30112) (w 0x92c17140638d02 0x2261e883cf0546 0x7de2b486390951 0xe2125c069094d)) (q (w 0x17c09380bb06e2 0xfb40be8135000e 0x15404740398c8e 0x10741d8817d00a2) (w 0x34c318801b07a2 0x15dc18a40bb8c62 0x10d429385430796 0x7e428442a38866)))))) (q (q (q (q (q (w 0xe7c17d845485c7 0x73a199c3e907da 0x7ec05086030072 0xe6064863f0616) (w 0x4d42bf82e703a1 0x4d430243bd83f2 0x8bc08d413581a2 0x2ea219c0d90797)) (q (w 0x16dc0fc83090bf6 0x4bc0e840bb8ce6 0x10e40e6443583f2 0xfb417381ce8873) (w 0x12a60fc85e688a7 0x13261d383bd0215 0x132408581f90269 0x28c21a810a826b))) (q (q (w 0x4d433f80bb02fa 0xb8c08540bb817e 0xb8e19e80e4826b 0x4d422981f90215) (w 0xe603180390176 0x12da05dc1f90cf9 0x10d417384c983f2 0x180c3208630886b)) (q (w 0x12840d784968a13 0xcc1ae8126892f 0xfb421780bb05ee 0x7ec05083eb039e) (w 0x164a2a8c63f0616 0x15dc2c8457f835e 0x166c2e2457788ee 0x72e17381cb07d6)))) (q (q (q (w 0x161e1f5842f05ed 0xcc2c382fb0a49 0x6bc0e581d1024e 0x49e2678439058a) (w 0x49c0e5c1f50b89 0x49e1bb836b09ba 0xb140d781cb0665 0x134c09384dd099e)) (q (w 0xe42ae85510192 0xd742c1403980c6 0xfb42bc82f70066 0x7ec05083eb0c8e) (w 0x10e2093c63f0616 0x56421a836b0a3e 0x21c2aa81a48397 0x7d41f183d1079e))) (q (q (w 0x193a043c1cb03f2 0x23c28f8073022e 0x8941e9801d06a2 0xa9c0e880650bf6) (w 0xfa422982e70612 0xaac2b0812707da 0x95c1b140658cfe 0x7e433d41cb87e2)) (q (w 0x324043867f00ca 0xaac01c8561024e 0x2ec334406580c6 0x21e0e780d302ea) (w 0x2ee0d280e10011 0x132405d80730011 0x2ee2b082e7014a 0x73c0b48159010d))))) (q (q (q (q (w 0x120c00440878176 0x49e05281c90177 0x13620acc2850bdd 0x72626d84d70796) (w 0x7ee28c851d0a21 0x7d40fc82850349 0xa9e117848e850b 0x16b426e84d7058a)) (q (w 0xcce15583f1064e 0xccc004836b0395 0xa14033807301a6 0x18c0fa81f9038e) (w 0x38c0e441c78ac2 0x35400480d30246 0x71c0d0848303a6 0x7e40fa812702b2))) (q (q (w 0x15742b08063010e 0x18c03285510192 0x7cc2e840398072 0x21e18984d480cb) (w 0xbfc21f40398072 0x192c0d241238606 0x3641a38660824f 0x71e0ed84ba82b3)) (q (w 0x1342091c4070245 0xe5426f41c98072 0x42c10484b68397 0x7240e580c90616) (w 0x7d60aa810a83b7 0x7260e481cb03b6 0x196a0edc10f0389 0x1374142c495058a)))) (q (q (q (w 0x71a0e4c4d50392 0xe426881c9017e 0x133a01cc4d307fe 0xe20e4c4dd0afe) (w 0x5bc21c40398626 0xf4413585fa85ff 0x7cc03280b9016a 0x147c2d7406580c2)) (q (w 0x34c28f85be816b 0x160433780d28173 0x11f42f841f38c16 0xcce0c480d284d7) (w 0xf421a3c1170d15 0x9b42fd801d04ce 0x99c18783ea84cf 0x892133c3b3040e))) (q (q (w 0xd762fd826d8bee 0x22a1a8c35101a5 0x67404843cb80c2 0x8941a4824d0b5e) (w 0x17ec1e983d10762 0xc3c1bc83ec849b 0xd4430f43498412 0x17ec31883d307a2)) (q (w 0x107407f823686a3 0x81c013437987a6 0xde4069402780c2 0x5fc07f83d486f3) (w 0x2dc04281a3034a 0x34c2c08009006e 0x22a01bc30f06f2 0x1bc06981a501fa))))))) (q (q (q (q (q (q (w 0x8da01bc03700be 0x8241a4824d0682 0xf2a042c0d1019a 0x16040d280d3001e) (w 0x3f40d240b780e6 0xdc133802681ff 0x2141a880b70a96 0xa8c10b40278616)) (q (w 0x155c05d403787fe 0x2de0b18488810b 0x6ac0d4806b0221 0x2ee1a185d880d7) (w 0x4462e2815505fd 0xc6c0e882ed06c9 0x8bc2ea8331020a 0x44406f84d701b2))) (q (q (w 0x37e246846107e2 0xc9c21980bb09ad 0x136c26a83f109b2 0x34c00d808a8223) (w 0x5f408c805f00aa 0x28403281cf03a2 0x6c24284ba8037 0x133c1ff80df0222)) (q (w 0x133c26f866b09aa 0x13341ff84d509a2 0x179426e401b8072 0x6c1ff84cf00bf) (w 0x65c036806a8037 0x4140e6815d0336 0x1961f7842b0baa 0x4d2035c1590a25)))) (q (q (q (w 0x28c32383ed02fa 0x18dc069408b85ce 0x14241d38673077a 0x5f4002833a81bf) (w 0x22c0e780df064e 0x135c06a83f10a12 0xffc032805f01b2 0xda02fc4d909aa)) (q (w 0x137401bc2c5035e 0x22c254810a80cb 0x135402f80650a12 0x6c26884cd099e) (w 0x1cc1a380088037 0x4142ea80d5034a 0x121425d80a103a2 0x137c042817502d2))) (q (q (w 0x135a02fc56107fe 0xe3c0f985230676 0xc9c2ea83a101aa 0x5740ba810509b6) (w 0x11bc05081cf03a2 0x12ec1ff83f10916 0x17c26e82c505b6 0x147a032c4df09aa)) (q (w 0x5cc08c80090b02 0x27405081cf03a2 0xb1416d84bb00ca 0x17c26a84df09ba) (w 0x19621a810a80bf 0x6d40dc81e50245 0x15dc15485910b42 0x103c22885510976))))) (q (q (q (q (w 0xffc03284dd058a 0x1cc210406589aa 0x1334032805e8117 0x6e189801b09a2) (w 0x56202fc0d907c1 0x19624a865f04fa 0xaca00dc5cf0035 0x1b4005832f05c6)) (q (w 0x6ac0d484050802 0x64c2ea8211021a 0x12342308539089a 0xffc0ee80d90092) (w 0xe4c02680988017 0x136c18f8163016e 0x10140b08419082a 0x6ac0d484d709b2))) (q (q (w 0x2c082810d021e 0x77426781430422 0x122c237840f08fe 0x133c0a1810707fe) (w 0x2e26a84df0152 0x2c26e81af0421 0x722005c4df099e 0x77400583dd07f2)) (q (w 0xd72005c3ff09be 0xd242fd83d10762 0x1261ff81c70216 0x1374267803709a9) (w 0x6c266800b0092 0xde0e5801a8017 0x6f4013861d0975 0xd5c13785ca804f)))) (q (q (q (w 0xdac26c810f0a7a 0x6f418583ed06ce 0x109401384dd058a 0xffc246846707de) (w 0xe4266861d0976 0xdc005801b09aa 0x4c41f3400b8b9e 0x2a00dc3f106c2)) (q (w 0xeac30a400b8626 0xd0c1f885d8804f 0xe607f8090806f 0xb62024c27f05ed) (w 0x134a01bc03705ba 0xa0421d400b8016 0x1b61d780d2809b 0xd7c00d82e507d9))) (q (q (w 0x175c0fd401b87e2 0x266311821a8123 0xed204ec3850015 0x55c04c40b781b2) (w 0x24204cc21b0406 0x2640628087050a 0x246266800b013a 0x2761fd838509b9)) (q (w 0xee2048c0910016 0x165c26240df8406 0x58c0e081d503c2 0x138c286850f0a26) (w 0x10cc04340ff89de 0x136c26784d9020f 0x62421c40ff81fe 0xb7c31a860d01a2)))))) (q (q (q (q (q (w 0x1362086c3d3079e 0x122c22f80d9076a 0xcac11784e08223 0x117c08884e5063a) (w 0x141a088c4d70916 0x122c22f805f0626 0xcf408884e70a1e 0x10e202fc4cd021a)) (q (w 0xf7c0ae81d508ae 0x12f41d08305071e 0xc7408384e909d6 0x11bc207847f00be) (w 0x3fc0f784d90916 0x41e266800b0122 0xc4c10d80630a09 0xe8418283df03aa))) (q (q (w 0x41c2888513098a 0x7bc02f840f08fe 0x2c266809101fe 0xfdc26f405f89b6) (w 0x17e048805f01ff 0x314048c65f0a75 0x58c0e081d50436 0x109400584d909a2)) (q (w 0x41e26784cd07de 0xc4c13e82390b95 0xe14086c49509ba 0x41c0058629018a) (w 0x2c0f6821a8223 0x126c261850a8233 0x31403181238626 0x44400581ef0232)))) (q (q (q (w 0x274083c4db020e 0xdc075409d8016 0x41c02f8327013a 0x264062810c806f) (w 0x189202fc00b070a 0x6141cc409d82ae 0x34a083c0bd0756 0x54c0838323004e)) (q (w 0xe62083c21b02ae 0x56c0864111831a 0x41e0058037020e 0x14b41db85a9077d) (w 0x4d61e882bf0233 0x30409a83ab0b69 0x17c01b8153018a 0x314086800b020e))) (q (q (w 0x17c07f800b020e 0x17e14d80bc806f 0x41e03b85df095d 0x4d624684090a79) (w 0x197c1c284d9090e 0x2c2668099018a 0x197c09a84d88287 0x2c0ad80ff099a)) (q (w 0x128c06941358286 0xdc0a981570a3e 0x126a01bc1350016 0x185403541358626) (w 0x1ae1fb80eb09d6 0x183a0a1c1570c85 0x50c26f849507ba 0x2c10d809902b6))))) (q (q (q (q (w 0x154c03584d482c3 0x5841fb80eb076e 0x197c0a1820d031a 0x26409b84cd02b6) (w 0x922035c00b0436 0x4942be800301da 0x15141d68363064a 0xfb41f480d305ca)) (q (w 0xfc410c815702a6 0x1a1204cc36b0036 0x133c26f83dd00ca 0x30408685390a86) (w 0x2c26a84cd018a 0xdc03580990626 0xdc04c80ff0016 0x1352032c00b00d6))) (q (q (w 0xc4c0f6821b00c6 0x624229406b870a 0x7c41b583e901a6 0xdc032815702a6) (w 0x3ac09140998016 0x2640f6821b00c6 0x1940ad81ef00d6 0xbb41aa40638016)) (q (w 0x4dc06940658bd2 0xfdc246406b830a 0x197c0a3840909be 0x1ac0d080d502b6) (w 0x2c03184cd0c4a 0x150c243831680d7 0x3540a082770846 0xc940d081050afa)))) (q (q (q (w 0x15141d6818906c6 0xfa406982fb05ca 0xe141b5801b07da 0x6e0a984cd07e2) (w 0x165c00d80c50a91 0x1ac10d80c50cbe 0x1334005803700c6 0x214032851e8037)) (q (w 0xfc400d85610c92 0x55c0058063006e 0x56c063400b8016 0x274005801b8436) (w 0xb4c27a4037827a 0xd420880ca80c7 0x9409680f704c2 0x514022804304e6))) (q (q (w 0x10942098441028e 0xb4c18c845b08a2 0x2f40c0838509ba 0x30c32f849504fa) (w 0xdc10280a90436 0x134c09e800b094e 0xd603184aa804b 0x137a01bc31302f5)) (q (w 0x18e18a804587ba 0xf4c0a983330c99 0x9f409a406587a2 0xdc1e6831880d7) (w 0x86c061813d0016 0xc6415f8064810b 0xb1c252406580d6 0x21403284a7092a))))))))) (q (q (q (q (q (q (q (q (w 0x30c295813d0016 0x4f4005801b0436 0x18542d7406582ae 0x192035c185031a) (w 0x4f403580d3026e 0xdc031406b80ca 0xde295813d0016 0xda031c06503fa)) (q (w 0x1ac03180d30402 0x94269815700ca 0xde06880de804b 0x18e1bd836b07cd) (w 0x16ac10d80af0035 0x147c0e780d30946 0x6e0f88385006e 0x69415e80170ca5))) (q (q (w 0x1960ba81a2806f 0x11ea035c27d093d 0x145a042c20f004a 0x2d204cc4f7021e) (w 0x33c2d9409d82a6 0x6e0ab801a8153 0x9f4057c15b0929 0x8d42cf40c18a5a)) (q (w 0xd3c1a683430b5e 0xb4c26e83d307a2 0x30415f82c709aa 0x30609e820f004a) (w 0x7340d180530c75 0x5d42af81ed039e 0x28434381ce8187 0x164418284bb03da)))) (q (q (q (w 0x1374054809c818b 0x30c04280c505a6 0x27626f80c1027a 0x30404e80c30035) (w 0x5aa00dc13d0106 0xa84028408380de 0x1dc25782b9011a 0x5c02e80ee811b)) (q (w 0x12bc15d82b9034a 0x1dc01b401780ee 0xa2407e8106806f 0x17603b82b9034a) (w 0xb7401b823507a1 0x17c25340378b5e 0x17401b405f8036 0xd3c2d7403785ba))) (q (q (w 0x16440e080e502ba 0x134409e803709aa 0x83c012844709b2 0x135201bc01b094e) (w 0x704162815d095e 0x136401b84dd0b22 0x129c1078025088e 0xc140f084d10036)) (q (w 0x134426f805f0976 0x91c26e4037810a 0xc140f083f507be 0x114423f805f0976) (w 0x137c01b84db081e 0x7840ed403789a2 0x6e00d84a680bf 0x27601b82050b2e))))) (q (q (q (q (w 0x1352060c31d06a5 0x172c15f82c500ba 0x54c24a806d04fa 0x4f41c284dd02b6) (w 0x27401b820f004a 0x5a02ec0850036 0x9d42e584d5057e 0x125426b813d04fa)) (q (w 0x137429c844502b6 0x6c042805d070a 0x5e1078025006e 0x6e13f82fb03fd) (w 0x4f423d81570169 0x5c0a9820f004a 0x9601f84a0802f 0x124a01bc3130a51))) (q (q (w 0xe14054403f80aa 0x1b606883b880bb 0x135a042c3fd0bc9 0x5dc053409d845e) (w 0x29e1ce82f305e2 0x12fa054c1730011 0x18b205ac4f70b52 0xb5c05340c3819e)) (q (w 0x67c19840a7851a 0xaec13f82270726 0x5c26640c58572 0x1662067c619018f) (w 0x1e42ac40df82e6 0x17c423e82a880f3 0x68a072c33f0b22 0xe8403b82b90bd6)))) (q (q (q (w 0xafc28184ff09f2 0x77427940eb858a 0x3b61e383a10426 0x3de0e881f90171) (w 0x2e207ec11d0a5d 0x73a05cc0f7022e 0x7c08340f78152 0x32200fc0b90a8a)) (q (w 0x85201cc0390266 0xae426a4123883e 0x1352092c2bf058a 0x1dc253412d8562) (w 0xe0c090859c8267 0x37e06f80088243 0x4d608f817303a5 0x11e05f801d008d))) (q (q (w 0x1dc06284470a45 0x11bc15f82d3094e 0x135c245859108be 0x3ac256414189b6) (w 0x4d400440eb85a6 0xf240dc80e4826b 0x122c29383a1068a 0x15cc2ca853e81cb)) (q (w 0x172c29382fb04ee 0x1b20a1c48b0b22 0x4c6031856d0262 0x51620784310ae1) (w 0xa520a3c44709f9 0x13020abc033000e 0x16a42c886070036 0x13ec27e831d0037)))))) (q (q (q (q (q (w 0xaba0b0c0cf09fe 0x7fc1e4827f0652 0x130417d8475089a 0x164420785390036) (w 0x13fc1d084f90b52 0x13ec0b0837b0bba 0x6e06784ff0742 0x111c27d860909f9)) (q (w 0x12b403b82b904fe 0xafc16282d309f2 0x13fc28183a10036 0x1a240e8401b819e) (w 0x55c0e841618066 0x50207bc68901ee 0x74401982f505f6 0x37c344801b01ee))) (q (q (w 0x31200dc01b01ee 0x31618e845f08de 0x11bc23280c109f9 0x122c2d3814305f6) (w 0x50627d84ff0b22 0xbd421e81610011 0x5042c882fb05e6 0x6c0a180cf0036)) (q (w 0x1dc062848a8287 0x13fc27c84ad028e 0xe2062c2bf09f6 0xe4c18e84b300ee) (w 0x1b40ae80510a3e 0x12bc2594039839e 0x181c1c8831d02ba 0xe40ea8213078e)))) (q (q (q (w 0x11bc2078431057e 0x7408340398916 0xbec227806b0a8a 0x7c290401d8616) (w 0xc2c205801d0072 0xbd413f829d05f6 0xb4c15f80cf05f2 0x3dc06f8161088e)) (q (w 0x50c16282d3018a 0x6e30c801b019e 0xabc12b85db09a9 0x181c18e832909fa) (w 0xbec17982f504fe 0x11d41d085910792 0x3ac29c844d081e 0x122c23784ff0a06))) (q (q (w 0xf6426f401d89f6 0x2642fc8516803f 0xbbc289403981ca 0xe5428d405189de) (w 0x10c4028803909e6 0xbec17a824f081e 0x6c00e84cd0b22 0x8bc0284039819e)) (q (w 0xbec179827f055e 0x14e42c88431089a 0x5c2035c4d5081e 0x168c17982f5051e) (w 0x6c00e803900d6 0x15942784039819e 0xf7c0ee84ef09e6 0xf0c313406b81da))))) (q (q (q (q (w 0xc7403b86070576 0x144c28d85170972 0xbd413f82fb00d6 0x11fc21882bf05f2) (w 0x122c237845f081e 0xc741ca84f080d7 0xe5427940c5871a 0x37c062805081bf)) (q (w 0x11bc207843101da 0x15ec28b40518916 0x316289851b0132 0x1dc1fa81dd0069) (w 0x9fc179812505f6 0x93c06280df00a2 0xb4c2d3846500d6 0xbe2035c2c509aa))) (q (q (w 0xb1426a807902e2 0x3b41ed40c5857e 0xeda06fc47f0862 0x9dc06f84b9008e) (w 0xbec18882250816 0xbd4015802906ce 0xb4c32e836506be 0x95c207821d06f6)) (q (w 0x1ac06282870012 0xafc16284d500f2 0x7426683250072 0x7630c80cf0036) (w 0x12c425a80c10965 0x19c03b812c8053 0xac02b80ee8057 0x51413f81bb0052)))) (q (q (q (w 0x5042c882fb05e6 0x122c2378539089a 0xc9409885a708ca 0x76067801b003a) (w 0xafc03c813301dd 0x7416282d309aa 0xae200dc6190036 0xb4c26a828d0266)) (q (w 0x762c882bf058a 0xac403385a50349 0xa3429c844d09aa 0x135416282f304fe) (w 0xa600d82f3051a 0x6c01482fb0039 0x28c224401b8c32 0x140c18284c0803b))) (q (q (w 0x2642d484c68053 0xa40c581c5021e 0x462015c0b50b22 0x27c01584cd02a2) (w 0x62c154402b812a 0x26c05a85910052 0x7401580298012 0x13f402f84c08073)) (q (w 0x712023c4ed0a06 0x14427b80990316 0x3240464047808e 0x8c402384cd02a2) (w 0x254129812504fe 0xb1426a82d3057e 0x1e4004809f019e 0xe415f82c509aa))))))) (q (q (q (q (q (q (w 0xe600d80cf003a 0x10b4023c0a30011 0xe41bd83250036 0xc94216802880a3) (w 0x135403c80088053 0x10b401482bf058a 0x33c01c837b00a2 0x6a014c3250036)) (q (w 0x1a24336401d803a 0xa7c13f82af07d6 0x11342e685ed0b0a 0xa42c8853905f6) (w 0x51201cc0cf09aa 0x3bc12984d30376 0x14630c82ab019e 0x14402c80530345))) (q (q (w 0x7400d859105f6 0x3ba01cc0290072 0x135403c861904a6 0xe415f82c505a6) (w 0x26c1054039803a 0xbac00485ab07da 0x4c4216835f0296 0x7401c837b06d6)) (q (w 0x6c06783250052 0xa6224801a803b 0xae162802b0011 0x68c21782e908b9) (w 0xbc413f82b100ce 0xbec0048031013e 0xb1424585910896 0x33c00d802b0ab6)))) (q (q (q (w 0xa426a8323003a 0x16402d839c8053 0xeec30e84ac8057 0x1dc2c882d3006a) (w 0x29c17d83090482 0x24018809f05e2 0x33c014828d0b1a 0x6c00e83230056)) (q (w 0xa0c026401b888e 0xa60088402803b 0xae2c2825505e1 0x7540f48667039d) (w 0xd612584d48063 0x85a01cc23300e9 0x44c069404d83ee 0x1460e881cf02de))) (q (q (w 0x14e30b802f0a6d 0x11e202bc5c90b1d 0xd426740118022 0x34c0f5803e806b) (w 0x68c0d080e100fe 0x1660a9805d0a3e 0x10fa02dc0d50479 0xf4202ec2cd05a2)) (q (w 0x29405c405f8442 0x1d609c829680d7 0x137203bc2d30629 0x4dc1f640798216) (w 0xc24183826c80ff 0x25632c85a6811b 0x2660d2858907a5 0x11da024c2fb0091))))) (q (q (q (q (w 0x18d416c409b8362 0x44421c40a38c2a 0x5bc068837b0ce2 0xb04161843e814f) (w 0x2e6218837c816b 0xa9c22f82bf0add 0x306117831d0916 0x11b4062c5470b4d)) (q (w 0x87c01c40c9871e 0x33e07d85308073 0x19d206fc1690c01 0x30426c40e18706) (w 0x151c26d84d509ae 0xa9c02c85468183 0x1cc03384a7058e 0x135c26a817500f6))) (q (q (w 0xcda02cc0a900f6 0x6740ba80590686 0x135200ac0a9002a 0x36c1e88283056a) (w 0xe4c196839f0746 0x136c1b78523071e 0x174c06540598256 0x35c15b82d50456)) (q (w 0x8ec14c83a304fe 0xe4c195832d0182 0x1642238523071e 0x314246846d08c2) (w 0x54c06f8547099a 0x135c069812b022e 0xcf41a6834f064a 0x57424080a309be)))) (q (q (q (w 0x8c001806702d2 0x8e0ba84db002a 0x8c08580cd00d5 0x148c0644015802a) (w 0x692011c4db09ae 0xfec22a4059802a 0x5e243801680d7 0x3fa03dc14f018d)) (q (w 0x1ec00b80a3870a 0x68200bc14f099a 0xfc004405980b2 0x1ee18485cc807f) (w 0xe5a01fc053007d 0xdfc0534053874e 0x6e1fd801a814f 0x512054c3f70b51))) (q (q (w 0xf0400d40c187fa 0xde16e80368037 0x133a035c2c500d5 0x1dc26e40c78aea) (w 0x5c2674077890e 0x1400380408193 0x31e06384dc800b 0x32e323813b0b6d)) (q (w 0x2206bc3ad0459 0x16ea041c0830a6a 0x27415740db867a 0xc6413d85f081bf) (w 0x6ec26e40e5862a 0x3b625780eb894e 0x13f4272856b0a29 0x3e407a832c81df)))))) (q (q (q (q (q (w 0x86081802081eb 0x3de282862f0a21 0x111a07cc44d0561 0x6dc24840fb8626) (w 0x8bc16282b281ff 0x41e17d80c08207 0x3060dd82c90181 0x1372088c65509b5)) (q (w 0x56428841138b96 0x121a012c4e9004a 0x70a051c5470146 0x3e208bc1df02be) (w 0x173c0e8411984fe 0x4960e881ed0a02 0x1372096c15b0cbd 0xa3426d41318462))) (q (q (w 0x4e60b684da8267 0x136a09dc3ab09b5 0x5e426d41418736 0x5161c483268287) (w 0xc520a3c0a30631 0xa2c26d41578146 0x57e051831682b3 0x136a0b0c17509b5)) (q (w 0xe2419241638752 0x5b6051859082d7 0x136a0b7c0a30331 0x28c20741718b7a) (w 0x5d6051847682e7 0x122a0bbc0a307dd 0x28c29c41798146 0x5f6051848c82f7)))) (q (q (q (w 0x136a0bfc29309b5 0x184426d418184d2 0x626051852c830b 0x46a0c5c0a30cad) (w 0x28c303411b8146 0x65e33184da831b 0x1b20ccc0a30815 0x157c26d406d8712)) (q (w 0x67633984da8337 0x136a0cfc3890cd1 0x61c26d41af8ca2 0x6de2dc84da830f) (w 0x136a0e1c23f09b5 0x90c26d41c58bc2 0x70605181c0838f 0x7220e6c41d09b5))) (q (q (w 0x28c0c941c98146 0x73e05182288327 0x1242061c3890185 0x19426d41db8146) (w 0x48e051812280cb 0x13203dc38900f5 0x14426d404d8146 0x77e2b184da80a3)) (q (w 0xa9a029c05309b5 0x29c26d41e18146 0x796051848e814f 0x136a013c02709b5) (w 0xe242f1403f807e 0xde01b84da83d3 0x252011c3890045 0x18ac26d40958146))))) (q (q (q (q (w 0x32e06584da83d7 0x164a06bc0d709b5 0x28c04d41ed8146 0x39605180e48137) (w 0x3fa077c0a301dd 0x28c07b40ff8146 0x28e051865a81ef 0x9620f7c4970931)) (q (w 0x6b40f641f18266 0xfac1ba829083e7 0xc742fe41f787da 0x132c13141fb82fa) (w 0x5b20fec4d709b2 0x5cc22841ff85f6 0x5060ae81408403 0xe1a0cec1370339))) (q (q (w 0x7ba0e1c1c70386 0xb14035836d04fa 0x920e3c387067a 0x15f40e384a104fa) (w 0x9dc0cc40258ce2 0xe7c0e184d5004a 0x52c09b84cd07d2 0x644338815502a6)) (q (w 0x962a282fb06ee 0xe7c26e857500d5 0xddc0a9813707d2 0x132035c4d505f6) (w 0x2401c85690852 0x171c0e880a509a6 0x54c1f2815d035e 0x65c088806700aa)))) (q (q (q (w 0x1ac18981330482 0x3440c88545004a 0xddc03f8309019a 0x55a012c377033a) (w 0x114417d808d057e 0xe61bb807f02e6 0x9401c813700d9 0x86010808e804b)) (q (w 0xb6201cc39f0281 0x534028404d857e 0xa940ae82d90046 0x18840ea803107b2) (w 0x12ec05082bf041e 0x9f40a38199060a 0x137c24a817b0a86 0x53c269814b0216))) (q (q (w 0x6540ed403182a2 0x484023813480a3 0xc442c2404781ce 0x184c31e80d280ab) (w 0x129a035c11f019e 0x69401a407780ee 0x26419c407f80ce 0x2361a583f101c6)) (q (w 0x34a04cc14b0015 0xafc04c81850202 0x34613a8494819f 0x38e08086310bfd) (w 0x1161e6804502bd 0x322055c0ab0085 0x62c05684d308d6 0x13440e680ab0086)))))))) (q (q (q (q (q (q (q (w 0x45c1d280948087 0x400e809702ca 0x11c4021803b007a 0x134424a80b50836) (w 0xb040e684bb0606 0x51c0af82bf0586 0x4341e0831309aa 0x5dc2068413086e)) (q (w 0x18ca000c04507ae 0x38c17085fb0a8a 0xfc4022800104ee 0x6100810d0016) (w 0x129c13e82c70311 0x76000831309aa 0x129c13e82c7028d 0x7600e84948077))) (q (q (w 0x156201ec1f509bd 0x10e03882dd0626 0x5ba022c31303e1 0xbca01cc1750072) (w 0xfc0d140718266 0x3e201fc1610336 0x26c0b7817b0716 0x1012034c1b100d2)) (q (w 0x18840ed81e70372 0x2560b98431066a 0x46a049c5fb0125 0x9dc03a409781aa) (w 0x26e2a084a680eb 0x2ae103830d03ed 0x9e4139825d0331 0x1352056c17b088a)))) (q (q (q (w 0x3262538313058e 0x134a071c10702d9 0x5c0b984dd0172 0x137403484ce8173) (w 0xc4c06480b909aa 0x5d41ec81ec80d3 0x137a05cc1bb02da 0x3240dd80b901c6)) (q (w 0x2e600b84dd09a6 0xe60bd81190071 0xe2073c0b9099d 0x135406484dd0362) (w 0x2e40348313006a 0x22201cc4a701ce 0xe418986030766 0xf3c0ac864480d3))) (q (q (w 0x61409d81710446 0x22601c831301a6 0xf205cc15903d5 0x13440518495072a) (w 0x512073c0390192 0x2ec14b863d06b6 0x62425d82770142 0x39c03484df0152)) (q (w 0xc4c01c80c907e2 0x32403a818880d3 0x9ac0f940758072 0x42c26f40a182da) (w 0x133c01a81cf0142 0x1d406980f3011a 0xc4c26a80390192 0x1162034c4d300d2))))) (q (q (q (q (w 0x19c03f80a181b6 0xc4c0bc81e108be 0x78401a80390192 0x32426a84d7013a) (w 0x125201ac31300d2 0xd406480a30b8a 0x3240ff80ca806b 0x1d404440698072)) (q (w 0x1d601c8313011a 0x1d403fc115099d 0x12a03ac03509a6 0x110c13882fd04f6) (w 0x5f40b681890896 0x42c01c404b82f2 0x22602584de8073 0x135404e80c90072))) (q (q (w 0x1a404440398626 0xc4c26a809d0072 0xd603a80350192 0x5ec2a1803b015d) (w 0xd601a831309aa 0x12a01cc09d03c9 0xd4253403b813a 0x1a62a78086806b)) (q (w 0x1d613e81510929 0x1a401a800b0226 0x1d40a3804d00d3 0x5cc22880350016) (w 0x34c06e85f2809b 0x4402085308113 0x22408f804700ae 0x48401a83f10106)))) (q (q (q (w 0x1ac00281e88023 0x1608f80e105da 0x242ff806f0b91 0xd429a80350106) (w 0x4400240478242 0x460a8800a800b 0x5ac01a80470015 0x21426e4047809a)) (q (w 0x20e26784d300d7 0x42c0e54047808e 0x19e402384d309a2 0xd4005804d02d6) (w 0x11c0a88004808f 0x5ac01a800b0cf2 0x54424e4005809a 0x2c18980f704fa))) (q (q (w 0x25c0d24047806a 0x1374081806709b2 0x5ec22684d5045e 0x5cc22880470626) (w 0x17a023c04d000a 0x69202fc3d301b6 0xafc01c80670142 0x8bc0bc845f00be)) (q (w 0x135402380d309ae 0xc4c01a800b0186 0xd4005814b009a 0x17e04c8034808f) (w 0x2408e80a50249 0x5407e8008810b 0x1cc01c82c5010a 0x2c02b806700de)))))) (q (q (q (q (q (w 0x2c043814b006a 0x560268047006a 0xf4c0a8818f0041 0x137408080d307a2) (w 0xd400582bf058a 0x54003808109aa 0x37a003c3130006 0xcc003816d0092)) (q (w 0x5ec22684d5005e 0x3c2010c313009a 0xbdc0168149029a 0x5b406f82fb04fe) (w 0x54400e809f000e 0x2c1f880030042 0x113400a84d5006a 0x1e189804d02f6))) (q (q (w 0xfc407880410805 0xfc400980288043 0x3400781488027 0x184009800d811e) (w 0x54400e802101a6 0xafc16284dd0202 0x13401a800b07e2 0x4a4189801509aa)) (q (w 0x82007c005000e 0x144267401382a2 0x10c4077811b09a6 0xe54268402182e6) (w 0x2ac26f84d30053 0x84006803505c2 0x544069801d00c2 0x19c156814d0026)))) (q (q (q (w 0x4a4007803901be 0x2c1f884d7000e 0x113400a84d5006a 0x14189804d02f6) (w 0x1601a800b0296 0x2c01880150105 0x2c0a78005006a 0x53c0054005806a)) (q (w 0x4e40d04007806a 0x9a006c00501d2 0x44000400f800a 0xc2c06b4001806a) (w 0x7740e44011800a 0x2c00684d109a6 0x400884df006a 0x17c069400d801e))) (q (q (w 0x534005400d801a 0x34a006c00d006a 0x418580d706e6 0xd4005814d000a) (w 0x1374162803a8003 0x3418984d5000a 0x6da000c00109be 0x73417085fb06e2)) (q (w 0x12a007c005006a 0x1401a809d019e 0x3c26f831309aa 0x137a000c00d0002) (w 0x37c13f80530076 0x13540028035019e 0xc4c0bd844d0646 0x6034800d0002))))) (q (q (q (q (w 0x69c004806f00c9 0x2c002816101fa 0x7c0b6400d806a 0xb140e480e302ea) (w 0x31c18984d509ba 0x6000800d09a6 0xafc0c285b10bfd 0xd400580750312)) (q (w 0x1252005c001000a 0x624025827d007a 0x1401a809d019e 0x4189800b09aa) (w 0x162238001800e 0x57a003c0010c31 0x392005c2790602 0x6cc203800d80ba))) (q (q (w 0x41f9400f8016 0x11ea009c3810023 0x6fc12f40158002 0x101c23484730642) (w 0x5e423781d703b2 0x1e00384cc803b 0x26000802b0011 0x73200fc1e70c41)) (q (w 0x4bc03140218302 0x58c2e040278ada 0x56c06884cc8057 0x111407d84d5029e) (w 0x4e00984d702f6 0x53c266815b0121 0x13642688177084a 0x417c40138026)))) (q (q (q (w 0xbe000858a805b 0x962018c0010b85 0x400d40358002 0xe600085848037) (w 0x1c201ec00100a9 0x4f42d740018002 0x9e09e80268083 0x9b2023c13d0871)) (q (w 0x134a015c5fb0056 0x12e03580498026 0x42a026c1090a65 0x137c0258025804a) (w 0x1712014c0490052 0x133c00c80730796 0xa4267801b0052 0x76a00cc01509ba))) (q (q (w 0x134c00c802981d6 0xa426940198026 0x6600c80bf0026 0x76416782cb0a99) (w 0x188408981b50372 0x9f426e81db015a 0x134c26884950cbe 0x6600c80070026)) (q (w 0x4c268861d09a5 0xda200cc0190976 0x7412881c10306 0x43c0ed80f506b2) (w 0x4ac26c84cb03fa 0xf041eb810b004e 0x119426b84d309a2 0x5f42308013018a))))))) (q (q (q (q (q (w 0xe5426f802102d6 0x1c00984d309a2 0x7d400c401d8032 0x1c13a84950396) (w 0x135426b84d309a2 0x740be84430026 0x660de8013802a 0x4a00ec1690025)) (q (w 0x29400940278286 0x1260e880128053 0x59a025c1d30025 0x58400940198032) (w 0x14e0fc801280a3 0x4a018c0310025 0x11c009405583be 0x15e0538012808f))) (q (q (w 0x4a02cc0590025 0x66c009405d8992 0x4e01f801280bf 0x2c40bf82450125) (w 0x2cc01e82d5044a 0x4017800300fa 0x4cc0248045038a 0xe2b380228003)) (q (w 0x7ec1b385cf033d 0x76c0d6809a805f 0x1c0968192807b 0xf4041403f89ae) (w 0x2dc19e809d09aa 0x136408d817d08c2 0xfc26984d701b2 0x542678007000a)))) (q (q (q (w 0x7b423e800c807b 0x5ec2a1800b001e 0x164231805a8017 0x79c0f180f5082e) (w 0x117c1e0862103b6 0x574020400d82f2 0x14c30d839f0046 0x1400b810b019a)) (q (w 0xb4019804a801f 0x3426f402d806a 0x134c00284cb001e 0x135c003803d002e) (w 0x22c093400d802a 0xe401482fb00ee 0x6340ae827f005a 0x5ec2a184cb0046))) (q (q (w 0x3e00b817709ae 0x7541e381ff07d5 0x3c1cf862103b6 0xf400b84d300f6) (w 0x3426e8015000e 0x4fc1da400f800a 0x74011802f078a 0x754036804702ba)) (q (w 0x137c007862103b6 0x137401e801709a6 0x5e422f84d9001a 0x5426b8007000a) (w 0x642138094801f 0xcd4001818d009e 0x10dc00783d70742 0x137400281770996))))) (q (q (q (q (w 0x134c00a84d7001a 0xe01e80170322 0x36253807f09a5 0x38a007c0030041) (w 0x3c07684dd0262 0x34269800300a2 0x1740608078801b 0x1354163868305f6)) (q (w 0x3626984a7001a 0x3426f801f0015 0x2e25384d301fe 0x2f2006c02900a9) (w 0x3e001801100ae 0x994188400b8016 0x44401380090062 0x2c01b81330086))) (q (q (w 0x2004c0030172 0x242a58027030e 0x2c01b80430222 0x600183230172) (w 0x426a80b50075 0x133c01284df0006 0x134015840704b6 0x76c20481ab0352)) (q (w 0x136400a84d702fa 0xc00384d3099e 0x604180050016 0x35400381050245) (w 0x22c009800d03aa 0x14400581a300b2 0x6a002c4d30006 0x1374001801500be)))) (w 0x78001000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2569732 : (runProg 5 (evenMask 217) (s2569732,get4 s2569732 0) p2569732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h55 h56 h59 h61 h79 h88 h92 h95 h97 h103 h109 h112 h120 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2569732 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1540,Z3317,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z564 u79 79),Z2067,Z3874,(R Z564 u79 79)⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u48 Z2343 48),Z4077,(R u88 (R u82 Z1009 82) 88)⟩,⟨Z1288,(R u127 Z2843 127),Z1288,Z1288⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1736 98),Z3540,(R Z190 u66 66)⟩,⟨(R u109 Z654 109),(R u98 Z2152 98),Z3916,(R u109 Z654 109)⟩,⟨Z1065,Z2525,Z1065,Z1065⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z2966,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u98 Z1827 98),Z3680,(R (R Z348 u79 79) u103 103)⟩,⟨Z815,(R u48 Z2224 48),Z3946,Z815⟩,⟨(R (R Z1150 u24 24) u31 31),(R (R Z2673 u50 50) u56 56),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3071,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z497,(R u34 Z1912 34),Z3789,Z497⟩,⟨Z951,Z2269,Z4039,Z951⟩,⟨Z1247,(R Z2748 u125 125),Z1247,Z1247⟩,⟨Z1510,Z3220,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1546,Z3335,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z604,Z2093,Z3882,Z604⟩,⟨Z1027,(R u109 Z2363 109),Z4122,Z1027⟩,⟨(R u82 Z1323 82),Z2912,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u39 Z1751 39),Z3572,(R u65 Z226 65)⟩,⟨Z671,(R u98 Z2161 98),Z3923,Z671⟩,⟨(R Z1074 u81 81),Z2597,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1395,Z2994,Z1395,Z1395⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1837 98),Z3716,(R u1 Z417 1)⟩,⟨(R (R Z827 u79 79) u112 112),Z2233,Z3959,(R (R Z827 u79 79) u112 112)⟩,⟨(R Z1181 u95 95),Z2681,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1479,(R Z3092 u59 59),Z1479,Z1479⟩⟩,⟨⟨Z522,(R u98 Z1948 98),Z3817,Z522⟩,⟨Z961,(R u109 Z2309 109),Z4048,Z961⟩,⟨Z1262,(R (R Z2779 u50 50) u56 56),Z1262,Z1262⟩,⟨Z1516,(R (R Z3225 u125 125) u128 128),Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1628 u24 24) u31 31),Z3378,(R u65 Z125 65)⟩,⟨(R Z616 u92 92),Z2106,Z3886,(R Z616 u92 92)⟩,⟨Z1039,(R Z2381 u112 112),Z4156,Z1039⟩,⟨Z1341,(R (R Z2935 u59 59) u61 61),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z238 65),Z1780,Z3614,(R u65 Z238 65)⟩,⟨Z713,(R (R Z2193 u47 47) u59 59),Z3934,Z713⟩,⟨(R u82 Z1107 82),(R (R Z2620 u55 55) u59 59),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1404,Z3003,Z1404,Z1404⟩⟩,⟨⟨(R u65 Z440 65),(R u39 Z1855 39),Z3758,(R u65 Z440 65)⟩,⟨(R u82 Z910 82),(R u48 Z2241 48),(R (R Z3965 u15 15) u79 79),(R u82 Z910 82)⟩,⟨(R u120 (R u88 Z1218 88) 120),Z2693,(R u120 (R u88 Z1218 88) 120),(R u120 (R u88 Z1218 88) 120)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z542,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3848,Z542⟩,⟨(R Z967 u81 81),(R (R u109 Z2323 109) u125 125),Z4060,(R Z967 u81 81)⟩,⟨Z1271,Z2787,Z1271,Z1271⟩,⟨Z1530,(R u127 Z3260 127),Z1530,Z1530⟩⟩⟩,⟨⟨⟨Z172,(R u88 Z1646 88),Z3489,Z172⟩,⟨(R (R Z640 u15 15) u45 45),(R u34 Z2125 34),Z3903,(R (R Z640 u15 15) u45 45)⟩,⟨Z1058,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z4165,Z1058⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2960 u123 123) u125 125),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1794 u97 97) u103 103),Z3620,(R Z296 u66 66)⟩,⟨Z720,(R Z2219 u123 123),Z3939,Z720⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z2645 u123 123),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨Z1412,(R Z3013 u114 114),Z1412,Z1412⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1901 u97 97) u103 103),Z3763,(R u65 Z449 65)⟩,⟨Z935,Z2257,(R (R Z3976 u15 15) u79 79),Z935⟩,⟨(R u120 (R u88 Z1227 88) 120),(R (R Z2726 u55 55) u61 61),(R u120 (R u88 Z1227 88) 120),(R u120 (R u88 Z1227 88) 120)⟩,⟨Z1502,Z3196,Z1502,Z1502⟩⟩,⟨⟨Z554,(R u48 (R u39 Z2013 39) 48),Z3861,Z554⟩,⟨(R u18 Z985 18),(R (R u109 Z2328 109) u125 125),Z4068,(R u18 Z985 18)⟩,⟨Z1280,Z2799,Z1280,Z1280⟩,⟨Z1535,(R u63 Z3268 63),Z1535,Z1535⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1541,Z3318,(R u65 Z24 65)⟩,⟨Z565,Z2080,Z3875,Z565⟩,⟨(R u82 Z1012 82),(R u48 Z2344 48),Z4078,(R u82 Z1012 82)⟩,⟨(R u18 Z1290 18),(R u127 Z2847 127),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z194,(R u98 Z1739 98),Z3542,Z194⟩,⟨(R u109 Z663 109),(R u98 Z2154 98),Z3917,(R u109 Z663 109)⟩,⟨Z1069,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1069,Z1069⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z2972,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R u98 Z1828 98),Z3684,(R (R Z377 u16 16) u24 24)⟩,⟨Z817,(R u48 Z2228 48),Z3950,Z817⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u120 Z2678 120),(R (R (R Z1151 u24 24) u31 31) u55 55),(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3085,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z498,(R u34 Z1916 34),Z3794,Z498⟩,⟨Z952,(R Z2271 u112 112),Z4044,Z952⟩,⟨Z1248,(R Z2750 u125 125),Z1248,Z1248⟩,⟨Z1513,Z3221,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1547,Z3337,(R u1 Z101 1)⟩,⟨(R Z612 u92 92),(R u109 Z2096 109),Z3883,(R Z612 u92 92)⟩,⟨Z1032,(R u109 Z2365 109),Z4123,Z1032⟩,⟨(R u82 Z1331 82),Z2922,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u39 Z1752 39),Z3579,(R u65 Z232 65)⟩,⟨Z680,Z2170,Z3924,Z680⟩,⟨Z1076,(R (R Z2615 u55 55) u59 59),Z1076,Z1076⟩,⟨Z1399,Z2995,Z1399,Z1399⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1839 98),Z3719,(R u1 Z421 1)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u48 Z2235 48),Z3960,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u120 (R u88 Z1212 88) 120),Z2682,(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,⟨Z1490,(R Z3094 u59 59),Z1490,Z1490⟩⟩,⟨⟨Z528,(R u98 Z1949 98),Z3830,Z528⟩,⟨Z962,(R u109 Z2311 109),Z4049,Z962⟩,⟨Z1264,(R u120 Z2781 120),Z1264,Z1264⟩,⟨Z1527,(R (R Z3226 u125 125) u128 128),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1629 u16 16) u31 31),Z3399,(R u65 Z128 65)⟩,⟨(R Z617 u92 92),(R u109 Z2109 109),Z3896,(R Z617 u92 92)⟩,⟨Z1051,(R u127 (R u109 Z2420 109) 127),Z4157,Z1051⟩,⟨Z1343,(R (R Z2938 u59 59) u61 61),Z1343,Z1343⟩⟩,⟨⟨(R u65 Z239 65),Z1781,Z3616,(R u65 Z239 65)⟩,⟨Z716,(R (R Z2195 u47 47) u59 59),Z3935,Z716⟩,⟨(R u82 Z1108 82),(R Z2641 u123 123),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1406,Z3004,Z1406,Z1406⟩⟩,⟨⟨(R u65 Z443 65),(R u109 Z1886 109),Z3759,(R u65 Z443 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2242 48),(R (R Z3966 u15 15) u79 79),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u120 (R u88 Z1223 88) 120),(R (R Z2721 u55 55) u61 61),(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z546,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3849,Z546⟩,⟨Z970,(R (R u109 Z2325 109) u125 125),Z4062,Z970⟩,⟨Z1273,Z2788,Z1273,Z1273⟩,⟨Z1532,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1532,Z1532⟩⟩⟩,⟨⟨⟨Z184,(R (R (R Z1655 u92 92) u95 95) u128 128),Z3495,Z184⟩,⟨(R u109 Z651 109),(R u98 Z2145 98),Z3907,(R u109 Z651 109)⟩,⟨Z1059,Z2488,Z4166,Z1059⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2961 u123 123) u125 125),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u39 Z304 39),(R (R Z1795 u97 97) u103 103),Z3632,(R u39 Z304 39)⟩,⟨Z722,(R Z2221 u123 123),(R (R Z3940 u15 15) u79 79),Z722⟩,⟨(R u82 Z1120 82),(R Z2646 u123 123),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1413,(R Z3015 u114 114),Z1413,Z1413⟩⟩,⟨⟨(R u65 Z450 65),Z1905,Z3764,(R u65 Z450 65)⟩,⟨Z936,Z2258,(R (R Z3978 u15 15) u79 79),Z936⟩,⟨(R u120 (R u88 Z1228 88) 120),Z2733,(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,⟨Z1503,(R Z3198 u61 61),Z1503,Z1503⟩⟩,⟨⟨Z558,(R u48 (R u39 Z2016 39) 48),Z3866,Z558⟩,⟨(R u88 (R u82 Z997 82) 88),Z2329,Z4073,(R u88 (R u82 Z997 82) 88)⟩,⟨(R Z1282 u81 81),(R u127 (R u120 Z2834 120) 127),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z1536,(R u63 (R u48 Z3270 48) 63),Z1536,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1542,Z3327,(R u65 Z25 65)⟩,⟨Z595,(R (R Z2089 u33 33) u45 45),Z3880,Z595⟩,⟨Z1023,(R u48 Z2345 48),Z4118,Z1023⟩,⟨(R u82 Z1319 82),(R u120 (R u88 Z2898 88) 120),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z213 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3543,(R u1 Z213 1)⟩,⟨(R u109 Z664 109),(R u98 Z2157 98),Z3918,(R u109 Z664 109)⟩,⟨(R Z1070 u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2991 u50 50),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R u98 Z1829 98),Z3686,(R (R Z378 u16 16) u24 24)⟩,⟨Z820,(R u48 Z2229 48),Z3955,Z820⟩,⟨(R (R (R Z1153 u24 24) u31 31) u55 55),(R u120 Z2679 120),(R (R (R Z1153 u24 24) u31 31) u55 55),(R (R (R Z1153 u24 24) u31 31) u55 55)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3086,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1936 98),Z3803,(R Z510 u66 66)⟩,⟨Z953,(R u109 Z2304 109),Z4045,Z953⟩,⟨Z1254,(R Z2752 u125 125),Z1254,Z1254⟩,⟨Z1514,Z3222,Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1551,Z3339,(R u65 Z115 65)⟩,⟨(R Z614 u92 92),(R u109 Z2102 109),Z3884,(R Z614 u92 92)⟩,⟨Z1037,Z2374,Z4153,Z1037⟩,⟨(R u82 Z1332 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1754,Z3596,(R u65 Z233 65)⟩,⟨Z691,Z2185,Z3925,Z691⟩,⟨(R u18 Z1082 18),(R (R Z2616 u55 55) u59 59),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1400,Z2998,Z1400,Z1400⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1841 98),Z3722,(R u1 Z424 1)⟩,⟨(R u82 Z906 82),(R u48 Z2236 48),(R (R Z3963 u15 15) u79 79),(R u82 Z906 82)⟩,⟨(R u120 (R u88 Z1215 88) 120),(R u120 Z2690 120),(R u120 (R u88 Z1215 88) 120),(R u120 (R u88 Z1215 88) 120)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3111,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z532,(R u98 Z1950 98),Z3835,Z532⟩,⟨(R Z964 u81 81),(R u109 Z2317 109),Z4050,(R Z964 u81 81)⟩,⟨Z1265,(R u120 Z2782 120),Z1265,Z1265⟩,⟨Z1528,(R (R Z3227 u125 125) u128 128),Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z1630 u16 16) u24 24) u31 31),Z3441,(R u65 Z129 65)⟩,⟨Z618,(R Z2114 u97 97),(R (R Z3897 u15 15) u79 79),Z618⟩,⟨Z1053,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z4160,Z1053⟩,⟨Z1349,Z2948,Z1349,Z1349⟩⟩,⟨⟨(R Z272 u2 2),Z1782,Z3618,(R Z272 u2 2)⟩,⟨Z718,Z2203,Z3937,Z718⟩,⟨(R u82 Z1109 82),(R Z2642 u123 123),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1407,Z3007,Z1407,Z1407⟩⟩,⟨⟨(R u65 Z446 65),(R u109 Z1887 109),Z3760,(R u65 Z446 65)⟩,⟨Z917,Z2252,(R (R Z3970 u15 15) u79 79),Z917⟩,⟨(R u120 (R u88 Z1224 88) 120),(R (R Z2722 u55 55) u61 61),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,⟨Z1500,(R (R Z3123 u92 92) u128 128),Z1500,Z1500⟩⟩,⟨⟨Z547,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3858,Z547⟩,⟨(R u18 Z972 18),(R (R u109 Z2326 109) u125 125),Z4063,(R u18 Z972 18)⟩,⟨Z1274,(R u120 Z2793 120),Z1274,Z1274⟩,⟨Z1533,(R u63 Z3265 63),Z1533,Z1533⟩⟩⟩,⟨⟨⟨Z185,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3496,Z185⟩,⟨Z652,(R u98 Z2148 98),Z3912,Z652⟩,⟨Z1063,Z2499,Z4167,Z1063⟩,⟨Z1381,(R (R Z2964 u123 123) u125 125),Z1381,Z1381⟩⟩,⟨⟨(R u39 Z307 39),(R u34 Z1802 34),Z3639,(R u39 Z307 39)⟩,⟨Z723,(R Z2222 u123 123),Z3944,Z723⟩,⟨Z1129,Z2647,Z1129,Z1129⟩,⟨Z1447,(R Z3016 u114 114),Z1447,Z1447⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1910 34),Z3765,(R u65 Z452 65)⟩,⟨Z948,Z2259,(R (R Z3979 u15 15) u79 79),Z948⟩,⟨Z1235,Z2736,Z1235,Z1235⟩,⟨Z1504,(R Z3199 u61 61),Z1504,Z1504⟩⟩,⟨⟨(R Z559 u79 79),(R u48 (R u39 Z2020 39) 48),Z3868,(R Z559 u79 79)⟩,⟨(R u82 Z999 82),(R u48 Z2341 48),Z4074,(R u82 Z999 82)⟩,⟨(R Z1285 u81 81),(R u127 (R u120 Z2837 120) 127),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1538,(R u63 Z3271 63),Z1538,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1545,Z3328,(R u65 Z28 65)⟩,⟨Z598,(R u109 Z2091 109),Z3881,Z598⟩,⟨Z1025,(R u109 Z2361 109),Z4121,Z1025⟩,⟨(R u82 Z1322 82),(R (R u120 Z2906 120) u128 128),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1746,Z3553,(R u65 Z225 65)⟩,⟨(R Z665 u79 79),(R u98 Z2160 98),(R (R Z3919 u15 15) u79 79),(R Z665 u79 79)⟩,⟨(R Z1072 u81 81),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2992,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z401,(R u98 Z1836 98),Z3697,Z401⟩,⟨(R (R Z825 u79 79) u112 112),(R u48 Z2230 48),Z3956,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R (R Z1154 u24 24) u31 31) u55 55),(R u120 Z2680 120),(R (R (R Z1154 u24 24) u31 31) u55 55),(R (R (R Z1154 u24 24) u31 31) u55 55)⟩,⟨Z1478,Z3087,Z1478,Z1478⟩⟩,⟨⟨Z512,(R u98 Z1937 98),Z3806,Z512⟩,⟨Z960,(R u109 Z2306 109),Z4047,Z960⟩,⟨(R Z1256 u17 17),Z2753,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1515,(R (R Z3224 u125 125) u128 128),Z1515,Z1515⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1606,Z3341,(R u65 Z117 65)⟩,⟨(R Z615 u92 92),(R u109 Z2103 109),Z3885,(R Z615 u92 92)⟩,⟨Z1038,Z2375,Z4155,Z1038⟩,⟨(R u82 Z1334 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u39 Z1763 39),Z3613,(R u65 Z237 65)⟩,⟨Z701,(R (R Z2191 u47 47) u59 59),Z3929,Z701⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R Z2619 u55 55) u59 59),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨Z1401,Z3001,Z1401,Z1401⟩⟩,⟨⟨(R u1 Z426 1),Z1852,Z3756,(R u1 Z426 1)⟩,⟨(R u82 Z907 82),(R u48 Z2240 48),(R (R Z3964 u15 15) u79 79),(R u82 Z907 82)⟩,⟨(R u120 (R u88 Z1217 88) 120),(R u120 Z2691 120),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z541,(R u39 Z1962 39),Z3837,Z541⟩,⟨(R Z966 u81 81),(R u109 Z2320 109),Z4059,(R Z966 u81 81)⟩,⟨Z1268,(R u120 Z2783 120),Z1268,Z1268⟩,⟨Z1529,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z1631 u16 16) u24 24) u31 31),Z3488,(R u65 Z130 65)⟩,⟨Z624,Z2117,Z3901,Z624⟩,⟨Z1057,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z4161,Z1057⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2959 u123 123) u125 125),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z282,Z1792,Z3619,Z282⟩,⟨Z719,(R Z2217 u123 123),Z3938,Z719⟩,⟨(R u88 (R u82 Z1113 82) 88),(R Z2644 u123 123),(R u88 (R u82 Z1113 82) 88),(R u88 (R u82 Z1113 82) 88)⟩,⟨Z1411,Z3010,Z1411,Z1411⟩⟩,⟨⟨(R u65 Z447 65),(R u109 Z1898 109),Z3762,(R u65 Z447 65)⟩,⟨Z924,Z2253,(R (R Z3975 u15 15) u79 79),Z924⟩,⟨(R u120 (R u88 Z1226 88) 120),(R (R Z2724 u55 55) u61 61),(R u120 (R u88 Z1226 88) 120),(R u120 (R u88 Z1226 88) 120)⟩,⟨Z1501,Z3177,Z1501,Z1501⟩⟩,⟨⟨Z548,Z2011,Z3860,Z548⟩,⟨(R u18 Z973 18),(R (R u109 Z2327 109) u125 125),Z4064,(R u18 Z973 18)⟩,⟨Z1277,(R u120 Z2794 120),Z1277,Z1277⟩,⟨Z1534,(R u63 (R u48 Z3267 48) 63),Z1534,Z1534⟩⟩⟩,⟨⟨⟨Z187,(R u98 Z1735 98),Z3536,Z187⟩,⟨(R u109 Z653 109),(R u98 Z2151 98),Z3915,(R u109 Z653 109)⟩,⟨Z1064,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1064,Z1064⟩,⟨(R (R Z1388 u92 92) u95 95),Z2965,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1826 98),Z3641,(R u39 Z310 39)⟩,⟨Z814,Z2223,Z3945,Z814⟩,⟨Z1141,Z2655,Z1141,Z1141⟩,⟨Z1452,(R Z3017 u114 114),Z1452,Z1452⟩⟩,⟨⟨Z486,(R u34 Z1911 34),Z3787,Z486⟩,⟨Z950,Z2265,(R (R Z3980 u15 15) u79 79),Z950⟩,⟨Z1242,(R Z2747 u125 125),Z1242,Z1242⟩,⟨Z1506,(R Z3200 u61 61),Z1506,Z1506⟩⟩,⟨⟨(R Z560 u79 79),Z2064,Z3873,(R Z560 u79 79)⟩,⟨(R u82 Z1000 82),(R u48 Z2342 48),Z4076,(R u82 Z1000 82)⟩,⟨(R Z1286 u81 81),(R u127 (R u120 Z2841 120) 127),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z1539,(R u63 (R u48 Z3274 48) 63),Z1539,Z1539⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2569732 ok2569732)
