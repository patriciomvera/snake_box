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
private def s1640574 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 6912794631) (lf 3391803) (lf 9518817198302440800262)) (node (lf 118209782145171) (lf 118211661586583) (lf 11678277678) (lf 118209782145171)) (node (lf 127005875364007) (lf 16712016103) (lf 16913309820) (lf 127005875364007)) (node (lf 4094074931) (lf 139104664576181) (lf 4094074931) (lf 4094074931))) (node (node (lf 40133852274697) (lf 8560262142083443769480) (lf 3490135) (lf 40133852274697)) (node (lf 1269787) (lf 136903762026649) (lf 105564793733166) (lf 1269787)) (node (lf 58827831877675) (lf 129207851638955) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531963) (lf 16712106216) (lf 1531963) (lf 1531963))) (node (node (lf 1171471) (lf 183623811153990) (lf 3342701) (lf 1171471)) (node (lf 106113677893785) (lf 1827031) (lf 15369453626) (lf 106113677893785)) (node (lf 15906218155) (lf 9298226494919463764140) (lf 15906218155) (lf 15906218155)) (node (lf 106115557187757) (lf 1024065) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 14161240211) (lf 7852433491) (lf 138548129792016) (lf 14161240211)) (node (lf 1482921) (lf 2007269) (lf 14362083414) (lf 1482921)) (node (lf 32439284424723) (lf 1666395641519816754) (lf 32439284424723) (lf 32439284424723)) (node (lf 12953551008) (lf 3490079) (lf 12953551008) (lf 12953551008)))) (node (node (node (lf 1204363) (lf 126457260597382) (lf 3522875) (lf 1204363)) (node (lf 10330573028832560988180) (lf 999917878962077846) (lf 12886237248) (lf 10330573028832560988180)) (node (lf 8486322021408760414342) (lf 136904835915945) (lf 138554169589866) (lf 8486322021408760414342)) (node (lf 16443154611) (lf 9298276040563618513076) (lf 16443154611) (lf 16443154611))) (node (node (lf 900803498022609030) (lf 15772262603) (lf 3408231) (lf 900803498022609030)) (node (lf 10537361547) (lf 14967087307) (lf 128654538260526) (lf 10537361547)) (node (lf 58827831861259) (lf 1071985919098699946) (lf 58827831861259) (lf 58827831861259)) (node (lf 1414162721943142426) (lf 139104664527069) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 3154255887) (lf 1712209) (lf 3473779) (lf 3154255887)) (node (lf 105563922071696) (lf 106994141370980030466244642) (lf 117660629778496) (lf 105563922071696)) (node (lf 1360113478899384334) (lf 16040943847) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 139100906021037) (lf 3162371) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 86321931657363) (lf 14832836821) (lf 117657945423896) (lf 86321931657363)) (node (lf 1876149) (lf 1612345848116068390) (lf 827488) (lf 1876149)) (node (lf 102816619602099) (lf 134706483585203) (lf 102816619602099) (lf 102816619602099)) (node (lf 581699) (lf 3227941) (lf 581699) (lf 581699)))) (node (node (node (lf 4764917767) (lf 14564270279) (lf 3195205) (lf 4764917767)) (node (lf 119307817394327) (lf 53332287348761) (lf 15436374118) (lf 119307817394327)) (node (lf 3825606697) (lf 136904835670185) (lf 3825606697) (lf 3825606697)) (node (lf 1396146674501828646) (lf 8121131113) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 11476885643) (lf 14027432139) (lf 3539303) (lf 11476885643)) (node (lf 8117288054694580748428) (lf 122060556288154) (lf 105565330604086) (lf 8117288054694580748428)) (node (lf 129205167055019) (lf 15906726093) (lf 129205167055019) (lf 129205167055019)) (node (lf 103366643761306) (lf 139104597410012) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 114909770817679) (lf 114912656949392) (lf 3449251) (lf 114909770817679)) (node (lf 1368227) (lf 1089999767986790562) (lf 126456722931776) (lf 1368227)) (node (lf 130853629116558) (lf 16040960209) (lf 130853629116558) (lf 130853629116558)) (node (lf 106115557073053) (lf 3482023) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 1237015) (lf 16443416725) (lf 105563585773596) (lf 1237015)) (node (lf 56628003282983) (lf 128108608413863) (lf 16241279072) (lf 56628003282983)) (node (lf 102816619585683) (lf 1099011914909499570) (lf 102816619585683) (lf 102816619585683)) (node (lf 1679561) (lf 3457327) (lf 1679561) (lf 1679561)))) (node (node (node (lf 11208417415) (lf 14027399305) (lf 3539279) (lf 11208417415)) (node (lf 972865490711134356) (lf 119311441764505) (lf 16644333688) (lf 972865490711134356)) (node (lf 127554691580040) (lf 1630362445917470762) (lf 127554691580040) (lf 127554691580040)) (node (lf 100617327796375) (lf 8121032761) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 24740957921293) (lf 15906513101) (lf 3441003) (lf 24740957921293)) (node (lf 157232243359758) (lf 16980353229) (lf 136351656640566) (lf 157232243359758)) (node (lf 8633913990596238000266) (lf 16980484301) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 33539064504349) (lf 1958111) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 10403111059) (lf 16309215443) (lf 9663922192) (lf 10403111059)) (node (lf 10773348927599370633250) (lf 958565) (lf 138551351017536) (lf 10773348927599370633250)) (node (lf 11215908654132547092496) (lf 15973843152) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 139100905906333) (lf 3424537) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 47832447049751) (lf 1540279456911376406) (lf 12885426206) (lf 47832447049751)) (node (lf 127005338443943) (lf 1071984270166769830) (lf 16242221170) (lf 127005338443943)) (node (lf 8929061901273753084066) (lf 139104933028083) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 125358554317000) (lf 3408183) (lf 125358554317000) (lf 125358554317000))))) (node (node (node (node (lf 1138823) (lf 56630687883271) (lf 3440955) (lf 1138823)) (node (lf 118209782145159) (lf 999917878962176198) (lf 12215148598) (lf 118209782145159)) (node (lf 127005875298439) (lf 15638257865) (lf 136354877866086) (lf 127005875298439)) (node (lf 7852204085) (lf 139104933028053) (lf 7852204085) (lf 7852204085))) (node (node (lf 110511187435657) (lf 1663051) (lf 3539287) (lf 110511187435657)) (node (lf 32437673631771) (lf 136903761928345) (lf 11677728814) (lf 32437673631771)) (node (lf 32438747488267) (lf 1071986469458690250) (lf 32438747488267) (lf 32438747488267)) (node (lf 1414163272303001642) (lf 16712106200) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 1140973575) (lf 183623811153934) (lf 3482023) (lf 1140973575)) (node (lf 106113677893777) (lf 6510288977) (lf 136351925076026) (lf 106113677893777)) (node (lf 15906349229) (lf 1958123) (lf 15906349229) (lf 15906349229)) (node (lf 106115557187741) (lf 991329) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 14161436819) (lf 14564368595) (lf 10200793112) (lf 14161436819)) (node (lf 1876137) (lf 1892455) (lf 15369683030) (lf 1876137)) (node (lf 63225878470707) (lf 1666395090623021106) (lf 63225878470707) (lf 63225878470707)) (node (lf 1581244) (lf 3522847) (lf 1581244) (lf 1581244)))) (node (node (node (lf 1335435) (lf 7047028807) (lf 3350935) (lf 1335435)) (node (lf 10330573028832560988168) (lf 999917328870719638) (lf 14362632278) (lf 10330573028832560988168)) (node (lf 1384489) (lf 16712016073) (lf 136355683172466) (lf 1384489)) (node (lf 16443220149) (lf 9150688575524852891828) (lf 16443220149) (lf 16443220149))) (node (node (lf 80396297311661228071944203) (lf 13758980235) (lf 3424615) (lf 80396297311661228071944203)) (node (lf 12550643867) (lf 14967087259) (lf 133052584837166) (lf 12550643867)) (node (lf 102815948431499) (lf 1941613) (lf 102815948431499) (lf 102815948431499)) (node (lf 103916399648939) (lf 139104664527037) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 3154370575) (lf 6510223377) (lf 3539315) (lf 3154370575)) (node (lf 352291) (lf 133606435250403) (lf 12885688384) (lf 352291)) (node (lf 1360112928808026126) (lf 16040943791) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 139100906021021) (lf 3326211) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 99516339658901) (lf 16443449557) (lf 10201333784) (lf 99516339658901)) (node (lf 1026919682631073954) (lf 1612345298024710182) (lf 1876064) (lf 1026919682631073954)) (node (lf 100617462112403) (lf 134156727894226) (lf 100617462112403) (lf 100617462112403)) (node (lf 614467) (lf 3326245) (lf 614467) (lf 614467)))) (node (node (node (lf 11208302727) (lf 15638012103) (lf 3440975) (lf 11208302727)) (node (lf 119307280507017) (lf 66526426882073) (lf 15704809578) (lf 119307280507017)) (node (lf 7046897705) (lf 1925227) (lf 7046897705) (lf 7046897705)) (node (lf 1396146674501828630) (lf 8121131097) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 13624369291) (lf 14832738507) (lf 3211625) (lf 13624369291)) (node (lf 8117414157133615939732) (lf 120960373571738) (lf 117659958689846) (lf 8117414157133615939732)) (node (lf 129205167022219) (lf 15906726061) (lf 129205167022219) (lf 129205167022219)) (node (lf 102816283967642) (lf 139104597409980) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 936828446616682632) (lf 1728595) (lf 3187075) (lf 936828446616682632)) (node (lf 1400995) (lf 827491) (lf 128655746220096) (lf 1400995)) (node (lf 26941189365777) (lf 15906709713) (lf 26941189365777) (lf 26941189365777)) (node (lf 139101174472877) (lf 3514795) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 30238650343447) (lf 1761367) (lf 10469769244) (lf 30238650343447)) (node (lf 30239724199943) (lf 1071984270166999238) (lf 16643981408) (lf 30239724199943)) (node (lf 133603213631667) (lf 133605831098546) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745097) (lf 3506479) (lf 1745097) (lf 1745097)))) (node (node (node (lf 13355901063) (lf 15638143177) (lf 3408215) (lf 13355901063)) (node (lf 972861642219094152) (lf 136903762043081) (lf 16912769148) (lf 972861642219094152)) (node (lf 1400875) (lf 1630362445917274154) (lf 1400875) (lf 1400875)) (node (lf 12282380454) (lf 8120901689) (lf 12282380454) (lf 12282380454))) (node (node (lf 112710479093899) (lf 15906611405) (lf 3457387) (lf 112710479093899)) (node (lf 157232243326990) (lf 16980353181) (lf 138550679928886) (lf 157232243326990)) (node (lf 3288703019) (lf 16980484269) (lf 3288703019) (lf 3288703019)) (node (lf 33539064438813) (lf 1949918) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 12013723795) (lf 14430134419) (lf 105562780467216) (lf 12013723795)) (node (lf 1384611) (lf 1876195) (lf 786499) (lf 1384611)) (node (lf 1466419) (lf 15973810384) (lf 1466419) (lf 1466419)) (node (lf 7084401006900703232156) (lf 3408159) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 100615582834835) (lf 1540278906820018198) (lf 786462) (lf 100615582834835)) (node (lf 100616656707719) (lf 1071983720075411622) (lf 16643981413) (lf 100616656707719)) (node (lf 8929043885775664726162) (lf 136905641320661) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1630279) (lf 3424567) (lf 1630279) (lf 1630279))))) (node (node (node (node (lf 1204359) (lf 127008023060679) (lf 3473723) (lf 1204359)) (node (lf 963853893275631750) (lf 999917878962176150) (lf 12483584058) (lf 963853893275631750)) (node (lf 6715398561535624495238) (lf 15638257833) (lf 138553901154406) (lf 6715398561535624495238)) (node (lf 12685058227) (lf 139104933028021) (lf 12685058227) (lf 12685058227))) (node (node (lf 110512261177481) (lf 7181279307) (lf 3514795) (lf 110512261177481)) (node (lf 32437539397643) (lf 977398781112287384) (lf 15369355310) (lf 32437539397643)) (node (lf 58827831894059) (lf 1071986469458690218) (lf 58827831894059) (lf 58827831894059)) (node (lf 1414163272303001626) (lf 16712007896) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 25840603766799) (lf 183623811121166) (lf 3391859) (lf 25840603766799)) (node (lf 106113677861009) (lf 1859683) (lf 138550948364346) (lf 106113677861009)) (node (lf 1433647) (lf 1958119) (lf 1433647) (lf 1433647)) (node (lf 139101174472891) (lf 991297) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 15944596496403) (lf 14832804051) (lf 100065759117336) (lf 15944596496403)) (node (lf 1482925) (lf 1612345848116297798) (lf 136353804124246) (lf 1482925)) (node (lf 63225610002451) (lf 134706483716307) (lf 63225610002451) (lf 63225610002451)) (node (lf 12953551008) (lf 3178789) (lf 12953551008) (lf 12953551008)))) (node (node (node (lf 1335443) (lf 7047159881) (lf 3547567) (lf 1335443)) (node (lf 119307280507029) (lf 1777753) (lf 786467) (lf 119307280507029)) (node (lf 3825541159) (lf 16712016041) (lf 138554706460786) (lf 3825541159)) (node (lf 1098981675319574676) (lf 9298262528114529304756) (lf 1098981675319574676) (lf 1098981675319574676))) (node (node (lf 10403029131) (lf 15772246155) (lf 3457383) (lf 10403029131)) (node (lf 12550627467) (lf 122060556353738) (lf 136351119769646) (lf 12550627467)) (node (lf 129205167038635) (lf 13429788191944442740780) (lf 129205167038635) (lf 129205167038635)) (node (lf 103366643826858) (lf 139104664395965) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 96216999387275) (lf 14027432081) (lf 3342709) (lf 96216999387275)) (node (lf 417827) (lf 1053968771944571042) (lf 12885729344) (lf 417827)) (node (lf 130853629149350) (lf 16040911023) (lf 130853629149350) (lf 130853629149350)) (node (lf 106115557138589) (lf 3350935) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 117108525703317) (lf 14564368533) (lf 136349643374616) (lf 117108525703317)) (node (lf 1368103) (lf 128108608643271) (lf 15435874400) (lf 1368103)) (node (lf 133602945179827) (lf 134156727894194) (lf 133602945179827) (lf 133602945179827)) (node (lf 811075) (lf 3408175) (lf 811075) (lf 811075)))) (node (node (node (lf 10134610055) (lf 14564335817) (lf 3457359) (lf 10134610055)) (node (lf 119307817394325) (lf 66526963769369) (lf 16241680498) (lf 119307817394325)) (node (lf 11342766217) (lf 58830516477995) (lf 11342766217) (lf 11342766217)) (node (lf 1396146674501730326) (lf 8121131065) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 13624500363) (lf 15906480331) (lf 3342697) (lf 13624500363)) (node (lf 8117414157133615890572) (lf 122059885199514) (lf 12214599734) (lf 8117414157133615890572)) (node (lf 6862972516324592599178) (lf 139104127639757) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1548349) (lf 139104597278908) (lf 1548349) (lf 1548349))) (node (node (lf 5570224147) (lf 14430150867) (lf 3219847) (lf 5570224147)) (node (lf 1466531) (lf 860261) (lf 133053792796736) (lf 1466531)) (node (lf 26941189333009) (lf 130857723298000) (lf 26941189333009) (lf 26941189333009)) (node (lf 139101174472861) (lf 3547567) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 47830836387863) (lf 1540279456911474758) (lf 136349911810076) (lf 47830836387863)) (node (lf 56628540203047) (lf 1071984270166999206) (lf 16912449632) (lf 56628540203047)) (node (lf 133602945163411) (lf 2007157) (lf 133602945163411) (lf 133602945163411)) (node (lf 1876169) (lf 3522863) (lf 1876169) (lf 1876169)))) (node (node (node (lf 13356032135) (lf 14564270217) (lf 3424599) (lf 13356032135)) (node (lf 972865490711134344) (lf 119311441666201) (lf 100067235512366) (lf 972865490711134344)) (node (lf 32438747504683) (lf 1630361895557480490) (lf 32438747504683) (lf 32438747504683)) (node (lf 12282380438) (lf 136905641238745) (lf 12282380438) (lf 12282380438))) (node (node (lf 918828891648401546) (lf 15906480269) (lf 3506539) (lf 918828891648401546)) (node (lf 1288046537603203086) (lf 139103053717661) (lf 105565599039546) (lf 1288046537603203086)) (node (lf 4094042157) (lf 15906480301) (lf 4094042157) (lf 4094042157)) (node (lf 68723570860061) (lf 1024121) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 14161207443) (lf 1089988771796639890) (lf 9664462864) (lf 14161207443)) (node (lf 1482915) (lf 1908965) (lf 15704342595) (lf 1482915)) (node (lf 32439284441139) (lf 15839592656) (lf 32439284441139) (lf 32439284441139)) (node (lf 9298010295745849426076) (lf 3440927) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 100615582834823) (lf 119311441748119) (lf 16643981342) (lf 100615582834823)) (node (lf 127005875314855) (lf 1908841) (lf 16644874360) (lf 127005875314855)) (node (lf 8929061900174174208146) (lf 136905641320629) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6912925767) (lf 3506487) (lf 6912925767) (lf 6912925767))))) (node (node (node (node (lf 1335431) (lf 117661167575174) (lf 3506491) (lf 1335431)) (node (lf 1253401) (lf 972895731106496662) (lf 12885426211) (lf 1253401)) (node (lf 8486285992611741450374) (lf 136904835915977) (lf 136355146301546) (lf 8486285992611741450374)) (node (lf 12148170901) (lf 136905641074869) (lf 12148170901) (lf 12148170901))) (node (node (lf 110512261243017) (lf 7181262859) (lf 3342691) (lf 110512261243017)) (node (lf 10537361555) (lf 14967087315) (lf 126455514972206) (lf 10537361555)) (node (lf 58827026554891) (lf 1071986469458493610) (lf 58827026554891) (lf 58827026554891)) (node (lf 1414163272302936090) (lf 2072701) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 2080514063) (lf 183623408467982) (lf 3424627) (lf 2080514063)) (node (lf 88521156264080) (lf 63229100089443) (lf 12885450816) (lf 88521156264080)) (node (lf 1360113478899417102) (lf 1958063) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 139100906021045) (lf 794689) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 46731190542357) (lf 16443416787) (lf 105563317338136) (lf 46731190542357)) (node (lf 1876141) (lf 1612345848116297766) (lf 138552827412566) (lf 1876141)) (node (lf 63225878437907) (lf 134706483716275) (lf 63225878437907) (lf 63225878437907)) (node (lf 1581216) (lf 3195173) (lf 1581216) (lf 1581216)))) (node (node (node (lf 89070240874630) (lf 14027399367) (lf 3178821) (lf 89070240874630)) (node (lf 88520954929289) (lf 66526963769431) (lf 1335392) (lf 88520954929289)) (node (lf 7046766631) (lf 15638012073) (lf 138555109113976) (lf 7046766631)) (node (lf 1499191) (lf 2039929) (lf 1499191) (lf 1499191))) (node (node (lf 11476787339) (lf 128656552321162) (lf 3506535) (lf 11476787339)) (node (lf 837755303000948874) (lf 122060556353690) (lf 138550143057966) (lf 837755303000948874)) (node (lf 102816082649227) (lf 16980484331) (lf 102816082649227) (lf 102816082649227)) (node (lf 103366643826842) (lf 139104127525053) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 1187857) (lf 14027399313) (lf 3252619) (lf 1187857)) (node (lf 811043) (lf 1089997568963535010) (lf 15369502784) (lf 811043)) (node (lf 130853629149326) (lf 16040960233) (lf 130853629149326) (lf 130853629149326)) (node (lf 139101174472885) (lf 3449251) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 954862087519248530) (lf 16443482325) (lf 138548666662936) (lf 954862087519248530)) (node (lf 30239724216359) (lf 128108608643239) (lf 15704342624) (lf 30239724216359)) (node (lf 133603213615283) (lf 134156727763122) (lf 133603213615283) (lf 133603213615283)) (node (lf 11953940565911115726914) (lf 3440943) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 11208351879) (lf 15638077641) (lf 3490127) (lf 11208351879)) (node (lf 720660063086346376) (lf 136903762043093) (lf 16643981347) (lf 720660063086346376)) (node (lf 15637749927) (lf 1630362445917470794) (lf 15637749927) (lf 15637749927)) (node (lf 1396146124410372118) (lf 8121032793) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 15944059559947) (lf 14832771277) (lf 3391851) (lf 15944059559947)) (node (lf 157232243359766) (lf 16980353237) (lf 15369420854) (lf 157232243359766)) (node (lf 8633859947400709554314) (lf 139104127639725) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 35738222026781) (lf 139104060407996) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 12013707411) (lf 16309199059) (lf 3416479) (lf 12013707411)) (node (lf 1859747) (lf 893029) (lf 136352327729216) (lf 1859747)) (node (lf 35737416622097) (lf 15973843176) (lf 35737416622097) (lf 35737416622097)) (node (lf 139100905971869) (lf 3457291) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 47832447000599) (lf 1540279456911474710) (lf 138548935098396) (lf 47832447000599)) (node (lf 100617059377319) (lf 8781695141208057757862) (lf 15705350250) (lf 100617059377319)) (node (lf 6863008549520194945170) (lf 112434676557187076642734132) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1745101) (lf 3244337) (lf 1745101) (lf 1745101)))) (node (node (node (lf 13745036271623) (lf 15638012041) (lf 3473751) (lf 13745036271623)) (node (lf 972865490711117960) (lf 136903762043033) (lf 102266258800686) (lf 972865490711117960)) (node (lf 58827026571307) (lf 130307900137643) (lf 58827026571307) (lf 58827026571307)) (node (lf 12282282134) (lf 136905574121688) (lf 12282282134) (lf 12282282134))) (node (node (lf 918828892453707914) (lf 5033746447) (lf 3539307) (lf 918828892453707914)) (node (lf 88521223381137) (lf 139103053652125) (lf 12483035194) (lf 88521223381137)) (node (lf 12684992683) (lf 139104127393965) (lf 12684992683) (lf 12684992683)) (node (lf 106115557187765) (lf 1024097) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 12013756563) (lf 1744981) (lf 136349106503696) (lf 12013756563)) (node (lf 1417385) (lf 1941733) (lf 16643981379) (lf 1417385)) (node (lf 63225610018867) (lf 1666395641519816786) (lf 63225610018867) (lf 63225610018867)) (node (lf 1581121) (lf 3473695) (lf 1581121) (lf 1581121))) (node (node (lf 118209782161559) (lf 122610110881943) (lf 16912449566) (lf 118209782161559)) (node (lf 100617059360903) (lf 13282196222757233557544) (lf 16912449637) (lf 100617059360903)) (node (lf 3825639475) (lf 139104664576213) (lf 3825639475) (lf 3825639475)) (node (lf 5839052807) (lf 3522871) (lf 5839052807) (lf 5839052807))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e2288c2590505 0x11441f74513842a 0xa7614e81f88a2b 0x144a216c3d10859) (w 0xf541f145178462 0xfc422183de87c7 0x146e038819c8a33 0x2e228ec125028d)) (q (w 0xcbc1aa451f8a32 0x148e14f83a48a43 0x1052292c30b073d 0xf1c23c45278886) (w 0x109420b452988f6 0xf3e1e783fa882f 0xf6c295c4570801 0x12f41e384be8a5b))) (q (q (w 0xf061e084f48a5f 0x3a244c489001d 0x1214007448f891e 0xa6614c829c890b) (w 0xff214ec3d107e1 0xf461f0819507a6 0xfc616f82e10761 0xf7420ec4510839)) (q (w 0x120c007453184f2 0xfd61ea83f48907 0xf82299c2b903f1 0xa7c1d143d387a6) (w 0x138c24580ea87c3 0xb7c17083b28917 0x140424d80ea89c7 0x3641e683ea8937)))) (q (q (q (w 0xfae1bc83a2879b 0x6b2280c1c103c5 0x123a29ac1af0062 0xfe229bc4a3025e) (w 0x65c0d283f98a56 0x14ee1bc836c8a73 0xe7a29ec3010a09 0x149c1ef453f86f2)) (q (w 0xefc1de84f28a83 0x11ec1e1847c8a87 0x132c1e184d68a8b 0xf1c1e284f289af) (w 0xf0c25c44d789ae 0x10b420f4547896a 0xfee28a83fa8a93 0x2ea28ac1850335))) (q (q (w 0x1144209454b8a62 0x1206240800e8827 0x1ba2a6c2c709dd 0xf0c2814187830e) (w 0x146405d454f89da 0x34408345518292 0x154e07b8150820f 0x15560df81690359)) (q (w 0x155e16e82e10741 0x156603d81710339 0x156e10a821b06b5 0x157609f8143064d) (w 0x7e22afc451088d 0xb7c1a0456184aa 0xfee1fd814a8ac7 0xf941e4c4530791))))) (q (q (q (q (w 0x49c1f2c0d90002 0x115c2224127823e 0x111422b842888a7 0x68c1fc81968853) (w 0x115c1f6444582c6 0x12b2200c4010acb 0x10222b3c4c3024a 0x3d417543d587aa)) (q (w 0x35c16d82ce8813 0x15a61978324859f 0x6422b5c1b50769 0xcbc1d843f987f2) (w 0x14ce15b85328adb 0x110c21d456f855a 0xedc0c583b08877 0x15ce09f814e8ae3))) (q (q (w 0x10da2bac1630349 0x99c12e445788ae 0x111c22884388aef 0xbda21cc35f062e) (w 0x159421b42f781da 0x111e13783b6886f 0x10aa2b2c2590569 0x9a40fc457988a2)) (q (w 0x134416382ea8af7 0x9ac10e81f88afb 0x160611a822e8aff 0x103a2c1c033045d) (w 0x7c0f780010792 0x22c03380650042 0xd2c166401f8112 0x5841f24021869a)))) (q (q (q (w 0x36c007406582ba 0x22613583b080cf 0xb32045c3d50349 0x940fc40db85b6) (w 0xf1c26c402581c6 0x9bc1b542cd877e 0xad411982ae84df 0x103e03a80b68793)) (q (w 0x69426cc52d0171 0x85c10782f88b0b 0x162629681a68b0f 0xab22c5c0a3081e) (w 0xd022c1c2af0b06 0xc041ad43418476 0x163e06081e48b1b 0x7e22c8c2fd06b5))) (q (q (w 0x164e2ad8357067a 0x16560c4818b0359 0x14c22cbc0a3016d 0x103e20780750522) (w 0xe8a2ccc3350645 0x14c405b459b852e 0xbd22cec0790a63 0x67a2cfc0fd060a)) (q (w 0x70c2c745a181f6 0x169600c819a8b47 0xca22c7c1d50b1d 0x109421045a7858a) (w 0x109610482828843 0xa121ffc40d07fd 0x128a00dc2830036 0x1092206c4af077e)))))) (q (q (q (q (q (w 0x64083401b8036 0x7e2212c19b033a 0x1e405b45a98662 0x17602e819c8b57) (w 0xbd22d6c3090749 0x81a2d7c30901fa 0x16c617982f5003a 0xec22d9c301073d)) (q (w 0x16de29985b586f2 0xb94175810f05fd 0x110c1ef80b8821f 0x11c1228415882a) (w 0x16ee1a183ba8b73 0xd622dec2690745 0x104c21545bf8686 0x10ae1e184a28827))) (q (q (w 0xd522e0c1b503c5 0x11c05c45c38602 0x16962d2819c8b8b 0x36a02bc057030d) (w 0x3540be40db81ae 0x416068810482fb 0xe320c3c2e10715 0x35c168438b85c2)) (q (w 0x5ee06a817a85a3 0x4e209ac0d30269 0x34c09b413981a6 0x4260688108826f) (w 0x5e21c4c2e10711 0x3540bb417981aa 0xe36160856482ef 0x822b2c2e10afd)))) (q (q (q (w 0xb5417f402181ae 0xdde16c837685ff 0xb2216bc2d70659 0x1f42d042c9819e) (w 0x49e0658126865b 0xaa000c3cb0001 0xf9c06c402b87ae 0x3661f480d88797)) (q (w 0xf620f7c41103dd 0x110c01543d788a2 0xf2e22a83ca8057 0x3620f7c45503dd) (w 0x102c00040d9889e 0x346068800e8003 0x3a06ec0dd001d 0x34c00740d781ae))) (q (q (w 0x35606a800e81a7 0x3a1ecc491001d 0x126400743e7892a 0x3e249800e87d3) (w 0x3aa003c00701d5 0x34075400b8016 0xb4c0f682c8801b 0xb2616d82d081d7)) (q (w 0xb92010c2db0041 0x1c06a42d18a92 0xc409b42d38016 0x104611582b08817) (w 0xdca137c26504dd 0x91a221c36d04ce 0xd141dd444f882a 0x11561bd85b288a3))))) (q (q (q (q (w 0x2c00680070901 0x124607682f88903 0x10e02182010489 0x10d2249c15b0a35) (w 0x114c1af40018002 0x114e1c183b0886b 0x61a24ac33306ad 0x12661d883b70316)) (q (w 0x7e2240c4a50901 0x110215ec2bd057e 0x9a40444441879a 0xd1418182f28113) (w 0x85c1ab4205840a 0xe041b6430386b2 0x146e07e819e8703 0x152619882290645))) (q (q (w 0xd72290c3430a41 0xb041dd457f8672 0x171e18185328b43 0xbd22e4c0570135) (w 0xeea2e5c2fb0426 0x6140bd45cd8552 0x14820bdc1b30362 0x9722e7c2150436)) (q (w 0xac22e8c2b100c2 0x9740048061045e 0xdd41d045d38b06 0x41600e81048bab) (w 0xbca2ebc3390761 0xe8a082c2f5020a 0xc2c1d245d9851a 0x177618581f88bb7)))) (q (q (q (w 0x177e14d829703f1 0x16c22f0c3010749 0x7e22f1c2f30422 0x144a2f2c2a30542) (w 0xab2289c269046e 0x15741db45d18ba2 0xc041ab4337866e 0xe821a4c349065e)) (q (w 0x8a42cc45e7870a 0xe140e383b48b33 0x99c17882868bd3 0x1fc1d283a3033e) (w 0x17b60c5838a8bd7 0xd722f7c30d0749 0x50c1da45f1867a 0x1f4081819e8be7))) (q (q (w 0x8de11b81f88207 0x17d61be816f06dd 0xde42fbc3010741 0x17ee19d83b28bf3) (w 0x17f60fc83390b69 0xdac2ffc2570a66 0x180e1c383a28c03 0x18161868301020d)) (q (w 0x7e2303c38303f1 0x1202229c53308a6 0x2ea304c1d3039e 0x8cc2bd460b80f2) (w 0x173c04481f88467 0x6140bb45cf865e 0x1836182835682ef 0x183e0fb83390931))))))) (q (q (q (q (q (q (w 0xe8a308c15b0335 0x8ec1d94613870a 0xc341ce81f90c12 0x8ee13484a50436) (w 0xedc1da83390c0d 0x1294185830d0c12 0xc3430481e28c2b 0x185e1d581e28c13)) (q (w 0x105c21e46198742 0x106e21a841a887b 0x185421ac61906b9 0x185411d84348c2b) (w 0xf0c25683c70942 0x160a11dc3bf095e 0xce419781f904c6 0x112c0b1808a886b))) (q (q (w 0x5f40ce835f093a 0x94c12d827d058e 0x129c254849f0142 0xdd42e882b1055a) (w 0x12ac0da81cf038a 0xec411883450686 0xd5c04485b5076e 0x144c304843508a6)) (q (w 0x12b4257823b042a 0xf1c1e183bf0942 0xe92044c4a3094a 0x2241e384a10c12) (w 0x12b2044c4a3081a 0xd5a044c0890856 0x12b425786090c32 0xf1c1e183bf0942)))) (q (q (q (w 0x22604483b90946 0xe84045c26b0715 0x3400584828477 0x2ac0d8425b896e) (w 0x96e003825a881b 0x18615880610559 0x6b2215c0750a95 0x12dc12d443582de)) (q (w 0x7960e681e484b7 0xdb2241c1170211 0xaba0b7c16f06fa 0x3b417d449d8a66) (w 0x12961958318893f 0x942214c42906bd 0x16c06a44a78462 0xac413282368953))) (q (q (w 0x8441044237856a 0x5ea104c28b050a 0x4040cf417b825e 0xad61fc81a484cb) (w 0xd7a1fcc4010345 0x155c27e4401858e 0x6460b181908957 0xec21fcc3f90295)) (q (w 0x3b430844af873a 0x152e07a84ec896f 0x17460fc82570939 0x16a22c8c2490b21) (w 0xbc408345a98ab6 0xdc01c83e485e3 0xe61858354806f 0x8d619282350651))))) (q (q (q (q (w 0x1166024804b08b1 0x12d2304c1fd0489 0x1e413b454b8a96 0x1846051847284ef) (w 0x11e230ac25906d5 0x1c1f346198096 0x12121f3c4f90016 0x1216260800b000e)) (q (w 0x1c06980d10299 0x3424244f98016 0x13e600684f8890b 0x1c005800d0911) (w 0xd1c0a6461b899e 0xd6c11c85628c3b 0x172c103461f86ae 0x13440fe84c88c43))) (q (q (w 0x61e22381868c47 0xe22223c5f30761 0xcbc1ab4187830e 0xd0c1a280da8713) (w 0x5400c81508be7 0x66c25483b9002b 0xf1c23d4625833e 0x18a629983b68c4f)) (q (w 0x18ae0f981f704a1 0x62c2ca8031035d 0xbc09c462d8312 0x72c206462f82a2) (w 0x18c60e281e2881b 0x18ce180834506ad 0x2ba31ac5330761 0xc341d040338066)))) (q (q (q (w 0x18e612781f88c6f 0xb92209c41305c9 0x49418c44298852 0x18f618482f48c77) (w 0x150c27a83c30a1d 0xb341e084ca8a1f 0xa3c149846a859b 0x11b414884f2851f)) (q (w 0xa54234428f851e 0x18c0be429389c2 0xa560c4836900c7 0xa3e147829309c9) (w 0xa4e14182130035 0x5321e0c1d303c5 0x16c0be402f805e 0x54231fc19f0336))) (q (q (w 0x8f401e402f805e 0x2cc05a83b7005a 0xe8413585a8805b 0x54201ec3a50c3e) (w 0xc3430f40b3822e 0x36c07c84f8816b 0xe1c0fc423d85b6 0x1794035809e870f)) (q (w 0xd0616f8340813f 0x1522288c2c10a21 0xd142e145498686 0x79606081e48b53) (w 0x18322e1c0c503cd 0x9342f8460d868a 0xb4e00682d28be3 0x2d21c4c3430711)))))) (q (q (q (q (q (w 0x3a404f40b581be 0x164e0738592813f 0x5ea14bc2970bd5 0x124122417b8012) (w 0x12122f5c1fd0496 0x1405744858982 0xb1c17340af8006 0x190612584608983)) (q (w 0x53401781410271 0xba60fe82e88c87 0x54602080ed02a1 0x19160be8005020d) (w 0x191e16e82df06ad 0x1042324c1fd0a09 0x4d2208c5d10a66 0x17461928323006a))) (q (q (w 0xfa2325c18b0741 0x13f4003800b001a 0xbee31082fa8c9b 0x18860e081bf09f1) (w 0x6ba327c059035d 0x3942aa840b8816 0x1fc0ce4651837e 0x195619d83b68ca7)) (q (w 0x61e19d81870bf5 0x1c005800d01ad 0x5a416940d785b6 0x2c00680d08bf7) (w 0x196607b86208caf 0x6ca32dc42104f5 0x67202cc19d00b2 0x197600c80fb0bf6)))) (q (q (q (w 0xa1414582110af5 0x15ee1c185bc8423 0x85e10b82150749 0xe2e0b981690715) (w 0x67202cc17100b1 0x3f42fd40818102 0x9122dec19d033e 0x8ec1d2465f8492)) (q (w 0x11ea330c30d0477 0x714331c47f077e 0x6be0e381ae8ccb 0x3a0e3c2c1040d) (w 0x13dc006800b000e 0xd6c19c8250801f 0xce431444f786ae 0x412333c38303f2))) (q (q (w 0x8fc18e46698602 0x10b421d814b05d6 0x4940d18405053a 0xf6400782c701ea) (w 0xd1c1a283430902 0xbf42ea423f82c6 0x10b42af82e706c2 0x101420182c701ea)) (q (w 0x49433481a307b2 0xf660b1818f028a 0x3c1ec814d0901 0x12140da823f0ad2) (w 0x14ec1f380d3038a 0x1c06880d705a6 0xe3c255800d0016 0x3e0f181cf03a6))))) (q (q (q (q (w 0x344007819b04b5 0x2c169800d000e 0x73c0e9838f0956 0xee4030400f83c6) (w 0xe0c1ab835d0a2e 0xe841d283ad0756 0x3c0f1830d01c6 0x34e1bc83a080c3)) (q (w 0xa7c2bb83b90add 0xd7410b84a7074a 0x38c1d083ab06ae 0x79c06380d300c2) (w 0x78c0ea800f061a 0x85c12681f880c3 0x78c1d5838306ba 0x8fe007830d01c6))) (q (q (w 0x18411f8637001d 0x1861a28104801f 0x18211fc3430ad1 0x1cc23440618602) (w 0x1c247425b80f2 0x12ca1ecc00b001a 0x96e12d846500ea 0x140a1ecc4eb07b1)) (q (w 0xaba1f3c4b901ea 0xb0412c83c90422 0x84c10d85108423 0x83c10a85108427) (w 0x1444176829288cb 0x84c0fc823304de 0xb0415783c9071a 0x12c123421384b2)))) (q (q (q (w 0x652137c1fd0467 0xe1426b42ed80f2 0x12c2a843c9859a 0x120602580ba88d3) (w 0x62c0f1448588f6 0x144616084e08967 0xb0423d807909c1 0x5d402e83728a2f)) (q (w 0x15be07c863c80bb 0xeea2eac0c103cd 0xefc2704637868e 0x14b629680bc8c7b) (w 0x6140f1466b834e 0x19be18283888cdb 0xcec1db83030579 0x13841e384c88ce3))) (q (q (w 0x171e1d785c68ce7 0x120a153c2a706dd 0x3b430e4675802e 0x17941d246778236) (w 0xce433dc30d0cf3 0x19fe05181a48cfb 0xed2340c2b90bc9 0x28c2e2468386f2)) (q (w 0x13941e184e08b8b 0x19cc31e84e7001e 0xbac10582fe8d0b 0x14b40d4420b85ce) (w 0x14b631e84e685ff 0x48c07980ef00c9 0xcd42db463d823a 0x16fa343c2a30bca)))))))) (q (q (q (q (q (q (q (w 0xcf42ee45bf865e 0x18e219ec35906b6 0x18e619e85dd849a 0x12a2344c1250345) (w 0x9940cd802f002a 0xbc31240158202 0x1896181862884cb 0xaf2345c54908a5)) (q (w 0xfac06986830436 0x5b60b68380857b 0x114a16bc44105ad 0x85c3144381849a) (w 0x114e2f183a48883 0xc1e18382a30749 0x26a01ec03d06ad 0x3fc13245e38026))) (q (q (w 0x1a36025860a81ff 0x146605d85190295 0x6cc07680710236 0x6c2347c19b033a) (w 0x2b424741418282 0x1a462ac819d00fa 0x2d212ec25d0565 0xc342fd41318262)) (q (w 0x10260fe84088d27 0x18ca34ac30d0079 0xd9c17a46978286 0xefc23f43678bee) (w 0x17ac29e803c8d33 0x11430583df0a4e 0x1184280838f0956 0x78c34a86208d37)))) (q (q (q (w 0xefc25d869b0112 0x14041c784ab018a 0x1a4a310c50f0d32 0x18b400546938a02) (w 0x1a6e08b819e8c5b 0x5cc0b486930475 0x18b406846938aae 0x1f41d283a3022e)) (q (w 0x6740cd85010122 0x18842ab85590d26 0x154c27c4621859a 0x10402280890a02) (w 0x1886310850e8c5b 0x18721b3c30106cd 0x22a349c1e30356 0xc042fb83a50966))) (q (q (w 0x128c07a84ed06ce 0xf3c0cb80ed0d26 0x1174023860b07ba 0x56c23d84b500f2) (w 0x46c2d343678a1e 0x9bc0a582eb0446 0x632137c0f503fa 0x6fc25983a3012a)) (q (w 0x14042a1869507b2 0x18841b384f509d6 0x17ea04ac2cd018a 0x143c27585010d2a) (w 0x6cc3478536831b 0x6fc27586910c5a 0x67403e848f0a6a 0x11ec04a818d0ab2))))) (q (q (q (q (w 0xb34062862108ba 0x9a410d82a4812b 0x7e20c6c3a30742 0xc341ad41b38622) (w 0x96c03b846284d3 0x1d4240407784e6 0xd9e037809a84b7 0x16d20d6c40b0359)) (q (w 0xd5a153c379054e 0x118e1dc840b861a 0x72431281c90281 0x72432a41418772) (w 0x14de33e84628947 0x5060a082ab0945 0xaae2f486810c25 0x133c29b81410c36))) (q (q (w 0xaac1ec44a3878e 0x128c27585370282 0x128e26b83b9012a 0xacc01a831f0b01) (w 0xed434183b70aee 0x103415d81cb0156 0x2ae068819a806b 0x116a0e5c0070016)) (q (w 0x156c1b3431f8092 0xd9e1dc84f703e6 0x26a138c27100ad 0xb042644027804e) (w 0x19f419d83d88137 0xee4312440d89d6 0x1b42f181068a87 0x67c08b829f052e)))) (q (q (q (w 0x19ca036c52300fe 0x197a251c4a30582 0xbe4277852103f6 0x149c276851d0602) (w 0xf7c07680f5053a 0x145c30581570aa2 0x14bc1e384b508ba 0xb3434283b908b2)) (q (w 0x55e25180890c4e 0xcbc278815b054d 0x14ac2778575034a 0x165c33583db024a) (w 0x145c02581b70146 0xf1c25a847b08e6 0x55c05f82cd0a5e 0x55e26b84a30112))) (q (q (w 0x554153c12300c9 0x11a40cb814b02a6 0x7fc18082f901da 0x17ac12284d103f6) (w 0xf7c1e7829d0a4e 0xee403c860b07ba 0x92c2638487099a 0x116c26b84790092)) (q (w 0x12c426586850112 0x54e2518157097a 0x186c311833b0c65 0xa341618613048a) (w 0xa9a28ec4cf0a6e 0x65c0a5813b0222 0xbe4076846905da 0x7ec0ff86230602)))))) (q (q (q (q (q (w 0x135c30c851d0b3a 0xf3c14e8527059a 0x1e42d583dd07be 0x2fc23884790146) (w 0x132c25884bd02a6 0x55c2668487098e 0x128c34280890772 0x199c0ec82d28223)) (q (w 0xc2c1868301084a 0x155c1d283a30c26 0x111c0eb82d28277 0x13dc186839d076a) (w 0x4ec04882a3033a 0x3261dc80c90576 0x103209dc0fd0c7d 0xb341da83b70792))) (q (q (w 0x102c1ec415389ae 0x7640eb840d02af 0xee415d815303ff 0xe92153c4d7059a) (w 0x66c2d280910c0a 0x28c2c242ed833a 0x12c1538473036e 0x56c251852f0112)) (q (w 0x44426b83c705da 0xfaa0dbc3c708f6 0xce425742a78d0e 0xb3426780c8888f) (w 0x3260db811109ae 0x6d4269832f0a85 0x14ac0d481a5024a 0x11c405180b907b6)))) (q (q (q (w 0x22430c80c9017e 0xb3425184bd099e 0x135c0db82ed02b6 0xc0c25340bf8222) (w 0xee419783270b7e 0x6dc05f84788193 0x46c0a540bf8582 0x6de2fd84248223)) (q (w 0x27404b826d00ad 0x2c2fd81ae80af 0x9b61dc8694835f 0x16940cf801300ad) (w 0x129c1ac405780fa 0xe1c1d144878606 0x8e04f85e50046 0x75c01182bf0769))) (q (q (w 0x176c0fc4023870a 0xd621c2c5e5013f 0xb4c21243878772 0xc462ab83070622) (w 0x272251c06b012d 0xc1c10f84250332 0xe941d1838303f2 0xeda10fc5570bca)) (q (w 0xcfe0ec82bf067e 0xe941d183110c0d 0xc462ab85e50c26 0xe941f581170c7d) (w 0x1ac0eb802c895f 0x2c00380d0805b 0x155c1f584af0c7e 0x1ae16981ca8017))))) (q (q (q (q (w 0x67c0be811701a5 0xec058808d033a 0x2c035832d00ce 0x25a005c2bf0aae) (w 0x1ec006819f022a 0x18fa005c00b00d2 0x76419f821f057a 0xee2ab80e501be)) (q (w 0x67c00380130945 0x2aa033c07d065a 0x1a605480a701aa 0xb2005c5570015) (w 0x19c034800b0046 0xaec2ab803b0622 0x16dc083863e8017 0x37c19d83030c66))) (q (q (w 0x8e2ab83b901ca 0xedc1d8818b03b5 0x8c18882b90672 0xb62b385068047) (w 0x45c00982f1050d 0xe8c0cf809d052a 0x1fc14f85230ca6 0x10340a081568027)) (q (w 0x13ac1dc82cd0556 0xee1e283c709e6 0xe12033c3fb032d 0x1a627582b9056e) (w 0x13ba03dc3b903fd 0x13c409283790ada 0x11cc05185750cd6 0x1a40a981b500f6)))) (q (q (q (w 0xb3426b83db0a56 0x12d403c804b0c16 0x2c02b802280d3 0x1a416684d70017) (w 0xf1c270803b097e 0x52a011c0bf0112 0x194a01dc1a3096e 0xa7c03683a30716)) (q (w 0x8e160802280d3 0xe8c04c82710ca5 0x1a603f829f00d2 0x1742036c0f505d1) (w 0x1ee1dc8325027e 0x23618083b908a5 0xff2011c0230c4d 0xdac0cb82530cb6))) (q (q (w 0x25e29d837902b6 0x11e41dc861904dd 0x107c1fa8527085a 0xf8c305409d8846) (w 0x135416384090862 0x13243118079012e 0x3d423c86190582 0x134c26b82cd09a2)) (q (w 0x182a04bc4b101b6 0xb0c053c6090a82 0x188c03c809d04f2 0x11e430c82c10992) (w 0x25c26584b109a2 0xaca04bc0230942 0xa7c2f0409d84a6 0x19f4319408d811a))))))) (q (q (q (q (q (q (w 0xb22054c3b90cd2 0x135c2fc80a90692 0x8c2678097059a 0x1ec15483b6812f) (w 0x2a054c3b90646 0x2b412e400b8342 0x12240fb82b90456 0xd40a080570622)) (q (w 0x2fc00584bd0ab2 0x25c26b82cd099e 0xa8c300400b8046 0x133c00583eb06f2) (w 0x36c01184d7059a 0x4b4188400b8582 0xb3c2b480a90b32 0x2c19783b9054e))) (q (q (w 0x135c01182cd099e 0xcfc037400b812e 0x184c04c85bd0ab2 0xa7c03f801303f2) (w 0x23201ac307052e 0x164c30d40578592 0xbe41bd837d01fa 0xee418085f7074a)) (q (w 0x15c01180970016 0x2c0818307038e 0xd40344057812e 0x87c17d40138026) (w 0x40c1dc85990b5e 0xcd40c283b6806b 0x8b419b83110c36 0x67c0cd83090952)))) (q (q (q (w 0x14cc08183b905f2 0x186a034c4cf060e 0xbbc11485e7066e 0xd403480fd043e) (w 0x4c10383b90a66 0xb340818307099e 0x8c04b800b00ae 0x1302005c4d7017e)) (q (w 0x12c033401381ea 0x11f401ac0790047 0x159c0b182c10d0a 0x18c41e185470986) (w 0x3c1f385070a16 0x15e044800b0786 0x58c28b802308f5 0x12d4011c0f5024a))) (q (q (w 0x1a431884be80d3 0x15c27784f109da 0x6b202bc0890016 0x22c2f680e50312) (w 0x1a61d283a10542 0xb04296803508fd 0x3d4262812502c6 0x1a3423f40358976)) (q (w 0x10c41f182c109ce 0xd403482fd05ce 0x143428480f5058e 0x143c1df84bb0a0a) (w 0x138404a81e6806b 0x13b401184bf0582 0xd427784b509e2 0x22400583b900ae))))) (q (q (q (q (w 0xd605180b88047 0x52a02bc1e70015 0x3c2834069893e 0x61c00340978a12) (w 0x19aa003c1e503aa 0xacc05185770ad6 0x8bc00380af08ea 0x14cc00180050c1e)) (q (w 0xbd42e582fb060a 0x1a1403c806701da 0x159c02581630582 0x151425c84c309fa) (w 0x25c04483b9001e 0xb2401183c3077e 0x23428740058016 0x14007850a800f))) (q (q (w 0xb2400583c3000e 0x28c17f40058046 0x11cc28b847b0096 0x13c40b181250b1e) (w 0x13bc25a84bf000e 0xb24044800b000a 0x18c400340058046 0x2c1648023000a)) (q (w 0x163c01a8474800b 0x12c0a583f307a6 0x130c28385670a8a 0x153c1e1854701ea) (w 0x1e044800b001e 0x8e0e981cf01ad 0xf7c0fd829d00d1 0x92c05180b90b72)))) (q (q (q (w 0x11d42b3845f0a8a 0x11641e183b90986 0xf0c04b800f0112 0x55416b4069874e) (w 0x51c0dc81bb044a 0xa740d3863b063a 0xf6c1ef852b08ae 0x117c2a280a30172)) (q (w 0x13ec24b84750ace 0x23604484590986 0x179401182b90d05 0x23406983eb0612) (w 0x31403482c505b6 0xf0c04b81e70182 0xe9c002800b000e 0xdb2002c00b0c62))) (q (q (w 0x1242003c1850316 0xa74324814b0602 0x7ec16083df0d0a 0x116405185b90172) (w 0x11dc230864108fe 0x4940f380c1018a 0xefc28784c50a12 0x14044800b0772)) (q (w 0x2660df81e280d3 0x1404055c2c10915 0x2be28783b9016a 0x15c04c83b9012a) (w 0x1603480050016 0xdc03282270055 0x6e40b0815501e6 0x6a40a3814b027a)))))) (q (q (q (q (q (w 0xf7c295829d034e 0x116405180b907b6 0x314239845d08f6 0x136c24684e90182) (w 0x2c25f81e7024a 0x1425a84ef0112 0xde00586310057 0x15c01b80950a21)) (q (w 0x161dc80050056 0x1aa015c3c30a0d 0x17243294037801a 0xb1c046406980fe) (w 0x167c1e1854f0a16 0x3c01583a70592 0xdc2c781e7018a 0x191c0f181d3039e))) (q (q (w 0xae002800b0772 0x146c182808f0231 0x4541b3406b81fa 0x194c0cf8175022e) (w 0x92c2dc408d80fe 0x117c27281fd0146 0x15142a784c308ea 0x3c015808d0786)) (q (w 0xdc035858f018a 0x191c0f181d3039e 0x1400581e70772 0x56c26c81a28057) (w 0x11fc17681250146 0x143c04b84c508ee 0x6d422c83c3077e 0x2240f381e30182)))) (q (q (q (w 0x2c00285c30056 0x1ae025847e8057 0xf6c29581250075 0xfe201dc3df053a) (w 0x6fc057408d824a 0xee40f381e3012a 0xae015800b0c62 0x11ea01dc5c10075)) (q (w 0x23e06084730b8a 0x1174024803b03ce 0x1fc34d40af8b86 0x187c0df84e107b2) (w 0x79c28081e3012a 0x2bc25f86310772 0x14277800b0112 0xd9415940058056))) (q (q (w 0x4d42b6860f0062 0xc8409f853304a2 0x3242df81e30606 0x2a416d800f0772) (w 0x121c2ae402b865e 0x1a12018c3b90666 0xc040c5864907c2 0x78c018803d03ba)) (q (w 0x11fc05185b90772 0x1314230864108ee 0xf0c1df850f0956 0x31406080050056) (w 0xbaa057c00b00ae 0x3ac16584ed0402 0xf340ee8427000e 0x5540f1803100ca))))) (q (q (q (q (w 0x57431e84f10292 0x6942ba8123023a 0xac27a81bd034e 0x136c24684e90626) (w 0x117423984bf096a 0xf7c2958579053a 0x23c05183db07ba 0x12fc239845d08f6)) (q (w 0x3040628459015e 0x2c044800500ae 0x2ac136850e800f 0x79c04a81e3037e) (w 0x18c41dc86470a02 0x2a2003c00b000e 0xda011c32f0046 0x6141dc86470062))) (q (q (w 0x79c176850e8063 0x1c2e180310046 0x2c0f1800b000a 0xc940d584248047) (w 0xb7416f85a10b62 0x70401b80d703ea 0x8c0f183b9037e 0x8e0058007000a)) (q (w 0x17540ee85c30055 0x38406f800b000a 0xae00581e30046 0xa6425381f300d1) (w 0x6ac194823506b6 0x45c08a82cf03c6 0x194c0cf851b02e6 0x170c07183b900fe)))) (q (q (q (w 0xef427240318b46 0x79c04a84e704da 0xc407180df0772 0x8c01581e3038a) (w 0x160058005000e 0xa3a003c33b0a85 0xa44273400b8582 0x156c152402388de)) (q (w 0xc628a863e8057 0x174202bc1fd0855 0x822034c343065e 0x760cf828b003a) (w 0x142203fc66d0339 0x4ea04ac4c5024a 0x14040db40a981c2 0x5a432840ab8aae))) (q (q (w 0x2c60708660815f 0x2fe06f83050c3d 0x35e21286450c7d 0x51a072c1c303c5) (w 0x12422f40eb8a3e 0x40e16e821281fb 0x1da083c3450b3d 0xee407f4077831e)) (q (w 0x47602d864e81ff 0x99200ac34d0029 0x3c05841238772 0x86010823c8163) (w 0xcf2032c0cd00c9 0x39c31c40cd81ce 0x4d60738670825b 0xf209dc00f0d29))))))))) (q (q (q (q (q (q (q (q (w 0x76409a403d8c8e 0x4ee071813a826b 0x760ce80630039 0x10aa031c1cf03c5) (w 0x28c2dc413d8096 0x3560b880d48283 0x13140518649081d 0x139c23b847f08de)) (q (w 0x5260e881e2828f 0x19fa0a9c2590559 0x18bc0a64155837a 0x6c40e481ae82af) (w 0x57409581ae82bb 0x8fc09f80688257 0x576163842880d3 0xc8a030c0b500c1))) (q (q (w 0x4120b0c2db05be 0x41616d80e305ba 0xc0a05bc3d1016d 0x19320b8c32f0686) (w 0x13ba0bac3d90786 0x224092802d0786 0xe5c00f417d8342 0xc34055401f8732)) (q (w 0xd1405f4187874a 0x6261a6856e817f 0x14320c7c32f0c51 0x14c20d2c3bf001e) (w 0x53c04441ab80ea 0x17f20d6c0410092 0xb4413a41af87e2 0x19e07a80668363)))) (q (q (q (w 0x6de1bc8525035d 0x6e60fe8413048d 0x53a00bc0170211 0x472084c61d0cea) (w 0x1974042800d037e 0x155c2fd819d0336 0x2ea006c5010162 0x5ac04041bd808e)) (q (w 0x2b6056812a8103 0x212095c5410489 0x1632004c0030012 0xcec1ac416b868a) (w 0x72e1c185b2838f 0x142a05ec0a10179 0x135a0d2c3c3034a 0xb1c25241db8bee))) (q (q (w 0x4dc0c484d106ae 0xee426a84d30592 0x110209bc30d0236 0xb341dc8359099e) (w 0x144c1d141e589ae 0x62c0ffc57103eb 0x81e23184d68403 0xf542ba80a308f1)) (q (w 0x134c16383610896 0x177426a80c902c6 0x135c1ba838306f2 0xec2104c4cf059a) (w 0x133c0da820903ea 0x13440e484bd027e 0x76423884d70d2e 0x18d20ecc2cd03ca))))) (q (q (q (q (w 0xb341dc8303099e 0x105c304809a83eb 0x134c16382e7085e 0x116c06480ed035a) (w 0xde42ee84d50c7e 0x76425881f50706 0x1a5c1ab84d105fa 0x9241dc813f0392)) (q (w 0xb3426781e50402 0x81c30d409b89ae 0xb3426b82010136 0x15c204dc1e5099e) (w 0x71c186861b0a66 0x133c04d83550072 0xe616684d70772 0x7f423981410a5d))) (q (q (w 0x18a427681350392 0x135c1dc830b0602 0xe1c12484eb059a 0xf1c22e847b09c2) (w 0x26e1dc83570072 0x7fa064c24f0701 0x13ac16684d70792 0x4d61c38039078e)) (q (w 0xe0c2ee82c10135 0xe1c23183d909d6 0xf1c09a84d7059a 0x171c1d8409b8072) (w 0xf1c275809b0766 0xe616683b90072 0x135c01c83530741 0xe0c10b81f88137)))) (q (q (q (w 0xce416f84d70136 0xf6204dc2cd0072 0x4d62f285ef0c26 0x75c29786110355) (w 0x13b41da85e903fa 0x177c27085f7031a 0x11ec1e483a3051a 0xcec19c813508d6)) (q (w 0x135c166803905be 0x4d413483d8826b 0xe419d809b0772 0x103a04dc4d7059a) (w 0x11c423c86230146 0xed42f481d7097a 0x17942648467031a 0xf241d181db0bbe))) (q (q (w 0xe419c82df09ae 0x4d604d83c7059a 0xee40fd82f30c45 0x624076857c8283) (w 0x135c1dc80890c86 0x4d430d832f09a6 0xf1c01c82cd0676 0x5ec09b41898136)) (q (w 0x6242508553029e 0x186420f842d0876 0x10ac13c80a10082 0x13541648141081e) (w 0x186c186832f0772 0xe4166833b026a 0x11e403a829109ae 0x34c04d83c70992)))))) (q (q (q (q (q (w 0xcec09a861b061a 0xf1c26b8039059a 0x19ec23382c10136 0xcec19c81350c36) (w 0xe416f809b078e 0x90201cc4d7059a 0x4ac0de40758492 0xf1c1ec4047808e)) (q (w 0x38c073809b8c36 0xf1c26840d381d2 0xf1c26940e789da 0xf1c26a40e989de) (w 0x2e4294412b89e2 0x4de01c83ba826b 0x5061bc83a90ba5 0xe820bdc3a109ad))) (q (q (w 0x135c16680390282 0x86c14d835d0686 0x4dc26b81f103e6 0xec41a7817a8313) (w 0x5ee06982cd0a66 0xe0c1ce857f03f1 0x34c26b82cd02f6 0x117209bc189026e)) (q (w 0x5ee024831f078e 0x93413185cf0b05 0xb3401c81898bba 0x63606981370a26) (w 0xd7c22583e30269 0x94c0508375058e 0xab411b83b101d2 0x129c06980390a92)))) (q (q (q (w 0x6bc09582510472 0x4d626b82cd0c56 0x8e431980e7059e 0x6343158251035e) (w 0x34c28984d7059a 0x5ea0d6c137042a 0xb3401c81ad0312 0x62606981370a26)) (q (w 0x94411c844706ad 0x6240448347031a 0x34c09b8513042a 0x9d209bc2cd09ae) (w 0x1e402341898836 0x2240bd8134808f 0x39c1ae8357068e 0x17c41db8697059e))) (q (q (w 0x4dc29f81f10572 0xbda0bdc2cd09ae 0x10cc087418d83f6 0x89422481ef085a) (w 0xb541cb820d03d6 0x10a40c4843906be 0x90a087c2c703fa 0x127411180a1082a)) (q (w 0x18dc0444189855a 0x6b601c85290096 0x34c15c82b7013d 0x34e166813709ae) (w 0x7cc0db85bb0ba5 0x34c166803903e2 0x7e20d7c13709ae 0x26c1c1833b02f6))))) (q (q (q (q (w 0x34c1f885e7073e 0x4dc26b85ef059a 0xb3c06481348137 0x26c180835301ce) (w 0x135c0d781890bfe 0x34c1f88039035a 0x9cc1248529059a 0x148419c81408193)) (q (w 0x16cc0e583010b52 0x88c050844e826b 0x1a2a0a0c2ad093a 0x28405c417b865e) (w 0x88c21882b107c6 0x3a416381b905ca 0x17fc09582cf02f6 0x6bc04d82fd0282))) (q (q (w 0x32409a80e703fa 0x6b426b813704e6 0xb3406983f10072 0x88c123409b8a52) (w 0x28414482b103f6 0x149c05d80b900e2 0x326225844907c6 0x3a209ac1370745)) (q (w 0xb3c0bd82530802 0x1784185829301ce 0x14a406483f1074a 0xdd401c8137035a) (w 0x19cc09a83790256 0x135c16680d30136 0x26e02280b88073 0xdba05cc0f70245)))) (q (q (q (w 0xd6a064c18b030a 0xa92069c305068a 0x5c0a640e7800a 0x22c2f04017829e) (w 0xc0401e408b8bee 0x48e00784ba81d3 0xaba095c1e70071 0xd02019c2ad0066)) (q (w 0x137209ac143075e 0x4de0f581ed062e 0x7e4012821500a5 0x14e05880aa804b) (w 0x11ec270805708d5 0x3401c405789da 0x3540b9808300fa 0x11bc324813c801b))) (q (q (w 0x13d423f802309ce 0x1f62a684ec8047 0x20e2ab80df0159 0xa419c824d06b9) (w 0x46410e80930aca 0xb4c18685ef0742 0xc0cc81690106 0x1872014c557001a)) (q (w 0x14c01c4083825e 0x340cc80830116 0x360b481730052 0xa600282c10109) (w 0xb4a006c00d033d 0x14e0b481730cc2 0x14a041c6310a1d 0x18c4041838f0956))))))) (q (q (q (q (q (q (w 0x3dc01b408b8a02 0x47406e40938132 0x15540df80af0266 0xe3c2558093006e) (w 0x9402085188157 0x7c402c803f0236 0xa940428009018e 0x9fc1bd81c30cca)) (q (w 0x8ec1d283a103c6 0x22405580e1022e 0x1c407685a503ce 0x14040498005033a) (w 0x22c0cd838f0956 0xf0c1f44009801e 0x2429a811d091e 0x9604585a5033a))) (q (q (w 0x16408d804b0a31 0x9404486650052 0x3b42d285010126 0x22c0ce80710336) (w 0x13ac1e184fc804b 0x191a004c009004a 0x73c012c0370772 0x143c0f180b903a6)) (q (w 0x69c18a8508807f 0x28c17382430aba 0xbf41248051094e 0x131423b847f0a0a) (w 0xefc181835706b2 0x53402080ed0202 0x6d409f81430ae6 0x78c1e0814903ce)))) (q (q (q (w 0xf7c29585790a4e 0x241dc83db07ba 0x11dc01a847e80b3 0x15cc02083bf098a) (w 0x78c1e081490772 0x138202cc0590012 0x14406386090ca6 0x56c1ac80410492)) (q (w 0xf7c295852702aa 0x13b4020803507b6 0x15cc27a847308f6 0x5240f380150286) (w 0x12fc1dc81e30782 0x1a020c00900b2 0xe8c287400783a6 0x7340c580c70122))) (q (q (w 0x2e41ec81e300c6 0x17640d540598082 0x20427081fd0a1e 0x46c0a7804d01ba) (w 0x165c1ed852b034e 0x6d40c584ed0146 0x78c00a847308d6 0x30c062806301fe)) (q (w 0x12fc1dc847b00b2 0x10405c83d90012 0xf640f3807f00e2 0x1412026c0410172) (w 0xefc0a34059877e 0x2401f83a30122 0x734031807f009a 0x5416081e30316))))) (q (q (q (q (w 0x2e4012401583ce 0x4ea00ac0150082 0xe3c25580370772 0x11ec022808c804b) (w 0xfe27784bf08ba 0x101c02583d30069 0x10940ad847b02aa 0x13d40e8869708e6)) (q (w 0x22425f83c103c6 0x9406f80150012 0xdec2cd80228083 0x1a5c06380d7025a) (w 0xee41e081e303a2 0x4ac1df80df000a 0x2400a80890082 0xb2c0834025804a))) (q (q (w 0xf0428740418152 0x13bc02083d9009b 0x96c02584bf0076 0x2404480250a8a) (w 0x138400a800508d6 0x1414780570582 0x942a2804b0582 0x143a01dc0150112)) (q (w 0x1042814007800e 0x6ac2c581fd005a 0x11b4160800b09ca 0x11d405181b5000a) (w 0x1c01b81e303aa 0x130c2a2850f09fa 0x2400a803b0786 0x262598007804a)))) (q (q (q (w 0x8c14683bf00ad 0x2428785f70746 0x5400282c10112 0x5f41e184be8013) (w 0x18c004400b805a 0x5400380890096 0x11ec0078698800f 0xaa003c0070a8a)) (q (w 0xd142fb85e104d6 0x6434b86568013 0x117a00ac19d084a 0x66a011c45d0786) (w 0x94c13a400d801a 0x160c13385d2804b 0xae4307402b8c1e 0x183c2b08582805b))) (q (q (w 0x7f401240378a66 0xa601482b0804b 0xee1bf825706dd 0xe2020c1a50071) (w 0xb040a94057800e 0x20606281e080ff 0x422042c5e1030d 0xb5400f408b868e)) (q (w 0x1861a28060803f 0x6c2049c3650505 0xcac08783910726 0x174c03e83b104be) (w 0x13b40fe84ef0056 0x13c4287802d09c2 0x88c03a402b8786 0xc3c07d802906ba)))))) (q (q (q (q (q (w 0xf640cd819d0142 0xedc0da81d3034e 0x107c293842307aa 0x104405081a68053) (w 0x9ec211802907aa 0x67403880fb01a2 0x6d40e983d90336 0x13ac1b48617076e)) (q (w 0x114427681fd04a6 0x1c401340298c6e 0x9d413d828d051e 0x1bc1ec84070842) (w 0x7540e981f90346 0xed42eb815b036a 0x18dc005802906da 0xac12b816d00ba))) (q (q (w 0x7f412984bf09d6 0x36c1e184e109da 0x9e228850f0b76 0xa041a881150441) (w 0xc4187849904fa 0xdc12a801d0776 0xfc40168583004e 0x74c1ec81c508a2)) (q (w 0x15c1e181e3039e 0xcc12c8026803b 0x114406d801d00ba 0x15c0f181d5038a) (w 0x7628780570b76 0x1a22013c0070c6d 0xfd41ea814b096e 0x1fc1d686148053)))) (q (q (q (w 0x90c2f5822309ca 0x78c0da80290832 0x114406d817d0a06 0x3f426185bb0a0e) (w 0x117c1258027095a 0xa6003850f09e6 0x82c02180a50001 0x14ac2bc8417034e)) (q (w 0x59c1f683ef07e6 0x3b423a808d0296 0x18fc0da81d5058e 0xa40f1810b0a16) (w 0x137c031804d0c9a 0x5f42288503092e 0x143c2dd85070986 0x9c25680fd000e))) (q (q (w 0x6279845f0496 0x3c406c83f702b1 0x6a40a581810376 0xf7c295829d034e) (w 0x12c01a80eb07b6 0x30c23e84750146 0x16ec0be8001009e 0x13ec24b81df0986)) (q (w 0x1c09584510a06 0x143c3188027095a 0xa6031850e8003 0x41e183c107b1) (w 0xb9a014c50f0052 0x2942358225003e 0x69c0478243058e 0xf4c20b807109e2))))) (q (q (q (q (w 0xdb429583d70af2 0xfb41f783f3033a 0x12401f814b02b6 0x177408c845d01da) (w 0xc3c1ae82490432 0xeb423982b70a66 0x78c0da81d5026a 0x36c00584ef0052)) (q (w 0x22404185bb097e 0x136c275848d004e 0x114409583c309da 0x400e80070a1e) (w 0x85c2b1835c8003 0x76000800f03e2 0x187c2f685f306e5 0x74152827d03c6))) (q (q (w 0x181404883a104d6 0x16ec32e8145010a 0x6740f3800d000e 0x12ac007850100a6) (w 0x78a00fc001071e 0xe3c25583470cb2 0x222006c001001a 0x3a2006c00d003e)) (q (w 0x124c28c401f8d2e 0x16ec2848095011a 0x3c262806b08fe 0x78c0da800d000e) (w 0x9f41b940298002 0x2fc00e80db054a 0x24400a823b01be 0xe841d2864b04d6)))) (q (q (q (w 0x12ac0ce80190c0a 0x79c0f1800f071e 0x12c04640158002 0x56c277847b097e) (w 0x78c0da8145002a 0x340768029077e 0x16ea00ac0070b76 0x120423f4019800e)) (q (w 0x6d4344840707a6 0x131400c850903c6 0x56c006800f077e 0x540cf80710336) (w 0xf4c24240018002 0x78c0da8689080e 0x67c038819b02b6 0x400a800d097e))) (q (q (w 0x342dd84ee801b 0x222000c0070002 0x7a000c001004e 0x83c1284007868a) (w 0xd5c1ad83390bba 0x5621e8242801b 0x66089810d05cd 0x76319823902d5)) (q (w 0xdda00fc1bf0869 0xefc04b4027889a 0xba014c0390786 0x4e401e80030906) (w 0x78c05a8017027e 0xefc2394003868e 0x83c04982048057 0xd14160835b03f2)))))))) (q (q (q (q (q (q (q (w 0x742ef84550b66 0xb618083450c8e 0xbe06580cf0631 0x13c2018c2c10b75) (w 0x5c40c740338082 0x37c08b8156806b 0x64433b81a2806f 0xfe0b183ff07aa)) (q (w 0x11bc1e1800f08d9 0x10e2358041877e 0x13ba005c00f0015 0xefc04a40298052) (w 0x51401c800b097e 0x49a005c029024a 0x3bc079816502be 0x126a026c1950326))) (q (q (w 0x2a029c3d9077e 0x13b202bc0390106 0x394063405980b2 0x13c01c800b0256) (w 0x7ac119404f810e 0x1761ef852703d2 0x18e27f83bf09d1 0x40ca84510a95)) (q (w 0x94342406b8072 0x56c291828d06e6 0x14c0cb830d0bde 0x7c06d84ed0a96) (w 0xf3c08d800108a2 0x514002800f083a 0xf2a012c0390a02 0x65c037c43302fe)))) (q (q (q (w 0x1f42a580190416 0xcc164806109da 0x11ac002806b004a 0x47c06581450002) (w 0xe3c2bc83cf0052 0x6601c800f00c6 0x65c089806f0415 0x141407a8013058e)) (q (w 0xcc164804d00c2 0x47c06581450002 0x3c031838f0052 0x148c34240138072) (w 0x1414029830d0bd6 0x14040098451003e 0x641df8041000a 0xe408d8145001e))) (q (q (w 0x13c0418579079e 0xf741ef852700ba 0xe400580450176 0x6631880388027) (w 0x2fc2fb859500a5 0x143c08d80f500b2 0x17d200fc0390a02 0x18402982c906ca)) (q (w 0x143c00080bf0bee 0x1172012c0390a02 0x26401c4041877e 0xfdc0ac8468808b) (w 0x114029810b01b2 0x7c0ca819702fe 0x32c01c81df0a02 0x640318029023e))))) (q (q (q (q (w 0x4e1e7800b0026 0x14a00fc04108c1 0xf742404041837e 0xefc09140138026) (w 0xe400084b50a8e 0x5bc0ae8032808b 0x136029825303f6 0xa14144837501b6)) (q (w 0x9417e830d0a7a 0x148c14f83e10a02 0x143c01c846f000a 0x36c0268058809f) (w 0xc34142828906ea 0xf84280802505fa 0x11ac0028523053e 0xe4287804f077e))) (q (q (w 0x1cc0388019000b 0x11400980790d0a 0x198c00581450052 0x2e01c8057001e) (w 0x4e01c81c10081 0x12ea00cc0430071 0xe400084b5077e 0x151c03c8544804b)) (q (w 0x1512020c0390002 0x1160a580438096 0x10a026c1e30071 0x198a027c039001e) (w 0x13e02780578096 0x17625f83c30985 0xf4c108860b0d09 0x6d400581a3080e)))) (q (q (q (w 0x38c02e815b009a 0x151c2a2805b00be 0x3c0bb817902ea 0xe400081c503a6) (w 0x16e027804d030a 0x77407a869700b1 0x143c0da81a1011a 0xefc262405f804a)) (q (w 0x143424063897e 0x19c038807300f2 0x51400980bf00b2 0xa4026815b0016) (w 0x2fc0294067804a 0x17c07a81d100b2 0x198c0338063011a 0xe4027805b004a))) (q (q (w 0x1340c281b502b6 0xac23b404f8052 0xb433c80088057 0x18408282c9003a) (w 0xe400083450602 0x3d402b85188013 0x2c287800900b2 0x9400c8073028a)) (q (w 0x14031401d8cc6 0xac03886850146 0x7c28c860b0136 0xf4c0f385c30182) (w 0x21c02b814b07e6 0x2402c80f5003a 0xa428780250cc6 0x1600581450072)))))) (q (q (q (q (q (w 0xe40e981cf02e9 0x1a14111838c8013 0x69c30482430142 0xfb41f9852b082e) (w 0x177401180490296 0x42a380f50492 0x40c342401d8072 0x15e40d3806d0142)) (q (w 0x151c1f683ef0a56 0x11417e80390002 0x13c221801d06ba 0x153c07a80db01c6) (w 0x6d400085470c1a 0x2c02681c500ba 0x7601c8005001e 0x3d40b180430119))) (q (q (w 0x7e01c80010a8e 0x153c00f801d0065 0x71402e81b50c1a 0x140078029009a) (w 0x185c1b6401d8072 0xe4002801d009e 0xc6a00fc2e301b6 0x10428c4015802a)) (q (w 0x161c23280ed0d0a 0x10c01d854503f2 0xce4071804f0016 0x153c0698345003a) (w 0xe4002800f003e 0x2340c68244803f 0xc1406982490086 0xc64163854f068a)))) (q (q (q (w 0x68c20285270876 0x6d40e2805d02c6 0xe4000800f0a8e 0x1cc05e82b2805b) (w 0xf8c00c854504ce 0xadc20c8081076a 0x7ec00682450c56 0x38c000800f0a8e)) (q (w 0x10dc18c400d8072 0x6607a82c70296 0x92400a82230019 0xd1418280d305e6) (w 0xb402180190a9e 0xcac00f80330592 0x151c014800b003a 0xe40008005001e))) (q (q (w 0x3c00481e28017 0x16002800b0072 0x10b4304859100d9 0x7f413c841f0a4e) (w 0x36301809e8017 0x1404167807b0035 0x7e41bd826703c6 0x14c19983030c66)) (q (w 0x5142ef85ef001a 0xe400780050686 0x1ec2dd401585c2 0xccc28082cf03c6) (w 0x340fc805306f6 0x5141858301061a 0xe4170800f000a 0x661a18494801b))))) (q (q (q (q (w 0x94124804b014d 0x16b402c86850cc6 0xe4007818b00a6 0x3400c804d06b6) (w 0x3600a80050686 0x341ce80190079 0xe400780050686 0x3c2598052801b)) (q (w 0x15740f140158072 0xe41a180cd0462 0x102c00a401983ee 0xd0c00683310032) (w 0x15c005400d800a 0x341d0400b8686 0x940058004802b 0x3c00685f700b2))) (q (q (w 0x1a12005c28d0072 0x2e002800b0062 0x7dc2dd82c101cd 0x541858005028a) (w 0x179403b86848033 0x9400580190bbe 0x5416e8039001e 0xd2005c00d0746)) (q (w 0x19bc004800d89c6 0x5600580050a1e 0x14005800d0a1d 0x340e28068801b) (w 0x143c00281450072 0xf0c23a400d8016 0xb6c2e3401988e6 0x143c00680050686)))) (q (q (q (w 0x444193401b8016 0x177401184a70092 0xfd400d856d06fe 0x5c417e82e70862) (w 0xcbc1a185bf06ae 0x153c07a80050a1e 0xe4000800b0a8e 0x3416782db058a)) (q (w 0x3416d8035002a 0x16002800b0a1e 0x2e1d0857b0365 0x13e2006c5c70099) (w 0x73c0e981610016 0x14044834b075a 0x173415c804d0072 0x2e00280890696))) (q (q (w 0x74c00680e302e9 0x3601c804d039e 0x74c0ba80b30711 0xd2c01c804d039e) (w 0x3200ac0050112 0x14044834b0016 0x7f402385448017 0x92401c80010a8e)) (q (w 0x168434280510046 0x16fc33781e70a9e 0x2c1f884f9002a 0x1404481d30696) (w 0x3c01c804d039e 0x60c1f2400b8072 0x44094812100aa 0x4dc1b1836105aa))))))) (q (q (q (q (w 0x13041758319005e 0x100c216843b0abe 0x15d415a8539080a 0x3b4195810b036a) (w 0x153c01482c702c6 0xdc1ab864301f2 0x2c01c81c5068e 0x13400480050112)) (q (w 0x11f40518474801b 0x75421684c10732 0x9a008c039009a 0xb641ca8183079a) (w 0xd84065812104c2 0x101422481a306c6 0x1340da83a70022 0x88c04e4011858e))) (q (q (w 0x10fc225831706c6 0x340508011007e 0xa40da8163058e 0x3b409a832b0216) (w 0xd5c32180f90a9e 0xe40e28347006e 0x2400280890016 0x28c2a2400d809a)) (q (w 0xe402681d50032 0x80c27d80648023 0x48413b827b0736 0x69c09b82530252) (w 0x14ac22b841d06e2 0x2dc1ed83dd02b6 0x151403c85ab0a72 0xcc2d086850022)))) (q (q (w 0x8407c854f001a 0xcac1d5864301da 0xd1c085803706ae 0x6d400280890012) (w 0x1340e281cf03a6 0x3c00580290072 0x3c2a340098072 0x2600480390002)) (w 0x2402e800f0071 0x2601c804d038a 0xb8a1e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581239),(1,623997044066214829741005258927),(2,47),(3,138555177099453),(4,253),(5,248),(9,138551150207144),(11,8781686107067345354920),(18,2064438),(21,16912711708),(25,1982578),(28,192),(30,1135044011268833452),(41,138550546104488),(49,16912957498),(68,1425454),(69,1049465169229766826),(100,133604757184693),(149,160),(152,76171514186229872760021161),(168,130853628076047),(359,16242229475),(489,3514655),(546,34758831188952051322503190),(676,15772434637),(685,15973687497),(708,1292566082363932698),(715,1288061931101593622),(751,1121521666105204940),(759,16711876777),(773,1288077325875011598),(795,1818799),(803,1949925),(817,2064414),(834,1753174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1640574,get4 s1640574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1640574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x22c00b80df0079 0xd1c00580090002 0x3601c80050112 0x2c006800703c5) (w 0x78a006c0090072 0x3e0068039027e 0xe8c2f7818b00a5 0xe4005800903c6)) (q (w 0x182c0a884448023 0x58c0d1840707a6 0x2241a3800d0236 0x240128079000a) (w 0x4e0988012802b 0x4a008c00f0021 0x2241a3800d0012 0x14a009c00b000a))) (q (q (w 0xf40f1830d0192 0x156c1528263001e 0x2c00880090072 0x28c2c48596801f) (w 0xac0da801300c6 0x198c060807903c6 0x24095800f004a 0xe4342800d0236)) (q (w 0x360028089068e 0x22400682c10c6d 0x1524001400d800a 0x42ef8007059e) (w 0x4c00686470022 0x14044834703c6 0x600580090072 0x434280150cc5)))) (q (w 0x78c0da801300c6 0x3401980090072 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h55 h56 h59 h61 h64 h79 h88 h92 h95 h97 h103 h109 h112 h120 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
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
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1640574 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u39 Z1765 39),Z3591,(R (R u1 Z18 1) u2 2)⟩,⟨Z554,Z2211,Z3982,Z554⟩,⟨Z961,(R u120 Z2678 120),Z4152,Z961⟩,⟨(R u18 Z1293 18),Z2998,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z159,Z1850,Z3722,Z159⟩,⟨Z618,Z2265,Z4019,Z618⟩,⟨Z1032,Z2745,Z1032,Z1032⟩,⟨Z1447,(R (R (R Z3119 u92 92) u123 123) u128 128),Z1447,Z1447⟩⟩,⟨⟨Z300,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3817,Z300⟩,⟨Z815,(R u127 (R u109 Z2420 109) 127),Z4058,Z815⟩,⟨(R u82 Z1109 82),Z2804,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1528,(R u64 (R u63 Z3268 63) 64),Z1528,Z1528⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z2125 34),Z3917,(R u65 Z450 65)⟩,⟨(R u82 Z907 82),(R u98 (R u82 Z2587 82) 98),(R Z4115 u112 112),(R u82 Z907 82)⟩,⟨Z1247,(R (R Z2934 u59 59) u61 61),Z1247,Z1247⟩,⟨(R (R (R Z1653 u88 88) u92 92) u95 95),Z3465,(R (R (R Z1653 u88 88) u92 92) u95 95),(R (R (R Z1653 u88 88) u92 92) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1795 u97 97) u103 103),Z3596,(R u65 Z28 65)⟩,⟨(R Z588 u16 16),(R Z2221 u123 123),Z3988,(R Z588 u16 16)⟩,⟨Z967,Z2682,Z4161,Z967⟩,⟨(R u82 Z1323 82),Z3013,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z189 u66 66),(R u109 Z1886 109),Z3786,(R Z189 u66 66)⟩,⟨(R u109 Z653 109),(R u109 Z2304 109),Z4029,(R u109 Z653 109)⟩,⟨Z1043,(R Z2752 u125 125),Z1043,Z1043⟩,⟨(R (R Z1473 u31 31) u61 61),Z3220,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u39 Z310 39),Z2011,Z3839,(R u39 Z310 39)⟩,⟨(R (R Z827 u79 79) u112 112),Z2513,Z4068,(R (R Z827 u79 79) u112 112)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u127 Z2843 127),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1535,Z3317,Z1535,Z1535⟩⟩,⟨⟨Z486,(R u98 Z2154 98),Z3929,Z486⟩,⟨(R u82 Z914 82),(R (R Z2619 u55 55) u59 59),(R Z4133 u112 112),(R u82 Z914 82)⟩,⟨Z1262,Z2948,Z1262,Z1262⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3491,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1827 98),Z3633,(R u1 Z103 1)⟩,⟨Z598,Z2230,Z4006,Z598⟩,⟨(R u18 Z981 18),Z2693,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u64 Z3082 64),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1932 98),Z3792,(R u65 Z237 65)⟩,⟨Z719,(R (R u109 Z2326 109) u125 125),Z4035,Z719⟩,⟨Z1064,(R u120 Z2782 120),Z1064,Z1064⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z388,(R (R Z2059 u103 103) u112 112),Z3861,Z388⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2539 u97 97),Z4073,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1180 u88 88) u95 95),(R u120 Z2888 120),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z1540,Z3335,Z1540,Z1540⟩⟩,⟨⟨Z512,(R u98 Z2163 98),Z3946,Z512⟩,⟨Z924,Z2630,(R Z4138 u112 112),Z924⟩,⟨Z1273,(R Z2963 u125 125),Z1273,Z1273⟩,⟨(R u98 Z1735 98),Z3540,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1838 98),Z3688,(R u65 Z128 65)⟩,⟨(R Z614 u92 92),Z2253,Z4014,(R Z614 u92 92)⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z2722 u55 55) u61 61),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z1381,(R u64 Z3089 64),Z1381,Z1381⟩⟩,⟨⟨Z261,(R u98 Z1943 98),Z3805,Z261⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u109 Z2363 109),Z4048,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1074,(R u120 Z2793 120),Z1074,Z1074⟩,⟨Z1506,(R u127 Z3260 127),Z1506,Z1506⟩⟩,⟨⟨(R u65 Z443 65),(R u109 Z2102 109),(R Z3897 u79 79),(R u65 Z443 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 (R u18 Z2561 18) 34),Z4078,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1208 u56 56),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z1546,Z3434,Z1546,Z1546⟩⟩,⟨⟨Z531,(R (R Z2195 u47 47) u59 59),(R Z3966 u79 79),Z531⟩,⟨Z950,(R Z2645 u123 123),Z4148,Z950⟩,⟨Z1283,Z2992,Z1283,Z1283⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3574,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1766,Z3593,(R u65 Z24 65)⟩,⟨Z558,(R Z2217 u123 123),Z3984,Z558⟩,⟨Z963,(R u120 Z2679 120),Z4156,Z963⟩,⟨(R u18 Z1303 18),Z3003,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z185,Z1852,Z3724,Z185⟩,⟨Z621,Z2269,(R Z4025 u112 112),Z621⟩,⟨Z1037,(R Z2747 u125 125),Z1037,Z1037⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u39 Z307 39),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3830,(R u39 Z307 39)⟩,⟨Z817,(R u64 Z2452 64),Z4063,Z817⟩,⟨(R u82 Z1120 82),(R u127 (R u120 Z2834 120) 127),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1529,(R u64 (R u63 Z3270 63) 64),Z1529,Z1529⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2145 98),(R Z3919 u79 79),(R u65 Z452 65)⟩,⟨(R u82 Z909 82),Z2594,Z4117,(R u82 Z909 82)⟩,⟨Z1248,(R (R Z2938 u59 59) u61 61),Z1248,Z1248⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),Z3467,(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 Z1802 34),Z3613,(R u65 Z29 65)⟩,⟨(R Z590 u16 16),(R Z2222 u123 123),Z3996,(R Z590 u16 16)⟩,⟨Z970,(R u120 Z2690 120),Z4165,Z970⟩,⟨(R u82 Z1332 82),Z3015,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z218,(R u109 Z1887 109),Z3787,Z218⟩,⟨(R u109 Z654 109),(R u109 Z2306 109),Z4031,(R u109 Z654 109)⟩,⟨Z1057,Z2753,Z1057,Z1057⟩,⟨Z1478,Z3221,Z1478,Z1478⟩⟩,⟨⟨(R u39 Z320 39),(R u39 Z2020 39),Z3841,(R u39 Z320 39)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2525,(R Z4070 u112 112),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u127 Z2847 127),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1536,Z3327,Z1536,Z1536⟩⟩,⟨⟨Z497,(R u98 Z2157 98),(R Z3931 u112 112),Z497⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2620 u55 55) u59 59),(R Z4134 u112 112),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1264,(R (R Z2959 u123 123) u125 125),Z1264,Z1264⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3496,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1828 98),Z3683,(R u65 Z117 65)⟩,⟨Z600,Z2233,Z4008,Z600⟩,⟨(R u18 Z985 18),Z2700,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u64 Z3083 64),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1936 98),Z3794,(R u65 Z238 65)⟩,⟨Z720,(R (R u109 Z2327 109) u125 125),Z4039,Z720⟩,⟨Z1069,(R u120 Z2783 120),Z1069,Z1069⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z402 u88 88),Z2064,Z3866,(R Z402 u88 88)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u18 Z2551 18) 34),Z4074,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1185,(R u120 Z2897 120),Z1185,Z1185⟩,⟨Z1541,Z3337,Z1541,Z1541⟩⟩,⟨⟨Z518,Z2170,(R Z3952 u112 112),Z518⟩,⟨Z934,(R Z2641 u123 123),(R Z4139 u112 112),Z934⟩,⟨Z1274,(R (R Z2964 u123 123) u125 125),Z1274,Z1274⟩,⟨(R u98 Z1736 98),Z3542,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1839 98),Z3718,(R u65 Z129 65)⟩,⟨(R Z615 u92 92),Z2257,Z4016,(R Z615 u92 92)⟩,⟨Z1023,(R (R Z2724 u55 55) u61 61),Z1023,Z1023⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R u64 Z3090 64),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z282,(R u98 Z1948 98),Z3806,Z282⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u109 Z2365 109),Z4049,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1077 18),(R u120 Z2794 120),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1508,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1508,Z1508⟩⟩,⟨⟨(R u65 Z446 65),(R u109 Z2103 109),Z3903,(R u65 Z446 65)⟩,⟨(R u82 Z901 82),(R u98 (R u82 Z2577 82) 98),(R Z4085 u112 112),(R u82 Z901 82)⟩,⟨Z1235,(R (R u120 (R Z2910 u88 88) 120) u128 128),Z1235,Z1235⟩,⟨Z1547,Z3462,Z1547,Z1547⟩⟩,⟨⟨Z541,(R (R Z2196 u47 47) u59 59),(R (R Z3972 u79 79) u112 112),Z541⟩,⟨Z951,(R Z2646 u123 123),Z4149,Z951⟩,⟨Z1285,Z2994,Z1285,Z1285⟩,⟨Z1746,Z3575,Z1746,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1780,Z3594,(R u65 Z25 65)⟩,⟨(R Z560 u79 79),(R Z2219 u123 123),Z3986,(R Z560 u79 79)⟩,⟨Z964,(R u120 Z2680 120),Z4157,Z964⟩,⟨(R u82 Z1319 82),Z3004,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z186,(R u39 Z1855 39),Z3763,Z186⟩,⟨Z626,(R Z2271 u112 112),Z4027,Z626⟩,⟨Z1038,(R Z2748 u125 125),Z1038,Z1038⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R (R Z3122 u92 92) u123 123) u128 128),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z308,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3835,Z308⟩,⟨Z820,Z2488,Z4064,Z820⟩,⟨Z1129,(R u127 (R u120 Z2837 120) 127),Z1129,Z1129⟩,⟨Z1530,(R u64 (R u63 Z3271 63) 64),Z1530,Z1530⟩⟩,⟨⟨Z460,(R u98 Z2148 98),Z3923,Z460⟩,⟨(R u82 Z910 82),(R (R Z2615 u55 55) u59 59),Z4122,(R u82 Z910 82)⟩,⟨Z1251,Z2946,Z1251,Z1251⟩,⟨(R (R (R Z1655 u92 92) u95 95) u128 128),Z3488,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z1655 u92 92) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 Z1813 34),Z3620,(R u65 Z31 65)⟩,⟨Z595,Z2223,(R Z3999 u112 112),Z595⟩,⟨(R u18 Z972 18),(R u120 Z2691 120),Z4166,(R u18 Z972 18)⟩,⟨(R Z1337 u92 92),Z3016,(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩,⟨⟨(R u65 Z225 65),(R u109 Z1898 109),Z3789,(R u65 Z225 65)⟩,⟨(R u109 Z664 109),(R (R u109 Z2323 109) u125 125),Z4032,(R u109 Z664 109)⟩,⟨Z1058,(R Z2779 u56 56),Z1058,Z1058⟩,⟨(R (R Z1495 u95 95) u125 125),Z3222,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z329,(R u120 Z2053 120),Z3849,Z329⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2537 u97 97),Z4071,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u88 88) u95 95),(R u127 Z2850 127),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z1538,Z3328,Z1538,Z1538⟩⟩,⟨⟨Z498,(R u98 Z2158 98),Z3938,Z498⟩,⟨Z917,Z2623,(R Z4135 u112 112),Z917⟩,⟨Z1265,(R (R Z2960 u123 123) u125 125),Z1265,Z1265⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3538,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1836 98),Z3684,(R u65 Z125 65)⟩,⟨Z604,Z2242,Z4012,Z604⟩,⟨(R u82 Z999 82),Z2719,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u64 Z3084 64),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1937 98),Z3800,(R u65 Z239 65)⟩,⟨Z723,(R (R u109 Z2328 109) u125 125),(R Z4041 u112 112),Z723⟩,⟨Z1070,Z2787,Z1070,Z1070⟩,⟨Z1500,(R (R Z3226 u125 125) u128 128),Z1500,Z1500⟩⟩,⟨⟨(R u1 Z421 1),(R u109 Z2091 109),Z3868,(R u1 Z421 1)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u18 Z2557 18) 34),Z4076,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1188,(R (R u120 Z2906 120) u128 128),Z1188,Z1188⟩,⟨Z1542,Z3339,Z1542,Z1542⟩⟩,⟨⟨Z519,(R (R Z2191 u47 47) u59 59),Z3959,Z519⟩,⟨Z935,(R Z2642 u123 123),(R Z4140 u112 112),Z935⟩,⟨Z1277,Z2965,Z1277,Z1277⟩,⟨(R u98 Z1737 98),Z3543,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1840 98),Z3719,(R u65 Z130 65)⟩,⟨(R Z616 u92 92),Z2258,Z4017,(R Z616 u92 92)⟩,⟨Z1025,(R (R Z2726 u55 55) u61 61),Z1025,Z1025⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z3111,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1950 98),Z3808,(R Z296 u66 66)⟩,⟨(R (R Z750 u31 31) u47 47),Z2374,Z4050,(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z1087 18),(R u120 Z2795 120),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1510,(R u64 (R u63 Z3265 63) 64),Z1510,Z1510⟩⟩,⟨⟨(R u65 Z447 65),(R Z2114 u97 97),(R Z3909 u112 112),(R u65 Z447 65)⟩,⟨(R u82 Z903 82),(R u98 (R u82 Z2583 82) 98),Z4093,(R u82 Z903 82)⟩,⟨Z1236,(R (R u120 (R Z2911 u88 88) 120) u128 128),Z1236,Z1236⟩,⟨Z1551,Z3463,Z1551,Z1551⟩⟩,⟨⟨Z546,Z2200,(R Z3979 u79 79),Z546⟩,⟨Z952,Z2647,Z4150,Z952⟩,⟨Z1286,Z2995,Z1286,Z1286⟩,⟨(R u39 Z1763 39),Z3578,(R u39 Z1763 39),(R u39 Z1763 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1794 u97 97) u103 103),Z3595,(R u65 Z26 65)⟩,⟨Z565,(R Z2220 u123 123),Z3987,Z565⟩,⟨Z966,Z2681,Z4160,Z966⟩,⟨(R u82 Z1322 82),Z3007,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z187,(R u39 Z1868 39),Z3774,Z187⟩,⟨(R u109 Z651 109),(R u109 Z2303 109),Z4028,(R u109 Z651 109)⟩,⟨Z1039,(R Z2750 u125 125),Z1039,Z1039⟩,⟨(R (R Z1471 u31 31) u61 61),Z3177,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u39 Z309 39),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3837,(R u39 Z309 39)⟩,⟨(R (R Z825 u79 79) u112 112),Z2499,Z4065,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u127 (R u120 Z2841 120) 127),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1533,(R u64 (R u63 Z3274 63) 64),Z1533,Z1533⟩⟩,⟨⟨Z472,(R u98 Z2151 98),Z3925,Z472⟩,⟨(R u82 Z912 82),(R (R Z2616 u55 55) u59 59),Z4123,(R u82 Z912 82)⟩,⟨Z1254,Z2947,Z1254,Z1254⟩,⟨(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),Z3489,(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128),(R (R (R (R Z1657 u88 88) u92 92) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1826 98),Z3632,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z596,Z2229,(R Z4000 u112 112),Z596⟩,⟨(R u18 Z974 18),(R u120 Z2692 120),Z4167,(R u18 Z974 18)⟩,⟨Z1341,Z3071,Z1341,Z1341⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1901 u97 97) u103 103),Z3791,(R u65 Z232 65)⟩,⟨(R Z665 u79 79),(R (R u109 Z2325 109) u125 125),Z4033,(R Z665 u79 79)⟩,⟨Z1063,(R u120 Z2781 120),Z1063,Z1063⟩,⟨(R (R Z1496 u95 95) u125 125),Z3223,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z353,(R u120 Z2056 120),Z3854,Z353⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2538 u97 97),Z4072,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u88 88) u95 95),(R u120 Z2886 120),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z1539,Z3333,Z1539,Z1539⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z2160 98),Z3939,(R Z510 u66 66)⟩,⟨Z922,Z2624,(R Z4136 u112 112),Z922⟩,⟨Z1268,(R (R Z2961 u123 123) u125 125),Z1268,Z1268⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3539,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1837 98),Z3686,(R u65 Z126 65)⟩,⟨(R Z612 u92 92),Z2252,Z4013,(R Z612 u92 92)⟩,⟨(R u82 Z1000 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u64 Z3088 64),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z249,(R u98 Z1942 98),Z3803,Z249⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u109 Z2361 109),Z4043,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1072,Z2788,Z1072,Z1072⟩,⟨Z1503,(R (R Z3227 u125 125) u128 128),Z1503,Z1503⟩⟩,⟨⟨(R u65 Z440 65),(R u109 Z2096 109),Z3875,(R u65 Z440 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u18 Z2560 18) 34),Z4077,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1190,(R (R u120 (R Z2907 u88 88) 120) u128 128),Z1190,Z1190⟩,⟨Z1545,Z3366,Z1545,Z1545⟩⟩,⟨⟨Z522,(R (R Z2193 u47 47) u59 59),Z3960,Z522⟩,⟨Z948,Z2643,Z4144,Z948⟩,⟨Z1282,Z2991,Z1282,Z1282⟩,⟨(R u98 Z1739 98),Z3547,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨Z146,(R u98 Z1841 98),Z3721,Z146⟩,⟨(R Z617 u92 92),Z2259,Z4018,(R Z617 u92 92)⟩,⟨Z1027,Z2736,Z1027,Z1027⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R Z3118 u123 123) u128 128),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R Z298 u66 66),(R u39 Z1971 39),Z3809,(R Z298 u66 66)⟩,⟨Z814,Z2375,(R Z4056 u112 112),Z814⟩,⟨(R u82 Z1107 82),Z2799,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1527,(R u64 (R u63 Z3267 63) 64),Z1527,Z1527⟩⟩,⟨⟨(R u65 Z449 65),Z2117,Z3916,(R u65 Z449 65)⟩,⟨(R u82 Z906 82),(R u98 (R u82 Z2586 82) 98),Z4099,(R u82 Z906 82)⟩,⟨Z1239,(R (R Z2933 u59 59) u61 61),Z1239,Z1239⟩,⟨Z1606,Z3464,Z1606,Z1606⟩⟩,⟨⟨Z548,Z2203,(R Z3980 u79 79),Z548⟩,⟨Z960,(R Z2673 u56 56),Z4151,Z960⟩,⟨(R u18 Z1290 18),Z2997,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u39 Z1764 39),Z3579,(R u39 Z1764 39),(R u39 Z1764 39)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
