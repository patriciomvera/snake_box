import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2577759 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1062952877763674252) (lf 7852499029) (lf 3178821)) (node (lf 96216999387271) (lf 100617260679318) (lf 14832803997) (lf 126454038577176)) (node (lf 48932092846103) (lf 1646787) (lf 13282196222757368004680) (lf 16241770610)) (node (lf 417827) (lf 7315529805) (lf 9150688575524852891828) (lf 417827))) (node (node (lf 2617434119) (lf 92487031319405306755432466) (lf 5906251846) (lf 3318163)) (node (lf 936836693155233932) (lf 833265998702641304) (lf 123710025179345) (lf 133051376877596)) (node (lf 32437673615379) (lf 56630151012359) (lf 129207851638955) (lf 123157785346106)) (node (lf 1026919682631073954) (lf 43435743043599) (lf 1121530463204868280) (lf 1026919682631073954))) (node (node (lf 756688309946753158) (lf 4094074931) (lf 66526963769417) (lf 3219847)) (node (lf 12013723795) (lf 103366643761306) (lf 8929260084949279064226) (lf 16643981342)) (node (lf 121506572230805) (lf 7047159881) (lf 893009) (lf 15705071722)) (node (lf 8486322021408760414342) (lf 5436465225) (lf 2105567) (lf 8486322021408760414342))) (node (node (lf 11476885643) (lf 1499191) (lf 6174687258) (lf 15704653930)) (node (lf 30238650343447) (lf 4094107681) (lf 57181517430822) (lf 15704342563)) (node (lf 2214846493) (lf 7181295691) (lf 1099011914909499570) (lf 133055940280416)) (node (lf 129205167038635) (lf 7718215763) (lf 3227941) (lf 129205167038635)))) (node (node (node (lf 1597575) (lf 96218677297294) (lf 14295916693) (lf 3342661)) (node (lf 113811198697607) (lf 8120639543) (lf 15034212558) (lf 10469228572)) (node (lf 119309428007061) (lf 1745097) (lf 136904835670185) (lf 13087719478)) (node (lf 1466531) (lf 14832738507) (lf 66528238960696) (lf 1466531))) (node (node (lf 13355786375) (lf 102816485367955) (lf 5503500310) (lf 3342691)) (node (lf 1812111379) (lf 33539064487979) (lf 8302034753247350751392) (lf 1425438)) (node (lf 3959676955) (lf 113812943986823) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 1324114368157466630) (lf 43435675926542) (lf 17248985277) (lf 1324114368157466630))) (node (node (lf 1812062219) (lf 4094074901) (lf 136903762026649) (lf 1179683)) (node (lf 14161436819) (lf 4094124085) (lf 860261) (lf 12215148598)) (node (lf 8117414157133615939724) (lf 13490512009) (lf 64329148424243) (lf 16644595832)) (node (lf 12416524425) (lf 12396644407632502292552) (lf 17249018081) (lf 12416524425))) (node (node (lf 86321394720907) (lf 30790016974886) (lf 6510321749) (lf 10200793112)) (node (lf 30238650327059) (lf 581699) (lf 127008828350631) (lf 16643981347)) (node (lf 6509830175) (lf 99740291179273090748661770) (lf 66528306159669) (lf 15705350250)) (node (lf 129204361715851) (lf 7718199315) (lf 3162407) (lf 129204361715851)))) (node (node (node (lf 1335443) (lf 1466419) (lf 16443482325) (lf 3162443)) (node (lf 927837190347636870) (lf 8120639513) (lf 53332287299617) (lf 102265050841116)) (node (lf 7969822190145161576596) (lf 1876181) (lf 1925227) (lf 15369420854)) (node (lf 1417379) (lf 15906513101) (lf 141303956283577) (lf 1417379))) (node (node (lf 11208417415) (lf 133603213631667) (lf 5973385241) (lf 3285391)) (node (lf 3422773267) (lf 32989308665882) (lf 9445746396616225063072) (lf 1597470)) (node (lf 102814874558603) (lf 1035937878814244998) (lf 1639370194860933196) (lf 13826023502)) (node (lf 100616656707719) (lf 936862535504150670) (lf 16443482301) (lf 100616656707719))) (node (node (lf 5033385995) (lf 12148170901) (lf 136903761928345) (lf 12483428410)) (node (lf 99516339658901) (lf 12685107381) (lf 1908965) (lf 1597603)) (node (lf 18144022421519) (lf 15638143177) (lf 63228495937586) (lf 126457662455886)) (node (lf 1400875) (lf 114912858284177) (lf 3227907) (lf 1400875))) (node (node (lf 918828891648401546) (lf 101717107957927) (lf 53332555767837) (lf 100065759117336)) (node (lf 3691241495) (lf 1630403) (lf 1044962122311188646) (lf 1425475)) (node (lf 88521223381137) (lf 129206509461643) (lf 136905641320661) (lf 16644874360)) (node (lf 8633913990596238000266) (lf 133055068520594) (lf 3162411) (lf 8633913990596238000266)))) (node (node (node (lf 1006706695) (lf 63225878470707) (lf 5973368903) (lf 3178845)) (node (lf 114908697043081) (lf 136901614297257) (lf 53332220182560) (lf 10469810204)) (node (lf 1269787) (lf 56630151028807) (lf 58830449360938) (lf 136351656640566)) (node (lf 1876137) (lf 8707854109071898132620) (lf 141303956185273) (lf 1876137))) (node (node (lf 110511187370119) (lf 8929043885775664726162) (lf 8120901705) (lf 3309941)) (node (lf 10403094675) (lf 103916399583387) (lf 106994141352965631956762658) (lf 1875998)) (node (lf 102264984453258) (lf 5973286983) (lf 15906480301) (lf 1597541)) (node (lf 127005875364007) (lf 1712209) (lf 140753864720572) (lf 127005875364007))) (node (node (lf 13624254603) (lf 16443187381) (lf 6241804363) (lf 15033565280)) (node (lf 954862087519248530) (lf 12685058205) (lf 57731273482279) (lf 15033720928)) (node (lf 17594266599438) (lf 1663051) (lf 133605898215603) (lf 15033213024)) (node (lf 102816082665643) (lf 941365585509941392) (lf 3350935) (lf 102816082665643))) (node (node (lf 43432789794823) (lf 101167352135846) (lf 123709890928797) (lf 113259898847256)) (node (lf 83573018345606) (lf 630857) (lf 8121032807) (lf 1425509)) (node (lf 123156108116112) (lf 1679437) (lf 134706483601589) (lf 133056611369066)) (node (lf 15906218155) (lf 7852433491) (lf 3277107) (lf 15906218155))))) (node (node (node (node (lf 1138823) (lf 96218744414351) (lf 14564368595) (lf 3227973)) (node (lf 113809185431687) (lf 1515577) (lf 14832738461) (lf 128653061865496)) (node (lf 3246879176145877778452) (lf 1679555) (lf 136904835915977) (lf 16644423800)) (node (lf 811043) (lf 5436448781) (lf 2039929) (lf 811043))) (node (node (lf 4764917767) (lf 102816619602099) (lf 48384015122454) (lf 3162467)) (node (lf 936836693155233928) (lf 1116994424628740264) (lf 123710025179297) (lf 136349911810076)) (node (lf 2080595987) (lf 6912794631) (lf 129758144512202) (lf 12483076154)) (node (lf 1368103) (lf 43985767317574) (lf 1153058409375531192) (lf 1368103))) (node (node (lf 900812294115631238) (lf 7852171315) (lf 66526963769369) (lf 10201727000)) (node (lf 14161207443) (lf 846779546229620890) (lf 8929278099347788546210) (lf 1425443)) (node (lf 6936696433977169445004) (lf 14027399367) (lf 860241) (lf 16241279043)) (node (lf 12416524455) (lf 6510223439) (lf 2097374) (lf 12416524455))) (node (node (lf 13624369291) (lf 31339772796951) (lf 6174621722) (lf 16241524850)) (node (lf 2080579607) (lf 499745) (lf 56631426072614) (lf 15704809578)) (node (lf 53328528793629) (lf 5302214667) (lf 133605831098546) (lf 136354475212896)) (node (lf 129204227498123) (lf 7718215763) (lf 3260709) (lf 129204227498123)))) (node (node (node (lf 1204363) (lf 11745443982) (lf 14832836821) (lf 3162439)) (node (lf 927820697673220230) (lf 66524279136281) (lf 1843297) (lf 10940022812)) (node (lf 119309428007049) (lf 1876169) (lf 1117020816129425576) (lf 113261912113206)) (node (lf 1859747) (lf 15906480331) (lf 66528238829624) (lf 1859747))) (node (node (lf 10134610055) (lf 133603213615283) (lf 1777753) (lf 3309929)) (node (lf 1812127763) (lf 33539064487963) (lf 9445746397716005191840) (lf 12214255646)) (node (lf 3959644179) (lf 127007083520135) (lf 129207784521898) (lf 133053390143546)) (node (lf 100617059377319) (lf 122609439694991) (lf 17248919741) (lf 100617059377319))) (node (node (lf 2885804043) (lf 7852236853) (lf 136904298930377) (lf 1335440)) (node (lf 7748434236364146507923) (lf 4094124061) (lf 893029) (lf 12482723875)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 63779392733266) (lf 123159127523406)) (node (lf 15637881001) (lf 123709085573325) (lf 3162371) (lf 15637881001))) (node (node (lf 95117487743115) (lf 30790016974870) (lf 6510321741) (lf 10200834072)) (node (lf 2080563219) (lf 614467) (lf 127558852821190) (lf 16644333688)) (node (lf 2214830105) (lf 129206509478091) (lf 13724904574675183108148) (lf 16241279077)) (node (lf 129205167022219) (lf 7718199315) (lf 3211559) (lf 129205167022219)))) (node (node (node (lf 1597587) (lf 32439284441139) (lf 14832803989) (lf 3342667)) (node (lf 79724190736521) (lf 101717107974297) (lf 53332488683600) (lf 13087506460)) (node (lf 7969822186296669536392) (lf 1026937276964864194) (lf 59380809351242) (lf 126456051843126)) (node (lf 1482915) (lf 14027432077) (lf 136905641238745) (lf 1482915))) (node (node (lf 13355901063) (lf 133602945163411) (lf 6510288969) (lf 3178869)) (node (lf 5570256915) (lf 32989308600346) (lf 1859683) (lf 13825064990)) (node (lf 85772310036618) (lf 1035941177349128326) (lf 15906726093) (lf 15033172035)) (node (lf 127005875314855) (lf 999913480378728590) (lf 15906611389) (lf 127005875314855))) (node (node (lf 9597722763) (lf 16443154611) (lf 1117015867454554312) (lf 1179715)) (node (lf 117108525703317) (lf 103916399599773) (lf 1941733) (lf 13825064995)) (node (lf 17044242358287) (lf 14564270217) (lf 134706483716307) (lf 128656685744206)) (node (lf 58827831861259) (lf 123709085573265) (lf 3285391) (lf 58827831861259))) (node (node (lf 918828892453707914) (lf 101717107957911) (lf 53332555702301) (lf 102264782405656)) (node (lf 3691175943) (lf 1663171) (lf 127558852591782) (lf 1597614)) (node (lf 123705863938201) (lf 927853687049044106) (lf 136905641320629) (lf 128658296356966)) (node (lf 8633913991695749628042) (lf 1744981) (lf 3244331) (lf 8633913991695749628042)))) (node (node (node (lf 1543626759) (lf 63225610002451) (lf 5973368855) (lf 3244381)) (node (lf 720655664502898824) (lf 136901614297241) (lf 123710025212121) (lf 15369207836)) (node (lf 32437673631771) (lf 6912811079) (lf 130307900334283) (lf 12482797626)) (node (lf 1482925) (lf 1695823) (lf 1153058410180968664) (lf 1482925))) (node (node (lf 92919001391241) (lf 8929061900174174208146) (lf 5973286937) (lf 3342709)) (node (lf 12013707411) (lf 102816351084699) (lf 106994141370980030466244642) (lf 15435874334)) (node (lf 1286173) (lf 7047028807) (lf 1067481769849749676) (lf 1876163)) (node (lf 127005338427527) (lf 53331750412365) (lf 140753327849660) (lf 127005338427527))) (node (node (lf 10403045515) (lf 12685058197) (lf 6241804315) (lf 1179749)) (node (lf 1237015) (lf 12684992669) (lf 57731273252903) (lf 1335397)) (node (lf 17044175241230) (lf 5302231115) (lf 134156727894226) (lf 15369764960)) (node (lf 96218878664843) (lf 1008921229187940496) (lf 3162383) (lf 96218878664843))) (node (node (lf 1216014781350232070) (lf 101167352135830) (lf 15101305037) (lf 123155503644696)) (node (lf 100065692762246) (lf 696393) (lf 7047274569) (lf 1876142)) (node (lf 1335331) (lf 5436448843) (lf 16712114389) (lf 136355146301546)) (node (lf 12684992653) (lf 6241853525) (lf 3309875) (lf 12684992653))))) (node (node (node (node (lf 1204359) (lf 96218677297294) (lf 14832804051) (lf 3260741)) (node (lf 113811198713999) (lf 3825655861) (lf 1008927826794610844) (lf 133051108442136)) (node (lf 3246879176145877778440) (lf 1745091) (lf 136904835915945) (lf 102266795671606)) (node (lf 1368227) (lf 7315628109) (lf 66528306077785) (lf 1368227))) (node (node (lf 4765048839) (lf 100617462112403) (lf 5906251798) (lf 3260771)) (node (lf 936836693155217544) (lf 1116994424494424216) (lf 123710025113761) (lf 286750)) (node (lf 32437673615371) (lf 98531217785703672605851654) (lf 129758144512170) (lf 15369453626)) (node (lf 56628540137479) (lf 43985767317518) (lf 17248985325) (lf 56628540137479))) (node (node (lf 900812294652502150) (lf 3825639445) (lf 136904298930389) (lf 10470162460)) (node (lf 12013756563) (lf 102816283967642) (lf 1876069) (lf 1425571)) (node (lf 8117288054694580748428) (lf 14564270279) (lf 7248609360) (lf 16241942642)) (node (lf 11342766217) (lf 6510223437) (lf 2105593) (lf 11342766217))) (node (node (lf 13624500363) (lf 31339772698647) (lf 5503533082) (lf 16644178040)) (node (lf 1677910023) (lf 466977) (lf 128108608643239) (lf 16241279011)) (node (lf 2214846489) (lf 58829174300683) (lf 2007157) (lf 15435874405)) (node (lf 102816082649227) (lf 942163) (lf 3309861) (lf 102816082649227)))) (node (node (node (lf 1335435) (lf 11745411214) (lf 16443449557) (lf 3211591)) (node (lf 927837190414786698) (lf 3825639449) (lf 53332555800657) (lf 11678220316)) (node (lf 6789122479188201341064) (lf 1745101) (lf 1049465172316979368) (lf 123157516910646)) (node (lf 160535408967714) (lf 13758980237) (lf 66527433523256) (lf 160535408967714))) (node (node (lf 11208351879) (lf 133602810945683) (lf 6510288981) (lf 3178861)) (node (lf 3422740499) (lf 32439015923739) (lf 9445746397716005126304) (lf 12482723870)) (node (lf 3959644171) (lf 127007486173319) (lf 1941613) (lf 136351925076026)) (node (lf 96218610196615) (lf 122609439662223) (lf 16443613405) (lf 96218610196615))) (node (node (lf 5033287691) (lf 12416622771) (lf 123709622395033) (lf 1425552)) (node (lf 86321931657363) (lf 1423171021246464028) (lf 958565) (lf 12483584058)) (node (lf 18144022454295) (lf 15638077641) (lf 63779392733234) (lf 13825253454)) (node (lf 15637749897) (lf 114912858316945) (lf 3187075) (lf 15637749897))) (node (node (lf 95118293082253) (lf 30790016876566) (lf 6510321693) (lf 10939990040)) (node (lf 30238650327047) (lf 680003) (lf 127558852821158) (lf 12215238710)) (node (lf 6509830173) (lf 113813212455051) (lf 13724918087123332661300) (lf 16242221170)) (node (lf 6862972516324592599178) (lf 133604958691475) (lf 3309863) (lf 6862972516324592599178)))) (node (node (node (lf 873787397950750854) (lf 63225610018867) (lf 16443416725) (lf 3178833)) (node (lf 88520417992841) (lf 136901614297269) (lf 53332488683552) (lf 113260167282716)) (node (lf 7969822190145161576584) (lf 1630279) (lf 59380809351210) (lf 128655075131446)) (node (lf 1417385) (lf 15906611405) (lf 136905641238713) (lf 1417385))) (node (node (lf 13356032135) (lf 133603213598867) (lf 8120967257) (lf 3228021)) (node (lf 5570453523) (lf 32438948806682) (lf 63229100089443) (lf 15033171998)) (node (lf 102265051635858) (lf 1646665) (lf 15906726061) (lf 15033983072)) (node (lf 127004935774343) (lf 999913480378695822) (lf 140753864851676) (lf 127004935774343))) (node (node (lf 10403029131) (lf 12685090997) (lf 1008925627771322520) (lf 1597584)) (node (lf 117110136316053) (lf 12685107373) (lf 2007269) (lf 13825761358)) (node (lf 17594266632214) (lf 15638012041) (lf 134706483716275) (lf 133054732320846)) (node (lf 1342104577679573002) (lf 123709085556881) (lf 3293443) (lf 1342104577679573002))) (node (node (lf 1171471) (lf 101717107859607) (lf 12839366271999003951132) (lf 10201096216)) (node (lf 100615582834835) (lf 1728707) (lf 127008761233574) (lf 13825851470)) (node (lf 123705863938193) (lf 1053954476615417994) (lf 16443662549) (lf 133056342933606)) (node (lf 12684992683) (lf 5973385299) (lf 3309867) (lf 12684992683)))) (node (node (node (lf 2617368583) (lf 63225878437907) (lf 5973270551) (lf 3277149)) (node (lf 7674566190327676371080) (lf 136901614280857) (lf 123710025212113) (lf 126454307012636)) (node (lf 2080612379) (lf 6912860231) (lf 130307900334251) (lf 13087752250)) (node (lf 1876141) (lf 44535523139655) (lf 1153058410180968632) (lf 1876141))) (node (node (lf 110511187435657) (lf 1482805) (lf 8120901657) (lf 3252619)) (node (lf 14161191059) (lf 103366643826858) (lf 133606435250403) (lf 15704342558)) (node (lf 3394471143134332141588) (lf 5973352521) (lf 7315726417) (lf 15435874371)) (node (lf 6715398561535624495238) (lf 5436465229) (lf 134156258083004) (lf 6715398561535624495238))) (node (node (lf 11476787339) (lf 16443220149) (lf 6241738779) (lf 1876112)) (node (lf 17044108140563) (lf 851282596235411612) (lf 57181517660230) (lf 15435874339)) (node (lf 1318945) (lf 58829174317131) (lf 134156727894194) (lf 126458870415456)) (node (lf 129204361732267) (lf 1728595) (lf 3244303) (lf 129204361732267))) (node (node (lf 96216999387275) (lf 828762948696850582) (lf 123709890863261) (lf 10201374744)) (node (lf 1253401) (lf 696397) (lf 66527500755017) (lf 15436464230)) (node (lf 319523) (lf 6241755211) (lf 16712114357) (lf 136355683172466)) (node (lf 15906349229) (lf 7852466261) (lf 3277117) (lf 15906349229))))) (node (node (node (node (lf 1335431) (lf 11745444006) (lf 16443416787) (lf 3293509)) (node (lf 113811198697611) (lf 3825655833) (lf 15101321423) (lf 136349643374616)) (node (lf 101715094462613) (lf 1679561) (lf 128108608430249) (lf 12214362166)) (node (lf 1400995) (lf 14027432139) (lf 66528238960728) (lf 1400995))) (node (node (lf 9597689991) (lf 133602945179827) (lf 5906153494) (lf 3309923)) (node (lf 1204243) (lf 1531963) (lf 9445746397716005191888) (lf 1335326)) (node (lf 2080595979) (lf 127007486189767) (lf 129758144315562) (lf 126456320278586)) (node (lf 1324087979878400006) (lf 43985767284750) (lf 17248985309) (lf 1324087979878400006))) (node (node (lf 1138699) (lf 7852204085) (lf 123709622493337) (lf 1179678)) (node (lf 14161240211) (lf 1548349) (lf 827491) (lf 12214255651)) (node (lf 8117414157133615939732) (lf 15638012103) (lf 1990771) (lf 16643981379)) (node (lf 15637749927) (lf 6510223433) (lf 2105569) (lf 15637749927))) (node (node (lf 7453250302387237781643) (lf 30239992635415) (lf 1810525) (lf 85772107743256)) (node (lf 3691192343) (lf 4026990624) (lf 128108608413863) (lf 16241680498)) (node (lf 53328528793625) (lf 7181262859) (lf 66528306159701) (lf 15436914790)) (node (lf 129205167055019) (lf 679955) (lf 3326245) (lf 129205167055019)))) (node (node (node (lf 1597579) (lf 96218677297294) (lf 14564368533) (lf 3342663)) (node (lf 927837190414786694) (lf 8120639541) (lf 53332555800609) (lf 100066027552796)) (node (lf 7969714099905612644488) (lf 1876173) (lf 1117020815994978472) (lf 12214640694)) (node (lf 1384611) (lf 14832771277) (lf 141303956283625) (lf 1384611))) (node (node (lf 13355835527) (lf 102816619585683) (lf 8120901717) (lf 3244397)) (node (lf 5570224147) (lf 32989308665898) (lf 9445746397715736690848) (lf 548894)) (node (lf 102814874558611) (lf 927851487757353094) (lf 7315742797) (lf 13825065027)) (node (lf 127005338443943) (lf 999913480378728646) (lf 16443613373) (lf 127005338443943))) (node (node (lf 2885902347) (lf 12685058227) (lf 136904298930329) (lf 12214992950)) (node (lf 99516071190675) (lf 103916399665309) (lf 1876195) (lf 1597475)) (node (lf 18144022454287) (lf 14027399305) (lf 63779392602162) (lf 15369617486)) (node (lf 1044936279962468488) (lf 123709085573321) (lf 3195139) (lf 1044936279962468488))) (node (node (lf 112710479126669) (lf 30239925518358) (lf 6241820701) (lf 11678187544)) (node (lf 2080563207) (lf 811075) (lf 1044962122311188646) (lf 12483674170)) (node (lf 6509830169) (lf 129206375243915) (lf 16712114419) (lf 16643981413)) (node (lf 8633859947400709554314) (lf 116562394103954) (lf 3326247) (lf 8633859947400709554314)))) (node (node (node (lf 1105927) (lf 32439284424723) (lf 9003002018649834406036) (lf 3244369)) (node (lf 114908697059465) (lf 101717107875993) (lf 53332488618016) (lf 123155772080156)) (node (lf 7969822190145161560200) (lf 5302198343) (lf 59380809154602) (lf 133053121708086)) (node (lf 1482921) (lf 15906480269) (lf 136905641107641) (lf 1482921))) (node (node (lf 84122371432583) (lf 6863008549520194945170) (lf 6510288921) (lf 3277173)) (node (lf 10134659219) (lf 103916399648939) (lf 106993846205060452603936802) (lf 827422)) (node (lf 102265051635850) (lf 5436416071) (lf 130307900154029) (lf 1876035)) (node (lf 100617059360903) (lf 999912930287337614) (lf 140753864851644) (lf 100617059360903))) (node (node (lf 11476770955) (lf 12416622741) (lf 1117012018828214424) (lf 13825605710)) (node (lf 954862087250813074) (lf 12685107357) (lf 1892455) (lf 15033172003)) (node (lf 17594266632206) (lf 8560262142083443769480) (lf 134706483585203) (lf 136353267253326)) (node (lf 1342130965958639626) (lf 123709085524113) (lf 3326211) (lf 1342130965958639626))) (node (node (lf 43432789794827) (lf 100617327796375) (lf 15101305045) (lf 13087473688)) (node (lf 100615582834823) (lf 1859779) (lf 1908841) (lf 15033811040)) (node (lf 123705863905425) (lf 1053955576127045770) (lf 16443662517) (lf 136354877866086)) (node (lf 11611234445) (lf 6241820755) (lf 3162419) (lf 11611234445)))) (node (node (node (lf 4764852231) (lf 92487031301390908245950482) (lf 5570617367) (lf 3342685)) (node (lf 936828446616682632) (lf 136901614182553) (lf 123710025212065) (lf 128653330300956)) (node (lf 3959660571) (lf 5302181895) (lf 130307900137643) (lf 113262180548666)) (node (lf 1876149) (lf 44535523106831) (lf 1153058410180837560) (lf 1876149))) (node (node (lf 110512261243017) (lf 3825639475) (lf 66526963769429) (lf 3187075)) (node (lf 10403111059) (lf 103366643826842) (lf 8634112179769926238370) (lf 16241279006)) (node (lf 3394471143134332141580) (lf 7047094345) (lf 893033) (lf 15436636262)) (node (lf 8486285992611741450374) (lf 53331750412361) (lf 1153055660864929980) (lf 8486285992611741450374))) (node (node (lf 13624270987) (lf 16443154581) (lf 6174687306) (lf 15436218470)) (node (lf 1677910035) (lf 499769) (lf 57181517660198) (lf 15436374118)) (node (lf 18144022470681) (lf 7181279307) (lf 134156727763122) (lf 128657893703776)) (node (lf 102815948431499) (lf 696403) (lf 3178789) (lf 102815948431499))) (node (node (lf 113809185431691) (lf 101167352037526) (lf 15101304989) (lf 15369175064)) (node (lf 48930482233367) (lf 11953940565911115726914) (lf 8121032777) (lf 15704899690)) (node (lf 352291) (lf 6241787981) (lf 16443416757) (lf 352291)) (node (lf 15906218125) (lf 5973385237) (lf 3350935) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8a3bfc4cb0a61 0x1d8c3ab87818786 0xba417784dc8f07 0x5f40c184de8f0b) (w 0x1e261a583128f0f 0x1e2e1db83430765 0xf34326478d8b82 0x1d7427c87628f1f)) (q (w 0x1e4e09481548f23 0x1e56360872d02d2 0x1e5e04283cd0765 0xafa3ccc4dd0eb9) (w 0x4a4390479b8232 0x1e7e25e84ea8f3b 0x1e8604480830c99 0x161a3d1c1690931))) (q (q (w 0x4a439347a589f2 0xa040e1827a8f4f 0x6840ee81be8f53 0x1eae140827b0386) (w 0x1eb60c3818b0a49 0xb40de82330029 0xd340d083b503ba 0xc9c27a84eb038e)) (q (w 0xbdc29147af8b82 0xa0c13d47b185e6 0x1ed60e3850e8f67 0x19823dbc1690929) (w 0xf3433047b987a2 0xf4418947bb8626 0x19843dfc3cd0f7b 0x1d0426a85c1075e)))) (q (q (q (w 0x13541a187ba8f83 0x21437f47bb8e82 0x8cc13d47c38cc2 0x1f0c1d947c581ea) (w 0x15d42e087c10f76 0x54066814a8f77 0x5c4189836d071a 0x1a7c193832d0d06)) (q (w 0x11b43b982910cc2 0x135424a87a50b16 0x169c3a086e30aca 0x1dec21a85750b52) (w 0x1eec2e3875f0b8a 0x1f060b486bc8b4f 0x169e2e3875f0b4e 0xdb41da87b90625))) (q (q (w 0x1d0426a85c100be 0x1d041c3837486db 0x1ee43e183b48f73 0x17043dd85a706da) (w 0x1e34198436d8aea 0x148c02e84bd076e 0x170400183710a4e 0x10d43d2865e8b4f)) (q (w 0x1e663c887988f73 0xf343cc87b90cc9 0xdac29183b30966 0xcb4194802f0626) (w 0x159426a85c1062a 0x542ba85c70b8a 0xca62d287ad0b4e 0xedc1da836b0f79))))) (q (q (q (q (w 0x18ba3ccc5c10106 0xbfc29886030c7a 0x18be0f3820e8a63 0xca43cc85c50cc9) (w 0x16943d685a7002a 0x1eee26a857506da 0x1ef607b81b704fd 0x1e923e1c2310579)) (q (w 0x1ee432c47c7886a 0x1e642e385650f76 0x1eb42d380150652 0x13542ba836d0b4a) (w 0x71c3d7850e8f33 0x13ac27a85250ac6 0xca41f78799097a 0x15dc2ba85c509aa))) (q (q (w 0x16941b685a70f5a 0xa0c2c487028653 0x6840ee81bd04f6 0x158c27b81c70186) (w 0xc9c3d784eb09ea 0x12f4291836b0626 0x15d42e2856509aa 0x16942d387ad0aee)) (q (w 0x5a435d45a7800a 0x3d411987aa8f33 0xa4414486810e26 0x1ddc3ae84350b16) (w 0x171c2e2856509aa 0x142d287ad0aee 0x15943d247af8b4e 0x1eee07a87aa8f73)))) (q (q (q (w 0x1f263d784350f71 0x36c05f82bf0f29 0x1f2e00282330f56 0x1f3636080f10f29) (w 0x1c0a3e7c5c5054e 0x17143e7872d03ce 0x13543e487cb0e32 0x1eb42bb85a90b8a)) (q (w 0x1e4a3e4c5a70b4a 0x1f3e0b487cb81e2 0x84433d87bb0e19 0x162415a843d0512) (w 0x159426a81290f4a 0x16223ddc1d1000a 0x2fc3d5870d0512 0x1eec3908235057e))) (q (q (w 0x1f243b187910d6a 0x171c2e2856509aa 0x16943d685770b52 0x169e3d785a7000a) (w 0x1eae35481e70d59 0x1e94232841909b9 0x1d743c886b50252 0x3d413d47ad8ec6)) (q (w 0xa4414486810e26 0x1ebe3d2858b0506 0x1eba3ddc0db04f5 0x68c14047af886a) (w 0x107c38c87c989c6 0x11943ca87cd01b6 0x1ebc3bb86c10252 0x1eb62e385c50f5a)))))) (q (q (q (q (q (w 0x1c8439387c70e59 0x15541ac82bd0f5a 0x149429384b3097a 0x17142b283290b4e) (w 0xdb42d285a90b8e 0xca62d2836d0f62 0x5a41b6c12902ad 0x169e0b486588b4b)) (q (w 0x1eb60c482350029 0x1ebe2e083d30769 0x87c2ef863f0bed 0xa2413445f7831a) (w 0x1e6e163879a8f8f 0x1f360b380e102b1 0x16da3e8c24d046d 0x180a3e9c1f503f2))) (q (q (w 0x6e427647d58c7a 0x1f662b7855e8faf 0x523edc2d7057d 0x5236cc6d90e6a) (w 0x1822366c71d0d9a 0x1f762f382ff0bb2 0x11ec23b83cf0625 0x1f7e2e384ab095e)) (q (w 0xc4c23d83cb0959 0x121c3ef844d088e 0x11dc18947df8b8e 0x6e410347e188f6) (w 0x4dc00581348fc7 0x4de1e58312826b 0x16d23f2c2110561 0x3ea3f3c4d309aa)))) (q (q (q (w 0x1b2400a47e9817e 0x76c10546c98e12 0x1fb60dc82808fd7 0x1fbe35a84350d81) (w 0x1fc638684350e31 0x1d8a3f9c1c70341 0x1c2a3fac70d0512 0x1fde38487110fbe)) (q (w 0x178c11085d30bf1 0x17e630082fe8ba7 0x1fe626984d50b6d 0x17660c685d90bcd) (w 0x91617f82450c12 0x83a2f3c5c70b85 0x314138801500b6 0x1fee0ec82c1057a))) (q (q (w 0x1fca3fec56f0b3d 0x167c2d184d50ae6 0x13542ae47f3830a 0xaf2400c4cf0fff) (w 0x81a401c2bf00c2 0x79c293480583ce 0x20262b7855c900f 0x170a405c4bd0a49)) (q (w 0x6e4106480d890e 0x20462b7859a901f 0x13ca409c2f10661 0x6e410748158372) (w 0x20661f28774902f 0x206e39382cb0d39 0x207635082cb0e55 0x207e17882f709e9))))) (q (q (q (q (w 0x52410c4f909c1 0x362411c6c50de6 0x50605c84130282 0x1b5639886d50029) (w 0x1afc412c4b50d79 0x20a625a875e904f 0x1a5a415c25101b1 0x13542ad482d823a)) (q (w 0x794105482f899e 0x6fa419c0871063 0x13542ce41bf830a 0xc44229483589a2) (w 0x8bc13d44538616 0x10d4381483781ea 0x7d40fe85269073 0xc2418683da9077))) (q (q (w 0x6540cd82a2907b 0x21060428646907f 0xafa421c4f90a89 0x82a422c24d04aa) (w 0x18fc2e5484783b2 0x63400085df1093 0x21360d184e29097 0x1dea021c3530085)) (q (w 0x172c000484f8512 0xd0c40945cb8b9a 0xb9a2e6c3b70766 0xa243434851858e) (w 0xa243764853850e 0x215e144875690ab 0x13060c584cf0981 0x216603080630a55)))) (q (q (q (w 0x14aa26cc4d904d1 0x163242dc05d00be 0x744107485d89f2 0x21860f3820a90bf) (w 0x218e2b282c70b71 0x1602432c2890e91 0x15942dc4867881a 0x21ae0fa820a90d3)) (q (w 0x16ea436c2190561 0x10442dd486f8a5a 0x184631f861090e3 0xc4a439c43d10b9) (w 0x103418948758816 0x21e6225831290ef 0x162a43dc1950549 0x13dc2d1487d887a))) (q (q (w 0x167c0e5850c90ff 0x6f427648818b36 0x4de1e781369107 0x9ec1e7c1c3037d) (w 0x52443c281110b 0x1802336c6770cda 0x180617f80011092 0x212610982171095)) (q (w 0x15720c7c18f0029 0x8c414048898966 0x12bc1c784aa9117 0x223e11882c4911b) (w 0x12aa3eec7dd0319 0x16d2448c4ad0696 0x133c25f4893881a 0x22561a2832e897f))))))) (q (q (q (q (q (q (w 0x167a44bc4110ab5 0x63244cc59b0396 0x38c0aa45d38ba6 0x227611885629137) (w 0x180244fc22504f5 0x13ca450c35b06c6 0x682451c34d0686 0x22642da825503fa)) (q (w 0xab42a848a58b3e 0x1f5430b42ad8a32 0x180230bc3c905fe 0x138a3eac3e707be) (w 0x111c18948a7834e 0x111443c48a9889a 0xd8408e846290f3 0x540ed81a09157))) (q (q (w 0xaf2456c1bb035e 0x112457c25304ba 0x9e05280a1004e 0xeca458c3290abd) (w 0x184a459c06300b6 0x41b485d70bfe 0x22d6148858c8c27 0x17940c648b789f2)) (q (w 0x22e6118855c8bcb 0x13ee27d83c70a89 0xb0245dc1690d51 0x22f612982370b5e) (w 0x6cc45fc5350341 0x156c2b18253117a 0xc241a383ef09da 0x22f625e8525065e)))) (q (q (q (w 0x143a460c5710a1d 0x157420182710b3e 0x170418988c10ab6 0x1bcc1f74271838e) (w 0x158c12988be9183 0x9c418488c10ab6 0x13ac27a81c7037a 0x12f437986fb0d8a)) (q (w 0xdc41b78063117a 0x1bec362852b0a4a 0x9c600584bd0de6 0x158c0f58579046d) (w 0x1b1425e82710ab6 0x78c03342718016 0x12c40d080970132 0x5dc088841301aa))) (q (q (w 0x157a033c4470076 0x3561518259049a 0x22f618e843d084d 0x9c437e86a901c2) (w 0x1bba460c6ed0cde 0x5dc32648c3857e 0xec06a8066918b 0x1bec362864d0b82)) (q (w 0x4740b0815480cf 0x231408780d30d1a 0x3ec078844700ce 0x160c00586a90912) (w 0x19e37a88c10dda 0x220206ac4f909b9 0x39c33748c18b82 0xc74463c4270892))))) (q (q (q (q (w 0x1bec2b888c10856 0x1c0a464c6fd0dda 0x9c437a88c900ce 0xec41dc849880cf) (w 0x1bdc0b388c980fe 0x19bc32686a9090e 0x15c4460842b0892 0x232437b48cb8df6)) (q (w 0x5a432688c9890e 0x1bdc35488cb1072 0x19c19888cb890e 0x1262033c2710de6) (w 0x10ac224866f02ce 0x233637d85711182 0x121c37b816902a9 0x46437686a901e2))) (q (q (w 0xf0c2a248cf80ce 0x234e073842691a3 0x15c4460842b118d 0x1a32463c6ed0df6) (w 0x59c35448d582da 0xe8c1bf846291af 0xf9c46cc7d51142 0x109c21480790872)) (q (w 0x1aa407888db82b6 0x1bc418e88c70e06 0x11c1f986f90d86 0x1bd403381190dda) (w 0x19e13886fd119e 0x156a138c1eb111d 0x233e25e88c78aea 0x126246ec3bf0931)))) (q (q (q (w 0x21e424448df8786 0xc3437d85711182 0x233c37983311196 0x228427e84dc91c3) (w 0x175431086270976 0x17b425d88a689fb 0x42ea86210c4e 0x4a40aa80ef01d6)) (q (w 0x1be436186f10d52 0x1bbc02385110a8e 0xea2453c6f5063a 0x3ac0a8800109fa) (w 0x4a446d831d01de 0x238438188a70d52 0x1bbc46586f5063a 0x1be436186f104e2))) (q (q (w 0x11c1f985110a8e 0x1bf4379833104c2 0x226a033c067119e 0x2304224866f11ae) (w 0x1aa408c86fb0ae2 0xc3446483da84e3 0x9c441c8169090e 0x121c1d886a90dee)) (q (w 0x235c46f427180b6 0x21e422486f70cde 0x1bec2b888c10856 0x13f6467830d0de6) (w 0xc7427e80d50e05 0x14ac25982710dea 0x1bcc198806700c2 0x231a033c8cf0dfa)))))) (q (q (q (q (q (w 0x19e03382718a36 0xec427ec07502b1 0x1aa40b388cd0772 0x1bcc18688790dee) (w 0x2304224866f01ce 0x1bec2b8855b097a 0x229e18e84268a37 0x19bc073851b0dea)) (q (w 0x1bf4198842b0892 0x15c42ad84bd1182 0xb1228dc6f30df6 0x23263d685630a3a) (w 0x121c35487cf0ded 0x1e421c88d89197 0x56c213842900ee 0xc7435480f10252))) (q (q (w 0x232437788cb0dea 0xfcc37c86c30de2 0x1b143798015014e 0x157a464c6fd0e06) (w 0x232406288cd8aea 0x1b143798067002a 0x7e40f6451b8a36 0x23262b1852b0f5a)) (q (w 0x146c37682331199 0x19c00a88c9097a 0x19e13886c50de6 0x146e35487930ddd) (w 0x11b4464c2d70d19 0x125446bc5b9119b 0x1aa407181670a36 0x102c37b866f0b82)))) (q (q (q (w 0x230421588790892 0xc3437986fb0ae2 0x236614182e69183 0x6840d8827902d2) (w 0xaf42bc82c71076 0x2274118851d0abe 0x15e635486fb0d8a 0x236e0d8829704fd)) (q (w 0x36c071866f117e 0x1aa437d86c50a36 0x15d42af822702d2 0x235a28dc6a90af2) (w 0x15d43db857988ce 0x146c37688cb0dde 0x121c35486f71072 0xf0c24b451b8b82))) (q (q (w 0x182630482fe917f 0x232e2ad84b301a9 0x15d446548d78f72 0x238637a88cb863a) (w 0x19c46087030a36 0x13b2033c2710dfa 0x233c033451b806a 0x230606a86fc80cf)) (q (w 0x1aa4078816902b1 0x2202471c6ed00ea 0xf6a472c5c9088a 0x238c119801500fe) (w 0x15c42af88e50dee 0xedc18686fb0d8a 0x19c3798331075e 0xee442186fc91c7))))) (q (q (q (q (w 0xcc41d787030a5a 0x238e47180670de6 0x2202472c3d30c99 0x17142e148e78b8a) (w 0x56a475c06711d3 0x23be07788ed80f2 0x1eb2478c0f1084d 0x12cc46048f383d6)) (q (w 0x1ee618e87b90ab6 0x1bd447588cb0e05 0x232e13886fd11c6 0x9aa471c7a50df9) (w 0x1512475c0e70516 0x47435448f58772 0x23e60b7849491ef 0x23ee460831d0de9))) (q (q (w 0xbc1d748fd8e06 0xc5426e48ff8766 0x23fc1ed8083076e 0x23a438188e109f2) (w 0x15d42ad84b3061a 0x179c03386fd1196 0x19e467827100ce 0x9c61d788ff0661)) (q (w 0x7b2198c3310761 0x1aa21edc05d11e6 0x17242e148cb81c6 0x13e418e84dc919f) (w 0x9ec01881be91c3 0x4a415a41bf84f2 0x19bc071842691e7 0x2406299831291ff)))) (q (q (q (w 0x19e37986fb00ce 0x239a481c8bb092d 0x14cc1898403080e 0x241603386f30df6) (w 0x234437a88f504e1 0x1bcc482870309f2 0x241637b86fd0a5a 0x101c20186fb11cd)) (q (w 0x12ec46048e780ce 0x18841da8627062a 0xbfc32686070106 0x1bc41dc83c7078a) (w 0x542a286f90d86 0x13e446886f506e2 0x151c36288e70e06 0xfb41f9852d0a22))) (q (q (w 0x1bec379838b0626 0x1bdc48286fd00ce 0x2416078815491cf 0xc4c43c84071101) (w 0x233c47349078b92 0xa440bb866e919f 0x1082484c58d0c9a 0x2314337490b863a)) (q (w 0x10ac21e84a9121b 0xe4413886f51216 0xf74379838b072a 0x233c38188e700ce) (w 0x171c253490f8dfa 0x1bcc1898403080a 0x19c473890f0df6 0x1c0c29684f911ea)))))))) (q (q (q (q (q (q (q (w 0x18e2467c6fd119e 0xbfc2b586070c42 0x161c2c683c5048e 0x20e427c84fb0a8a) (w 0x100c20388810e06 0x1bc4299831307e6 0x151c37986fb0df2 0x170437e80670a5a)) (q (w 0x231425848e7919e 0x19bc2a285c10772 0x1c0c27c8421087a 0xc4c4838403080a) (w 0x14b437986fb0a66 0x1bd418e806707ba 0x233c47386f7090e 0x30c13d48c58dfa))) (q (q (w 0x13b40e185a2919f 0x6cc27648e78a0a 0x1572487c505120f 0x16e2488c573044e) (w 0xc4c2018405114a 0x19c2e285330ade 0x229636286fb0de6 0xcba301c60305fd)) (q (w 0x244e27584ed006a 0x151248ac32d09e9 0x1ed427a491789ee 0x20e421047b589d6) (w 0x1ed418a806707ba 0x1bec46284bd114a 0x246e12e82be9233 0x247648c85e70ded)))) (q (q (q (w 0x14ac2dc82b7046d 0x101c20283730aba 0x65c13f83ef061a 0x72c00180050066) (w 0x244c197850f038e 0x1b1448e85c1090e 0x22943da80670de6 0x1bdc37d88c5097a)) (q (w 0x15bc2da40679232 0xa6c13f48a58b8a 0x24660b18494918b 0x1bcc1b5878f04e1) (w 0x4dc1b582708f1f 0xf0c249491d8626 0x24860e3850c923f 0x1932491c1750c99))) (q (q (w 0x10ac253892587aa 0x15cc113855e924f 0x1bdc48f86f49253 0xe3c23d842b04e2) (w 0x229444084670712 0x1bcc18985c50ade 0x19ba138c0670df6 0x4a4231492b81c6)) (q (w 0xee449184b0925b 0xc02e8330925f 0xadc48f81ed0dea 0x20ec21585270dee) (w 0x119c1c4838f08f6 0x22942db855f1102 0x1b1413885c10ade 0x1bec379831300ce))))) (q (q (q (q (w 0xcc630382fe84e3 0x1bd2458c8b10b85 0x20e43c787b98f72 0x1c0a3c7c7030dfa) (w 0xc742e3892711ae 0x1bdc48e87e10dea 0x1bcc18986fd0f1e 0xf6a3c7c2710df6)) (q (w 0x19342af87d30106 0x1e941dc85650762 0x1b1446b83150f46 0xdac35485270de6) (w 0x1bf441c87b90b82 0x12ec26e43db8e06 0xbfc30386210c4e 0xc7446b8439085e))) (q (q (w 0xf6c37b84870dea 0x151c37c86c30de2 0x1c0c27c83790a22 0xc4c138878f0dfa) (w 0x9c603386fb0de6 0x4a408e88c90ddd 0xd6408f846287b7 0x68416a883b0dde)) (q (w 0x120412788990d1a 0x22942db84670816 0x157c03386fb0d8a 0x23a42e082710ae2) (w 0x1e3e078826a8c0f 0x105a3dcc31d1181 0x1edc37b48c981a6 0x19ba3dbc6a90b8e)))) (q (q (q (w 0x105c34680d3116e 0x20e43db846708da 0x9c437e85c70dee 0x22de2e186070e06) (w 0x148c46bc06506e5 0x15d413849278a4a 0xf6c15848b7916e 0x1edc46686a90dde)) (q (w 0x171c2de86f7058e 0x1034205855f0422 0x9c403388b70856 0x11dc2da47b78b86) (w 0x1c0a498c575116f 0x23f437e49339182 0x1a3247ec55b0966 0x16d423384811232))) (q (q (w 0x121c35486f71072 0x181c3db85c111fa 0x1bf247ec06704e2 0x121c49384b311f6) (w 0x238a47dc7030de6 0x159447d86f71072 0x1c0c3db830d11fa 0x9c603382710c0e)) (q (w 0xe8a303c7e10b69 0xc743c047b7863a 0x654287888291f7 0x1eb400a81ed0466) (w 0x1ed446b8883865a 0x158c2ad830d0ae2 0x7d40f648d780ca 0x1b1446b48fd856e)))))) (q (q (q (q (q (w 0x16ea46bc6f30df6 0xc4c1c489198b8e 0x23f437986fb11ae 0x12f42b1852300ca) (w 0x1b1403382711016 0xd643c086f491af 0x220c37d87b5062a 0x1bcc37d86c50f6a)) (q (w 0x158c405857100ca 0x19c25e85230ab6 0x220e46b86f704e2 0x1bec3da83150f01) (w 0x163c48949358dea 0x156c37989350b86 0x23f42e085ba8b1f 0x1b14405856300ca))) (q (q (w 0x1bcc44183130712 0x19c25e85230df6 0xc4c1b5858f04e2 0x1bec46b86f71106) (w 0x12f429183590de6 0x9e2138c06704e2 0x181a2c7c27b0062 0x239425346078b8e)) (q (w 0xc4c20386068d8b 0x9c403386f30df6 0x130617b84c09107 0x12fa415c0bb1055) (w 0x62411d44bf8316 0x6f60c281bc8477 0x16021f7c2f507dd 0x62c261458189aa)))) (q (q (q (w 0xcce17883328987 0x8e2197c2f1065d 0x61c0f642398312 0x7c60c381f083db) (w 0xdca0f7c18703dd 0xbd41f8437385e6 0x7060c281c087e3 0x7ca11bc189046d)) (q (w 0xbcc1ba41f3830e 0x14ee269853a86eb 0x142a1bbc2f306ed 0x1344286450b89a2) (w 0x143e268850e8a1b 0x219a3e8c1890fa1 0xbc444a486789aa 0x75e0bf81d6912b))) (q (q (w 0xda22b5c4cd0ad5 0x1324280436985d6 0x15b6266856c8a03 0x87a110c1810441) (w 0x5f40d3421f8302 0x7560bf81d4834f 0xc920d4c17d0351 0x60c25c432585d2)) (q (w 0x12de0c184b68973 0x236a25dc1830975 0x6042fb48d781ee 0x22b60c388ac8bef) (w 0x2282309c2eb0c25 0xbb43ea48a185d6 0x1fee0c887fa8fab 0x22eac5d50001))))) (q (q (q (q (w 0x173c00045d78bae 0x62e880008b9f 0x6322e8c5df0319 0x178c0c645df8bc2) (w 0xbfe30282fe831b 0x182a2f0c63f0c45 0x18fc2ed45e38c7e 0x17a631f85e88bb7)) (q (w 0x173a2f8c63f0be1 0x18f431a45cf8c82 0x631e80008c0b 0x180a2efc63d0bbd) (w 0x18c431246038c7a 0x636318818c8c17 0x175217fc63105fd 0x188419845d58c42))) (q (q (w 0x17be2ff85ee8663 0x522ebc5ff0bad 0x64c00a4185830a 0x62e0c580148327) (w 0x520bdc17b0029 0x62400a4187830e 0x6460c880148313 0x522ffc6db0029)) (q (w 0x1b7c00a46218d4e 0x189637380148c47 0x52318c68b0029 0x1b8c00a46358dd6) (w 0x5632580148c7b 0x682003c0070341 0x440d0400d801a 0x68636881a08023)))) (q (q (q (w 0x12da25cc2ef0971 0xbbc25d44b785de 0x12e626384b88977 0x12ea25bc4c7096d) (w 0xbdc25f44bb898e 0x130e26784c28c7f 0x5ea0c5c2f70315 0x1ce42ff417b8d9e)) (q (w 0x68639d81a08bff 0x188a310c6b10c41 0x1d1431246238e7e 0x18c634986308c4b) (w 0x18f231ac7490c69 0x195400a463d8e82 0x13dc2cd8932802b 0x12cc21084dd0856))) (q (q (w 0x1bf413883dd0aba 0x10e421783308c83 0x12ec31384210c97 0x170c2e487031182) (w 0x14442a386f10df2 0x9c4441837907ba 0x1bcc48e86f5063a 0x220c18686fd0df6)) (q (w 0x9f613e86ec8d17 0x119421481530751 0x154c29183590d4f 0x17041ee80670c82) (w 0xc341f780c90d52 0x1bd418e82711106 0x154e37e868b090e 0x42320c0c907dd))))))) (q (q (q (q (q (q (w 0x9ec12c891903ea 0x157427a81c7037a 0x1406180c9065e 0xdcc186838907de) (w 0x1942f384871226 0x154c25e880b0a46 0x1bec379806704e2 0x1a2e1b087b68aa7)) (q (w 0x1622368c2730fa1 0x1c0c446db85be 0x4a444d46df801a 0x1b9e16582e68dc7) (w 0x221a320c6410ab9 0xa92375c0050186 0x7d40f7473b8386 0x2c06382c5057e))) (q (q (w 0x220e2ea85fa8f6f 0x1792443c8cb0849 0x47448248c18c96 0x225e20288969197) (w 0x236e2ae84070ac5 0x1aa435383dd118d 0x19ba47ec31d06c2 0x38c0d18703118a)) (q (w 0x13842c386ed01b6 0xcf419f88f1084e 0x159403b80790faa 0xf742ad868b0752) (w 0x23f418983790d4e 0x12fc36186f90df6 0xc741b086a90de6 0x179c37e84870dea)))) (q (q (q (w 0x1aa2462c5530dfe 0x17c1ba48fd82ae 0x14ea48ec3b5075e 0x22dc499c5b903fa) (w 0x3bc07585d6916f 0xc543da493582b2 0xc7c18b8600926f 0x1f842ba88b69273)) (q (w 0x170437986fb0626 0x7ba49dc5530bce 0x5d4256493d9006 0x28249fc47d07aa) (w 0x1c411494180de 0x157a4a1c00d0022 0x68c279494587ba 0x9b418a84f7128f))) (q (q (w 0x215407888f10b1a 0x47444d48558dda 0x13fc1fb87dc9293 0x161c2318465051e) (w 0x16ec2b283db0b16 0x1be437d86f30c0e 0x171c1bc86c30de2 0x1c0c1b086a908f6)) (q (w 0x179c24386f51276 0x143a27fc5530dfe 0x1ed4489889511ae 0x13fc29685130966) (w 0x1bcc215845710aa 0x1aa418688c50df6 0x121c37a870306c2 0x154c49d85e70dfe))))) (q (q (q (q (w 0x119420d815490ab 0x5742dd84ff07b6 0x171c23d88550962 0x154c37f8361124a) (w 0x179c24386f50d52 0x192c48444ff9276 0x12e4489862709ee 0x13fc29685130966)) (q (w 0x1be437988550962 0x231426b85470de2 0x1c0c23d85c706f2 0x154c37f8361124a) (w 0x24ec2f384870dea 0x154e108888889ff 0xa0c2ce8505004d 0x19bc0b288510c9a))) (q (q (w 0xe5c46284b1089e 0x171c2b785b90722 0x11ec27f88a50d52 0xa0c42840279276) (w 0x9c0ae84a30b3e 0x179c27f856f0b72 0x9e49d85c708f6 0x1f7227fc2110f65)) (q (w 0xf9423048558802 0x22561b0845e9113 0xf94462c11d08c1 0x1a3423386a91213) (w 0x1bcc37d831308f2 0x151249dc0270e02 0x2524337494b8a5a 0x5741ec81770d52)))) (q (q (q (w 0x12ac491868d11ca 0x51a472c93b094e 0x4742dc868d082a 0x10824a6c11907b6) (w 0x3bc1d088a10872 0x11940aa815701d6 0x10e418b8420929f 0xd6c23a861b0c06)) (q (w 0x2224232894f02c2 0x1b0c37886f9129a 0x1aa41f283f30916 0x1a3408e894e929b) (w 0x1aa44a6815d1246 0x1be447284870dea 0x1bec18983f30d86 0xf94381893b0de6))) (q (q (w 0x23962e380270e02 0x1bf24a6c2d70b71 0x47434649518f6a 0x252c2da49539246) (w 0x255e016818492ab 0x221a3ddc2110f75 0x111c443c66f0856 0x1bcc37d831307ca)) (q (w 0x239647280270e02 0x22824acc28b0b15 0x152a4adc31f062e 0xcc4315495d8aca) (w 0x258607588a092bf 0x1bec18a831d12a1 0x38c0af815492a3 0x16d427b894a92c7)))))) (q (q (q (q (q (w 0x12c41dc857b0b36 0x23942e484451276 0x259637986fb0626 0x15ec499c9330b69) (w 0x14d412a894292cf 0x22642cf85b50b72 0x172449d86fb0af6 0x1bec18988e5088a)) (q (w 0x254c23249698de6 0x1bfc1b086a907ca 0x9c380896512d2 0x183c19249538dea) (w 0x1724362460f8bae 0x111449d8953090e 0x1bcc37d831311ca 0x2316462868c8d8b))) (q (q (w 0xf94362846708fa 0x12c2472c0270e02 0x1b1435488e5124a 0x1bae06486ea91cb) (w 0x4744a7846f08c1 0x249612e858088df 0x11be491846f0d19 0x1b0c37c86a907ca)) (q (w 0x9c38087030dea 0xafa472c8e502ba 0x108249dc1190422 0x1bcc29984c312a2) (w 0x16ea4a7c6c5004e 0x253a492c5b5124a 0x2494013870107ca 0x1b1423d8027061a)))) (q (q (q (w 0x2396472842b0dea 0x16ea4a1c6fb1285 0x124a466c467119a 0xf94210845f073a) (w 0x12042418312873b 0x240a4a8c5bb129f 0x254434649038786 0x1bec379811d07b6)) (q (w 0x1bdc215891e92a3 0x224e2058892923f 0x254e08c811f1185 0x11924b2c8931249) (w 0x5bc1734969855a 0x20e43d186a892d7 0xc1c493496d8786 0x25c625e852292df))) (q (q (w 0x161c2c682470ad5 0x108422c878092e7 0x25de0d9827e92eb 0x25e61bf837d0745) (w 0xe8c026801b0bad 0x13dc4b9497b874e 0x12e42f084eb0c66 0x250a319c4b30dfa)) (q (w 0xe14298497d85b2 0x25fe27c85318a8a 0xe161c2837d0a25 0x13b24c0c2530b01) (w 0xafa4c1c4f5068e 0x249a4c2c55f0b62 0x261e25e89710712 0xb044c4c24f0471))))) (q (q (q (q (w 0x8ac2ae498b858a 0x4c4160498d8aee 0x264606680ca931f 0x13aa4c9c3d70c99) (w 0x1ee437e4995862a 0x10ac22688fe8f73 0xd8c47787d491ff 0x23be231846106b6)) (q (w 0x265e1b9800b07dd 0x9a3dbc0c90f6d 0x264c25849999326 0x266e0f082c09327) (w 0x10ac226892b0849 0x264e2e389929257 0x264c233847f1189 0xe6c2e388e51256))) (q (q (w 0x25b437b83e50d52 0x57423748c58e02 0x1c0435483e5118a 0x1bdc38186c30df2) (w 0x17bc0d3446f92da 0x109c314828b01ca 0xc7425d858d09c2 0x1e7c37e87b909f2)) (q (w 0x11bc2a387030a22 0x231611882788f73 0x1f54093807702b5 0x228437f85130a5e) (w 0xc7418f87b90c66 0x19bc1ef83e7083e 0xd141a8892b11fe 0x1b0c37c842b089a)))) (q (q (q (w 0x9c19a85470e06 0x25b437b86a908de 0x1a3408e88ee8c67 0x18cc258846708fe) (w 0x171c36186f91332 0x1aa42378027066a 0x362237c96d0dee 0x18ce08a8117016e)) (q (w 0xfbc087882b1309 0xc00280330266 0xc2401e83570666 0x162c43182e68f73) (w 0x4744b1890c90c7 0x11bc491868d0d52 0x18ea237c96d0dee 0x14042a248e58bb2))) (q (q (w 0x177c2f981d691df 0x14064af85008be7 0x13b427580350379 0x9fc126823a91ff) (w 0x10ac2cf490d8502 0x140c27549238506 0x114422483129257 0x102c1c7878892bf)) (q (w 0x258e12a89428f13 0x25b629a883b0b75 0x168c2be829f1285 0x19bc29884f70b36) (w 0x12641fd84370866 0x171437886f9092e 0x10ac1e187a2930b 0x13dc2c989548f47))))))))) (q (q (q (q (q (q (q (q (w 0xa542ce49938b8a 0x16ea4ccc5c50afa 0x16e24cec53505aa 0x267e2e2857d05a2) (w 0xaf416080c50471 0x268e11782809343 0xc7c1e1897b0851 0x12dc2a880b11142)) (q (w 0x18241f286c309ae 0x1be41ad83310c4e 0xa542cf49a58de2 0xb3c11182be934f) (w 0x14d416d85ba9353 0x166c25b895c9357 0x14c419884f70c4e 0x26142478975062e))) (q (q (w 0x11a4236868d1356 0x1bc437c846708d6 0xf9426b85c50a22 0x10b44d249758786) (w 0xe74230845f0866 0x1c0423783e512ea 0x239a1cec6f70a22 0x152c4a189758966)) (q (w 0x26962e285650afa 0x17142dc889912f9 0x266414c894292fb 0x14d42a284f70b46) (w 0x168a4d6c5c50a5a 0x13642a649af8532 0x5bc17385e50482 0x168c141829f0cde)))) (q (q (q (w 0x1514376833109ee 0x1be429689ad09f6 0x13662e286c30de2 0x11742f881d70565) (w 0x1dfc3c0862d06c6 0x13dc29885450632 0x1be417382830b46 0xf0c234846b0de2)) (q (w 0x16ec37782c71176 0x250c1e184d9119a 0x26ac4be85650afa 0x11ac234846d0d1a) (w 0x171437b851108ce 0xe7437e870108de 0xe762be894283af 0x75e37b81d71205))) (q (q (w 0x1366184830d0d89 0x152c0fa84b30a49 0x16ec2da8565134a 0x1bcc36287e10a66) (w 0x249a27dc5c90df6 0x26942a585350966 0xc1c281859b0aca 0x17241cd86f309f6)) (q (w 0x1c041f2846f03ae 0x19bc07386ec89f7 0x167c14e82950a63 0x14244a145f18afa) (w 0x18b629985350d8a 0x153c108826704f9 0x68c06d85650b2a 0x1f4c1ac852884fb))))) (q (q (q (q (w 0x2264233894308be 0x17c4316827d0b6a 0x13dc27083e50b92 0xa6414f853084fb) (w 0x16561ac84648a63 0x1a343778529023e 0x16ec4d5899d03ea 0x254c34645298a6a)) (q (w 0x119c23f85b108c2 0x84429889430a52 0x166c2d185650a9e 0x9f41f285c90be2) (w 0x1bf4260831d0852 0x75c38083e509f6 0xb6c4a141d788de 0x1a342dd827d85b2))) (q (q (w 0x13ee2e2846708da 0x13ec294c3e51129 0x14141e185450a5a 0x1bfc27b86f708de) (w 0x175a298c70103ae 0x1bbc4b481d307d6 0x11ac23488cd0c12 0x146436186f10df2)) (q (w 0x752316c5130a5a 0x17542fa86a90252 0x225423183eb009e 0x146419083190c5a) (w 0x14c437e84b509ba 0xd8438086c30de2 0x171437b81d70dfe 0x1aa2190c4f708de)))) (q (q (q (w 0xcec28043eb92a2 0x14b41e187810a8a 0x135c2c186f10df2 0x13ec0e184f08677) (w 0x168c19d8781062a 0xcee234846b0b8a 0xa6c278c96b0cdd 0x153415482190dda)) (q (w 0x166c2d185650506 0x146429688cd0dde 0xcec37e84b50a26 0xd8437984c30e02) (w 0x171437b81d70dfe 0x16ea154c32108de 0x14a438043218a72 0xaa615481d70dfe))) (q (q (w 0x1aa437785f10f25 0x250c258899f02ba 0xcee2e485390722 0x13ee49788f70d19) (w 0x1c041f283eb08c9 0x17240eb86ff06c2 0x11bc19d82a908de 0x1bcc37d87e10d8a)) (q (w 0x11bc28285030552 0x13ec4ca83a28677 0xf9444a846508ce 0xaa42e4833b0e02) (w 0x75c26186ff06c2 0x144a154c46f0de6 0xe8c26e833b8a7a 0xaa437e84b5063a)))))) (q (q (q (q (q (w 0x1c040eb86ff06c2 0xaa6117882283af 0x11b4346827d0b71 0x26ac34643eb88ce) (w 0x75a27dc46708da 0x140637b86a90f46 0x221a294c3e51215 0x11bc28083e5089e)) (q (w 0x269a0ebc70103ae 0x78415e45018ae6 0x239c47f45318462 0x17c60fe85b88a7b) (w 0x2352316c52d0b6d 0x3840aa46c584fa 0x1e061e189928eff 0xafa3d1c29b0b3d))) (q (q (w 0x8ac2af48878462 0xa7c27848cd8ae6 0x167414182551286 0x16e416381fd0f02) (w 0x1bdc48f8467114a 0x11bc0eb856f0b8a 0x1e0648186f689e3 0x18b246ac06d0135)) (q (w 0x18b624b85450d8a 0x22942dc81fd12c5 0x22642cf878108ce 0x75c27885c50ade) (w 0x19042ad44f188de 0xc7426e84b30c83 0x140c37e84f709b2 0x1724225856f0b36)))) (q (q (q (w 0x11bc0eb84f1004e 0x11be45d849483af 0x7b2278c11911f9 0x15ec44046c583f2) (w 0x1fc41147818612 0x18441b440838106 0x90c2b643698bf2 0xc4a308c54b0aa2)) (q (w 0xa6c29e48e78af6 0x259c189453d8b46 0x23f606082be91ef 0xc92481c2531235) (w 0x247e21284210046 0x249e18985331249 0x23a437b883908dd 0x24be078815888df))) (q (q (w 0xc4a4a8c5430b19 0xc9c411827107da 0x208e37d86f3065a 0x1f724a9c38910e9) (w 0x1ed24b1c3c5078e 0x1bec184830d1046 0x3cc0d44823897a 0x9044b3c26b04d2)) (q (w 0xcc430485d90bda 0x18b424883c505ce 0xa0c36186f10df2 0x10b4219859b09ee) (w 0x10dc337829b0dda 0x10ac2e288990b3e 0x18b611a82c48bdb 0x11841bd812706d1))))) (q (q (q (q (w 0x10cc216849708be 0x1bc437c8511092a 0x10a21b4c3e503ae 0x24d42eb8153003e) (w 0xf141b381230c12 0x10b424b845f08c2 0x1be437f84950866 0xda41f286c30de2)) (q (w 0x12121b4c6a90e02 0x202c13e836b0f02 0x1f4c2db88a50a4e 0x226414e89430a6a) (w 0x10dc2b7866f0b3e 0x1bec24a842b1072 0xda40eb86f50b82 0x157237dc6f708de))) (q (q (w 0x3c413584bf0422 0xa6c2f686ed09ae 0x15bc337859f0506 0x12542158839086e) (w 0x1aa42e086f30df6 0xda637b846f06d2 0x4641ed81291185 0x1aa40b4836888df)) (q (w 0x74c28c43698dee 0x1bb4117846e8bdb 0x55c1b687cd0dde 0x3340b8814688df) (w 0x11bc0ab866f07b6 0x247a237c0750d52 0x11ba376c5f90bc6 0x20e03a808309e2)))) (q (q (q (w 0x11be24c83c70dd9 0x1aa405581270bad 0x20c1d8835908ca 0x193401183150c12) (w 0x109421083b9078e 0x1b0c37886f90932 0x11ac23381d70dea 0xda4236868d08d2)) (q (w 0x2ae38083e50dee 0x75c37886f908dd 0x141414f85a289e3 0x13ec1ce83ea8ddb) (w 0x21bc2a2439d8b8a 0x13dc2e2836908ce 0x9f41ce84c30a7a 0x11b434686f30dda))) (q (q (w 0x9f62e286f706d2 0x171428884fb1309 0x18421cec3690dee 0x1bf41ce86ff096a) (w 0xcc4337863904fa 0x10d441c8433086e 0xf94055842b091a 0x1bc437c846b08d2)) (q (w 0x2ae38083690dee 0x94c27581c71285 0x158c2ad83271306 0x11ba13ec4bd04e2) (w 0x1be426b827d07ba 0x13ec234846b0de2 0x1bd437b83690156 0x69c271427d83ae))))))) (q (q (q (q (q (q (w 0x24140aa841f01de 0x49c232439d88b6 0x3ac1d885d706b2 0x108421283150646) (w 0x17bc2f084bb073a 0x193430485f90106 0x1be424c83b9078e 0x75c37a86c30de2)) (q (w 0x11ac055854708ce 0xda4236868d08d2 0x1aa413e86fd0dee 0x12e428c40838a22) (w 0x1f542fc804b0bc2 0x55c24c80ef078e 0x13c422c845b02aa 0x151c36186f10df2))) (q (q (w 0xda4234846b0156 0x135c35486ff0dee 0x15bc471870284fb 0x1f94377439d8aca) (w 0x15e42ae82c707b6 0x12fc1ce84670b72 0x2ac37986a904fa 0x20e04186f706d2)) (q (w 0x20e42b7889907d5 0x20c1b480ab0856 0xa3c2ec40838dee 0xe76186853a84fb) (w 0x25c21edc9510931 0xc24411806706e2 0x144425e83290c82 0xcec4b943298b8a)))) (q (q (q (w 0xcc42f086390972 0x116424c83c70bf2 0x20e419486ff09e2 0x1bd437886f909ae) (w 0x11ac055854703ae 0x1c0c37b836908d2 0x25ca194c0830b8a 0xf1c19dc3310c72)) (q (w 0x92c2c443eb8932 0x176414782e708df 0x11a423584410c12 0x1bf427c83eb09f2) (w 0x20c2e287030652 0x1bc437c846b08d2 0x151c1b486f70d86 0xf9421240838156))) (q (q (w 0xca61f284648157 0x20e37b88bb0105 0x10821b4c56512a9 0x1eb415f43eb87ca) (w 0x13c618a8428897f 0x75e0eb880d0de9 0x13ee2e387e1124d 0x20e04185c703ad)) (q (w 0x167a0ebc5c71019 0x15f42dc453d8afa 0x178629985b48af3 0x11822f7c38d00e1) (w 0x30c0c2466f823e 0xb5c347468d8062 0xffc12246c388da 0x4f609f813d0706))))) (q (q (q (q (w 0x1c6209fc1690d55 0x79c16242458522 0xffe25e852a8707 0x1752377c1d10415) (w 0xc4a379c123024e 0x1e5a37bc47d08f2 0x93c16246f986d6 0x3436446fb8582)) (q (w 0x1bf600387110022 0x1e5e20684030ab5 0xb02406c0810419 0x1304295482383ce) (w 0x21be25e87969073 0xfba45dc087076d 0x93c2dc48c38806 0x184e026861291c7))) (q (q (w 0x832493c38706e9 0xe2c1b949358062 0x1bf24a1c52b0a4a 0xf4c25646fd8e22) (w 0x255611a82be92a3 0x25a616b812f028d 0x25f60a480b90295 0x261611585730ab9)) (q (w 0xaf24c9c1af040d 0x55a4cac2c1018a 0x68c10449a5823a 0x26b64ae859a934f) (w 0x6224d8c1a30419 0x94c11b49b38182 0xed24dac5630ab6 0x6dc1024927924e)))) (q (q (q (w 0x26e60f2898a936f 0x9fa4ddc1e90415 0x61410749bd8372 0x71c0de49bf830e) (w 0x148a0dec4eb09ea 0x1c7a362c52b0d8a 0x27061088219058a 0x16724e1c35109e5)) (q (w 0x8642a749c58a1a 0x272610c8268938f 0x272e17784c71095 0x2736016802f09e9) (w 0x24624e7c0c30abd 0xc9c3f049d18a72 0x275625a854c93a7 0x1e5c4ebc56f0c81))) (q (q (w 0x14d416a85b693b3 0x1f4412684d10dbe 0x17142cf88990b36 0x156c17a80c913b2) (w 0x14aa4ecc56f0aba 0x195a1c5c5250716 0x3c421249db8786 0x277e3cb864093bb)) (q (w 0x27344f0c1bb0419 0x2734105806693c7 0x14ac16080630312 0x784440852503fa) (w 0x1f4444c824d0dbe 0xbd42ae80c90b3e 0x156c4ef859b09a2 0x19c184864080cf)))))) (q (q (q (q (q (w 0x277e1e183a480cf 0x7560ea85d50be9 0x1db400680070c49 0x3400386cc8beb) (w 0x61410349e58e4a 0x6840068007030e 0x81c02d895693cf 0x444f249578416)) (q (w 0x27a64ca895693cb 0xb024f3c01113cd 0x27ae0ec89e993d2 0x27b635886b913ce) (w 0x1ae4003800d0c41 0x16024f7c6b90022 0x16224f8c5b70822 0x7d415f49f389f2))) (q (q (w 0x260c19749f5858a 0x27e625e84ec93ef 0x157a4fdc2550579 0x70c10349fd818e) (w 0x14d44f8899c93ff 0xc5427a49f185aa 0x280e16a89a09403 0x1602502c40507dd)) (q (w 0xe5429d487190e2 0x1f4c503c5b90b6e 0x282e0fc853a9413 0x14922f8c5f10b69) (w 0x21ac1604a0d8a6a 0x9344fd4a0f83b2 0x28460e1820493f7 0x284e390846d0d21)))) (q (q (q (w 0x16da50ac3610745 0x12d43894a178ade 0x28c1c980729433 0xd6c3ea43938136) (w 0x70c1064a1b86c6 0x287e0f38942943b 0x2512510c1e70a55 0x27f44aa49458aca)) (q (w 0x288e0d6880c93fb 0x7640f2818713de 0x1f40c24a258d62 0x289410582070102) (w 0x1f43104a258d62 0x2041024a278102 0xf5c1894a29835a 0xac49a4a2b87aa))) (q (q (w 0x9e4516c9b3126b 0x1f842424a2f84fe 0xe3e208894f071e 0x16742cf83511241) (w 0x14940328522890b 0x28ce0fc82069463 0x28d6106805d03e1 0x28de0e1819513fe)) (q (w 0xe3e2db838f0b75 0x118a51cc3610749 0xb642dc4a3b86c2 0xd441a2879e947b) (w 0x27bc0d786a8947f 0x290e28284ec9483 0x29161b5853312e1 0x291e29581e90d51))))) (q (q (q (q (w 0x12f41f6862106e2 0x77428788fe87db 0x6bc1064a49832a 0xc4c1f688c69497) (w 0x1ac41968327148a 0x27da193c4bd0d72 0x12f44f781ed035e 0x29221f6c065064e)) (q (w 0x6540ee88ff068e 0x14116823307da 0x72c13f43ed897a 0x19042bb82370a1e) (w 0xcc01a8373061a 0xfb4310832b1226 0x12f4358832700ca 0x27bc0ee86a887db))) (q (q (w 0xfb415387aa918f 0xcbc00283ee87db 0xfb42b188db12de 0xc9c25e86b10a3e) (w 0x94c29a8a4087db 0x260c4cb855b0ac6 0xe2c29283270612 0xcba28fc4bd07da)) (q (w 0xe2c28f83730006 0xfb619384bd07da 0x108228fc4bd148e 0x10240898669087a) (w 0x143c2ad81cb07ba 0xcc480886f0aea 0x1ac4489832f0052 0xc9c18a84bd0d72)))) (q (q (q (w 0xa61f689710d82 0x256204fc09f0c8d 0x2f40898669087a 0x1b1411a85630d1a) (w 0x70c0d981af0d56 0x7e4358857713de 0x159425e852b12e2 0x260c28f86210c82)) (q (w 0xc241a2832b0692 0x12f436083ed0052 0x14d43e9880a8053 0x1574113890f13de) (w 0x12f42b789d90b8a 0x1572014c029064f 0x6f44f782270aee 0x71c00181e903c6))) (q (q (w 0xa43cf84bd09ea 0x18840dd81ec83c7 0x156c2ae80c90456 0x12f427a819b0aee) (w 0x71c46381e30052 0xa43cf84bd09ea 0x216c02c809e83c7 0xd5435481bb0c42)) (q (w 0x71c193850f069a 0x14ac014879f09ea 0x27ba04fc4bd03c6 0x71c11683278a6a) (w 0x1494014879f09ea 0x27e04f84bd03c6 0x27c2ae8577064d 0x13d40e381e30a4a)))))))) (q (q (q (q (q (q (q (w 0xa625e80290f3e 0x121c1e980850765 0x78e25a84e2813f 0x8b6396843d0ce5) (w 0x19ea193c34d0a1d 0x1d8a195c435087a 0xd261958687086e 0xf621f6c4430cd1)) (q (w 0x9e2204c309061a 0x10dc341451f84a6 0x10dc3b047ab8ebe 0x18fc2b1480b8d0a) (w 0x23fe02e8206918f 0x9fc13c80c10475 0x11dc29d85be921f 0x23fc10645bf861a))) (q (q (w 0x1541cb807091ff 0x25be0a3814b0b76 0x8324cbc0290d7d 0xdd43c54a41838e) (w 0x8a415f478b860e 0x10ac2d18348948b 0x18fc0d789e6948f 0x11542cd4a49899e)) (q (w 0xc2c26a831109a2 0x169e2d38646949b 0x1ca527c1e7115d 0xc3422a4a5180b2) (w 0xbdc2614a53860e 0x1a3617a868c8987 0x248202cc0590bdd 0xbcc4a945ef89a2)))) (q (q (q (w 0x254e2e28a169243 0x252236fc0110dbd 0x60c4e5415f82be 0x272e0cd89f09293) (w 0x7523c0c3110f01 0x20d424241d582fe 0x16fe2e385be890b 0x23a47bc5c511ed)) (q (w 0xdca046c08d0006 0x23e291852500ca 0x1b7a498c5c71261 0x8d44fe46df8342) (w 0x1e062e2878093e3 0x22da4dcc00b1371 0x177403d48b78b8e 0x1c944f240018002))) (q (q (w 0x27f60db890c93cb 0x1e7c25e851b065d 0x1e7e52089e68a37 0x7c250bc4b509bd) (w 0x295610388ff03f2 0x295e18784d3011d 0x6e42424a59899e 0x29763c5881294b7)) (q (w 0xeca52dca5b04fd 0x1844ab4a5f8b2a 0x13b44c1850e94c3 0x299644b864094c7) (w 0x1494291806503d9 0x224043862094cf 0x1dd427c877c94d3 0x29b600889be94d7))))) (q (q (q (q (w 0x1c00680110c69 0x27dc27a4a6f8ee2 0xc1b885cc93ef 0x29ce055876094e3) (w 0x4ca53ac3610a31 0xe5c0394a77817e 0x29ee1f2854a94f3 0x62a53ec1f90579)) (q (w 0x133c003800d0022 0x2a0611186de94ff 0x34541c0110309 0x6342fe4a858342) (w 0x17f607180aa831b 0x9ea543c1e713d1 0x2a2611888c50062 0xc40d88a8104f5))) (q (q (w 0x2a2e43885b68363 0x4ca546c43d0155 0xe742c04a8f88fe 0x14ea1ceca071516) (w 0xac13f4a918a56 0xd2c2d14a93805a 0x16c435434b869a 0xb1254ac2bd058a)) (q (w 0x2fc13d4a97817e 0x6dc549820c9533 0x2a6e0dc82789527 0x9ec13f81b31501) (w 0x2a7e0d989f6953b 0x1af2550c31d0d65 0x39c1364aa38052 0x8641354aa58516)))) (q (q (q (w 0xa5414c8a7e954f 0x2aae16882be9553 0x19b248dc91b1171 0x1c33f800d0022) (w 0x1edc2af467f8cfe 0x34003863c8f6f 0x9fa3b4c7690022 0x2652556c2970356)) (q (w 0x1c0c34aaf83b2 0x1c36a4ab18022 0x2ace3a78011001a 0x1672112c22504f1) (w 0xd843a54ab58ade 0x1a142218494956f 0x1c36c4ab98ec2 0x5255dc00d0022))) (q (q (w 0x2af60068011000e 0x2afe08f81290d11 0x1ab2560c11d0d21 0x19c2561c67301c6) (w 0x2aea562c0f101c6 0x1c3114abb8eb6 0x1d9e3b3800d0022 0x4e22fac0110be9)) (q (w 0x9b2563c00f0026 0x15942a94ac981e2 0x154e2c487c709be 0xb9a506c1e11419) (w 0x2b361438acb82ca 0x2b3e11989cf04f5 0x17924e7c9b3139d 0x271a123c4cd048e)))))) (q (q (q (q (q (w 0x13442cd49c787ca 0xd843b94ad189aa 0x2b4e1d383a5063a 0x2b5634d86931151) (w 0x2b5e14e829f1565 0xe9a56cc2310abd 0x66c43d4adb863a 0x2b760d6820c90f7)) (q (w 0xfba4b5c29112d5 0x110446e4adf8dd6 0x2b8e2a3890e95c3 0x291248ac1bb1229) (w 0x29045314a45825e 0x79454a4ae589da 0x9e401789b2952b 0x72c52088ff137a))) (q (q (w 0x1f5c0dc84f514c6 0x2ba6034814295cf 0x1512575c9830625 0x17a40d44aed86fe) (w 0x216c4dd41a98ba2 0x2bc6236849695df 0x1faa418c07d1061 0x21c10547eb80fa)) (q (w 0x27da57ac1e915e7 0x2241064af7939a 0x49609285ca95f3 0x2bee2cf83510a19) (w 0x167a57ec44b0a19 0x6bc5214aff889e 0x5a41734a43897a 0x121c1e984ae9603)))) (q (q (q (w 0x10ac23384b09607 0x12ac23c8a2a960b 0x24fc4548b07895e 0x158c46d83ee9613) (w 0x1bbe03a86ee9617 0x264a586c0750419 0x68c1034b0f946a 0x9bc03a89a69623)) (q (w 0x2c5651584ae9627 0x22a258bc0ed0b95 0x33407d43cb8796 0x19ba58cc115022e) (w 0x17a42e84b1b88da 0x2c7603a820a8bd3 0x113c2bd8a2b0961 0x103e207814a963f))) (q (q (w 0x12ac25684471455 0x2c8e0fa82dc9643 0x492592c56f0b71 0x3a458b41218242) (w 0x12bc23e8878824b 0x12f44ec447d895a 0x8de064823693b3 0x2baa58bc5750b71)) (q (w 0x27da575c4bd0aea 0x12f44fb4b2793c6 0x9e447f8a2c9653 0x16da516c1b9137a) (w 0x28ba595c25904aa 0x12d42a84a2f91fe 0x2cbe01285d4965b 0x26664cc857d15f5))))) (q (q (q (q (w 0x44a483c1cb120d 0x14cc5754afb807a 0x16341fe856a95d7 0x12d428c4b318b12) (w 0x93c12a82789667 0x1b6e27c86da966b 0x12aa59bc1ab121d 0x5dc5904b3990f2)) (q (w 0x2cee14482e69643 0x88259ec2890d1d 0xb4c37e42219106 0x7944c74883859e) (w 0x340c28280931f 0x2a040d08011000e 0x7f40fc82c0967f 0xba417684289683))) (q (q (w 0x2d1610680829687 0x2d2603a8b478346 0x2c60c080b10441 0x2782110c20b0105) (w 0xc541d849e18112 0x2d36078864e9697 0x1a3a0c6c18d0599 0x14dc29342cd81e2)) (q (w 0x2d3e14285d08a6f 0x155e2ab855900cd 0x19122acc089041d 0x71c13f4b51823a) (w 0x2d5608e815496a7 0x11525abc50509e5 0x16742058b5986a2 0x9143384b5b8b3e)))) (q (q (q (w 0x39c334424590a6 0x6ac1064b5d958a 0x6840068ab096bf 0x15f414e859e9563) (w 0x11825b1c5c116c3 0x340994b658836 0xb540064b678022 0x21a42a74b699006)) (q (w 0xa4c59f486988ce 0xb5453e4b6b852e 0x12545b2815494fb 0x2dae5b5827a96cb) (w 0x12540aa845b0849 0x20be417876c96db 0x17d249ec93d0579 0xb544cd45f58eda))) (q (q (w 0x1994144864e9337 0x2dc60c2827896df 0x2a2a5b9c007001a 0xafc36f82311682) (w 0x65416a85c10ff2 0x2dd602d81329683 0x2dde36f8ab10589 0xb125bcc03f0225)) (q (w 0x18225bdcab116ce 0x2daa238c47308e2 0x4a45b244739502 0x2df60d9890e96d7) (w 0x161e26684c90b0d 0x9f6238827d05cd 0x2dfe3608b3b0d55 0x2e0617b82f109d5))))))) (q (q (q (q (q (q (w 0x11ac24b837b08c5 0x2a240c58b0a9707 0x1b40a44b858462 0x345408aaa970f) (w 0x2dee36f8b7a9713 0x2dda5c5c0fb0221 0x4e25bbc2d105aa 0x1c125c6c003000a)) (q (w 0xb6c5c34b8f8252 0x2e46068810c970f 0xb6c2e084830641 0x1ff40e3890e8907) (w 0x2dca5c9c5c10b46 0xb640a34b738dbe 0x6245b84b9581a2 0x11cc14b8a9c96e3))) (q (q (w 0x2e661658644972f 0x2e6e29a82db12a5 0x25da5cec0d10221 0x163c0c34977852e) (w 0x1b625cfc2bd1006 0x253a5d0c131025e 0x2e8e088810d06a6 0x13b254fc4bd153d)) (q (w 0x29925d2c1cb0386 0x17042db85b90a3a 0x2a2c12985b6974f 0x3d43104a8b8b82) (w 0xa742b9859e9753 0xa2421a858c9757 0x2ebe18e84e2975b 0x2ec616982cf13dd)))) (q (q (q (w 0x1c2a59ecb3d0d45 0x34c08b485790ae 0x1c00886309767 0xb644f24bb5801a) (w 0x34c0884bb785b6 0x23725ddc4491773 0xf942a848dd8866 0x3243e84bbd8432)) (q (w 0x15725dfc55b0aba 0x2a7a5e0c55b046e 0x4b42ea48d791ae 0xaf42aa85b6953f) (w 0x146428981d10a5a 0x2f0e2e084b30986 0x280254fc12b153d 0xf843004a018346))) (q (q (w 0x2f1e23688aa978b 0x2f26093836708c9 0x2f2e39389f30e59 0x15725e6c6df1615) (w 0x2dca5e7c24f04ba 0x2ac25b9c1a10022 0x295e53f894314ae 0x9e42c780f50309)) (q (w 0x15dc503458f84f6 0x4ca5e8c5c10336 0x19a25e9c2bf1006 0x2db20b7c16902de) (w 0x2f325b6c43701c6 0x243a5e6c01114fe 0x17040d98505156a 0x2f5e14a853c97ab))))) (q (q (q (q (w 0x35a55ec65d1579 0x7e44b84bd98176 0x2cd448743ff87fe 0x202636f880892e3) (w 0x1ff43cb850908a9 0x100419d4bdb956a 0x2f7e015888a97bb 0x2df25f0c7a50d39)) (q (w 0x1c5414b7d832e 0x1212541c00d0342 0x94c11d4be38ade 0xf141e38bdc97cb) (w 0x13e424c84950f4a 0x227e07a889e97bb 0x2dc25dac69b1769 0x19ca5f3c2f306e2))) (q (q (w 0x10dc3334be9886e 0x2841a7804497d7 0x217431a40458136 0x7fc53c4bed8c46) (w 0x2ad62e28ab494f3 0x2912123c17d048d 0x17145924a45859e 0x1ff62e287fc964b)) (q (w 0x2eda5aec26116b9 0x172457f4bb785ae 0x246e111891a95ff 0x2d024e7c005139d) (w 0x11dc45b4b418336 0x1ede11a87b6916f 0x2baa23ec5c908f9 0x5c45844aeb89aa)))) (q (q (q (w 0x2e4e14c8b929613 0x21225eac29917a9 0x14445e148498302 0xcee2c3833a9787) (w 0x22da4e7c013139d 0x65c5c948b78aea 0x2f560cb8bd49727 0x2d525f1c5c517c5)) (q (w 0x11b43224bef82c6 0x2fce0fc8ab097e3 0x156a550caa10d75 0x103c2554bf585ea) (w 0xc44320440f88f2 0x6ac402431189aa 0x2fe60dc8a6297ef 0x28b25fdc4350e41))) (q (q (w 0x82a5fec1b9103e 0x65c59b4bff83ba 0x28d651a8206966f 0x300653784351575) (w 0x1cb2601c41d09b9 0x1f44dd4c0597f6 0x82c0fb80449377 0x30261e18ada980f)) (q (w 0x29760428a5d0769 0x29c2605c0db084d 0x22144d14a7180fe 0xb0416a8b88910b) (w 0x6ac50888c49347 0xb4416a805b16ce 0x8c40f287c3058a 0x268c0ef8b889423)))))) (q (q (q (q (q (w 0x2d9e05586be9347 0xb0415f822f030d 0x303614886849713 0x303e39387930d75) (w 0x304606681710219 0x2e1c0a382d90021 0x17642384c13929e 0x1b4c3978695078e)) (q (w 0x237c24c84950b0e 0x20cc173828f086a 0x79416082c705ae 0x11a42ed85f888e3) (w 0x126424a807b078e 0xa3c42a4c1591be 0x1e143c3885d0f4a 0x303a42ac58709f2))) (q (q (w 0x1aec1b68c150036 0xf1c42a873d0e4e 0x126424a8587078a 0x23964728b30981f) (w 0x2cc60238435181d 0x2152238c08308e2 0x126424a83c5078e 0x22cc3a84855886a)) (q (w 0x11b424b83b90786 0x2cc409888550d3a 0xf1c13e447188e2 0x1a7421a8499092a) (w 0x4c5c482c705ae 0x1b7439e87650c46 0x264440d427d90aa 0x12c15a82b30422)))) (q (q (q (w 0x1a0409085d702ae 0x182435d80e301de 0x36c1ee83f70bf2 0xed418a84270842) (w 0xf1c32f8751010a 0x125446f83b9078a 0x1d9439e86dd0932 0x50a40dc0a70e4e)) (q (w 0x10d440d48b382e2 0x20c13e88550c46 0x8bc162427d88e2 0x16542e6481b83ce) (w 0x2cc642a86229323 0x297440c85111161 0x197c3a880851322 0x46424c88df0772))) (q (q (w 0x2cc40638435018a 0x20c238885504fa 0x5b40b4868884fb 0x21560b4862088e3) (w 0x22c623882d7131e 0x9440ae8ae908e1 0x2d9a4c8c23b049e 0x1aca52ec43502d2)) (q (w 0x36c52e4b3182d2 0x122c2d3899104f6 0x124c1c2897e9323 0xcec2ad83c50966) (w 0x109418d83dd07f2 0x161c27c80db1816 0xcee2a38565086a 0x156c32088c31771))))) (q (q (q (w 0x9fc0d184df0966 0x5bc4c8833b078b 0x13e43c2815d08e2 0x1e942b2885d0506) (w 0x21543cc88b1086a 0x161e16b8b8887f3 0xec01e84531825 0x21741418c110222)) (q (w 0x334009848b086a 0x3d4238848b0b4e 0xfe43cc815d02de 0x11c21fcc27d0106) (w 0xcec52e44538262 0x1e9427c878501b6 0x2e8c0a5433b886a 0x8ec0cf824f04a2))) (q (w 0x2c007815d04f6 0xcec1e2847102de 0x21743d282830aca 0x5bc005815d086a) (w 0x114c3cc84f908e2 0x33b80aa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23576488605835282509545478),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80274013634694),(19,133605763907758),(20,133606435250206),(33,977373487780929670),(34,50780788066544879878111366),(44,111611974123661),(51,77380440032896890051510454),(65,174),(70,113261375783055),(71,1062978719843991756),(79,1013423729169260689),(85,7718240278),(88,282270278373146871828672757766),(106,66527366496326),(144,117570471193471488694116358),(146,117570471175457090184601610),(154,12483526811),(155,8412728724089973891266),(158,1115162498626862568999740453831559923582083098),(159,100062068129825),(160,121508115734677),(175,2080612377),(183,10201341985),(189,80273610948643),(194,873790146729820294),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(198,3689623566208507068444),(199,873791246241448070),(200,873793445264703622),(201,873797843311214726),(208,107214464712872),(211,161631833481222),(212,3763586179589405425670),(216,68915671629080378624761991),(222,8523413684433464967302),(223,8486331036855090659496),(224,1035927981128999046),(234,2435231450148756340742),(235,1843407),(241,517972787932479526),(246,837765199746654346),(247,1053937981860438154),(248,1053944578930204810),(249,1053944579064422538),(271,11289920813158069854226),(272,1392782),(274,828762948898177171),(278,1116994972370542650),(283,950361788171845811),(284,1089971177462849682),(285,1089973376486105234),(290,136351656902713),(291,222109201014823),(312,1094503916161794222),(318,69521425806442311795351584),(340,6899906540717149864070),(342,34760565358550211042435099),(358,819740896169000983),(383,14794739153262386675778),(392,16309330146),(400,1153042464644759725),(402,12027736546106405347334),(403,136355079921832),(404,7718125594),(405,123155503849561),(407,113263121064070),(408,14942313105852063088706),(409,126457663250566),(413,69519986834306521663021089),(420,136354475475033),(421,1153058407831904440),(436,1153042458738491472),(438,32437740757006),(441,113263389532298),(442,128656552321162),(443,128656686538890),(449,1058448728716075162),(450,58830449516621),(453,129207784546474),(455,77379960345474685518495932),(457,51989713904173907562283144),(462,77380403130396592420847788),(485,68917073730263064254103705),(487,1035929630799093894),(493,544988887131815968),(501,7718240326),(502,684613670324084766),(503,14228807826),(504,16242073746),(508,614087780911355069657749856353),(511,1094503917571096749),(516,117112015798416),(519,633893310382781762451931373708),(567,544992733610573877),(568,10469777441),(569,68915671624570731414888598),(574,616563056637872157411526312093),(577,122609305231517),(578,9445854496202360815783),(603,194620672491619),(604,194621209362531),(605,194621209395299),(607,73449401725068866288173190),(608,16242229475),(609,16242262243),(620,15101239470),(632,13355335702),(637,614091408168631960482851913922),(638,78617229123606),(639,100615380738099),(640,9445854495651665469621),(645,136355080093864),(646,128108541313192),(647,136355079848104),(653,8966176093294126809288),(655,1103483076057931942),(660,63228831531087),(664,8966176069101918019757),(667,1058458625931321514),(669,130307833036972),(670,1153058408301527221),(681,73446708122085549928800294),(683,77380440028388890766655667),(684,932341341542989959),(693,1675403390463148084),(694,1675405039931916340),(700,1153058408569995445),(704,1117027414004367540),(707,58639802157838136153030790),(711,7158165463548002771082),(714,13623771162),(722,53330273624078),(723,15033565217),(735,9003065073992419737772),(741,14351864145614343323654),(742,8486502186836680622214),(743,14499438098204019736582),(744,213311967100962),(745,34458075469069042502090770),(746,14942159955973048975366),(747,15089733908562725388294),(748,224856839192610),(749,3186959),(751,218259769425954),(752,1153055660797821133),(753,3187015),(754,222108060123170),(755,1843422),(756,162184676409378),(758,481939041164943371),(759,128108541313191),(760,140753864720557),(761,3911160132179350274058),(762,1089970077414260850),(763,4206308038458818846738),(764,14315123807345938333762),(766,63227824431129),(767,80273610948709),(768,2028448957264014187361744988487686),(769,14647165200672710262850),(770,3252597),(771,9003074082841747325122),(772,15052993570294320398402),(773,3285347),(775,2068998919981883390543564107759622),(776,13724918086023686815826),(777,262466865186225991416331493382),(779,247617025176164644919093821506),(784,80273610948638),(785,1035908187906162790),(786,1089951383434608754),(790,1094477525197996179),(791,1058448728514674830),(792,702641815480746012),(793,534854176828936409132123234440),(794,1116972981198831736),(798,1053922586415644778),(799,15705358563),(800,134156727894228),(805,14942407690241203339330),(822,684627416971264024),(823,50583038287901),(831,810742502202212376),(837,58830784954447),(838,116009685147786),(851,369338605120307231),(865,6973711533054597242934),(866,8670987639222433071242),(868,819735405792378934),(870,837749804301860922),(872,837771247530205330),(874,927821796849270862),(876,1008886590141939808),(877,66528238952509),(879,1026919683100868776),(881,32437740757017),(883,32439351377949),(885,1035943925054292115),(886,9445854489054595588249),(887,11744403471),(889,14942159955973921529862),(891,8412728729037172129949),(892,8670969627573977735313),(893,102816485294234),(894,819754099772031030),(925,1116994424494416024),(947,1035926881885814886),(948,1053941280395296874),(959,247715573772009497),(960,136904634466517),(961,9150593980134219923526),(963,6980165667),(964,1026942225639678146),(965,8634076139426289926282),(966,1157538917245329550),(967,30790016974879),(968,1117019166458323040),(969,32437740757014),(970,1116994970223124502),(971,133605831155925),(972,126450683093025),(973,102816283074587),(974,1008908577555079195),(975,8597209658031483486350),(976,13892706439),(977,9445854496201421283481),(978,66528238952536),(979,1035930175721955355),(980,100617260703894),(981,1053965468308422745),(982,8965991420966902775942),(983,9482639877615610110094),(984,15839617219),(985,100617260548153),(986,9150625517433353994438),(987,9003105611335123452051),(988,22199143316502619494665345939691455377325937598609),(989,101167351095319),(990,828762948495417479),(991,8412670175645416308881),(992,128649974784033),(993,1094478076094898346),(994,1094475876802961555),(995,66524144877606),(996,6752310054181652938822),(997,32439284269087),(998,436879402505281550),(999,53330273820703),(1000,837771247731761298),(1001,140753864335531),(1002,30226207992195121533763590),(1003,1044962122311065775),(1004,136905506832562),(1005,102816283861146),(1006,30226244885683271100694562),(1007,8412728721340187803801),(1008,1026944424931295426),(1009,127005875364010),(1010,98410317701146),(1011,17181745372),(1012,100065961238662),(1013,96218878451851),(1014,1040432131183337622),(1015,136354474958878),(1016,1117015865104736310),(1017,77380440028378443594170535),(1018,1117015865104793657),(1019,8301854576272678174774),(1020,17181745340),(1021,480377561656164984347566645382),(1022,136905506881720),(1023,133606032556210),(1024,16309330098),(1025,103366643826827),(1026,129205167055014),(1027,1062978718233223343),(1028,75264598415575460902961320),(1029,1089994265327452249),(1030,96218408689799),(1031,127005875363982),(1032,1153058410113859800),(1033,126457260597382),(1034,1044962120432017583),(1035,1040432130981970062),(1036,133056342835283),(1037,8670811988390866796691),(1038,1089973374874959933),(1039,15503745190),(1040,66527366266918),(1041,1058449279075868826),(1042,1053905541636317214),(1043,1089999759597133854),(1044,8634085096041432768608),(1045,116560246309013),(1046,1008892084880662555),(1047,15369650290),(1048,102816082436235),(1049,113812004266123),(1050,140754200338616),(1051,842274297670213779),(1052,1090000317876617386),(1053,129206173802669),(1054,123159598211216),(1055,136351858475181),(1056,113811198697502),(1057,66527702081616),(1058,102816753819802),(1059,102816082665614),(1060,30225580726326077035724806),(1061,30225580694789332557447174),(1062,91816133935174),(1063,1117021357562339383),(1064,12684034080),(1065,136349642858551),(1066,657601420891791393),(1067,1117005969499996217),(1068,129207784136843),(1069,129207784038539),(1070,66527366414392),(1071,96218408665131),(1072,129205167054990),(1073,9445723824183671455776),(1074,136352528539703),(1075,1117027414004408500),(1076,9445579705697396473906),(1077,103915594293390),(1078,517946946456313882),(1079,1094503917571219669),(1080,77380403143911792570761396),(1081,66527366152217),(1082,8412710712439907877058),(1083,9039931536143424225474),(1084,9187505493132019597506),(1085,136351858401432),(1086,66528238567449),(1087,1153058408301527145),(1088,77380440032889742756085960),(1089,6973711533059362496566),(1090,569508942105651977746461646982),(1091,1094478076094898330),(1092,7718273050),(1093,1094477526070509718),(1094,9445746397715736666272),(1095,1094477526070542490),(1096,9445746397716005068960),(1097,140753327825109),(1098,58830046773327),(1099,133605831188693),(1100,1153058410180837545),(1101,17594266632217),(1102,1094498968359362743),(1103,828762948898070675),(1104,247613398214211335395356065798),(1105,127007620407462),(1106,136905507045596),(1107,56630755057686),(1108,8412728726838417309849),(1109,481935742965375005),(1110,571997214079711165617330774162),(1111,134702725243050),(1113,56825306493165181198278796),(1114,66527433523225),(1115,1094503367412719820),(1116,1099011914909311159),(1117,8191286724913870004363),(1118,544992185062465558),(1119,53332488609824),(1120,36573695793019427152625698),(1121,14564352146),(1122,1094477526137757862),(1123,1094503367748239538),(1124,73752592536779443454320793),(1125,30238717501469),(1126,1121529911972421813),(1127,950360688727310483),(1128,59380608016463),(1129,48383209693209),(1130,6383294111765278867592),(1131,73450914551748141755211929),(1132,12415631392),(1133,133605831123122),(1134,53331616145440),(1135,53332220174368),(1136,66527366496335),(1137,1153055659790868659),(1138,36574212369420678899073058),(1139,9187582055974079889602),(1140,2040030),(1141,66524144877593),(1142,355801414737510407),(1143,13282196224406635282504),(1144,48383209693215),(1145,32438948806687),(1146,14026637416),(1147,75264266374178837206991042),(1148,53332488683545),(1149,56631359037514),(1150,846779544618852499),(1151,11745411211),(1152,8744815162209313816770),(1153,134702725243034),(1154,30238717501466),(1155,1040455771153162409),(1156,63228092866589),(1157,56630755082319),(1158,8929061901822569136274),(1159,8929061902373466046630),(1160,1121529913046130869),(1161,8560329705973794537666),(1162,1040455772629491847),(1163,15637250128),(1164,129757473374396),(1165,8966135536155247419546),(1166,8634076139976448901318),(1167,12027736551604634632264),(1168,1026942225639629000),(1169,1153058410179797049),(1170,9445849991503624765652),(1171,70730351734181270345859210),(1172,1121529911972389045),(1173,1121523315976511686),(1174,50582501416991),(1175,30238717501454),(1176,133606502310101),(1177,1153055660730712268),(1178,11745288327),(1179,9150625517433353994311),(1180,2028448958170856148560897942634506),(1181,103366642786331),(1182,8633923006042299809964),(1183,9445746397714998075537),(1184,7674768860558251925646),(1185,1058470171071824010),(1186,133602609111123),(1187,127558852591655),(1188,445884951620042758),(1189,15905652816),(1190,1153055659790917789),(1191,1026942224498704541),(1192,77379554490089513927573649),(1193,136905507045564),(1194,1094478076094660755),(1195,873794546387083410),(1196,544999332492271641),(1197,30226244899195719585644562),(1198,134697892724818),(1199,9187505488733100589209),(1200,2028448958170819259558757763571718),(1201,30226724537062932370325538),(1202,9445849991503624765657),(1203,1324114369298489394),(1204,8117409653533988520083),(1205,66526963531801),(1206,1153050711988715693),(1207,633891797970943984175127101584),(1208,8929075414271926919334),(1209,13724922589073961058388),(1210,9445854489054595588195),(1211,1040432130579177622),(1212,51132592922694),(1213,1012659133566734209357168435218),(1214,8117414157133615882380),(1215,2454434036463710244688289382072386),(1216,1117027414004367539),(1217,127008761258150),(1218,1121529913046163637),(1219,73450951463264434129584322),(1220,1089975025887764626),(1221,8929066404872709161106),(1222,133605830910133),(1223,846779546028187787),(1225,127005338452137),(1226,103366643761299),(1227,129208119345182),(1228,77380439969814056185274536),(1229,129205167038618),(1230,1153050711988592813),(1231,136903963140277),(1232,8929070911221921120426),(1233,8412557571358463312011),(1234,17594266656782),(1235,96218677100583),(1236,842273747780214938),(1237,1153050711988478109),(1238,77380439978838843061977170),(1239,9445854489604351516841),(1240,11745214503),(1241,873796744135131270),(1242,8966135548799832473746),(1243,824254950485901447),(1244,8929066404873044705419),(1245,129204361502859),(1246,1040432681274695830),(1247,7158124910807975280774),(1248,62265952296756033513513011),(1249,1040450824424702118),(1250,77380440032889740876775592),(1251,63779392413751),(1252,517946396499173414),(1253,9445849991503557386413),(1254,127008760782983),(1255,1099011909875818634),(1256,1013430876196274349),(1257,69823878811473872481214658),(1258,522480785875066930),(1259,136905506963668),(1260,1121529913650503862),(1261,113259362132049),(1262,48384014999583),(1263,53331616153614),(1264,127007485976711),(1265,127008761045127),(1266,837768498281513018),(1267,1026919682832433320),(1268,873801694353678506),(1269,873801694353678509),(1270,6936818043812901617694),(1271,98967590600734),(1272,1099011912359174291),(1273,66528238952504),(1274,102816283992218),(1275,1040455772562309254),(1276,1094503917638443174),(1277,102816753819818),(1278,73146875099735434166681735),(1279,101716571013289),(1280,127008760193063),(1281,8929066404873380405418),(1282,14832787602),(1283,1153055660730450092),(1284,1153055660730450091),(1285,130307833036971),(1286,129207784399021),(1287,842269349196808334),(1288,73450656099160081296490635),(1289,1008908581582118970),(1290,58829241442374),(1291,517972787999858726),(1292,8486321992267675230262),(1293,30226208005707572233650182),(1294,101716571005070),(1295,8670987641421523443850),(1296,1058470170803527855),(1297,96218610016391),(1298,6899893027717365506078),(1299,788210208870621214),(1300,788223404620783751),(1301,8412728724089973784721),(1302,1040438178900009135),(1303,873799495061987494),(1304,129758144512139),(1305,130303873360038),(1306,1053944579131539622),(1307,1053944579802652841),(1308,58829241442318),(1309,58830046748698),(1310,1153055659790868637),(1311,1094503917571219657),(1312,128104850071694),(1313,9187573052624927580329),(1314,102816485187731),(1315,9445777924010491969625),(1316,8634098642579275219111),(1317,127005338443918),(1318,1153058409174270104),(1319,1103511113872875695),(1320,918845935957803149),(1321,123159866613912),(1322,1067481767030939814),(1323,8670897555134318182538),(1324,15772459214),(1325,77380440032864450968412310),(1327,8191291231258517585946),(1328,873794545380376715),(1329,1117019716348870822),(1330,134156727894237),(1331,8707921672960638042284),(1332,932341339932188702),(1333,1117025763930816617),(1334,4624869764775942602002249773301894),(1335,1116991675178483832),(1336,8671005664617467879563),(1337,1089994261569142806),(1338,58830449401898),(1339,85772310077578),(1340,130302598029450),(1341,7785570402),(1342,130304678707373),(1343,124806650757288),(1344,8412557571359201657000),(1345,1026919682631073959),(1346,8412526040113757872262),(1347,1058452577677959343),(1348,1094477526137757831),(1349,9150675061427100156083),(1350,66528171204630),(1351,1013431422596300938),(1352,8744774616617856630954),(1353,101167352111239),(1354,842270998598623371),(1355,842270998262898835),(1356,828762948696760467),(1357,1040432681274720431),(1358,69823878640316744065187990),(1359,14942159969718018203654),(1360,126457662201886),(1361,133606165790750),(1362,66524144779289),(1363,517946396499173398),(1364,1121521114201645228),(1365,102816485359770),(1366,824254950418882710),(1367,846779546028318867),(1368,1026919682631098536),(1369,927840490828922958),(1370,136905507012792),(1371,1008919573410086987),(1372,73148276912643758413807648),(1373,1008905284121591904),(1374,98967590600848),(1375,10469466139),(1376,837755296490446875),(1377,102264782405655),(1378,100065758928919),(1379,13087752347),(1380,30790016876575),(1381,32989107183641),(1382,32989040074777),(1383,1099011912090706067),(1384,140754200338648),(1385,1053968762011246606),(1386,8302012226449093894172),(1387,9187406391946964574286),(1388,1099011913835569335),(1389,56630218186766),(1390,96218609991815),(1391,1035944476689227950),(1392,544988886527975456),(1393,6863017558368784269427),(1394,9150625516330419536014),(1395,9150625516331694743727),(1396,56825417187140972093513867),(1397,74055672636498179599646886),(1398,59380607983693),(1399,129207784300683),(1400,53331682918429),(1401,113811198918795),(1402,129206509232267),(1403,1040455772562309263),(1404,113811198886023),(1405,65289410679054060817121425),(1406,9187528013879472496808),(1407,1121530462734844057),(1408,53330340937759),(1409,9445746394416597434513),(1410,9445746390015396257881),(1411,5192861427203010442511651326632081),(1412,633894217187867473561049571473),(1413,133605830836370),(1414,11745411087),(1415,70730683680983610035609766),(1416,11745443879),(1417,6457126067974921437199),(1418,5192861427203010442521549213008017),(1419,1153055110035316924),(1420,534845714274322056791045767302),(1421,53331817357341),(1422,11745443855),(1423,42540346791768153522437489108756668561),(1424,633894217187867487857183760529),(1425,851282596235403420),(1426,136905506914492),(1427,1040455772562383014),(1428,8966176092742692946054),(1429,140753327562933),(1430,517972787932577842),(1431,122406358970898688860373002),(1432,113256207859745),(1433,517972787932512298),(1434,103916131229862),(1435,8929061902373466005673),(1436,5192913421591465500694505596666016),(1437,66524480462880),(1438,1116992773615460380),(1439,68915671624575129729958038),(1440,9150589466093460758682),(1441,548886),(1442,1360014),(1443,1163303),(1444,319503),(1445,936862535503691847),(1446,100065222058007),(1447,1747451634826797090),(1448,85771570896923),(1449,1049439880529387670),(1450,17594266656790),(1451,1121523314097201318),(1452,1049461873043996824),(1453,77380440032886443751178392),(1454,10200997911),(1455,100617059377294),(1456,1153058408301502617),(1457,1121518917258748057),(1458,436899743537553434),(1459,133046812786710),(1460,8412557569709867073675),(1461,436899745349500959),(1462,53328461684761),(1463,136351656837177),(1464,7158165463545855164550),(1465,8412544060560386654376),(1466,85772310036623),(1467,1026924631440031898),(1468,65289410679062857111486612),(1469,8412557569709464420508),(1470,8929264565456276480169),(1471,1116992767172804638),(1472,15571148995),(1473,53331481591834),(1474,8965959894120512241802),(1475,8117346603139205382289),(1476,58639839069354975732777094),(1477,534845714274322054591687049350),(1478,12483518599),(1479,837769589873172507),(1480,55617266144289887205113992),(1481,9187482970183999873193),(1482,8117382631936224346265),(1483,69823878640316193571020950),(1484,85771571142715),(1485,1121529913650028701),(1486,65288783476248604570755222),(1487,58639839069355527435075730),(1488,8264983604474263158880),(1490,127008761127081),(1491,9003105611887295299755),(1492,6752197464743073595422),(1493,9445854495651665453209),(1494,66527433596983),(1495,56631426146342),(1496,851283145185796126),(1497,65289853400915678606860424),(1498,810742502202245148),(1499,103915124400186),(1501,75263491412736369298186390),(1502,63228495749175),(1503,9003105606937009922230),(1504,9003105606937009897652),(1505,8375826215547683299402),(1506,19109680885889549608608827686720192518),(1507,481938491744444445),(1508,58829375266827),(1509,9150620990736599302200),(1510,1094500065857601704),(1511,133605830926517),(1512,1094503367278297269),(1513,846779546229506194),(1514,9187519002829309534377),(1515,1153058408301519029),(1516,954862089062776981),(1517,633900564712521267910756606104),(1518,299615947693400735936191938592),(1519,8965959893569615552647),(1520,8486204901976502370332),(1521,1121529913314574503),(1522,1103514962096447634),(1523,71032029768737871476441222),(1524,837753100084912186),(1525,702645111263797276),(1526,74961886975982336117243960),(1527,53328394559510),(1528,85771571437661),(1529,1067478468093370536),(1530,134156727894211),(1531,1058448729051619497),(1532,9150625516330956480680),(1533,1008908579233275962),(1534,127005942538415),(1535,129204361732238),(1536,9150593965844059193433),(1537,468430992672759831),(1538,1117015865373171770),(1539,433331305990408097205903802502),(1540,56631359037454),(1542,1089954680828477497),(1544,55616380669045303061651592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577759,get4 s2577759 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577759 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e08880430219 0xf16238812f10a9 0x10d43cc87b310b9 0xcec42a80c5017e) (w 0x27219dc27d07f2 0xcec38143f9807a 0x8140d589a288a7 0xcec3b8866500fa)) (q (w 0x29ba102c45303ca 0x2144238b5f1556 0x11b445f87570cca 0x1e142c386a28f0b) (w 0x81431a822f0e92 0x1f72102c4530676 0xac41e383f5047e 0x2c6c17384951706))) (q (q (w 0xb2c236811f15e2 0x177c11e8a6e847f 0x2d7c10585dd03b6 0x1dbc374839b00f6) (w 0x8f6332807d008e 0x11a446e896111f5 0x6c11e8757117e 0x1ba4360879506da)) (q (w 0x81439684530ede 0x1df211ec33b0eee 0xf741f280cb0466 0x3342e6835908ca) (w 0xdb406d868700ea 0x1b043ca8b6d0252 0x8fc351823d0c6a 0x1d1c3b782050e5a)))) (q (q (q (w 0x10a2065c33b0dd2 0x10b422c88a10036 0xc7456d88fb117e 0x1d5c1e188df11ba) (w 0x29c3b786e90196 0xcec3bb823d0c6a 0xf1c21984988197 0x18402d820a840b)) (q (w 0x1d244ab8452847b 0xcec06580610016 0x1a8c2368b6488a7 0x18d408c812f0d82) (w 0x1776065833b08a6 0xad41f282c9043d 0x13402584650566 0xcc430485fb0bae))) (q (q (w 0x2d941b680ef08d2 0x2e0c10286c10f2a 0x4643b787470dd2 0x18d4130872d014e) (w 0xcec2ee80cb08a6 0x87e0b486c08197 0x1542065c33b0196 0x221219dc1810306)) (q (w 0xf945964453845e 0x14ac17981888bbb 0x177e40d81e7058a 0x238a064c0c9119d) (w 0x31c2b145fb84a6 0x28ec3594785818a 0x4c41e247b38d7a 0x5a435c43c588e2))))) (q (q (q (q (w 0xfa61f48bc49037 0x19e2442c1b715f1 0x20ac08748b182ca 0x23761838026919f) (w 0x181e18385330c0d 0x4da471c509135d 0xd5a09bc3d30cba 0xbcc1d740418082)) (q (w 0x4c00a465d85e2 0x241c5be4961801e 0x26460f38082920f 0x158252ec1a31391) (w 0x25822b0c4050822 0x4c4da49618012 0x36256dc2f705ea 0x2bc6087811504ae))) (q (q (w 0x1af25b2c1610c89 0x11825bec6b3112a 0x2cc43a54ba38252 0x2ee60b4875e9663) (w 0x1af25e2c1650cf5 0x5943334bb99772 0x1b4606086d09817 0x302a440cad11101)) (q (w 0xec0524c0b82c2 0xf5c0bb84ae981f 0x1a5c0b086b49827 0x1bbc159447188e2) (w 0x30561e186b28ddf 0x1a2260bc24505cd 0x5ae605866902d6 0x217260cc1610d59)))) (q (q (q (w 0x19e43a8870b0516 0x76436f4c1b8eae 0x263c25f4c1d8456 0xb0460e82be897f) (w 0x20360dd880c983b 0x221c030812f030d 0x5a43564c1f8f86 0x4bc0c54c218e42)) (q (w 0xf161e28ba09847 0xaf25abc1af16ad 0x12fc3d6812f030e 0x4c461144bf931e) (w 0x308e0e184f28263 0x1b12612c1e5030d 0xb1c4f44c278966 0xa242a94c2985ce))) (q (q (w 0x30ae0e88a748aa7 0x1c3210fc21f0ec5 0x2f1435a413f827e 0xd8435e4bc582de) (w 0x202653f8808985b 0x1f0a617c9e90105 0x14c2618c88700c2 0x2d94323453185aa)) (q (w 0x2a044fd827a96cb 0x27fc13f4b3f967e 0x26da59fcb3f0356 0x46423249b78056) (w 0x2fd617b8bf49867 0x30d65628b5d0d55 0x10a2058c0790161 0xccc0204c37863a)))))) (q (q (q (q (q (w 0x30e64d286908083 0x2b0261dc02d0381 0x20a61ec1550f26 0x17145b04c3f8412) (w 0xa0c516808296c3 0x147c2cf4a2d85ce 0x774261451f852a 0x3106406820713ee)) (q (w 0xed2621c033065d 0x11ac24b4c4580fe 0x15f45034c478776 0xc00580f89893) (w 0xfdc05986009897 0x40c05481548167 0x5a435f40a981ba 0x124e21a849281bb))) (q (q (w 0x9b42f280b5165d 0x162c1218425084e 0x304c33140b584d6 0x1db42e387e1089a) (w 0x2cbe06e87610e8a 0x2c82530c00b14c1 0x2cbc06e87610b8e 0x2b2206ec7450eda)) (q (w 0x3743314b2f8346 0x31360e882b281bb 0x37434281650d7d 0x313e14985f481bb) (w 0x16ec2de85c51301 0x12c24c0c533057e 0x1df2628c1771152 0x10ac405843516c6)))) (q (q (q (w 0x238c3f0480b8ec2 0x622471c5c10936 0x2a5a629c559010e 0x249c1db4a97845e) (w 0x315614c827a924f 0x9ea62bc1b909e9 0x28042144c598526 0x1d45a24a0184de)) (q (w 0x167c12a85b898b7 0x2cac2cf4c5d8afa 0x7ec0524c5f8afa 0x318e25a877a98c3) (w 0x29b21c4c38906e5 0x2472536c00d000e 0x2ac248ec65d13a6 0x12aa4e9c29f053a))) (q (q (w 0x20a632c47f02ea 0x119c51d4c678c5e 0x31ae1f8841698d3 0x20a636cb811225) (w 0xf942144c6f946e 0x1c84373869698e3 0x148c1c3808e98e7 0x2f5e2e28bd698eb)) (q (w 0x16d258fc5c7163d 0xf942a58c778aca 0x6ac5174c798eaa 0x2e943a84c7b8532) (w 0x1d5463c84c3096a 0x170429d8753116e 0x2e960ca8487061a 0xda62e083690b11))))) (q (q (q (q (w 0xfac1f285850a95 0x146c25983150eaa 0x13e43a8891309e6 0x70c5d2873106d2) (w 0x12741dc82830396 0xda624387570612 0x25e0e780971689 0x19e42c2cbb30d29)) (q (w 0x16125d2c16502c2 0x2a940aa8679023a 0x1bd40d5870b01e2 0x16160e28ba50346) (w 0x1aca5d9c1af0105 0x128425280970b0a 0xda424387570812 0x16160d58082812f))) (q (q (w 0x28bc03a892f0e15 0x7345d286f5041a 0x12941b48097038e 0x121c35987310942) (w 0x244c1a184ea812f 0xda651586568687 0x2ef428e87e30e15 0x12cc25e875518f2)) (q (w 0xb1c296838e894b 0x81c0e882b30a2a 0x1c7c3a787311146 0xa2456449138ea6) (w 0x2e960d181b90e16 0x12cc3ab84a51226 0x20c359871f0252 0x14b44988368894b)))) (q (q (q (w 0xda6243874f0e62 0x14540e88ba5040d 0x1acc3a984c306d2 0x121c37a84b30eae) (w 0xb444c98b7a86d3 0x15942dc899d05ae 0x79c3aa83e50a96 0x129437a8369097a)) (q (w 0x121c3a785c10966 0x278c3264369893a 0x1ed404b832f1456 0xda41a1834d0a1e) (w 0x25e243874f0e62 0x14b43aa84b518f1 0x17043a98545116e 0x1d4427c849d0772))) (q (q (w 0x28ac1ea8757012e 0xda6243874f0e62 0xee41b4894b18e9 0x1d5c04b875109f2) (w 0xda62438657090e 0x24c2252c4870cad 0x129451585450a5a 0x1d4427c83690982)) (q (w 0x1d3c39883b9012e 0x22d204bc4870eae 0x31dc3d24369887a 0x14b42e084b10856) (w 0x1ea252c4f90a8a 0x1bcc0ab8463009a 0x68c2ed88210646 0xa3c51785d10bca))))))) (q (q (q (q (q (q (w 0x1cc414182e510ae 0x1d5c369872f0e9a 0x584173407b8dea 0x11fc2db8695058e) (w 0x170403d85890aca 0x121c3ab84f90d66 0x5dc25284670a5a 0x13e42a283690cf2)) (q (w 0x2b2203dc4870eae 0x68c0dc870b10ae 0x176e07a8b96894b 0x2d42c482431181) (w 0x1c2c42b80f104d6 0xd9c1b486790bb6 0x145428c853f0a5e 0x7640f381870ea6))) (q (q (w 0x1d3439881d103ca 0x1d5c3a786d30e5e 0x1acc25289f70966 0x2d624386f5101a) (w 0x4a415982e306d9 0x81c0e880b50e3e 0x1bd4252820d00ea 0x2d63a884870d66)) (q (w 0x12c203dc48700f6 0x29401e810b0dee 0x16b4320410b80da 0x12f4243898708ee) (w 0x1ee40af86788487 0x126c23f87e10d2a 0x121c359874f0e62 0x1ee04b807a86d3)))) (q (q (q (w 0x7340cb81cb0c65 0x57c1b486790a16 0x127c24d80970d66 0x121c23f869508ee) (w 0x1a5408e88890eaa 0x119c24386b308fe 0xd7c30b436989ae 0x1d4c23083df08c6)) (q (w 0x47444487550486 0x11fc3f08695066a 0x1cc424583690ea2 0x1acc3a7872f0e9a) (w 0xda6233807b090e 0xdec30b83350fc1 0x4a4230846307be 0x122c23383690e3e))) (q (q (w 0x1d3c397874d0e62 0xda603d84870d66 0x9fc0d188210169 0xa0c385842701b6) (w 0x1d5c359858d11e2 0xcf419f8337090e 0x1c2c10888ea816b 0x12c42068ad90abe)) (q (w 0x24b434a871f02ea 0xf7435985c102be 0xcfe24383e50eaa 0x306c14589471591) (w 0x1d5c33c843d0e16 0x103416b8886881b 0x1c7c0ba84b106a2 0x24b434a83150232))))) (q (q (q (q (w 0x17040af842708c6 0x19e40718757087a 0xcfc18984870d66 0xdec1bf8c510cf2) (w 0x1d5405a861706f2 0x170424583e507be 0x1d3c397874d0e62 0x109205ac4870eae)) (q (w 0x11820afc43d01c6 0x247c09387a50802 0xf2430a85e30b96 0x3ac07783370c2e) (w 0xde421584250842 0x19e40bb8c510962 0x1ec1b480b502be 0x1d3439885c10916))) (q (q (w 0x1acc3a786d30e5e 0x195c04b84870eae 0x574582407b890e 0x4a40aa80ab1746) (w 0x2904276409787ca 0x22a05aca6315ee 0x3104625820f136e 0x2a6c554829b03ba)) (q (w 0x1c2a0afc4c30502 0x1544108815f0432 0x2c9c3aa83e50966 0x57e243871f00f6) (w 0xcfe078821904dd 0x57c0d181b90e16 0x121c3aa86b30e3e 0x14ac0e882b482bf)))) (q (q (q (w 0xda4596875286d3 0xf94094846506b2 0xda624386b30e3e 0x12841a585ef0b45) (w 0x5940aa437b8b82 0x103633c83c981c6 0x36c04b44a58536 0x844252827b06f6)) (q (w 0x68c19f870b06d2 0x1c7c094807b0b82 0xcfe24387510d66 0x94c28f8afd0b39) (w 0x170413c8b37121e 0x121c4e3871e86d3 0x147e03a815a86f7 0x15942cf842b0155))) (q (q (w 0x3c403d85c106f6 0x1ec35983690e16 0x1d540af84c1067e 0x3c4553415f890e) (w 0xa0c252870b067f 0x1c7c094807b02be 0x20c24387550d66 0x1c2c14d867882bf)) (q (w 0x2b221b4c9051136 0x3c40ad837b9692 0x59433c829b0e16 0x1c7c094807b06d2) (w 0x185614184870d66 0x1c7c30bc1290791 0x20a379c4870d66 0x15bc57f47b9840e)))))) (q (q (q (q (q (w 0x57c03d86f30cf2 0x1a520afc4870c2a 0x195c0b08a2b0216 0xda456b857102ba) (w 0x19e422785a30b36 0x1d3c39885c10792 0x42a1b4c4870d66 0x2b5c2b886571456)) (q (w 0x113c0b985a30b36 0x121c3a787310b82 0x31ec5078ab08217 0x1d437a888f1352) (w 0x59456681590e16 0x1a54085867901c6 0x1cc41b48119023a 0x42e24386b30e9e))) (q (q (w 0x84415e81d90de9 0x2b5c38580f104d6 0x113c2d182830536 0xda624386b30b82) (w 0x8442b8c2870f1d 0x46444382bf0e16 0xb1c1b486790792 0x57c03d86b30216)) (q (w 0xc8c000410b890e 0x10a40ac81270246 0x185607181650792 0x19e41b482d515ad) (w 0x1acc369872f0c2a 0x19e21b4c4870ea2 0x10ac22780ab01c6 0x18541b485a28c2b)))) (q (q (q (w 0x1704085875507ca 0x57c03d84870d66 0x13ac25989ac8217 0x12cc27643698b82) (w 0x13c41b446f38346 0x113c14d870b01e2 0x121c3aa83e50d66 0x13ae27884ea86d3)) (q (w 0x159427584b30a95 0x18542cd44eb8eaa 0xda433c80e309d6 0x1acc2e0875507ca) (w 0xda6085807b090e 0x2b6440a87b71185 0x2774211870b062a 0x9ac38544238856))) (q (q (w 0xf742af8ad90422 0x19e428d80e30846 0x1acc227844b0b2e 0xa0c085815f090e) (w 0xf22085c36900f6 0x108e0b282e70f36 0x1ec1b4810b1021 0x2ad43aa410b8b82)) (q (w 0x170408585a30c2a 0x42e03d84870d66 0x19e424385710d65 0x1c2c2af8211089e) (w 0x42c2c9815f15b2 0x10921b4c48700f6 0x10ac1b484eb87ba 0x1ec227867901c6))))) (q (q (q (q (w 0x1ec3fe84870d66 0x2acc16a832086d3 0x140c28287e111ee 0x121c3a787310b82) (w 0xc86085815f00f6 0xc843a884b50a95 0xf9403d85650afa 0x121c3a983690eaa)) (q (w 0xc8430a859e8643 0x1d5403d86b30b82 0x21e2190c48706d2 0x17042cf849b0bc2) (w 0xc4c4c8838a89e3 0x15ec2be8ab30a12 0x1d3c3988a0d09e2 0x2644292451b890e))) (q (q (w 0x42c28d83208a4b 0x1bd228dc07b02be 0xc84243815f100a 0x42c1b484c109ca) (w 0x58434a43218a36 0xda616382d305ce 0xaf428dc1d90105 0x108c33c8ad706d2)) (q (w 0xa0c0af807b0d66 0x9ac10884870642 0x1acc07883210506 0xda6243870b090e) (w 0x46403a8a0f0de9 0x38c0b284a502b2 0xa54559829b0cf2 0x42c19081cb06d2)))) (q (q (q (w 0x121c359807b02be 0x8c454c8b8480f7 0x56c20f83a88217 0x76451d86fe82bf) (w 0x29f448c82bd08ce 0x27d408c807b05aa 0x2abc04143218462 0xca2252c2d506d3)) (q (w 0x2a3c48c457186c2 0x129416a8b6914fa 0x2df22c9c9f5033a 0x178635f83e510d2) (w 0x1856099851b0581 0x46451d88890ef1 0x119c23f86151346 0x8bc16a819d00f6))) (q (q (w 0x6540cd83210b26 0xc4c4f484d88643 0x6540ce8bf30a72 0xb542e085bb0336) (w 0x164e1f2854e89b3 0x16e42b284d90e8a 0x157a26cc5c105aa 0x10a212ec25d049e)) (q (w 0x1856232815b0742 0x1bd604080370145 0x36237fc9350105 0x2d2413647b78826) (w 0x22d608c815490d3 0x81a460c0c707dd 0x1ff2475c20b1876 0x151c41c490f92be)))))))) (q (q (q (q (q (q (q (w 0x244e2268c129073 0x174a4a3cb210fc2 0x9a41368241015a 0x9042e9494b85ce) (w 0x261e0f38c288ba7 0x31222acc1bb0ab1 0x30d413549ad8336 0x1b6e2b286da936f)) (q (w 0x27c41158a050abd 0x27c61b0851693c7 0xafc2b1878507dd 0x101620288c0940b) (w 0x230615e81e70c7d 0x28be16982cf13cd 0x1c52547c36108c9 0x1c5c54cc70b0ae2))) (q (q (w 0x1af42b886be95af 0x1343004afd8d66 0x19bc49680af07ea 0x5540ab801b1706) (w 0x125c24a833d0236 0x10b421986088cdf 0x64124884a925b 0x56408280a90206)) (q (w 0x2a62e08a088033 0xb9a081c1610dcd 0x18fc44e40198032 0x79c46281b90d1a) (w 0x21fc26e410583ca 0xc7425a88a70856 0x212e144872c8493 0xad243fc1610d45)))) (q (q (q (w 0xb242f24a098432 0x1dc42485d50562 0x5540ab80e901da 0x2cb616485d0960b) (w 0x2da60a981250562 0x5541358121169d 0x14aa424c84916d2 0x1a825a7c37103d2)) (q (w 0x14c0394b698236 0x23f25c2c0a3014a 0x3843c948fd817e 0x2e964ab8082972f) (w 0x2182448c5c71121 0x264c2604c1380ea 0x251e2e389469837 0x1f44c984c1143d))) (q (q (w 0x30ee43081e7010a 0x21d25bac0c516e9 0xd4e086811106a6 0x25608980950221) (w 0x21d6223844d09f5 0x23fa624c1590c41 0x36c1244c7784ee 0x1b6442a8c4898f3)) (q (w 0x18f2624c075090e 0x24436a8a2118f2 0x18940c580db1892 0x23a440f86230b82) (w 0xbcc13b82730462 0xaa2048c22f0312 0x2a4c0488277041a 0x1af2048c08304e6))))) (q (q (q (q (w 0x92635f86bb0492 0xaa63a985dd0ea1 0x1aca414c8290eb9 0x5d459c42498492) (w 0x2a4e2e486f7127e 0x294259cc31d18e1 0xb544e84a51871a 0x275434f49d188f6)) (q (w 0x1a724eac11d0d42 0x27560aa89d5023a 0x206645388190849 0x2460418c770121) (w 0x149a124c9d50491 0x206c3ad436f86de 0x27564ed86589037 0x26e0ae809b0b4d))) (q (q (w 0x116001806b0089 0x1ae41a829b1499 0xbdc17983031521 0x93e1278c58906b) (w 0xc4a4edc22718b1 0xf5c1e9874f0e62 0x17245688b14949b 0x2c560d988c49523)) (q (w 0x2ac2624c1b90105 0x20a63bc1c3108a 0x1fb40414105820a 0x172422785a298f3) (w 0x6e45934c7d8536 0x31fe5fe8082964f 0x32064f381ab1469 0x320e17882f3076d)))) (q (q (q (w 0xe1e1db83870769 0xac2642c30706e9 0x17ba3ddc1550f76 0x24413f44e789ce) (w 0x2b3c63b8280990f 0x223c0fa8231139e 0x2b3e56c80c7110e 0x322601a80331115)) (q (w 0x29da645c00306e9 0x14843e182c505ae 0xe1c1db8c8b1616 0x1400182310056) (w 0x6dc04143879912 0xe1c11882811917 0xb60168bde870f 0x16a443d820d1279))) (q (q (w 0x21ee118855d0b22 0x16643ab843d0b19 0x21ec31f84f309ee 0x3dc63386790506) (w 0xb45448c891116 0x1d2a1c3c3871916 0x16661c380cb0b8e 0x2a1454a8acf0321)) (q (w 0xf3c2cc82950b22 0x1d3c39883870462 0x8c413a8c790386 0x2a5c5d282c48b33) (w 0x1aca43dc7310462 0x41443d48b19162 0x416118859904f6 0x166640188fd0da9)))))) (q (q (q (q (q (w 0x16641638acb0d65 0x2acc14b86790462 0x166412a887b03ea 0x41444588c50506) (w 0x22e2082c3870462 0x204a2c8c5911552 0xa5c53f850f09da 0xedc3c685911896)) (q (w 0x23140fa805d00ca 0x30fa2c8cc31166a 0x8c42c882c500b6 0x3c53080828b23) (w 0x246c26a8a848b33 0x17340d984e90aba 0x7d402e8065076e 0x8c42c88599111e))) (q (q (w 0x29fc3ff45919862 0x8c444781f518ee 0x15722ccc2550386 0xf3a36ac2310b52) (w 0x1b542748a7f152a 0x1664031805b076e 0xa0413d81c304aa 0x18e1188c310b22)) (q (w 0xf3e0c585a9159d 0x29fc1b484cf00c6 0x133c0c58acf04b2 0xa0413d81c300c6) (w 0x1e140c245918462 0x227436a82f5110e 0x18c11882810b22 0x62c17a889c8b23)))) (q (q (q (w 0x1f0c47e878d830e 0x1b5426783ce8fff 0x41403185910ffe 0x16644434063870e) (w 0x416118827b0502 0x20a031c0630b85 0x66c501438783ca 0x1646505853b079f)) (q (w 0x12522ccc8850105 0x321c13c46d5886a 0x20a401c5850fff 0x134c5f9487b93d6) (w 0x231600589ce9173 0x156a48dc0f71751 0x171440849cf8ade 0x280e1ea8a4c9023))) (q (q (w 0x227a45bc30d116d 0x171c632489f8526 0x29362e28c5c9417 0x14f2530c5c118bd) (w 0x133c188453d8b8a 0xc3e18786068623 0x26b2229c00508a5 0x65402246078b8a)) (q (w 0xe3e3fc838e808b 0xd0a471c19911c5 0x68453643439702 0x17ce0bf85f2935b) (w 0x266243ac44f10e9 0x59c5b649998b8a 0x2ce17680b282cf 0xfa2536c4d5163d))))) (q (q (q (q (w 0x158450243e985da 0x28160ca8c068ac3 0x32a11fc16d047d 0xc0c1874a858b06) (w 0x266614a8998861f 0x2f6a536c17714d9 0x10ec3044a958b8a 0x22456e443b8862)) (q (w 0x2ace282863e952f 0x2b2e16a82d114fd 0xc4c2dc839512a5 0x15bc28285031596) (w 0x1fd44f94acf8b8a 0xa243554add8eba 0x2cd60788c36963f 0x2ad25b6cacb0b71))) (q (q (w 0x2ffc0414ba99846 0x2a844104bdb80ea 0x325efc6c10d76 0x139a52bca5714b2) (w 0x20a426f4347868e 0x2182273c75d0ec2 0x17ec36f485b90b6 0x216e42d8a1e94b3)) (q (w 0x5aa5f9c89914ad 0xb02603c15d028e 0x9aa611c94310b2 0x1540a54c378512) (w 0x1cb262ec139026a 0x12fa62fc6730522 0x29f42dd4c6585ae 0x1c7a53ec5c105aa)))) (q (q (q (w 0x2a3a633c6b30252 0x312427a4a8f8252 0x32263f18082990f 0x30e2646c1cb14c5) (w 0x216409c4c3986da 0x32466408082991f 0x301e0ae8c5d180d 0xdda649c05b0271)) (q (w 0x2c045437780be 0x4743474c95800a 0x326652a8082992f 0x1b0256ecadd0ec5) (w 0x212c3824c9b963e 0x1aec4f986c09097 0x19be236866e993b 0x2d7a64ecc9b1939))) (q (q (w 0x32860418c9f80ea 0x1d8a4abc9570589 0xdca651c75711be 0x7fc02a8527071a) (w 0x2c940fe88a480ab 0xe361b0851286e7 0x20a289c44310c5 0x29245874ca5901e)) (q (w 0x2c2524c1950c7e 0x5541358159024e 0x28f2058c0e1172e 0x31740a34a3d8aee) (w 0x314e629820e961f 0x314a62ec5c10961 0x6e407a89b303d2 0x14aa4d9c9bd1536))))))) (q (q (q (q (q (q (w 0x148a653c5231172 0x12a4518ca310712 0x170451884b09953 0x8443f64a319952) (w 0x151c25984c10aa2 0x227c3de8b709953 0x3c435d4cab8526 0x93453f4cad8e26)) (q (w 0x20224e7c9cf0fb2 0xc2c2288b61053e 0x32be03a822096c3 0x273a658c9ff0105) (w 0x273e2b787fd1132 0x19a658c51d1961 0x17ca033c5731222 0x13e15882af009e))) (q (q (w 0x1f0a09ec33d0279 0x307a0f7cc3103de 0x5aa2f9c2d71512 0x10545ec4cb385ae) (w 0x28925ecc147057e 0x11fc4a68bd9025e 0x32cc5e2816b0b8e 0x29e42dd494d82ba)) (q (w 0x12844ff80a50572 0x2e4087810d0936 0x171c01d812f017e 0x8442f040b98016) (w 0x1ac454382bf12aa 0xadc4ff810c8bc3 0x2a8265ac0c10176 0x146425983a913ee)))) (q (q (q (w 0x74435980750406 0x32dc16b8392996f 0xe0c16286bd06c2 0x2c05c85e1196a) (w 0x251c3598a23144a 0x1ac435c85c70fbe 0x2df265ac03b032a 0x1e2405183e5010a)) (q (w 0x25a408786bf08ce 0x1406688fd18ca 0x1ac416b8a870d72 0x32d401d8471144a) (w 0x26da3c4c15d129a 0x2e2410886ab050e 0x4bc0058669057e 0x253600286b102d6))) (q (q (w 0x2a4a45ecc351179 0x1aca4b4c47d07ae 0x25a424389e91856 0x1ae45128985104e) (w 0x18fc35d86bd0d62 0x9b407f885c930b 0x68c0db86ab0516 0x2044c286c1041a)) (q (w 0x19a40ae894d0c42 0x2f14659898f0d76 0x20c44a6862081ff 0x2a1c65980ff101a) (w 0x3fe0b58cb30d62 0x24824a6c2d513dd 0x27c5818b211226 0x29440504985890e))))) (q (q (q (q (w 0x2536168894c936f 0x27c0428847136d 0x27ac29d49b787a6 0xf5c54385c7071e) (w 0x2bf21c7c6b107aa 0x146408c84b3131a 0x27a431081d10bc2 0xd842e3883113da)) (q (w 0x1ac454386bd0d66 0x26dc4a6838f0dea 0xe3e0ae80ff08e2 0xe3c1ebc1970f11) (w 0xa0c215858c871f 0x1aec086810f09f2 0x188401b880d126a 0x263c30386c1148a))) (q (q (w 0x2ec43588a8701a2 0x20401b88d48bc3 0x27bc55786210deb 0xe3c5d8898f0bc2) (w 0x3fe0ae80ff07ae 0x21da1c7c8bd0cd1 0x178623f8a0b1122 0x20a3c4ca690105)) (q (w 0x1ac43f0480d9082 0xa6c57f48418d72 0x112c1a584b090ef 0x40421448918b92) (w 0x275a080c3e507d6 0xfac29986bf0c7e 0x1ae4215844510f2 0x261c04148bd8d62)))) (q (q (q (w 0x222455f86ad11ab 0x11824a6c6b10d7e 0x30f44dbc6ad157e 0x2d84161816b186a) (w 0x2aa41ee84050aae 0x1ff44e788810a3a 0x119c2e2853513ae 0x16cc2d6847708fe)) (q (w 0x1ae40b0869a8587 0x198c5cc886c8aaf 0x1ae63278651157e 0x6541a688e7064d) (w 0x28ec38a434d833a 0xc7425a80d49103 0x2f445d382bc91cf 0x2f4a4e7c2d10456))) (q (q (w 0x18cc08b882b019e 0x45412b810e93d3 0x4644cd8b8493db 0x1afc1f28b7d1112) (w 0x18cc3e1883e944b 0x66c63081f712a6 0x294029807314f2 0x23f45e9483f8146)) (q (w 0x121c41f8a2494a3 0x11ec23b847f08ce 0x20fe24d849f093a 0x29e40fb85270f65) (w 0x294029838900e6 0x20fc356811f0146 0x11fc23384870d12 0x1ece24f849d08f6)))))) (q (q (q (q (q (w 0x1a7a41fc16102ad 0x1a4241fc83f1476 0x46408e8abf0582 0x7dc03d8527107e) (w 0xe240398a7918c2 0x11fc233848700a6 0x1d424f849d08f6 0xb045ba82bc80a7)) (q (w 0x1b4636888ce80e7 0x29241fc05f0711 0x1ecc24f849d00a6 0x14e24f849d0146) (w 0x45c319825b13d1 0x20ac0a082be8f67 0x191a0a0c10f13da 0x36c61e48cf80a6))) (q (q (w 0x126c24f811513d3 0x233c23f805316ca 0x1ae43ec82a2944b 0x1fb446388708d73) (w 0x1f4c0ee86b90536 0x82c0e18a8303f2 0x36405e8107041a 0x1fe423b825708fe)) (q (w 0x20c1058b230b8e 0x43a083c47f04ae 0x2894368810713d2 0x2d9424d849f08ee) (w 0x41e467847f00a6 0x1fe40a08a7718ed 0x7640f288510f66 0xa0c041820d0416)))) (q (q (q (w 0x11dc2e381070f66 0x14c5b2849b093e 0x9cc162410788fe 0xf944db41418f66) (w 0x20ac2af81590d7e 0x119c08b863304be 0x36c1f7807516ca 0x22c02d805d0282)) (q (w 0x3254578802b01f6 0x126c0298487020e 0x50623f8477093e 0x1740a08275040d) (w 0x2bc401580fb0116 0x14c083808d192a 0x127c23b847f090e 0x1b9c35640538936))) (q (q (w 0x1b9c322405d8d12 0x1f82046c28308fe 0x41e23f869b0d26 0x1c743f041418dce) (w 0x5840a042578e4a 0x506420810704ae 0x194423f8b650119 0x14c1418141007a)) (q (w 0x95c01e8650811b 0x286c230414180a6 0x19241b6807908c6 0x11fc55f84670cb6) (w 0x1ec029803d066a 0x504029803d0c8e 0x1d143dd8ada84af 0x1f84188876c84e7))))) (q (q (q (q (w 0x2afc233888904e6 0x41c165884108fe 0x2360a0808d04ae 0x5064208161020d) (w 0x95e23f8b65007a 0x67418888890be9 0xa8c5c54273833e 0x9d63c689d7131a)) (q (w 0x1d0419ac8230105 0x9d431283e5112a 0x2ddc16082bf1056 0x3c00987310266) (w 0xdc13987e105ee 0x11fc23384870076 0x23424d849f08ee 0x41c08e805304ae))) (q (q (w 0x66413942759082 0x47413a89610fc2 0x41e2338841020e 0x64e0c9819116f5) (w 0xe40c984a516f5 0x41c180830b007e 0x11fc0298257011a 0x20c4c380a884e7)) (q (w 0x2654088828304b2 0x9cc16880cf11fa 0x126c24f847f0326 0xc2c1808257011a) (w 0x14c0838039007e 0x93407d83528153 0xb445e9882b1502 0x272c19041118336)))) (q (q (q (w 0xd4c2d180fb0f86 0x1edc1aa849b0b8e 0x4445bd81df05aa 0x127c18080390016) (w 0x11fc01f847708f6 0x95c04681070616 0x1fec041419380a6 0x2dec16a80390602)) (q (w 0x41c185847f007e 0x9ce0298257011a 0x9cc1e788110545 0x4445bd81df0326) (w 0x11dc23f80a90016 0x23424d849f08f6 0xfc185830104ae 0x14c083803906aa))) (q (q (w 0x14e0948ac08073 0xe4046c16b1879 0x2d5435040a988fe 0x22544cd869e820f) (w 0x46408e8695176a 0x2a408383e502aa 0xe40b58467090e 0x2424333410788fe)) (q (w 0x119c08380e30d0a 0x1ab2083c03908fe 0x222408c811f1336 0x27bc35f83e516fa) (w 0x119c24381070d12 0x764039410788fe 0x4640298a0f05aa 0x218434f411182aa))))))))) (q (q (q (q (q (q (q (q (w 0x1a841f28083112a 0x55403a811d0d2a 0x119c24380a902b2 0x64e23f803902d6) (w 0xa6415b81e70739 0x9fc14082071872 0x6545af81ab00ea 0x36c61a81df8106)) (q (w 0xe40b585c70326 0x1aaa0c9c10708fe 0xa4414386c111c6 0x1afc1f28b7d129a) (w 0x41c0c986b10cd2 0xe40b58467090e 0x2fdc041410788fe 0x1b04148805d0327))) (q (q (w 0x5ac33486b111c6 0x162a12bc47f0072 0x8c412b8b7d128a 0x1b0421e829100ba) (w 0x11fc0b5846711c6 0x121c01c86690d62 0x157c2d88bc284af 0x9ac1ee82110ac6)) (q (w 0x119c35e8b7d06c2 0x142440842738d66 0xc861c786ba84eb 0x1aac02e82730486) (w 0x1b0412b8b1f186a 0xe40b5849b04ea 0x121c35986b108fe 0x15410042579082)))) (q (q (q (w 0x121c29a899b03c2 0x2f0c320405585aa 0x1af41b0858b0aca 0xa4402e82d500aa) (w 0x11fc0b58477087a 0x121c01c86690d66 0x18fc298805c8403 0x275c28182830542)) (q (w 0x80436088110ffa 0x11dc4208257179a 0x11fc01c816b0936 0x9aa100c1070622) (w 0x38c12282578422 0x22742b089d70d92 0xbd400780130cee 0x20a139c2f70012))) (q (q (w 0x30d40b581118222 0xb5423f85610462 0x9d601c81070402 0x42a088cc350221) (w 0xa940888b411862 0x2042085c2d502d6 0x9d431f810b0a06 0x9cc3f0849b08fe)) (q (w 0x8045e682d500aa 0x41c18884770072 0x2b0c373866680ab 0x42e0b5815501c6) (w 0x154088c0530072 0x149a13ac47f0402 0x6fc62581dd0712 0x16dc152855504f6))))) (q (q (q (q (w 0x6fe25e853512a6 0x142c00180450081 0x1f8441d838900be 0x28c43d884bd037e) (w 0x127424385c70a6a 0x9141888bcd093e 0x41c24d82830ffa 0x1a0a020c2750072)) (q (w 0x55407186671156 0x14c020804580f6 0xe40b5846700aa 0x112020c20108fe) (w 0x5ac233804580a6 0x15623f82010072 0x222a02fc56f1131 0x2b640d983ef0186))) (q (q (w 0x5ac4288a06837f 0xe4122819508fe 0x154320863f037e 0x41c020805f08ee) (w 0x2d4213ac5c70936 0x20c0f2818f1446 0x55408c89550582 0x9ce0b58c3504e6)) (q (w 0x7bc52881ab0501 0x9d42d882730462 0xe423b847f00aa 0x41c02081950402) (w 0x2f4c25e845280ab 0x16b42d88a3114a2 0x127c24e847f090e 0x1040838bf70936)))) (q (q (q (w 0x6fc56f427380aa 0x11dc5fb827315b2 0x9ce02a8041020e 0x147437589ff0191) (w 0x157c2db824307de 0x11dc2e38bf50c82 0x9cc16e8055020e 0x9ce020819508fe)) (q (w 0x72c49a833306ad 0x6ac13c82810392 0x1ec425e87e10106 0x121c13985ad1462) (w 0x126c0838311093e 0x72624e804100aa 0x20c139cc9f1871 0xe40b581c90462))) (q (q (w 0x104083820108fe 0x80423f808c8083 0x2360208039186a 0x79c2d9883f0a4d) (w 0x464041882310c2 0x10461a808d02aa 0x5ac243820100aa 0x273a020c47f0072)) (q (w 0x2c434240558aee 0x208a046c7170e86 0x11fc0b58083116a 0xe461a804105a2) (w 0x1aac143894c820f 0x5ac23381070cd2 0x10402a847f0072 0x41e4c882bc80ab)))))) (q (q (q (q (q (w 0x10416880550446 0x22044828afc80ab 0x2aac528811904f6 0x14ec3038b2b1516) (w 0x121c2e3807b17a2 0xe40b5847b08ce 0x104168819b08fe 0x55457e405580aa)) (q (w 0x8065e880408393 0x9741ee804516f9 0x5ac23384870402 0x10402a847f0072) (w 0x91461e805c808b 0x42a100c16b186a 0x324141805d00a6 0x5ac113855f07de))) (q (q (w 0x2982100c2010aee 0x11412182010586 0x11dc23f857717ea 0x15402080390936) (w 0xa0c054805c808b 0x126c5eb853d186a 0x10423f803902d6 0x11fc088404180aa)) (q (w 0x14c44440a980aa 0x44602a847f08ce 0x19a4360829100b9 0x30343be405d82d6) (w 0x10402e80a90222 0x11fc01c8055008a 0x5ac029889a8073 0x36c27f8c348083)))) (q (q (q (w 0x5ac0aa810b0562 0x10433386730596 0x3164541404180a6 0x36c140808316be) (w 0x8440aa870500ea 0x153c0b088cb134a 0x14c395869107ca 0xb2c377836c808b)) (q (w 0xa5c59b405582c2 0x1a845da89c70d1e 0x114029808300aa 0x1f9c02085b90aca) (w 0x25a02ec5c70072 0x58434986a11456 0x20a04bcc3d16ca 0x3164347805580aa))) (q (q (w 0x14c04b80db01e2 0x1742fd857f012f 0x1042dc8565008a 0x1162e380390fce) (w 0x1a8434f83e5151d 0x15c4394405d80aa 0x14d403d805d0e56 0xe42e385bb008a)) (q (w 0x32ac5b9404580a6 0x20c5ff89bb04e6 0x194438282830e52 0x2414173836100ea) (w 0xf940b084651872 0x1c7439586910e3e 0x31ac04b40a980a6 0xb742d7825b113e))))) (q (q (q (q (w 0x1a3c1ac883b0a4e 0x21d41f2886d08ca 0x17402a86930d42 0xac410882b303a2) (w 0xe43f380410152 0x11416384870b8e 0xa0c3dd405580a6 0x584081870b00bb)) (q (w 0x15434a87551382 0x2a415982b103a2 0x171c01c87e7090e 0xb1c0208053026a) (w 0xd640af4045808a 0x97416e8bdb12da 0x10e438c405587ba 0x9ec38786c71142))) (q (q (w 0x36c07880ef01d6 0x25e210842907f6 0xc7461c81610d39 0x119423080970742) (w 0x9545e78aff097a 0xe42e385fb0aee 0x25b2054c07b00a6 0x15405482dd0b2a)) (q (w 0x10402980390b8e 0x314202ac07b008a 0x30e45b28a2b0732 0x1d41bb8adb0153) (w 0x7f40fd886b164e 0xddc054410b8106 0xbdc041886b00ea 0xb740fd81fd0216)))) (q (q (q (w 0x1042e380390fce 0x121c02a8045116e 0x56c0b082cc8153 0x7c40418b1d1872) (w 0x9741f7800b113e 0x10402980a90336 0x2a602a8045116e 0xddc1cc816115a9)) (q (w 0x5745b284b10142 0x32bc5698c390772 0xb742d781f503f6 0x2a431f8bcf0c82) (w 0xe42438055116e 0x1ec02280410b8e 0x2a65158c5080ab 0x2d9405481610d25))) (q (q (w 0x1f9c29c8c390217 0x16e42ba85bb0082 0x1142e3803900aa 0x20c0d78aea8223) (w 0x7ee1cb80a4826b 0x2d9408583d50076 0x4445e68c3902ba 0x15dc2dd80410fce)) (q (w 0xe402a85b90aea 0x272088c0450b8e 0x14e41cb8bcd0076 0x5745b2810b07aa) (w 0x7f62e380390fce 0x193a100c1770141 0x19241658b050f76 0x191432886530cb6))))))) (q (q (q (q (q (q (w 0xe441cb8a370402 0x1ec04180530a66 0x15d4088807503fa 0x1542dd85b90aee) (w 0x10402285c70072 0x3c4556864e8403 0x2b6a111c15501b6 0x80411180a916be)) (q (w 0x7f404180530fce 0x15dc2ba811100ea 0xe402a85bb0b72 0x10602080450b8e) (w 0x1040fec8b9195d 0x16ec2dc85770222 0x1142e3803900aa 0x1165a681548083))) (q (q (w 0x9b202ac0410c8d 0x1aac64d83a9083e 0x82c0d181b900ea 0x11941ee87d9040e) (w 0x2f7a088caa306c2 0x293416e42019622 0x2c941b988a5117a 0x1acc0888aa10402)) (q (w 0x7441588211090e 0x1ab41658abf0566 0x10401c86a90d12 0x5ac03e891a8223) (w 0x13046548a2d102e 0x119435583590a56 0x1afc57e83e510da 0xacc0e886a90222)))) (q (q (q (w 0xb2c55f86b1090e 0x10402a86890d5a 0x299c0d780b48083 0x21e402f4055897a) (w 0x2d62e380390fce 0x9ec58780bf028d 0xb642dc825904be 0x4463f3867f14b2)) (q (w 0x4445c38b8d1409 0x1d4321808316be 0x4a43c9815b02ba 0x171c30b86710223) (w 0x152a100c0410072 0xfec111c529096e 0x186431384750802 0xd6c1b185cb0baa))) (q (q (w 0xf9454784651746 0x19ac33a86850252 0x3bc07180eb0cf2 0x4ec243848b0402) (w 0x10c411142018082 0x186431384750802 0xd6c1b185cb0baa 0x37c1f2846508c2)) (q (w 0x2f54541422381ca 0x1b0413d828104aa 0x15942b382110b72 0xc5c2a585510c12) (w 0x14a41f586bb096e 0xf9435b86af0fce 0x90e35b86af0876 0x9ec14082550e75))))) (q (q (q (q (w 0x159410885830b72 0x12dc2a585510c22 0xd6c22f8979063a 0x189c31c824305fa) (w 0x88c0968a9f0bae 0x171c24586bd1356 0x1acc020813b0072 0xf9435286af090e)) (q (w 0x19a407280df01b6 0xc5462b86a88447 0x84463c424392f2 0x90c23a84010a9e) (w 0x12d42e586bb0c32 0x2bf426182ad025a 0x88c2888361112a 0x1acc020813b0916))) (q (q (w 0xf9435286af090e 0x39406f80db0d7e 0x130c49540df8cd2 0x120c4d5857b0626) (w 0x2f545eb89ef0be2 0x1b0421583151542 0x37c54680ab0852 0x1aac33486bf07ca)) (q (w 0x1f9c24382010d62 0x37e02085c70072 0x806360829110f9 0x88e2f883730aca) (w 0x8062b2856f0401 0x2d4360829110e5 0x1ac4014830f0d76 0x88c5e682011922)))) (q (q (q (w 0x28f43f386ab0cd2 0xe402085c701be 0x57a100c6170053 0x16ec547836103fa) (w 0x2f344d582db0d06 0x7f60948a3d0fce 0x35a111cca106d9 0xb1c2dc8c070aea)) (q (w 0x1ea410882330562 0x44406d81fd0446 0x80433c86710252 0x171c06f8a3d090e) (w 0xa601480390082 0x37e341887d0ef5 0x9b40d18a330105 0xdcc16d88530b76))) (q (q (w 0xa45ae80390b8e 0x25e43ea41118082 0xd0420c807700f2 0x16242c5815b1476) (w 0x19f43438129151e 0x2c20fec6790cd2 0x21f4360875702ca 0x6045a180df03fa)) (q (w 0x2d74429826b0426 0x24cc1bc82fe8163 0xce41fe856b0c6e 0x157c1ee8429084a) (w 0x84c05884cd0aca 0x151c429826b0422 0x2ea2058cb5d1686 0x18fc2138505062a)))))) (q (q (q (q (q (w 0x15bc44c8bc10856 0x2c65ae82610162 0xe445285330169 0x21f44f98680816b) (w 0x1a1c0b2879281bf 0x37e64e80df03fb 0x218a0fec1fd0d81 0x1a02100c43d02ca)) (q (w 0x12cc190820111c2 0x214c06f85651782 0x2c405a81fd00f6 0x2f341308adb090e) (w 0x171c51e87e70222 0xa45ae80410072 0x15409a8bc081bf 0x2c405a80df097a))) (q (q (w 0x28f456d8111179a 0x171c01c87e7090e 0x15601482610082 0x1a143aa81650119) (w 0x9ac10c82130d7e 0x121c429808d84c2 0x2c602a802916ba 0x37e5ae82830119)) (q (w 0x271c088c2870d09 0xa42438b5d011a 0x44209ac56500aa 0x167c215808d0156) (w 0x154058813501be 0x121c2e3802916ba 0xa1c43481588053 0x2edc2bc405582ca)))) (q (q (q (w 0x5d45c38b5f13ca 0x20c08c80750ca2 0xe42e3815502b2 0x15438281650082) (w 0xa433986ad1586 0x1cb462f8862811b 0x171c0b2808d045a 0xa435686730072)) (q (w 0x43c01d80108053 0x2c05f81ff00e2 0x34c58781470296 0x2362c08867061a) (w 0x52c4b7806f0151 0x5cc2e380390fce 0x14ea058c0410052 0x12c42b183911962))) (q (q (w 0x33408487d107de 0x65414b8adb0162 0x16ec020802902e6 0x171c01c85b90aea) (w 0x25f45638ba481bf 0x22e40ff81098292 0x16ec04680df179a 0x1f9c020802902e6)) (q (w 0x37e2e380390b72 0x5cc0ff81f90211 0xe42dd80410052 0x6bc52a41098b8e) (w 0x171c01c85bb0106 0x12f446b89b48223 0x3341f784870222 0x104014817312de))))) (q (q (q (q (w 0x171c01c85b90aea 0x18fc64889b48223 0x15d44b780cd07de 0x2340848bcd0222) (w 0xa40b985bb0b72 0xe42e387e70082 0x1c402b852a8223 0x166647814900b2)) (q (w 0x52209ac58504f1 0x3ec0018b8d00e2 0xc4c01f8135022a 0x16417b85551152) (w 0x3342ba81110a66 0x37c0848bcd12de 0x5cc2dd85b9011a 0x171c3f380410052))) (q (q (w 0x84415a40598072 0x20d42b1812903a2 0xbdc17a86b10e3a 0xe43f385330152) (w 0x324a038c0290b8e 0xe5c04e814912fa 0xec038853b0722 0x15d40848bcd00b2)) (q (w 0x1f9c2dd85b9011a 0xa40b985c70072 0x4a43f240598082 0xbd4358871d0ac6) (w 0xf54052407185ee 0xec020817300de 0x1bfc07d408d8052 0x105c08b80c3052e)))) (q (q (q (w 0x22a42ba80d3021e 0x1f9c01d808d0152 0xa40b985c70072 0x1c616380710082) (w 0x12cc1078c951615 0x74410880d50346 0x13e415982b109c2 0x197c3328129063a)) (q (w 0x23604186470ca2 0x36c07889770c9d 0x274657815a813b 0x194409482b303a2) (w 0x29640a8082813b 0x1ec046809d0c8d 0x2f340388029090e 0xb1c2e380390fce))) (q (q (w 0x1c6020805905b6 0x72c0e18c4309e5 0xc240698117021e 0x6cc0da8b18811b) (w 0x23427d88a30386 0x1f9c43a84b1090e 0xa40b985c70072 0x102427d408d8082)) (q (w 0x1f9c243834f0076 0xfc204ec5c70072 0x34c08784170186 0x199427c865e81bf) (w 0x16bc06f8a2b0a8a 0x2342608c750a5a 0x21d425883b9013a 0x171c01c87e7090e)))))))) (q (q (q (q (q (q (w 0x164020802902e6 0x4a4626408d80e2 0x3c358871d1286 0xb1c243808d05ee) (w 0x14ec492408d80b2 0x2b5a04ec3050606 0x37e06d80f10f52 0x8ec06280bb0289)) (q (w 0x206449b84268177 0x3c45c780de818b 0x2522084c0db0f52 0x271c5de80f30ad2) (w 0x2bf4355812b025a 0x42435686bf0d82 0x2ec06280db0f52 0xe441cb84b10856))) (q (q (w 0x16044928933060e 0x171c01c87e7090e 0x1ec020802902e6 0x2ee038808d0986) (w 0xf6401d8c6f022d 0xc3422380d30962 0x171c04680bb0612 0xa40b98039090e)) (q (w 0x239c311408d8082 0x29fc2fa876914c6 0x2a0c0068011000e 0x1ec0468a6f14ae) (w 0x121c02c82db00e2 0x1042e380390fce 0x2b1c2bf80b0800f 0xb645ca80d10b72)))) (q (q (q (w 0x5cc01c85c70336 0x168a02cc0410052 0x1c60d0829f122e 0x224429d829f14ad) (w 0x1f9c24380710626 0x16ec1c8852d0772 0xa40b9844f0962 0xe42dc857b0082)) (q (w 0x1c602c80070b8e 0xd34657834315a5 0x1ec2618149158e 0x1c44d581ff03f2) (w 0x16ec2dc8b250722 0x113c25883b9090e 0x171c01c8059000e 0x1c6020802902e6))) (q (q (w 0x16bc1c88bf30a75 0x31d437684c0811b 0x290404140b194ae 0x2b4c084c0750177) (w 0xee414f86ed0b46 0x2c455e844f0962 0x1ec04685b514da 0x1c22784b1090e)) (q (w 0x5cc2e3803900b2 0x10403882db0052 0x2c602f8808811b 0x2e4c2b289c70e11) (w 0x6843a2871d1132 0x1c416d80b1011a 0xa402c8007089e 0x171c01c87e70082))))) (q (q (q (q (w 0x1c241f28b34800f 0xa635887450e7e 0x32b2020c31d0cbd 0x153c214826709c2) (w 0x193c020866307ca 0x71c3ff802914da 0x168c03d856509ee 0x171c14f86ed1132)) (q (w 0xaf2014c039000e 0x2dec52c8ab1176e 0x168a020c2a70fce 0x2684048829916a6) (w 0x164c3314059857a 0x5d410888990aca 0x1c644c82bb17b2 0x57404181e70391))) (q (q (w 0xe424385c712de 0x1c22046c00705ae 0x28ac358867700aa 0x30d404681750962) (w 0x4bc06b81190532 0xb5c02c8071057e 0x15ec3f380b10052 0x1c4cf80411132)) (q (w 0x23d202ac5c70072 0x114323408d8a5a 0x234258815d02ea 0x168c27b81c704f2) (w 0x1c415f811900aa 0xa416b85bb00b2 0x267c02087e70162 0x1162e38039000e)))) (q (q (q (w 0x5540e486b11201 0xc4c4c0824880ab 0xafc10882390026 0x1f9c2d780550232) (w 0x1562bd8565133e 0xb9a02cc10902b1 0x19a435f8aa10202 0x15448c82c700b2)) (q (w 0x14240e387ff186a 0x121c2e381cb0a0a 0x1560b580070072 0x1c635f8aa118e1) (w 0x152a046cc5b02b1 0x1afc03883e512ea 0x70c44c8565011a 0x26bc61a85a3090e))) (q (q (w 0xa444c816b00aa 0x1c4cf80b10082 0x1142e380390fce 0x1160468b668053) (w 0x13cc197802f1689 0x275c5fa80b50c7e 0x16e461a8cb3008a 0x165c14c81cb0386)) (q (w 0x1c01c85c7090e 0x112c222844f0856 0x13c4567863e808b 0x15bc4eb8bf5156a) (w 0x1c2e380390fce 0x1ffc61a881880ab 0x30d2048c505038e 0x154058c8191006)))))) (q (q (q (q (w 0x1c215844f088a 0x14cc26140b5808a 0x2d45c08c6d10f2 0x171c01c87e7090e) (w 0x111402a80910896 0x1c215844f008a 0xdbc017808a816b 0x6bc1078c3b16ae)) (q (w 0x21e4261808303ce 0x2442258b8118da 0x2d4058842b089e 0x171c01c87e7090e) (w 0x154227842b000e 0xa403d8445008a 0xe42e3899f0082 0x306c42d4029800e))) (q (q (w 0xe4020808303ce 0xbe24380070b8e 0xbc2fd82d1020d 0xbe00385c70072) (w 0xf9418e809708c9 0x1af43bc87731112 0x143c08c8c6d13e2 0x17ec18381d11556)) (q (w 0x14ec12c88af032e 0x16ec2dc839d0a5a 0x37c0e440458986 0x1af434f811d02c2) (w 0x72406f8afc80ab 0x47409a8b3c8123 0x28b435d40978506 0x24404b8b7f104e)))) (q (w 0x70c62d409785ce 0xec1dc81171472 0x5740b58b650962 0xb1c03d80970163) (w 0x15453a848700aa 0x5ac07b090e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,23576488605835282509545478),(3,15101321402),(6,1026919682631073931),(8,1026919682631073939),(10,80274013634694),(12,16617134962781581159962425951181258762),(19,133605763907758),(20,136904298979500),(22,1094477526070321287),(23,1090000317541245100),(28,15101321437),(32,9445723860473730138280),(33,455612715245090992391564951686),(34,42540326501932722839253711027271204943),(39,3911160136578470674482),(41,102265050619931),(42,73148646090750952255750250),(44,1049431624057610262),(46,55310570122401846132989978),(47,1153058410113728681),(49,1094496767792570446),(51,9445854495652940890293),(53,1153058409174270135),(56,1089997567485526038),(57,846779545692635279),(61,15101321294),(65,174),(70,91261612843030),(71,1062978719843991756),(72,73148646090750952254734362),(74,65288783350142316842197135),(75,337600321879037386650969460006663936770080),(77,1008884391252918305),(78,77380403130396594568454316),(79,1013423729169260689),(82,127558852591799),(84,5192861427202936637526457818751121),(85,7718240278),(88,42539859952037035074295864818299166753),(89,2028471242300489109506482273075206),(90,1569461031586393677797210829517611547859013383977232924714),(92,37389060821834844680984634722715066513),(93,15637749902),(98,614091407910368522499445612566),(100,116010826260627),(101,9150621010532305518689),(106,66527366496326),(110,133055806062625),(127,842269347316768798),(129,32439351369757),(130,1094477526070411414),(133,42539920811646456934616721560487338015),(144,117570471193471488694116358),(146,117570471175457090184601610),(152,1022419930287661190),(155,1013426478418354370),(158,136128234695661932878741025743838665482266),(159,123157516566561),(160,123709890822177),(175,3062515341290358652942),(179,6509813785),(181,10470228001),(183,10201341985),(189,80273610948643),(194,873790146729820294),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(198,3689623566208507068444),(199,873791246241448070),(200,873793445264703622),(201,129205167120553),(208,107214464712872),(211,161631833481222),(212,3763586179589405425670),(216,68915671629080378624761991),(222,8523413684433464967302),(223,73753441154560277205147817),(224,1035927981128999046),(234,2435231450148756340742),(235,1843407),(239,5192896076828839589013476685905951),(241,517972787932479526),(246,837765199746654346),(247,73450877464594764998754476),(248,1053944578930204810),(249,1053944579064422538),(253,8744693552371500982408),(258,6510157856),(271,136354475212833),(272,1392782),(274,828762948898177171),(278,1116994972370542650),(283,950361788171845811),(286,11745321099),(287,3689785700193608679453),(290,136351656902713),(291,222109201014823),(295,851280947034923158),(299,98410049232918),(312,1094503916161794222),(318,69521425806442311795351584),(340,8634112167667781189682),(383,14794739153262386675778),(402,12027736546106405347334),(403,136355079921832),(404,7718125594),(405,123155503849561),(408,14942313105852063088706),(410,129205234262170),(413,7718191139),(415,517946396499173407),(419,15637995687),(420,136354475475033),(421,1153058407831904440),(425,4624936620792319960538468557439124),(436,103366643785875),(438,32437740757006),(441,136905506914477),(442,128656552321162),(445,30790016819215),(449,1058448728716075162),(450,58830449516621),(451,12550758539),(453,129207784546474),(454,59380809351247),(457,51989713904173907562283144),(462,77380403130396592420847788),(482,8264983604474263158817),(484,2080587801),(485,68917073730263064254103705),(487,1089973926376087722),(491,6899870506420625743902),(493,544988887131815968),(500,284756435243629658348332335110),(501,7718240326),(502,684613670324084766),(503,14228807826),(504,16242073746),(508,62871558931738411075223692),(511,1094503917571096749),(514,14832787611),(516,117112015798416),(518,927825091356778522),(519,633893310382781762451931373708),(529,842270990611505177),(567,544992733610573877),(568,15033663521),(569,68915671624570731414888598),(574,616563056637872157411526312093),(577,122609305231517),(578,9445854496202360815783),(585,66526963794000),(603,194620672491619),(604,194621209362531),(605,194621209395299),(607,73449401725068867697614982),(608,16242229475),(609,16242262243),(620,599230989319716134698448429106),(627,73148646198862627717513254),(629,14160691222),(638,78617229123606),(640,9445854495651665469621),(646,128108541313192),(647,136355079848104),(649,77379369567717584368042009),(653,12550774955),(655,78617161973782),(658,129758144512187),(660,63228831531087),(667,1058458625931321514),(669,130307833036972),(681,8965662612559271223334),(683,15369207841),(684,1040445325121503367),(693,1675403390463148084),(694,1675405039931916340),(700,1153058408569995445),(707,58639802157838136153030790),(711,7158165463548002771082),(712,8929291613443661979830),(713,7785570354),(716,13893034119),(722,53330273624078),(723,15033565217),(735,9003065073992419737772),(741,14351864145614343323654),(742,8486502186836680622214),(743,14499438098204019736582),(744,213311967100962),(745,34458075482583139919085586),(746,14942159955973048975366),(747,15089733908562725388294),(748,224856839192610),(749,69823878640316193571020947),(750,63229100089394),(751,581900129672843494267743715462),(752,4969754921562842013805036034039953),(753,3187015),(754,222108060123170),(755,1843422),(756,162184676409378),(758,481939041164943371),(759,128108541313191),(760,140753864720557),(761,8965991420967238688925),(762,1089970077414260850),(763,4206308038458818846738),(764,14315123807345938333762),(766,63227824431129),(767,80273610948709),(768,2028448957264014187361744988487686),(769,14647165200672710262850),(770,3252597),(771,136904902672565),(772,15052993570294320398402),(773,3285347),(775,2068998919981883390543564107759622),(776,13724918086023686815826),(777,262466865186225991416331493382),(778,369338602234265622),(784,80273610948638),(785,1035908187906162790),(786,1089951383434608754),(790,1094477525197996179),(791,1058448728514674830),(792,702641815480746012),(794,1116972981198831736),(798,1053922586415644778),(799,15705358563),(800,134156727894228),(805,14942407690241203339330),(814,122059751022787),(822,684627416971264024),(823,247617326743437658538832551965),(831,810742502202212376),(837,58830784954447),(838,116009685147786),(851,369338605120307231),(865,6973711533054597242934),(866,8670987639222433071242),(868,819735405792378934),(870,837749804301860922),(874,66526963793952),(876,1008886590141939808),(877,134698295418941),(879,1026919683100868776),(881,32437740757017),(886,9445854489054595588249),(889,127558851780647),(890,52896887902251792209158279),(891,8412728729037172129949),(892,8670969627573977735313),(893,102816485294234),(894,819754099772031030),(947,1035926881885814886),(959,247715573772009497),(960,136904634466517),(961,9150593980134219923526),(962,133605830647955),(963,6980165667),(964,113809252540446),(965,8634076139426289926282),(966,73449143448125039587704966),(967,30790016974879),(968,1117019166458323040),(969,32437740757014),(970,1116994970223124502),(971,133605831155925),(972,126450683093025),(973,102816283074587),(974,1008908577555079195),(975,8597209658031483486350),(976,13892706439),(977,9445854496201421283481),(978,66528238952536),(979,1035930175721955355),(980,100617260703894),(981,1053965468308422745),(982,8965991420966902775942),(983,9482639877615610110094),(984,15839617219),(986,9150625517433353994438),(988,1392806),(990,828762948495417479),(991,8412670175645416308881),(992,128649974784033),(993,1094478076094898346),(994,1094475876802961555),(995,66524144877606),(996,6752310054181652938822),(997,32439284269087),(998,436879402505281550),(999,53330273820703),(1001,140753864335531),(1002,30226207992195121533763590),(1003,1044962122311065775),(1004,136905506832562),(1005,102816283861146),(1006,30226244885683271100694562),(1007,8412728721340187803801),(1009,127005875364010),(1011,17181745372),(1012,100065961238662),(1013,96218878451851),(1014,1040432131183337622),(1015,136354474958878),(1016,1117015865104736310),(1017,77380440028378443594170535),(1018,1117015865104793657),(1019,8301854576272678174774),(1022,136905506881720),(1023,1121499123901980838),(1024,16309330098),(1026,129205167055014),(1027,1062978718233223343),(1028,9187573048773214306472),(1029,8929233060599648108633),(1030,13892706334),(1031,127005875363982),(1032,136905507012824),(1033,126457260597382),(1035,1040432130981970062),(1037,15369764897),(1038,1089973374874959933),(1039,15503745190),(1040,66527366266918),(1041,1058449279075868826),(1042,1053905541636317214),(1044,8634112177563386011744),(1046,1008892084880662555),(1047,15369650290),(1048,102816082436235),(1049,113812004266123),(1051,842274297670213779),(1052,1058472369826644083),(1053,129206173802669),(1054,123159598211216),(1057,66527702081616),(1058,102816753819802),(1059,102816082665614),(1060,16616688732438838041762871605100363782),(1061,1116994974383554617),(1062,91816133935174),(1063,1117021357562339383),(1064,12684034080),(1066,657601420891791393),(1067,1117005969499996217),(1068,129207784136843),(1070,66527366414392),(1071,96218408665131),(1072,129205167054990),(1073,9445723824183671455776),(1074,136352528539703),(1076,30790016745487),(1077,103915594293390),(1078,517946946456313882),(1079,1094503917571219669),(1083,1121530462734835865),(1084,9187505493132019597506),(1085,106665245892781),(1087,1116978477548183583),(1089,6973711533059362496566),(1090,113811735830663),(1091,1094478076094898330),(1092,7718273050),(1093,1094477526070509718),(1094,9445746397715736666272),(1095,1094477526070542490),(1097,140753327825109),(1098,58830046773327),(1099,133605831188693),(1100,1153058410180837545),(1101,17594266632217),(1102,1094498968359362743),(1103,100617461899411),(1104,247613398214211335395356065798),(1107,56630755057686),(1108,8412728726838417309849),(1110,571997214079711165617330774162),(1112,113259898847265),(1113,56825306493165181198278796),(1115,133606368092373),(1116,130304208887976),(1117,8191286724913870004363),(1119,53332488609824),(1120,8486524694388450672815),(1121,14564352146),(1122,134156727279763),(1124,73752592536779443454320793),(1125,30238717501469),(1126,1121529911972421813),(1128,59380608016463),(1129,48383209693209),(1130,1058452577609777184),(1132,12415631392),(1133,133605831123122),(1134,133605763948718),(1135,53332220174368),(1138,36574212369420678899073058),(1139,544998784011919439),(1140,2040030),(1141,1035927981598785704),(1142,355801414737510407),(1143,13282196224406635282504),(1144,48383209693215),(1145,32438948806687),(1147,75264266374178837206991042),(1148,53332488683545),(1149,56631359037514),(1151,11745411211),(1153,134702725243034),(1154,30238717501466),(1155,8929264587446643253417),(1157,56630755082319),(1158,8929061901822569136274),(1159,75264598415563367214678169),(1160,1121529913046130869),(1161,9445746397714729607313),(1162,1040455772629491847),(1165,824242854582894622),(1166,4746655844469714477678319724257484),(1167,12027736551604634632264),(1168,1026942225639629000),(1169,1153058410179797049),(1171,8634076139426088599690),(1172,1121529911972389045),(1174,15052993577442018426946),(1175,30238717501454),(1176,133606502310101),(1177,1153055660730712268),(1178,11745288327),(1180,2028448958170856148560897942634506),(1181,103366642786331),(1182,8633923006042299809964),(1183,9445746397714998075537),(1184,7674768860558251925646),(1187,8412728729586524954769),(1188,445884951620042758),(1189,282280554242631612774928891936),(1191,1026942224498704541),(1192,77379554490089513927573649),(1193,136905507045564),(1194,1094478076094660755),(1195,7158178971597904625810),(1196,544999332492271641),(1197,30226244899195719585644562),(1198,134697892724818),(1199,9187505488733100589209),(1201,30226724537062932370325538),(1202,9445849991503624765657),(1203,1324114369298489394),(1204,616563056637872149712663191697),(1205,66526963531801),(1208,8929075414271926919334),(1209,13724922589073961058388),(1211,1040432130579177622),(1212,51132592922694),(1213,1012659133566734209357168435218),(1214,8117414157133615882380),(1215,2454434036463710244688289382072386),(1217,127008761258150),(1218,5192861427202456941099802877436049),(1219,8670843515787280842784),(1220,1089975025887764626),(1221,8929066404872709161106),(1222,133605830910133),(1223,846779546028187787),(1224,15772115115),(1225,127005338452137),(1227,129208119345182),(1228,1121522763334852776),(1230,1153050711988592813),(1231,136903963140277),(1233,8412557571358463312011),(1234,17594266656782),(1235,96218677100583),(1236,842273747780214938),(1237,1153050711988478109),(1238,8412526041763293757582),(1239,9445854489604351516841),(1240,11745214503),(1241,4766938247725361725835215040094342),(1244,8929066404873044705419),(1245,129204361502859),(1246,1040432681274695830),(1247,7158124910807975280774),(1249,1040450824424702118),(1250,77380440032889740876775592),(1251,63779392413751),(1252,517946396499173414),(1253,9445849991503557386413),(1254,127008760782983),(1255,1099011914707984565),(1256,123708816973997),(1257,9187505471138766872729),(1258,123159127916625),(1259,136905506963668),(1260,1121529913650503862),(1261,1094475326912929942),(1262,48384014999583),(1263,53331616153614),(1264,127007485976711),(1265,9003105604188365086901),(1267,1026919682832433320),(1269,873801694353678509),(1270,7969808679346279465096),(1271,98967590600734),(1272,59380809195562),(1274,102816283992218),(1275,1040455772562309254),(1276,1094503917638443174),(1277,102816753819818),(1278,73146875099735434166681735),(1279,101716571013289),(1280,8523413620653266714646),(1281,1013426478417846350),(1283,1153055660730450092),(1284,517946396431958042),(1285,1013431976445845649),(1286,129207784399021),(1287,842269349196808334),(1288,73450656099160081296490635),(1289,1008908581582118970),(1290,58829241442374),(1291,517972787999858726),(1292,8486321992267675230262),(1294,101716571005070),(1295,8670987641421523443850),(1296,1058470170803527855),(1297,96218610016391),(1299,788210208870621214),(1300,788223404620783751),(1301,8412728724089973784721),(1302,1040438178831892512),(1303,8412566580757211185309),(1306,1053944579131539622),(1308,58829241442318),(1309,58830046748698),(1310,1153055110035054749),(1311,1094503917571219657),(1312,128104850071694),(1313,9187573052624927580329),(1314,102816485187731),(1315,9445777924010491969625),(1316,8634098645878145671337),(1317,127005338443918),(1318,136903963377845),(1319,1103511113872875695),(1320,846779546229506199),(1321,123159866613912),(1324,9445759907412623851688),(1325,77380440032864450968412310),(1326,752164363649351735),(1327,8191291231258517585946),(1329,1117019716348870822),(1330,134156727894237),(1332,932341339932188702),(1333,1117025763930816617),(1335,1116991675178483832),(1336,8671005664617467879563),(1337,1089994261569142806),(1338,58830449401898),(1341,7785570402),(1342,1004423675733491885),(1343,124806650757288),(1345,1026919682631073959),(1346,8486502173637977514081),(1347,1058452577677959343),(1348,1094477526137757831),(1350,66528171204630),(1351,481930245407465503),(1352,616562149832799962598647005329),(1354,75264598406567162405003416),(1355,113811198910599),(1356,8634004068082584567834),(1357,1040432681274720431),(1358,69823878640316744065187990),(1359,14942159969718018203654),(1361,133606165790750),(1362,66524144779289),(1363,517946396499173398),(1365,102816485359770),(1366,824254950418882710),(1368,1026919682631098536),(1369,1121524965713928361),(1370,136905507012792),(1371,1008919573410086987),(1372,73148276912643758413807648),(1373,1008905284121591904),(1377,102264782405655),(1378,100065758928919),(1380,30790016876575),(1381,124807254859944),(1382,32989040074777),(1383,5050921700596811045636193622966459),(1384,140754200338648),(1389,133603750527158),(1390,9150621011631749890144),(1392,544988886527975456),(1393,6863017558368784269427),(1394,9150625516330419536014),(1395,9150625516331694743727),(1396,56825417187140972093513867),(1398,59380607983693),(1399,129207784300683),(1401,113811198918795),(1402,129206509232267),(1403,1040455772562309263),(1404,113811198886023),(1405,65289410679054060817121425),(1406,1089999766508781594),(1408,53330340937759),(1411,5192861427203010442511651326632081),(1412,633894217187867473561049571473),(1413,133605830836370),(1414,11745411087),(1415,66497856892333821558685842),(1417,6457126067974921437199),(1418,8966158054153451397289),(1419,1153055110035316924),(1421,53331817357341),(1423,100063678767134),(1424,633894217187867487857183760529),(1426,136905506914492),(1428,8966176092742692946054),(1430,1747451635095265314),(1431,91812979466271),(1432,123159127375905),(1433,517972787932512298),(1435,8929061902373466005673),(1436,63228831457302),(1437,66524480462880),(1438,1116992773615460380),(1439,68915671624572380950904982),(1442,1360014),(1443,1163303),(1444,319503),(1445,936862535503691847),(1447,1058470171138973835),(1448,85771570896923),(1451,1121523314097250473),(1452,1049461873043996824),(1453,77380440032886443751178392),(1454,10200997911),(1455,100617059377294),(1457,1121518917258748057),(1458,10470162465),(1460,8928926755893415239707),(1461,436899745349500959),(1462,9445831968857704063144),(1463,136351656837177),(1464,7158165463545855164550),(1465,8412544060560386654376),(1467,1026924631440031898),(1468,65289410679062857111486612),(1469,8412557569709464420508),(1471,1116992767172804638),(1472,15571148995),(1473,53331481591834),(1479,837769589873172507),(1480,55617266144289887205113992),(1481,9187482970183999873193),(1483,265742616732360729),(1485,1121529913650028701),(1486,65288783476248604570755222),(1487,58639839069355527435075730),(1488,8264983604474263158880),(1489,50583038287903),(1490,106664037671058),(1493,9445854495651665453209),(1494,66527433596983),(1495,56631426146342),(1497,15503532199),(1500,128657893703713),(1501,75263491412736369298186390),(1502,63228495749175),(1503,9003105606937009922230),(1504,9003105606937009897652),(1506,15033630753),(1507,481938491744444445),(1508,58829375266827),(1509,9150620990736599302200),(1510,1094500065857601704),(1512,1094503367278297269),(1515,136903694672053),(1518,299615947693400735936191938592),(1520,8486204901976502370332),(1521,1121529913314574503),(1522,1103514962096447634),(1523,71032029768737871476441222),(1524,837753100084912186),(1525,702645111263797276),(1526,74961886975982336117243960),(1527,53328394559510),(1528,85771571437661),(1530,16376553667),(1531,1058448729051619497),(1532,9150625516330956480680),(1533,1008908579233275962),(1534,127005942538415),(1535,129204361732238),(1536,9150593965844059193433),(1537,468430992672759831),(1538,1117015865373171770),(1540,56631359037454),(1541,85772107784223),(1543,7674606730971398152332),(1544,55616380669045303061651592),(1545,129205167054863),(1546,113256207884318),(1547,1116992773347049504),(1548,102258473967645),(1550,73450656103665879947215002),(1551,73449401725068868234485894),(1552,123157785034785),(1553,8670987641421590651050),(1554,7158178969948368552070),(1555,8670879544034477555811),(1556,7158178969948300705824),(1558,128648162664478),(1559,106665245892778),(1561,10402545738),(1562,12215058455),(1563,66524144877590),(1566,837755294745616406),(1567,11409866894),(1568,73148535410284860999516305),(1570,8191291231262276198539),(1571,53331616178208),(1572,15503646887),(1573,10201784459),(1575,73146838206245638688153714),(1577,62569069307998211073687698),(1578,1121496924475957398),(1579,1040455772025577647),(1580,824258249557745814),(1581,1359887),(1582,8302039256846978121888),(1583,1116994972370288697),(1585,9150638968851158327395),(1586,8965991420966634496134),(1587,113262180548635),(1588,121503216164890),(1590,1044962122311254216),(1593,8264979100320919912480),(1596,127005875388566),(1597,1121502972125503657),(1598,1121523865665069209),(1599,15503655095),(1600,70730573000523566361731244),(1601,122059683815566),(1602,128656485195914),(1603,127008761233591),(1604,15503646890),(1605,12282290311),(1606,9150634526281876054182),(1610,113259563843727),(1611,819740897712529435),(1612,130307832889510),(1613,136351656124446),(1617,9150593980134220038176),(1618,15503646862),(1619,1058470170803470504),(1620,8375646064413279936594),(1621,7158160958848662446218),(1622,126456051843095),(1623,1392655),(1625,103916399427617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577759 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121c02a80b10121 0x2d40e882c50232 0x25c53a40b180f6 0x24408c82c503a2) (w 0x10544994091858e 0x2c42588a2b07aa 0x5742e380390fce 0x1ec02a809116ca)) (q (w 0x25e00382d7090e 0x12844b281fb1151 0x5ac5b2803b012e 0x1f9c02a809102ba) (w 0xb5c1688041013a 0x171c01c8007008a 0x121c014807b005e 0x3c40ef864e80ab))) (q (q (w 0x24632380db16ca 0xe5c22b8c0f018a 0x259429d8307061a 0x1f9c21584a10946) (w 0xb5c16880410986 0x171c01c8007008a 0x121c014807b005e 0x2445a88154812f)) (q (w 0x2462e38b650c8e 0x1c2058ccaf02b1 0x1c60588b7f145a 0x36c61a8b3f0105) (w 0x5740bb80710163 0xec08740b5890e 0x2622058c0db0162 0x43c08b80c1052e)))) (q (q (q (w 0x32cc03840c18076 0x24cc20a80b10182 0x2d42588a2b07aa 0x15415b80970122) (w 0xb1c16882d70082 0x1c3f38487008a 0xa4017809d00f6 0x30da017c5c70072)) (q (w 0x158c364821101e2 0x4c3588749113a 0xbdc00482f5001e 0x9e40d58026808b) (w 0x9e183823111b2 0x1eb410180b90589 0x20c45118393030a 0x9145b7808302ee))) (q (q (w 0xb1c017802905ce 0xb4402081c505ae 0x1562e38039000e 0x1c60788c9702ad) (w 0x104181802700a9 0xb1c2e3803905a2 0x562048c007005e 0x2dfc586807180e2)) (q (w 0x10401380910106 0xb5c2e3803905a2 0x1c014802f058e 0x2465f086a2804f) (w 0x2442c585db1679 0x288c0b0887f031e 0x10ac46e83d71062 0x5ac5b28a2b0962))))) (q (q (q (q (w 0xa43f3802702ba 0xb4402082d7005e 0x1594181830d000e 0x9e01c85c70b6a) (w 0x1a7c38a81611195 0x6fc048c38d1546 0x16bc32084b30c7e 0xc34013852d0a66)) (q (w 0xb4402082d7005e 0x1ec00385c70072 0x79c02a8206804f 0x14ec0c98bf50106) (w 0xb4402085af004e 0x1c01785c70072 0x454346855e812f 0x288c4ff82070f5a))) (q (q (w 0xec5fa81e71062 0x5ac5b288a90106 0x14ec5fa809702ba 0xb5c01787e70b5e) (w 0x171c01c82d10082 0x2a204bc027000e 0x5ac5b2810b0d62 0x9144548b78813b)) (q (w 0xa0c06180bd0192 0x163c02a81ce8163 0xb9c1418313007e 0xa41688041008a) (w 0x25c498809d058e 0x1c16b8027005e 0x2d62e380390fce 0x141c05a8b150489)))) (q (q (q (w 0x63c05885630c7e 0xb9c14183130f5a 0xa41688041008a 0x25c498809d058e) (w 0x1c16b8027005e 0x2c62e380390fce 0x91462582310f51 0x44c50880fa816b)) (q (w 0x22a4054803f0c9a 0x2c400580d9016a 0x11417382830626 0xb1c01482d10082) (w 0xbc04b8931013a 0x1f9c00382d7004e 0x269201fc5c70072 0x15459e8083161a))) (q (q (w 0xa0c01f8a8916fe 0x9c498809d05ce 0xe404b87e7008a 0xb1c00382d70b8e) (w 0x305a01fc029005e 0x32544ab40558326 0x2a404181e710c2 0xfc047855500aa)) (q (w 0x16d4498809d008a 0xa43f38487012e 0x10416b82c7005e 0x1c2e3803905a2) (w 0x29443d44027804e 0x3c438c403f8462 0x23e4c8800680ab 0x23c15e85551845)))))) (q (q (q (q (q (w 0x9c2dc8007090e 0x23e01785c70072 0xbc0138045185d 0x198204bc0070052) (w 0x14b404ec07b13e2 0x23c04b81d10b76 0x2a62e38039004e 0x1ec25980910c7d)) (q (w 0x288c63281870f0a 0xaec030893d0152 0x10402285bb0a5a 0xe401385b90aee) (w 0x1c017808f0b8e 0x62203dc0970052 0x11404181e51446 0xe42dc85770082))) (q (q (w 0x255404b80290b8e 0x9c03d82bf005e 0x25c0e8809d000e 0xe401385bb0a5a) (w 0x307a03dc08f0b8e 0x1ea40f7803f126a 0x23c022807b0462 0x9c2dc85770082)) (q (w 0x171c01c8029005e 0x8c426c4027800e 0x1c0138a7d0422 0x2c9402240298072) (w 0x27ac18080290b22 0xb542dd899d13a2 0x9c2e38039000e 0x171c2e180078106)))) (q (q (q (w 0x222449d854e804f 0x10f4334402987ca 0x93c4d6402f8d82 0xb2c159403990d6) (w 0x2ab4239403f823e 0xbdc179852a8083 0xce4304407b83ce 0x2b4412a8808811f)) (q (w 0x171459287fd00be 0x8cc05f87ec8123 0x2762408b16812f 0x2a639484b50e4d) (w 0x1262058ca190e29 0x1eb41c140b5886a 0x2461b980908173 0x243c3fe887916b5))) (q (q (w 0xc4a05ec56f0b8a 0x119205fc86f147e 0x3161f280c18252 0x35e35f83c90d09) (w 0x1daa06cc7e714b1 0x37e26684c714f6 0x40635d85dd0d79 0xf6a083c49914e5)) (q (w 0x17f436041098522 0x594360410b8d0e 0x2be4041410f8d0e 0x44e00289fc8223) (w 0x41208fc2931721 0x227458580c70186 0x22ec04141358462 0x6ce5a78082828f))))) (q (q (q (q (w 0x18c20dac0850105 0x1c4a341bf82c2 0x302c34d8b65038b 0x72634484710d26) (w 0x23c20e7c07d0105 0x3c421441df862a 0x7e6507808283df 0x2b920fdc8330105)) (q (w 0x13b20fec9cd0376 0x73428741ff991a 0x10d442e420186aa 0x84e07b81128407) (w 0x12aa111c42b13b9 0x2c2a11cc4ad0796 0x28ec3a54227844e 0x60c28a423b8ebe))) (q (q (w 0x1b42df424382fe 0x24fc51585e1081e 0x11fc2e38007095a 0x55405784648493) (w 0x1a41ba424f8246 0x966221810884ab 0x198a12dc43507b5 0x1d143b6825d838a)) (q (w 0x9ce06e810684bf 0x198c04281df0769 0x1d8421a82730772 0x1c04474877d04be) (w 0x10d446f41df81e2 0x97c12e876084bf 0x1d143b681df0eaa 0x77e474877d01ba)))) (q (q (q (w 0xf6a12ec0dd04bd 0x1d544f089b30506 0x171c3b0843504ba 0x1d140ef87170b86) (w 0x23a43be86bf01ba 0x10ac43141df8e02 0x1d842e3847f1416 0x261c40e866304b2)) (q (w 0x37438087450522 0x23a43be81df0d0a 0x1b9416f88e483bf 0x97616482598ed6) (w 0x13e412e8a870e55 0x97616387010e8a 0x1dd412e88e90ef9 0xaac135425d83be))) (q (q (w 0x9d608e86a084e7 0xa86018802b0c5d 0x1a12152c28705cd 0xa24148871701ee) (w 0xab621e88d28557 0x28d215ecc1302ad 0x35a161c195038e 0xa6c13d40d781fa)) (q (w 0xb344828716859b 0x96217ec15501b6 0x1afc17e877d14d6 0xb2410880d70d0a) (w 0x125206bc2b3056a 0x185217ec7611016 0x35a181c3e701d6 0x1d438b820d0372))))))) (q (q (q (q (q (q (w 0x1cac3808157120a 0x1a140208716860f 0x55406d80e301e2 0x1db40e8830703b2) (w 0x32bc0ab43078e02 0x1252183c307061f 0x10ac0a2831188ce 0x36c60880950126)) (q (w 0x1d840b483070232 0x18940668171000e 0x24e380808100fa 0x1c3b0816909f9) (w 0xc86094872a812b 0x1c3b08169060e 0x46413782110fb6 0x254380820d0346))) (q (q (w 0x1c3b08169060e 0x17d44d48320865f 0x254197871716be 0x5a418381190e02) (w 0x32aa04ac0070ec2 0x9ec2fa825115d2 0x1d143b68b5f0072 0x1c5a01cc1710e02)) (q (w 0x36c049803901e2 0x5a41838119012a 0x313a01cc0070ec2 0x36c0788717155a) (w 0x24e33180390e02 0x25608c88450641 0x70c128c4fd0419 0xe404980950bea)))) (q (q (q (w 0x1d840b483070e02 0xc1c13a8663000e 0xe6003876102d2 0x1df2049c5c10af1) (w 0x125455c842b17ae 0x144c3be40958ec2 0xbf213ac5c10126 0x5a416f827508ce)) (q (w 0x1d8416380390d0a 0x2da43954275800e 0x1df217ec2d105b2 0x1c5a197c09312d6) (w 0xcbc2338095159a 0x5a4183827505fa 0xe434280070ec2 0x9d62338862812b))) (q (q (w 0x170455c82910886 0x21a217ec6850ec2 0x1c5c07087cd050e 0x1d1417e877d18f6) (w 0x1c3b081690e02 0x2542fa80390d0a 0x1a84517872a8073 0x1c043b6811d0252)) (q (w 0x1c3b08169060e 0xc8204ac039032a 0x254380803913d6 0x1d840b483070e8a) (w 0xeac2954039800e 0x9343f640958416 0xe601c86be81c3 0x1dc03c824f0bad))))) (q (q (q (q (w 0x285404783611472 0xedc0328926811f 0x1734032878a849b 0x1f3c4a542fd9026) (w 0x6e42d187170506 0x10d43be85c505fa 0x68c1268347006a 0x23c3aa842b041a)) (q (w 0xfec23586bf0ef2 0xe406e8499092e 0x1c0437287430ed6 0x23c3aa80850416) (w 0x1dac3a186e50ef2 0x1afc23583fb0e02 0xe406e8499092e 0xacc0ef80d6811f))) (q (q (w 0x21840e8872b0252 0xe406e80850416 0x97415940d78e02 0x7440f3872b0252) (w 0x277a0efc0390e02 0x82c03a815708ba 0x23c06b875503be 0x37424b87010d7e)) (q (w 0x23a2047c6630072 0x37412d40d78072 0x6dc54241df8072 0x2a1212ecbfd04fe) (w 0xa0c5fe825d0556 0x1df401c870103be 0x11bc2a1825883bf 0x1c5c14482e70a86)))) (q (q (q (w 0x23c01c80dd03be 0x2a12047c0d70efa 0x3ea06bc1b70372 0x278400588ff0372) (w 0x23c2f387608017 0x9cc17340398072 0x10f4431408f82aa 0x11fc25540dd8522)) (q (w 0x11a423585f8836f 0x9661e6894083bf 0x1ad20b7c16f0cf5 0x1c48e425d8932) (w 0xaae2b1803884e7 0xe2183cb810e7d 0x21433243218fb2 0x1992199c20b065f))) (q (q (w 0x28e43bd43419062 0x3c458981588687 0xb1410887190d82 0x28a45374347911e) (w 0xd1c43f82d30cca 0x1eb436082c10df6 0xd063a482c50682 0xd0401c85dd0eed)) (q (w 0xea21a3c77b0422 0x218403a834d863a 0x1d5c1a38a2106b2 0xd0426083330eee) (w 0x46415e4341858a 0x24ba15ec6c110fe 0x6e438c86c110fe 0xd0453782d3040e)))))) (q (q (q (q (q (w 0x1d40f386fb0582 0x79c1a0899310c2 0x18d409782bc868f 0xd1c02d86650102) (w 0x20403e863480b7 0xd1e3168038857b 0x1d243b881c5021d 0x1d41a183c30ec6)) (q (w 0xd3e332805b0eae 0x17e444a83f50929 0x8c09385cb03be 0xefc1dd83a902ae) (w 0x1d1c03a834302b2 0xd8436086e90ede 0x29c3ab805b0ef6 0x8e1a78665057a))) (q (q (w 0x1a8c0ba82d70491 0x19943a48771134a 0x1d41a780230ec6 0x2552011c6c100b6) (w 0x8d43c2855d0b52 0x8e197802280b7 0x712053c47b04e5 0x5ac2ab81610d26)) (q (w 0x712124c47116ca 0x2d940b585570d62 0x45a124c24908e2 0x72e100850f0396) (w 0x80614f8a410b45 0xb9a139c0db02a9 0x2b2c43d405d80ba 0x169a15ec2f714fe)))) (q (q (q (w 0x214244432f81fe 0x6ec04143438106 0xd560ee8082869f 0x56a1abc1dd0fc5) (w 0xdbe56481291692 0xdd632381650c85 0xdde01c82310845 0xd8e093836308c9)) (q (w 0xe92181c1230605 0xa14027438992b6 0x12f4033404f8432 0xe361f686c080cf) (w 0xe2115c22b0071 0x15dc01c438f8ae6 0xe4e2ae80388723 0xe21cbc55b0071))) (q (q (w 0x12f401c43998abe 0xeee3d680388743 0xe21e5c5470985 0x15d401c43cd8ade) (w 0xf5e2a383f087ab 0xe2118c2310071 0x8cc01c4235846a 0xf663f980388467)) (q (w 0xe21f3c5470981 0x24a401c43ed9116 0xfd645b803887e3 0xe2138c2710071) (w 0x236c01c440f912e 0x105e3208038882b 0xe2218c5010071 0x151c486443b8f2e))))) (q (q (q (q (w 0x11162a389b88887 0x272a223c9550071 0x1f0c01c444b8a8e 0x115e4a9803888a7) (w 0xe21cec5470739 0x233401c446f956a 0x11de4c6803888e7 0xe223dc8c50071)) (q (w 0x2c9401c44819222 0x12763fe80388937 0xe224fcb0b0071 0x1f1401c44a193b2) (w 0x129652180388947 0xe2258cbbf0071 0xffc01c44bd9782 0x13065e8803887ff))) (q (q (w 0xe2261c54712e1 0x2f8c01c44d9952a 0x13c62a38b3689db 0xe227dc547120d) (w 0x12fc01c44ff8f0a 0x140660f8038897f 0xe2282cc1d0071 0x154c01c45079736)) (q (w 0x142e56d80388a13 0xe2289c88f0071 0x275c01c4527979a 0x14d65fa80388a63) (w 0x310229cc8110071 0x27e401c453b8a8e 0x154e4f180388a7b 0x2bf22aac8870071)))) (q (q (q (w 0x18c01c45578a8e 0x156e532803880c7 0xe22aecacf0071 0x41401c455f8f1a) (w 0x15862a3898a820b 0xe2273c54709cd 0x200401c402d805a 0xf3e2a383ce8ac7)) (q (w 0xe21b9c3730071 0x319401c456f939e 0x15ce51e80388ae3 0xe2022c0450071) (w 0x17cc01c405f80be 0x27604e80388aeb 0xe205ec0bd0071 0x2fc01c4227844e))) (q (q (w 0x37e2a380de817f 0x84a089c5470225 0x24401c42138a8e 0x2e605c80388123) (w 0x2f9204bc0970071 0x4d401c45778a8e 0x41e2a38106826b 0xe22a3cb290071)) (q (w 0x2eac01c405b80b6 0x15ee4ed80388af3 0x12aa01cc0670071 0x31742544067800e) (w 0x16062288afa8953 0x1a94344823f0d69 0x16162388c3d0d5a 0x29d22c7c46d0ec5)))))))) (q (q (q (q (q (q (q (w 0x30941604591896a 0x10ac2d04595888e 0x1d4c25a85148b2f 0x4e40a445a18ea2) (w 0x13e450b413992fa 0x16b60cb89988293 0x16c63908a130929 0x16ce39088df0e3d)) (q (w 0x16fe1cc85650b15 0x2aa2edc1c50c9d 0x176c355842b158a 0xca22edc7090e22) (w 0x49c0ab85e1809a 0x125419b81df0b96 0x2ac07580ef0932 0x1c3c1f581690bcf))) (q (q (w 0x1c3421587070d8e 0x4fa2edc6ab0bb6 0x4fe3848711038a 0x4fc33881650d55) (w 0x104c1a9413f8c9e 0x22a4254430d861a 0xf437b806f0132 0x1be1088398807b)) (q (w 0xe5a04cc3a10ab5 0x91400c435387ba 0x38c21e889b024e 0x1c1c363870f01fa) (w 0x2c1a00cc719027e 0x6435540fd82ea 0x5d44b48b090ce2 0x663888709000e)))) (q (q (q (w 0x193a209c8831045 0x16c200cc5c70032 0x1ab221ec72d17f6 0x1a8a2d8cac91392) (w 0x163e24b80b50b1e 0x29a20edc1db15e5 0x1d436c86cd0b4a 0x1c141b686aa8b4b)) (q (w 0x3c42a87348be7 0x140c29c45f58012 0x17ee1a289c28a73 0x18260b5847f1789) (w 0x171c00389130281 0x5062388b650c12 0x152a037c56500dd 0x247a1f0c3e10802))) (q (q (w 0x269c134461587ca 0x21b450482e103a2 0x134463646178432 0x237c386430b8616) (w 0xf2a312c13f0e16 0x7741e5435786ae 0x279c106820715ee 0x143c183462d8372)) (q (w 0x79c1e543078602 0x18b4267830a8c67 0x156431989148617 0xe4e10883928c5b) (w 0x20ba319c8851509 0x8de0cf8563046e 0x2f72035c5c500d5 0x1ac3b88c011036))))) (q (q (q (q (w 0x8dc04187d70ece 0x6740cc84cf033e 0x1d6c39b84d1098a 0xa0c571406b804e) (w 0x17143b880d70406 0x67c3eb87670b86 0x13440ce8199099e 0x1ae03580270eb6)) (q (w 0x125a11bc28904b5 0x23a43b8425b92c6 0x206c013875b046e 0x1ae013806b0e22) (w 0x119c40d8b6b13dd 0x67c03585c10fce 0x9c3ad819d0332 0x9f2035c0830e4a))) (q (q (w 0x1d3c04187d70b32 0x5b411b88df0e22 0x171434d87711802 0x16f43f382d70b82) (w 0x134c26884d5099e 0x67403580270eb6 0x1ae2338199033e 0x10ac60085c515a1)) (q (w 0x9c0ce8199033e 0x1ac013875b092a 0x1b62035c0271036 0x169c03f816d90aa) (w 0x666061878880ff 0xf4c0bb87af095d 0xc54212842b0c8e 0x67606d83dd0852)))) (q (q (q (w 0xc5462287810f7d 0xbd421284290856 0x1b04323806b07ba 0x3dc06d86b5150a) (w 0x6640ce419f9236 0x166407c4199833e 0x6660618199033b 0x10920cec0c30339)) (q (w 0x1e8c35a86c1086a 0x230c1f78407033a 0xf7406d85c1090e 0x29a4407419f8186) (w 0x20c0cf81990186 0x20c27e89be8333 0xbd406d819d01ee 0x3f20cec1990186))) (q (q (w 0xac24387af1186 0x3e45e2816b06ea 0xae03580c305ea 0x3dc36c81c50029) (w 0xbd40ce81690056 0xae03581990186 0x2c558863f044d 0x2d7c57981db1376)) (q (w 0x20f40358083010e 0x121c06183d707de 0x18fc24f400b8056 0x2c1d840f984ee) (w 0x2e0158083010e 0x19440b80f9041d 0x20c043800b06e2 0x2e06183d70056)))))) (q (q (q (q (q (w 0x20c015806515e5 0x2e015800b028e 0x36c18a83dd0851 0xc4088400b8016) (w 0x2e00580c301f6 0x52015c24d0411 0x1ac1894015810a 0x19603587de8063)) (q (w 0x1ed2061c06b1159 0x1ac43c40f980d6 0x46035801081fb 0x23da006c06b0019) (w 0x1ac4af414780d6 0x676035894e8333 0x28aa0cfc06b0dbd 0x1ac490420980d6))) (q (q (w 0x6c603581b084ef 0x2c8213ec06b1539 0x1ac23e431380d6 0xf5e0358b7686e3) (w 0x2ac21f7c06b16f5 0x1ac5b9440780d6 0x131603589a288fb 0x1bda267c06b0a09)) (q (w 0x1ac4e944d180d6 0x135603589ac89a7 0x28ba27ec06b0a4d 0x1ac0e2450580d6) (w 0x149e03587be838b 0x2a0a2b1c06b1901 0x1ac2ae464180d6 0x10603580408abb)))) (q (q (q (w 0x2612321c06b12d1 0x1ac05e464580d6 0x2fe03580be817b 0x29a11cc06b0471) (w 0x1ac18640a780d6 0xf6035803c861b 0xe5a035c06b0f3d 0x157431f464d8aca)) (q (w 0x10941ee83208abb 0xc86073826b0422 0xd1419080a50e19 0x102c0cc80310cf6) (w 0x11bc2cd82830856 0xe541e685c50e6a 0x3262052c49b08ae 0x140c018840f09ca))) (q (q (w 0x115c1ca8735014a 0xe241d340a58936 0x13dc27986ba8643 0x16340d1831509b6) (w 0x19a41458aa5055a 0x11ca017c583005e 0xab6444846107ba 0x4641568467133d)) (q (w 0xbb417580c0855b 0x7bc35740c18d5e 0x298a1a2c2ed05d2 0x11dc50689930c82) (w 0xe261d081e70942 0x29e24380a7094d 0x4121cac43b082d 0xba421480db1866))))) (q (q (q (q (w 0xd1438382ed05d6 0x414060871a820b 0xbb417785508183 0x83437841058182) (w 0x56403a84e30346 0x1abc0b482ef05d2 0xe9e06d873d0e66 0xe9c08282110f91)) (q (w 0x1c1c17782e90e7a 0x8442a84105868a 0x30606082ed05de 0x3043f680db04a1) (w 0x6e439986af02d2 0x41437883450e0e 0x4160dc8b0c8183 0x170c24386a70e5d))) (q (q (w 0xbb417582e90d5e 0x13ec5fc42e98182 0x3042e382e885d7 0x105411981848183) (w 0x13fc09942e9860a 0x18402b88b285db 0x1dc093815680af 0x2ac2b2892280c3)) (q (w 0x1ad2177c54f04d6 0x61a1a2c67b0efe 0x6c60f581e10362 0x78624a87930e41) (w 0x119c334838d11f1 0x1ac40b2867683d7 0xe9e0038bc4871b 0x24d41a1807f0115)))) (q (q (q (w 0x1c04188ff041a 0x73408b8115016e 0x6542e083d90b46 0x1fe1d3829f02ba) (w 0x149c045c0130be9 0x169c01d80850146 0x2de041815d0912 0xe9c03f8449089e)) (q (w 0x105c2ae82c280ff 0xf3423784490a6a 0x20c14f85c100be 0x16d40ce82dc822f) (w 0x2014298851d0b6e 0x11242288535040e 0x170402f83cd09da 0x129414f8195032e))) (q (q (w 0x30d208bc083022e 0x11ba0e6c0db04fe 0x51a161c4d91566 0x294c2fd84550816) (w 0xf3429a85c100be 0x45c00382c30386 0xb0e21d8530828f 0x17c16181470c7d)) (q (w 0x27fc13841478b82 0x51c449851d0612 0x170402f84030586 0x13b4103827085bb) (w 0x100c449851d05ba 0x51c05f82c30612 0x14d408b800714a6 0x81e2e0805f079a))))))) (q (q (q (q (q (q (w 0x27fc28e88510b6d 0xd4423782830106 0xb0c0a3820708aa 0x1fc2e0805f079a) (w 0x96a02fc007022e 0x63423680c105c6 0x45e1c5803080ff 0x124091801f0c1d)) (q (w 0x5640aa84290866 0x51e06083e50156 0x18fc1a882770a6d 0x11bc24e87d3017a) (w 0x17141e683730ab6 0x1244bc8600817b 0x22841d4845f08ca 0x3041f28439085e))) (q (q (w 0x60c5d786dc831b 0x2d4360418382fa 0x18409281de840f 0x30424c8495077e) (w 0x77c19c8a1484b7 0x1222138c0c1091a 0x71c3ff4277800e 0x24e216ec299135e)) (q (w 0x89457143098182 0x109c1cf8498844b 0x78c133842886a3 0xe2e22684d084cf) (w 0x282190c3b90641 0xf61e980a3007a 0x4da051c38b0471 0x28c25784ab08f2)))) (q (q (q (w 0x121c4a840a382e6 0x8e61e584f482e7 0x5c4036852707f1 0x3043254171810a) (w 0xe7e06085d48717 0x25fa1dfc0c10bad 0x30430143d98182 0xbfe06082fe87f3)) (q (w 0x17e2198c0c10661 0x3042e5440b8182 0x105e06085ce881f 0x75221dc0c112f5) (w 0x30409241d58182 0x4860608120824b 0x2f72226c0c1153d 0x30411f44558182))) (q (q (w 0x115e0608848847f 0x19ba237c0c11259 0x30400044798182 0x126e06089628003) (w 0x161209ec0c10279 0x3040ef44a18182 0x129606087dc83bf 0x9aa060c0c10bcd)) (q (w 0xb9a037c58b00de 0x1c50544a78f36 0x13660cb8a4889a3 0x11e226dc3910add) (w 0x19140b5416382c6 0x11e60ae847116ca 0x2ff2271cb6f05cd 0x13ee04184ed8536))))) (q (q (q (q (w 0x29d2281c1b904a1 0x324461451d83aa 0x32621883f1052a 0x11ba14ac8610105) (w 0x152421243f192f2 0xa2c073895904d6 0xcdc1bf80b28a63 0xd461a881588167)) (q (w 0x83a29aca230105 0x7a457784b3109a 0x242c2b2835283d3 0xd942f6420f8f4a) (w 0xac4131815486a7 0xd960f381bc84c7 0x1ac229bc50b030d 0x1b3410c826f01e2))) (q (q (w 0x61c17884f50346 0xbc427a45498316 0x152464387088abb 0x15260c382f10316) (w 0x315c0f983ff03d9 0xbc40c585490a6e 0x321a0f6c18705e6 0x7ce0c5818705e2)) (q (w 0xb4417883650c0d 0xffe233888886cb 0x7cc1b2818b01f1 0x62c0c3830105e2) (w 0x71c32040f983da 0x6f45c084f503b2 0x61c0c580f905e2 0x11207cc1f303da)))) (q (q (q (w 0x6f60ec81a100be 0x94c0de88f30d99 0x74415583970422 0x61c31082f50316) (w 0x5464141bd8106 0x1cc40418187037a 0x21432a4015830e 0x6f60c380830e62)) (q (w 0x3bc0758127077d 0x5640ab846b08de 0x17d40e3c4970932 0xec424383b90db2) (w 0x17fc0bd81bd076e 0x1cc431082f305e2 0x123c44441bd830e 0x7b60a8814f0156))) (q (q (w 0x17bc0ee84d30b45 0x184425a820d0e82 0x10cc3a483310c72 0x2d4234846b0856) (w 0x19dc0f684970932 0xee436c83e502ce 0xedc1d885c1090e 0x188400a81bd00ea)) (q (w 0xbc418085ff0e62 0x3e4311818705e6 0x10b445040158106 0xf9418186a70866) (w 0x1cd20dec31d0a52 0x17fc0bd81bd004e 0x3e43118015030e 0xcf43ea8428837b)))))) (q (q (q (q (q (w 0x1a2c18e88a70702 0x1c7403d863d13e2 0x5ec0e881530252 0x188c04181870bfe) (w 0x5403b807901f2 0xad410882aa82f7 0x3c4384855f0d9a 0x62c0e8817b02aa)) (q (w 0x1e40de818705ea 0x5ee0c386b1002a 0x219422780fb0229 0x704136803b0386) (w 0x1b241c6820d0346 0x4e207dc5f502ba 0x7dc0fa863d18d2 0x5404181dd03b2))) (q (q (w 0xb1c23f8b0e822b 0x18f209cc6cd0566 0x4e42af807b0b22 0x6fc08a81a101a2) (w 0x17d407d8b5f071a 0x3e4311801503a2 0x18840ae81870106 0x18840a8814f0caa)) (q (w 0x3ee03a818702f6 0x3ec3118c090029 0xd841a6411581f2 0x20c07d807b0c7a) (w 0x3e43118015030e 0x10ac2278bec802b 0xe3415984ab05c2 0x18841b6812902ba)))) (q (q (q (w 0x11fc2e380070d9a 0x54366803f0c62 0x3e407d81150e6a 0x26f200ac1d1030e) (w 0x4f4580403f81c2 0x30a203dc495092e 0x4644fa40e183b2 0x994253815681f3)) (q (w 0x1d442f40fb9692 0x132c46841159412 0x92c17341398992 0x2e4a09ec56d051a) (w 0x77a0a7c5c105ba 0xe9400f8339081e 0x184091845d0746 0x8645a4826e82f7))) (q (q (w 0x96c21f840a830f 0xc20d0c061024a 0x34420340d381a6 0x26c10581450076) (w 0x1a403e815d047a 0x20a01dc4710b4e 0x1e643ae406993c2 0x26e05d832680fb)) (q (w 0x2ee21582e510b9 0x2a9a0a2cc190d21 0x20a0dec86d05c2 0x171c0db41bf95de) (w 0x70e1c18082836f 0x20a0f6c4450105 0x311c0d041f581fe 0x8f600f83be83ef))))) (q (q (q (q (w 0x56403a89b104dd 0x48e091815484b7 0x99600e801f03c5 0x22245f4821101f1) (w 0x12343348b6b0b26 0x19ea07cc67b0922 0x119c304828d892e 0x15941a483cd01f2)) (q (w 0x152c25a88ee8567 0x18ac3d585bb0a5a 0x199c19889ab05b6 0xf94146846d08d6) (w 0x10b433e832b0b82 0xf3407c867b0866 0xacc0b785650692 0x3ac20e843a81f3))) (q (q (w 0xa410c8672851b 0x2faa014c6710b26 0x30d416b8155023a 0x2fa40b780290cd2) (w 0x53c338867b138e 0x8f2014c42b0692 0x48c0aa84290092 0x11bc3348c35038e)) (q (w 0xa4235848f091a 0x19ec335867d07ca 0xa62158349029e 0x20c03a8a1d148d) (w 0x1662e0815900b2 0x15f407c80290cfd 0xa61a48565079a 0x3e61f28ba30cd1)))) (q (q (q (w 0x21142db88b90581 0x46407c8be907ae 0x22642cf867b1112 0x10ac2e083490052) (w 0x29342f8867e81f3 0x3e20a7c5c11132 0xd24014814f08ce 0x2dac33440f98856)) (q (w 0x19ec014814f08ce 0x71e33983490856 0xaf4422840508e5 0x22640e3823d8ab6) (w 0x167c0a780f902de 0x10ac1a485c10052 0x3e626780828053 0x1ad20a7c4370051))) (q (q (w 0x71e0a780290dc6 0x46441684c50b0d 0x12242cc86b50792 0x71c39087350052) (w 0x108c35a41c7829e 0xb6e38682b3850e 0x39c390818702b1 0x84416d42dd8d6a)) (q (w 0x1c3414380e704d6 0xa40e3870d05ba 0x38c02c41c7829e 0xa40a781c70d6a) (w 0xf3411e4059978a 0x29431f41c7893a 0xb9c1638c730a0e 0x12741e682830ab6))))))))) (q (q (q (q (q (q (q (q (w 0x10ac2188abb06e6 0xd2402c805f0b82 0x2e5c35a40a5829e 0xa439080a50e1a) (w 0xf2435a40a5829e 0x8c455d89f50232 0xa421585c10862 0xd2402c805f029e)) (q (w 0x71c04842db814a 0x1c3411582b28123 0x46403a81f8838f 0x7e635a8345125e) (w 0xb6c38681c71576 0xa41a4805f014a 0x1c5e2814f00b2 0x2114481859e8053))) (q (q (w 0x7ac06e40598b82 0x150c08340a58d6a 0x38c05240dd8b1a 0x1704085829101ba) (w 0x1252052cbc50052 0x97206ec5c104ea 0x1402083c6b5182a 0xa4406e410b85ae)) (q (w 0x53e0b380290d82 0x71e36080e30f29 0x71c085c5990215 0x1b040718bef0d46) (w 0xa408487490912 0xa441bb4109814a 0x7ae0fe8082838f 0x11320e3c1c70d69)))) (q (q (q (w 0x1004212846101ca 0x396125856b07be 0x18ec07281c70e41 0xb9c12585d90bca) (w 0x1b5c05280290b16 0x4243b182910eb2 0x21443040e5978a 0x71e61480828213)) (q (w 0x39c037c4eb00dd 0x53c3b1870d0516 0x29607280a50052 0x292072c2d3099d) (w 0x2aa052c007178a 0x95c3ed40e78052 0x19c412289050232 0x39c3c986730216))) (q (q (w 0x2945f786670cee 0x364278808281cf 0x118433384671356 0x170433981291636) (w 0x20e2085c0a507ca 0x8bc13e8be70362 0x9ec085844b0b32 0x19dc2e08283039a)) (q (w 0x30d4052866901b6 0x294343802907b6 0x19ac33e85d08217 0x11c645866c829f) (w 0x9ec119814f081e 0x19ac141828f039a 0x3ac61a80db0d0e 0xf6c052866901de))))) (q (q (q (q (w 0x29434380290216 0x19ec0b7848901ce 0x39e00380a50cd2 0x5bc060c0c107d5) (w 0x19f401480070cf6 0x42e05286690cd6 0x174415a81d3081d 0x1e4c07580ef0bee)) (q (w 0x199c2ba86730252 0xa24122828f08da 0xa406e84950506 0x1a1c33b866b0cfa) (w 0x5bc33d810b0d06 0x29433480e7000e 0x1d3436980b2814b 0x7c1a884950932))) (q (q (w 0x10940aa81590092 0xa42fe40b3884e 0x3262e080c881bb 0x116c0f040e7814a) (w 0x27d2085c155084a 0x55408c810b0462 0x17c01480e709fa 0x3740718007014a)) (q (w 0x100c5ac859c829f 0x226c08c8059108a 0xa42e0810b08e6 0x1c052838f01c6) (w 0x7e438641b181ba 0x13f4085814f02ce 0x374071805f0362 0x3760038029014a)))) (q (q (q (w 0x53e12881a304d9 0x59e3ff81ab08f9 0x6ae51083ab10c1 0x77a0d8c03f0105) (w 0xfac19b86150bc6 0x1ad40e6c4950932 0x1adc1cd848703c3 0x37413b802909ae)) (q (w 0x1aec29486b283f3 0x7f601480dd03f2 0x84462a85ad13dd 0x4f441285931356) (w 0xc6c19886390c22 0x11ac23683eb0d12 0x36c61a846708d2 0xa42e080ab092a))) (q (q (w 0x1aec35b80a50b06 0x7f424386b507ca 0xdca09ec0dd03f2 0x7e605280290622) (w 0x15cc16382a50d1d 0x1254233846d0126 0x39c05280290b82 0x1ad40fc84fd0d6a)) (q (w 0x29409e805f090e 0x24e1d380dd04ee 0x77c06ecbc9081d 0x19f401480c0827b) (w 0x19a40b7867b0cd6 0x136c08541f98126 0x5bc01480e7186a 0xa6049866903f2)))))) (q (q (q (q (q (w 0x2d6c11e8b6b0ce5 0x17041e6837308ce 0x17c049816f0cf6 0xa433f80a503f2) (w 0x2940fc805f0cd2 0x20a014c0070126 0xeb462b40938a06 0x24c06d8ca9041a)) (q (w 0x24e04181b907ca 0xf2c20b81811401 0x7c19288610c1a 0x1d40248c050672) (w 0x24143e584290246 0x24c3f880f1125e 0xf941cd84d70106 0xdea049c4890fde))) (q (q (w 0xc2a052c92f0fea 0x140c06d8977007e 0x1892073c0290106 0x39c059810b81e2) (w 0x7e6052870c82df 0x41c04980e702de 0xd5c62b40e78126 0x1fb4106819f075a)) (q (w 0x20c0dc8977007e 0x7340fc403f8052 0x36c01f81e101be 0x39c1cd80df0156) (w 0xa2049c09309ae 0x1352073c09309f6 0x51a083c059141e 0x8340d1826f0302)))) (q (q (q (w 0x56403a8155171e 0x46403a81070f3a 0x135c041815502b2 0x170421586ed01ce) (w 0x12241cd80290126 0xca4309815682df 0x104c03841e19706 0x78408c8153171e)) (q (w 0x1b1c07780eb0a22 0xd7c22f407181e2 0x103c23781df02a7 0x1c438a8bc9077e) (w 0x3bc363870d0866 0x5bc20d80f101d6 0x1bb4244839b01be 0xa404185c10856))) (q (q (w 0x41a038c0e70126 0xfa439083790332 0xc7c18b818716ae 0x1cd43a5870d062a) (w 0x1d402486d70eb2 0x2cc21384250232 0xa4041815502b2 0x42c03880e70126)) (q (w 0x1c32059c07101ce 0x37c05580f1039a 0x39c03880b30736 0xb7c027407189ae) (w 0x1ffc07a8576809f 0x6e401f87a31536 0xa404185c10536 0x16c404289b0807f))))) (q (q (q (q (w 0x15942cf82830c8e 0x2ce2e086ad138e 0xf3a02cc2ad00b1 0x2cc02c89ef03b2) (w 0x10ac376803f0d56 0x1ad4244839b039a 0x20c2e080710d6e 0xfe04984d70052)) (q (w 0x203a038c29d1739 0x18bc11c4093810a 0x10a460281a3062a 0x3c44ee8ac9154e) (w 0x5a4049813f0fea 0xf942d38083010a 0xad2059c03f0912 0x7441088c210f3a))) (q (q (w 0x205c54d81690ffe 0xa4041829b0372 0x41c31683c481cf 0x10ac10c86ed1842) (w 0x4fc07889dd05de 0x11c42e080b301ce 0x169c0148083010a 0x2ce01f848907ca)) (q (w 0x2ef44e484f70de5 0x24c09f8c9b175a 0x308435a85a7043e 0x15a073c083065e) (w 0x2b8c261891b01a2 0xa6c0dc8817137a 0x54c23740578052 0xa142b6410b891e)))) (q (q (q (w 0xbec27a81a30b62 0x42c1f58615062a 0x189c31c860d096e 0x3cc2268417077e) (w 0x4ac09684b305de 0x185c5de89c70432 0x39c2c18057027e 0x1a9435a832f1842)) (q (w 0x21406f83e50166 0x20c2e084890736 0xfc2d3847109ae 0xa447f8caa807f) (w 0x189202bc1b9103e 0x3c405540b38fe2 0x21aa073cc050e0a 0x1992095c83b0756))) (q (q (w 0x8dc385412d816a 0x39c35641538eae 0xbcc00a852a81cf 0x61e004816f8026) (w 0x7f6014829709e1 0x135204ac1dd0129 0x6ac0fe8ca70756 0x2d3c0c380291956)) (q (w 0x10d43e586c083bb 0x326c1ed422f8fe2 0x1b1c0f042318d82 0x2ac07880eb01de) (w 0x39c11782310252 0x2540ee839b0a22 0x20c01f83e70912 0xc8c093800081cf))))))) (q (q (q (q (q (q (w 0x10a40aa812302b2 0x1c9c365870501e2 0x1aa11cc3e50d5a 0xa7c1b685a300ea) (w 0x1f2c01485c10dfa 0x122404a81dd16c6 0xa4041803f07ce 0x226414e89ee80d7)) (q (w 0x8642a785650b3e 0x7742e0806b0d56 0xf9c244809507ca 0x1ae0148083007e) (w 0x6641b585330a45 0x61c1cd823900d6 0x122404a81dd169e 0xa4041803f07ce))) (q (q (w 0x1f2c386406b81ce 0x77403586b50e42 0xfc1f38489012a 0x20c24481ab0106) (w 0x1772035c03f07ce 0x30043bd8c590422 0xa404181fd086a 0x3ac077840e81cf)) (q (w 0x3ac07783be830f 0x7340a38b8308de 0x39c06d8794847b 0x442d240e7886a) (w 0x36041800d09aa 0x8f212bc42b17ad 0x794199425d9792 0x94435a41e58c6a)))) (q (q (q (w 0x41a136c08301b6 0x5540ac811900ea 0x1b746568146820f 0xd7c205426f8d76) (w 0x994091840f1666 0x24bc1f28bc903a2 0xccc3bd86e901e2 0x1c52091c0df0fe2)) (q (w 0x277407586c7027a 0x10a44bc83e8827b 0x1dbc45f831d00f2 0x10cc21a87570dd2) (w 0x1260ac81550092 0x22fa13ac8df0ea1 0xf0c20e828d07e2 0x1243ab86e90ede))) (q (q (w 0xcc41234049886a 0xf1c10187a507c2 0x972123c4b50292 0xf943b987270252) (w 0x39a12ec6bb0dba 0xe6c06f825d04ae 0x22140fe803f001a 0x39e244806b0106)) (q (w 0x36c23380d918b1 0x3407380ab092a 0x20c0fe88850b82 0x372006c4890052) (w 0x2dac0ef80eb01de 0x1b043bd86e907ca 0x10cc21a8c050f2a 0x2a420e879281b3))))) (q (q (q (q (w 0x68c26f84e1104a 0xa6c2d18ae309ee 0xa42e0842b01b2 0x12241cd80df04ba) (w 0x340cd803f00d6 0xf9425a895c8153 0x119c2e0877b0be2 0x91c37080c081b3)) (q (w 0x37624a849906fe 0x37c06e82470d79 0x37624a849906fe 0xb342b282110b25) (w 0x364073c29b14b6 0x2ac24a80db01ba 0x170412e800d0152 0x37c1cd80290106))) (q (q (w 0x3601f806b0912 0x79414d805902cd 0x3d4055842b086a 0x20c442804101b6) (w 0x8445cf40418052 0x143416a85930602 0x1e8c2d188370aca 0x10ac21a83330536)) (q (w 0x7640ca80290b82 0x37407383328153 0x2a405580db039a 0x37c006804103b2) (w 0x20c2e084890736 0x36035803f0052 0x9e42ce825315c5 0x1d8c0d184f70536)))) (q (q (q (w 0xc7447381e309ba 0x1ffa020c0290b82 0x78c3b181a30536 0xa02054c31d11ce) (w 0xa6c24240d984da 0x3640d184e70f22 0x17742a582110aca 0x1d7c3ae882907ca)) (q (w 0xfc01485c1001a 0x1f3c394400d80d6 0x1b1c0c340d98e2a 0x2dac3c981df1792) (w 0x37c1f28239177a 0xe6c06c826f096a 0xfc035800d0912 0x20945de86ac81b3))) (q (q (w 0xf1c24c40dd8d56 0x37410280d881cf 0xfc244839b04de 0x1c8206cc00d00d6) (w 0x3643868829177a 0x366006806b007e 0x24bc08380750401 0x37601485c101e2)) (q (w 0x226427b8c03020d 0x41e21585c10b36 0x2c4083856514f5 0x10ac041812301ba) (w 0xa0c07089ee820f 0x152c2b2859f1132 0x209436083e500b2 0x10b421981070d62)))))) (q (q (q (q (q (w 0x20c2e0842b086a 0x1ac1cd826f01b2 0x16601f800d0912 0x40423482150935) (w 0x107c09e86a50d56 0x12641f5831b0646 0x9bc02c80ab092a 0xfc244839b01be)) (q (w 0x37202cc00d00d6 0x1ad41f281f90446 0x3406c80590e1a 0x2540ee400d8106) (w 0xfc1f380830912 0x10d43d1821e80b3 0x1ae01485c10856 0x9ec10f82830405))) (q (q (w 0x1ac05580db059a 0x12d42a582110aca 0x1f043cc83e50bba 0x3401f802900b2) (w 0x2a4020875e80d7 0x1063af80290e96 0x68c2428149043d 0x1d7400685c104f2)) (q (w 0x1ac02c875f007e 0x87c0d18148812b 0x20c04a829b041a 0xfc3ae800d0052) (w 0x159403580590ebe 0xf942ee854b0422 0x20c2d38041010a 0x20a43af875d001a)))) (q (q (q (w 0x10601f806b00b2 0x16610c82e3055d 0x74402c8a211841 0x2cc447d83590a56) (w 0x10409f83e70106 0x166006803f0f32 0x10d410189dd1935 0x1352035c13f043e)) (q (w 0xa42e080711132 0x149c1b58b4a80e3 0x10ac224819907d6 0x159406d8070812b) (w 0x170410c89c705de 0x6ac610407187ca 0xf94035809500e2 0x22c02c808517fe))) (q (q (w 0x20c3cc84710b4e 0x4fc0ae83e70052 0x16601f800d0082 0x27745e483bf0215) (w 0x99c610832301fe 0x17745de81810436 0x169c25a80df07ca 0x10409f80830f32)) (q (w 0xfc00680590f82 0x30843ce861680b3 0x16435a8041027e 0x169c0418489010a) (w 0xe1422f406b801a 0x103c1fe840b06be 0x17745e4854b0436 0x1ac084875f1052))))) (q (q (q (q (w 0xf94214831b0646 0x169c07884890156 0x10409f80830d6a 0x1d743ac86d7001a) (w 0x12a2006c03f00b2 0x10a4215814d07fe 0xfe1f2815d07d6 0xdb2006c0070019)) (q (w 0x1c145c7823d0bc2 0x1061f2833b0e1a 0x3c448281470f39 0xf9406f833b0082) (w 0x1664828a988083 0x1c3438281630d1d 0x554078870f0d8e 0x139451a406b80a6))) (q (q (w 0xe3c01c83950b3a 0x1cb201cc29d0af2 0x26f2038c7210daa 0x284c038829b04e6) (w 0x1c602980290106 0xa0c4de80db0941 0x1a64351843507b6 0xb2c02e40958106)) (q (w 0x28b204ac0950153 0x1c404a86970596 0x20c02981b9103e 0x1ac014808309da) (w 0x18fc57a818a80e3 0xa4c44f82270f7a 0x3660068029012b 0x1a8c06ec43508a9)))) (q (q (q (w 0x34054869d0d32 0x2a434b40e180a6 0x386029843d01c2 0x3407fc71d0179) (w 0x3434980bc820f 0x41c014829b0152 0x38414d805f09fa 0xa4041800d01b2)) (q (w 0x11444e240a980a6 0x36614e8579071e 0x122403880a900d5 0x1c614b8bfc80d7) (w 0x64411980f518f1 0x13f4442820d010e 0x6e440f8057001a 0x1c402bc0290106))) (q (q (w 0x252038c0290106 0x2560148083001a 0x1cb4054cc0508a9 0x3439087270e46) (w 0x82c45c85ba81c3 0x17045b58467020f 0x36c556836d00ea 0x42601480830f26)) (q (w 0x27401881710cb1 0x13f408487350906 0x17406d82c7155a 0x342e081290f26) (w 0x254014808301c2 0x176244806b00e2 0x13f4014829b01fd 0x25600680c900be)))))))) (q (q (q (q (q (q (w 0x13f45b5846706e5 0x17404a80c900be 0x256006848900e2 0xa6c04a87350179) (w 0x32402f84fd0052 0x34244807100ba 0x3014078806e80bb 0x34382872d1096)) (q (w 0x2dac233857280df 0x342e0806f03f2 0x27652586fc812b 0x2740ca886b020d) (w 0x1d40788b6b08ce 0x1bc1b6879303f2 0x1be04a80830b82 0xb641c880990981))) (q (q (w 0x25600685c10ae6 0x1be035805d00dd 0x1c1442580f1029d 0x115438c40998106) (w 0x1f2c04ec7130e1e 0x264037800d045e 0x1be02e81f900ba 0x342e0819b0071)) (q (w 0x14e201cc0290106 0xdcc241819d0332 0x13f404cc00d0052 0x17c28580c98072) (w 0x34035805d00de 0xa42e080d881c3 0x12c206cc00d00be 0x2f41e685070c7e)))) (q (q (q (w 0x13f407fc00d0a16 0x1bc02f80e101b2 0x176006806b00ba 0x89c65589bb0c7d) (w 0x1ae0068029113e 0x28431f82e90a4d 0x2ffc0ed820d00df 0x15c03584fd00da)) (q (w 0x1224041859916be 0x22c006824902ba 0x92202bc5a70686 0x149a035c05d012a) (w 0x52c05087e9061a 0xa8c036886b0286 0x30c0d78641019a 0x1ac4f0820b041a))) (q (q (w 0x9240ae84890106 0xa42d383430116 0x1422035c05d00ae 0x5a43c8815b1692) (w 0x4fc078821f001a 0x4a402b806b00fa 0x922035c05d1842 0x17c02e808b0192)) (q (w 0x702061c00d00d6 0x1b45ff81db00de 0x36427e820d0dea 0xd0c035805f0186) (w 0x57412485a70116 0x1224014808300ba 0x1c4244405d801a 0x1ad436084350462))))) (q (q (q (q (w 0x1adc22a406b80ba 0x10d4006806b0d76 0x1ae02e86b50d82 0x82c26c87d314fd) (w 0x15944cb8095097a 0x326c101858b00fa 0x9242d380570686 0x1704360843500d6)) (q (w 0x17435a800d0106 0x1a2201cc03900af 0xe44f7823f0132 0x1a9435886b70d6a) (w 0x15c02f805d0d5a 0xa6c05e4039801a 0xa406c89ef0d62 0x1a22035c00d00be))) (q (q (w 0x27bc035823f01fe 0x1adc35a803901b2 0x17c02e86ad0d4a 0x1a2a01cc00d00ae) (w 0x21c2af40578786 0xfb410687e301ea 0x3401481b90b32 0xe442a98b6c80bb)) (q (w 0x342e0847705a2 0x1b0446586a280d7 0x1b624a87f1086a 0x1ae01c819700d5) (w 0x82a021c1790085 0xfbc0ec82d500e6 0x832037c0830072 0x1b2038c0830686)))) (q (q (q (w 0xe4244805d17e2 0x6bc03882490106 0x1ae035806f0106 0xc9c2878c850761) (w 0xcb404481bb09e6 0xb3c183898f097e 0x1741c484d7032e 0x156425f406f801a)) (q (w 0xc1c27e81d905a6 0x1be03784d7001a 0x207c038ca970ae1 0x1224035806f035e) (w 0x1ae01c8083001a 0x139410680850085 0x230c2ce8005019e 0x15e41c7829d0016))) (q (q (w 0xe42e0847308ee 0x1ac006848900be 0xb0a005c0290106 0x3402f8091057a) (w 0xe4035800b0087 0x291446185788017 0x3401485c108e6 0xe40058043010f)) (q (w 0x20cc099400b80d6 0x293c1c18399018e 0x3423b822b0c7e 0x114c095863e8087) (w 0x23ac0ec800d026a 0x24627e806b83b2 0x18fa021c043001a 0x256006813517ee)))))) (q (q (q (q (q (w 0x201c06385af0731 0x1cc0c780b90776 0x79c43080890756 0x20cc00682f70c7e) (w 0x1140c740738086 0x2a5c0c74099801a 0x27205ec0830912 0x12341ee8b7f13ba)) (q (w 0x163c03682ab058e 0x11405e8235088e 0x254419807305da 0x3424482490086) (w 0x11600580390106 0xe404180430911 0x34022805f0087 0xb3c46040458016))) (q (q (w 0x1b600684770456 0xe400580450122 0x2e00684890106 0x218404481310171) (w 0x262039c2f70c7e 0x2c419805f152e 0x20c00680390912 0x1400985708017)) (q (w 0xe4022800d0016 0x39427e400b8106 0x232c34b4045801a 0x1ad401c805d0e1a) (w 0x20c244873508f2 0x1ba02ec00b0b82 0x20c01c8489010e 0x7642ac406f80ba)))) (q (q (q (w 0x1bc0228abb1742 0x122400580390106 0x20c02e807100ba 0x122400587350072) (w 0x2540fc4045801a 0x170423c804300be 0x122439a80390106 0x2c02286b5001a)) (q (w 0x12240358aba8087 0x176041803900da 0x7e41088415016d 0x1c3403980f104d6) (w 0x17c04a87f51066 0x1ad4022804300ba 0xa4041800d0912 0x9d2005c00b0072))) (q (q (w 0x17a44b3400d886a 0x12ec1df86288053 0x1e003800a8073 0x55a005c1270fa9) (w 0x2b840d04043820a 0x311c391872d0e0a 0x1760928270808b 0x40a022c0450e41)) (q (w 0x193c34781c5048a 0x1ae64a844280bf 0x1942036cc050181 0x1c52f406f838a) (w 0x23fc119818880e3 0x6e412880db0fda 0x20c0bd804280e7 0x1c841e188df092e))))) (q (q (q (q (w 0x21e39186cb0e3e 0x10e04181290085 0x85403f4087810e 0x10fc02282e704d6) (w 0x1cb4382884b0e42 0x1c8c36585b30e3e 0x12c09285d08113 0xad41b687930592)) (q (w 0x1ba438c82190562 0x97c048c1290ede 0x256043808902a6 0x4a404a89050e19) (w 0x25601380870112 0x71433980f11519 0x1cb438286510e3a 0x2de00c805e8133))) (q (q (w 0x29742ae40b981e2 0x2e417b870910ca 0x20a04cc0990f26 0x2e632880938126) (w 0x2141e58521102d 0x1944041809f05d6 0x10c05c8094817b 0x212c1ed87208173)) (q (w 0x135c02040c38e5a 0x10605c80950736 0x1c6204acc050185 0xf940f740c78f96) (w 0x10405c80988193 0x36c18484288083 0xbac2598ca907c2 0x5a43ac86d70106)))) (w 0x133 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2877845207782632013830),(3,223),(5,247613095872062435606000787462),(6,8486430081956931444768),(8,98967590600851),(10,94018043199622),(12,123707273224246),(17,1116995523670302840),(19,225),(20,30831298001219605057912866),(21,70730351734178520023482510),(22,842273745229897842),(23,83571004334110),(24,116561924391106),(28,34458297014635613919461382),(29,67707963254036169044877345),(30,557135586747643543626013876366),(31,8301971645118407778335),(32,9150625494336159350815),(33,1040432123196211231),(34,41210611589652313687993702061244145687),(36,614080523408473830799565914143),(39,4243228573493239423031),(41,102265050619931),(42,1116992771199328279),(43,58830785093711),(44,70729761325732531303342106),(45,1157549361598718066),(46,145657470359732989113769061128883440640010),(47,614086268721058380738397126687),(48,43432857034763),(49,999901933895303246),(50,1013423728632266905),(51,1153045214430691488),(52,15503843463),(53,510087517988444764503939342451),(54,41210611589632064955454061698110193695),(55,1013416581269758010),(56,936862531476668442),(57,571986937804393531105784102943),(61,2028481148540296019733353320390682),(62,126458870415393),(63,30226724537051936717176866),(65,174),(67,69823731151933646819295263),(68,5030592241109756834169253569757215),(69,15033983009),(70,91261612843030),(71,2176968032515577339926),(72,74960115971445020271312927),(73,127007486042257),(74,9150593969143264264224),(75,8523220017003292156018),(76,185596734829554356577554732053576027368500526263189514),(77,136355079921806),(78,614087779435304764047528214560),(79,1013423729169260689),(81,77379554490082366229553305),(82,74961665777159943141720095),(83,77379886572017986729279695),(84,41210611589633878860719362397476175904),(85,7718240278),(88,8634112154473641828406),(89,1117015866716110902),(90,66526963695648),(91,74961702724738565357879327),(93,119305132630049),(94,614088083253598541743832064058),(95,8671010165468115255410),(96,34760307099632875331649567),(97,74961665795221622866001952),(98,63226885136415),(99,9150404781666776383519),(100,63226616668191),(101,9150621010532305518689),(105,7527172408662136397973),(106,66527366496326),(107,8191178623677325320289),(110,4464625532826792239136),(111,942181),(115,53332220125216),(124,846779545558401138),(125,56523849355593576647745559),(126,1121520016837673154),(128,1053968764359819294),(129,32439351369757),(130,127005875363855),(135,136349643374625),(136,13892894855),(137,6863013050369096867955),(138,52896629445118894396358671),(139,8670987644720930898090),(143,55315034689386229911437448),(144,14351832620417824284678),(146,14351814606019314769930),(150,1116971878935298080),(154,124257364795506),(155,1013426478418354370),(156,6778789967),(159,12214255649),(160,14832336929),(162,102265050841121),(164,544998784011919398),(175,3062515341290358652942),(181,10470228001),(182,1008886590141939745),(183,1058470170333364358),(185,9445746396615620690065),(189,16617317571326751481730722625189306395),(193,15435685923),(194,873790146729820294),(196,873796743799586950),(198,2454456318477317125394549623111686),(201,129205167120553),(206,121509458231453),(207,98968060395688),(211,161631833481222),(212,3763586179589405425670),(216,127005875413142),(217,129207784562827),(218,13892722831),(219,1013431976445870237),(222,4243016879569996300310),(223,15772434571),(225,129205167079578),(226,123708078497937),(227,873801143456038944),(228,10469253148),(229,74961997971732838896312468),(230,34760380900124920478548000),(231,9731956875),(234,261232419095527430),(235,1843407),(240,19109802615010095679426152744003715078),(241,517972787932479526),(244,8670757922652933644358),(245,136354945843335),(246,842273196212314227),(248,1053944578930204810),(249,8523220014803664846982),(250,102814068252702),(251,20106601917391464307592502056025579543),(253,13893066891),(255,1117019716349010086),(257,66527366488120),(259,1116946039270801438),(260,1013426478418247825),(263,8338473319550704877647),(265,6863013050369298194547),(271,136354475212833),(272,1392782),(274,6863017558367844589683),(277,102816485367922),(278,1116994972370542650),(280,9150404769024338821150),(282,102816350888050),(283,66526963490848),(285,8634085146068742012954),(289,7248633891),(290,136351656902713),(292,1277985),(294,8634076139426088837262),(295,40684077965331),(298,8633995072431021236365),(300,7637875372410832822414),(301,6456608151267786874902),(305,18136064266755552825303066),(306,517972787932028935),(330,15772115086),(336,1058448728514551943),(340,8634112167667781189682),(341,124258908258418),(373,74961924229784845294100595),(382,579425459811472533093126094982),(383,1805998431794724936),(385,5301854227),(388,247613398214215838445227622410),(391,93460636098586),(393,77379554490089513055101073),(400,63170063802024917978988558),(404,7718125594),(409,1117006518786801784),(410,129205234262170),(413,7718191139),(415,517946396499173407),(416,74961887160650264221007992),(419,842266599142613106),(421,1153058407831904440),(422,56630151036942),(423,15503515783),(425,481939041500487691),(426,15772000427),(433,45085278593035),(436,103366643785875),(438,32437740757006),(439,265743168031678486),(440,75263934305757314929655965),(442,10201727009),(450,58830449516621),(451,12550758539),(453,1824024376250146892),(454,13087473697),(457,134155586125875),(462,77380403094342506097508467),(463,1823976541990764550),(464,129208120270962),(477,7158178972145177116786),(479,1841990940500246534),(485,15705333875),(490,16443416690),(492,299613529841761504478550949960),(493,544988887131815968),(496,63228496027733),(499,15436898419),(501,7718240326),(502,842273746773524594),(506,128657961689202),(508,1787984033285242952),(515,98967590625448),(516,117112015798416),(517,1747451636638908488),(518,927825091356778522),(519,1751918947952836614),(523,1769933346462318598),(553,846779546565165170),(555,2028387053913787259697558139781126),(567,1837523630058840140),(568,15033663521),(573,134150553231474),(576,1121520564311597170),(585,66526963794000),(589,3689785710090689871906),(591,124256760512626),(593,828762947018973298),(594,3689727158896883564578),(604,194621209362531),(605,194621209395299),(607,58639839069350577887559794),(616,123709554925713),(618,810744151738220686),(625,1116992772810178592),(632,6863017558368448749683),(637,136904701304985),(638,98967590600818),(639,124255217016946),(642,851283145655648413),(645,107214867447922),(649,842273747041992818),(653,12550774955),(654,32342381592346035103023110),(655,78617161973782),(658,129758144512187),(659,954878033860771985),(660,63228831531087),(664,544998782736457753),(666,11342585991),(669,69823066929528256861446259),(670,1058473471284396146),(675,8671010159418250674290),(682,846779546565034098),(683,1053955570220122138),(688,6899902032168378056819),(689,8633913996644156039340),(696,7158178969947428929650),(699,1103484175300837491),(701,824258247879999602),(704,75263048690874751508447377),(712,517972787932553258),(714,58639839069350577686233202),(715,1121530463204606041),(716,13893034119),(720,70730646877534465519370282),(723,15033565217),(728,837732756368056358),(735,7748434218219788238904),(742,8486502186836680622214),(744,213311967100962),(745,34458075482583139919085586),(749,119309226369078),(750,63229100089394),(751,581900129672843494267743715462),(761,837769589873180686),(770,3252597),(773,3285347),(777,262466865186225991416331493382),(793,69521425914555644511199329),(799,15705358563),(800,98967590600871),(801,75263934305749616066535569),(806,124258907758706),(814,122059751022787),(865,6973711533054597242934),(866,8670987639222433071242),(877,134698295418941),(890,52896887902251792209158279),(892,8670969627573977735313),(893,102816485294234),(961,9150593980134219923526),(963,6980165667),(967,30790016974879),(968,1117019166458323040),(969,32437740757014),(970,1116994970223124502),(974,1008908577555079195),(976,13892706439),(978,66528238952536),(979,1035930175721955355),(984,15839617219),(988,1392806),(995,66524144877606),(997,32439284269087),(1002,30226207992195121533763590),(1005,102816283861146),(1013,96218878451851),(1016,1117015865104736310),(1018,1117015865104793657),(1019,8301854576272678174774),(1030,13892706334),(1031,127005875363982),(1033,126457260597382),(1039,15503745190),(1040,66527366266918),(1044,8634112177563386011744),(1048,102816082436235),(1057,66527702081616),(1059,102816082665614),(1061,1116994974383554617),(1063,1117021357562339383),(1067,1117005969499996217),(1068,129207784136843),(1070,66527366414392),(1083,1121530462734835865),(1090,113811735830663),(1092,7718273050),(1094,9445746397715736666272),(1098,58830046773327),(1103,100617461899411),(1107,56630755057686),(1112,113259898847265),(1119,53332488609824),(1124,73752592536779443454320793),(1125,30238717501469),(1130,1058452577609777184),(1135,53332220174368),(1139,544998784011919439),(1142,355801414737510407),(1144,48383209693215),(1154,30238717501466),(1157,56630755082319),(1162,1040455772629491847),(1165,824242854582894622),(1171,8634076139426088599690),(1175,30238717501454),(1183,9445746397714998075537),(1188,445884951620042758),(1189,282280554242631612774928891936),(1209,13724922589073961058388),(1212,51132592922694),(1217,127008761258150),(1224,15772115115),(1225,127005338452137),(1227,129208119345182),(1234,17594266656782),(1252,517946396499173414),(1258,123159127916625),(1263,53331616153614),(1270,7969808679346279465096),(1272,59380809195562),(1275,1040455772562309254),(1277,102816753819818),(1281,1013426478417846350),(1283,1153055660730450092),(1284,517946396431958042),(1295,8670987641421523443850),(1299,788210208870621214),(1308,58829241442318),(1309,58830046748698),(1336,8671005664617467879563),(1338,58830449401898),(1346,8486502173637977514081),(1351,481930245407465503),(1352,616562149832799962598647005329),(1363,517946396499173398),(1365,102816485359770),(1371,1008919573410086987),(1373,1008905284121591904),(1377,102264782405655),(1380,30790016876575),(1381,124807254859944),(1390,9150621011631749890144),(1392,544988886527975456),(1394,9150625516330419536014),(1395,9150625516331694743727),(1398,59380607983693),(1423,100063678767134),(1430,1747451635095265314),(1431,91812979466271),(1432,123159127375905),(1436,63228831457302),(1437,66524480462880),(1438,1116992773615460380),(1442,1360014),(1443,1163303),(1444,319503),(1454,10200997911),(1455,100617059377294),(1458,10470162465),(1461,436899745349500959),(1463,136351656837177),(1464,7158165463545855164550),(1471,1116992767172804638),(1473,53331481591834),(1488,8264983604474263158880),(1490,106664037671058),(1494,66527433596983),(1497,15503532199),(1500,128657893703713),(1501,75263491412736369298186390),(1502,63228495749175),(1506,15033630753),(1507,481938491744444445),(1508,58829375266827),(1509,9150620990736599302200),(1535,129204361732238),(1541,85772107784223),(1546,113256207884318),(1552,123157785034785),(1554,7158178969948368552070),(1555,8670879544034477555811),(1558,128648162664478),(1559,106665245892778),(1562,12215058455),(1567,11409866894),(1572,15503646887),(1577,62569069307998211073687698),(1581,1359887),(1583,1116994972370288697),(1585,9150638968851158327395),(1587,113262180548635),(1596,127005875388566),(1598,1121523865665069209),(1599,15503655095),(1602,128656485195914),(1603,127008761233591),(1604,15503646890),(1605,12282290311),(1613,136351656124446),(1617,9150593980134220038176),(1618,15503646862),(1620,8375646064413279936594),(1623,1392655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577759 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x26409f80f10379 0xc0c232836306b6 0x30843ce83e51112 0x26602081691662) (w 0x2e632881c50ce5 0x13420740cf8e3a 0x10a40ad8619003e 0x154406d8475043a)) (q (w 0xbac2598ca907c2 0xf94232837d0676 0x5a404181291112 0x26406780d982c2) (w 0x6f2070c04102ca 0x3c40b280cf0252 0x10404c80e1027e 0x38604985a68133))) (q (q (w 0x39609f87f5067d 0x1040b48c2101c2 0x36405e40ff8132 0x2f6020809901fe) (w 0x194433981b50079 0x2dbc55340d98e3a 0x2140384107827e 0x4a4041810707a6)) (q (w 0x4fc07881c901b2 0x5840ae83e5017a 0x3fc04c804102ca 0x1c61d08ae68083) (w 0x9ac21f824100fd 0x1c8c46f804505ce 0x1c84382872d0d96 0x2d402a40459096)))) (q (q (q (w 0x2cb204cc7930786 0x1fd438682e7024a 0x1dc04c86d70eb2 0x21c022836d0f26) (w 0x1c2c3e5871e808b 0x1160138087008a 0x3c400c870900bd 0x71432b40198f26)) (q (w 0x6e440f807080bf 0x11a425240718106 0x22140394087878e 0x10402280830e3a) (w 0x1fc41ed40438086 0x174c3c740738e1a 0x194404f8359049e 0x212c04a82e70106))) (q (q (w 0x10439186cb0e0a 0x21a022c043008a 0x1b1c5b580b51706 0xa243fa828f0e1e) (w 0x1f2c03940878252 0x11402180c7010e 0x6602180450032 0x59438e80b91841)) (q (w 0x4140af40438032 0x2ee41b08a8f0106 0x1992022c1291662 0x1d240878073838a) (w 0x1c40138044810f 0x10e00c80410086 0x127c0d180050a8d 0x1fd413582111592))))) (q (q (q (q (w 0x3c402080270742 0xe12022c019027e 0x189c30f84750972 0x1dc1cf83bf07ee) (w 0xc0c0ad88ed151e 0x1e7436b8bb90476 0x92409d8b311842 0x33a038c13f01e2)) (q (w 0x10c022807102ca 0x135c020801902d2 0x213c5a38ac8812b 0x84421585be8133) (w 0x2a3c13581b707ba 0x57432b8b6f0cca 0x3c40b480710492 0x12b205cc007027e))) (q (q (w 0xfd423f850b0412 0x26405c80070b8e 0x254094815b00ea 0x9240ae84d700e2) (w 0x11409f80f10082 0x10e00c81690086 0x14f44c180d30395 0x62022c0bf0742)) (q (w 0x192038c04301c2 0x2560ae83750caa 0x2662e3847f02e5 0x6403880930129) (w 0x2cbc02240718086 0x169c3fa80830df2 0x5740138bc50116 0x10c0b480410492)))) (q (q (q (w 0x1c00c8071027e 0x146425982aa808b 0x2f240e9836707ba 0x85c564801d0002) (w 0x2ee40ad826b0422 0x30843ce86d70fea 0x24e09f80f102d2 0x194433980850079)) (q (w 0x2dbc1b7403d8e3a 0x28204ac13f01e2 0x27c042825904aa 0x57401e809507a6) (w 0x11404981650492 0x64021839b00e2 0x203a00cc0830082 0xa201ec1b900d6))) (q (q (w 0x115a020cb3b0592 0x10e0ac807700f2 0x2dc2022c0e51841 0x40a035c1b9044a) (w 0x1c608d82cb04c6 0x1c0a049c0070b85 0x5cc1ba4095910a 0x27e003815d0146)) (q (w 0x1682050cab70651 0x2843af40b993e2 0x2f600386328143 0x1c84365872300d9) (w 0x10fc2b4807e80db 0x212c0618b3b1796 0x44c065407f8e0a 0x1e5438c808301b6)))))) (q (q (q (q (q (w 0x1b4c06040bf800e 0x2fc06f843511be 0x1742061c019017f 0x31e63381210272) (w 0x84063811502ad 0x23c16481a302fa 0x2441448b3b0f8e 0x30c13082190106)) (q (w 0x242c18e818c8043 0x1e4c03c80eb07ca 0x1d8c3ae874b06da 0x6401086d70eb2) (w 0x6c07581e08043 0x1ba43ca812906da 0x1e1c24d40918736 0x1e9427c828f0ace))) (q (q (w 0x2d421a81cd07b6 0x246048839b01be 0x2d618a8b491041 0x314075837d0c25) (w 0xdb43c9801b1112 0xe6c048879d0dae 0x1b603685110042 0x22fc570843f07b1)) (q (w 0x24609c83c311be 0x2fe00c8261017d 0x8605f80210111 0x8400c85990195) (w 0x1fc3964089800e 0x203fc7230d96 0x3b40748a0903a6 0x1e5438c812906da)))) (q (q (q (w 0x205fc6e90ef6 0xedc0238359049e 0x1c03a839b124e 0x994062c3150187) (w 0x1b1c05885f301aa 0x1fc05f87150e26 0x1b4010839b0112 0x1fc05f82370032)) (q (w 0x1b4010839b0112 0xf8c20540218032 0xc641c2824f081e 0x8ec55b8353151e) (w 0x1d6436b875f0e96 0xae003802a80ff 0xc5401280c300fd 0x1d7406a836d0292))) (q (q (w 0x1d7c39086d70ec6 0x1b401088290f3a 0xa2402040218032 0x1d9436e87130432) (w 0x10605e8082804b 0x317a010c0270041 0x1b638e82e700de 0x197a03fc6db0b71)) (q (w 0x10ac42e4089838a 0xf0c0bd88be817b 0x1c8c24580a8817f 0x6401087270e5a) (w 0x1b4163807e8153 0x2a439085c708fe 0x14c00c872d0e4e 0x3c4047406d8252))))) (q (q (q (q (w 0x23e3fa870d00ff 0x2b0c06e806f0e41 0x55439387230e3a 0x6403680210e5a) (w 0x328c1ad846e80df 0x7143c183bf0ec6 0x1d5c332831d00ee 0x2a63a486e90ede)) (q (w 0x25406580730ec5 0x38c07586870152 0x1d240aa836d0036 0x1c62039c0070eee) (w 0x640398095920a 0x1a02039c06f00da 0x832044c75d0112 0x352054c00701ae))) (q (q (w 0x1b5c18e80770072 0x171c054875d0e96 0x3bc28880830b86 0x55c03a815501d6) (w 0x106c1074039800e 0x1d7c3ae874b151e 0x69c41040c78c7e 0x1cfc04440cf863a)) (q (w 0x105c2f580cf0113 0x98400c818300ee 0x55407580ef01c6 0x17c20640cf82ae) (w 0x2a406380cf0e62 0x55c03a80390106 0x1cc010801902aa 0x1c3201cc06d00de)))) (q (q (q (w 0x17e4828709016e 0x17c24589050165 0xe6036806f0072 0x10600c80730082) (w 0x20c5ff8b5f09f9 0x75c03a867b0af6 0x5540ab80e301b6 0x204c0238c8480bf)) (q (w 0x221406180010b9a 0x20c00380750736 0x3ac0ab801b0dae 0x10402f81d702aa) (w 0xe403680210032 0x241421a809c8083 0x1b40398021008f 0x912010c0190082))) (q (q (w 0x5dc327405f838a 0x30d4482808f0fee 0xe6c02081550042 0x86037806d0072) (w 0x63201cc0810105 0xc741818b3901de 0x21436240418a52 0x16642d38a710b9a)) (q (w 0x3bc0ad406d800e 0x11d430c840f04ca 0x17745e483e1043a 0x2cc4036875f1052) (w 0xca41ac837d0082 0xf9c0b080451112 0x87c390801900fa 0xf940b487590dae))))))) (q (q (q (q (q (q (w 0x840b4879d0042 0x319c59c87a6808b 0x544190406d829a 0xc0c294803f07f6) (w 0x1d5c18e88891672 0xfe06f86e90eee 0x840b481650111 0x60c020806f8032)) (q (w 0x114036803f01be 0x71201fc0190042 0xfc45886570e62 0x36201fc021008a) (w 0x4a4029816502ba 0x14e01f8021008a 0x171c032809f1815 0x280c32e406d82ba))) (q (q (w 0x119c03683050caa 0x14c003839b1112 0xfe0228021007e 0x1dc45384390fa9) (w 0x11941a6815100f2 0xd6c1c58972808b 0x189c230846307be 0x242a029c60b0c6e)) (q (w 0x25e4022838b08b2 0x14e18e862700a6 0x28ec1b089790089 0x14c25d4045863a) (w 0xc7427c80d5008a 0x5a43ac86d70e96 0x107c28f83b4808b 0xf62029c007062a)))) (q (q (q (w 0x25ca036c2f906fe 0x186c30283f90872 0xfdc036807388ea 0x1b627c846508c6) (w 0x1e606a8085184d 0x14e00380530766 0xf5417280bd1191 0x14c1e88527033a)) (q (w 0xc5403c405387ba 0x1e600383af0766 0xb941ec843910b9 0x1e41dc852707e6) (w 0x1b41ac805308c2 0x5a40b0851114e2 0xbfc30e4053800e 0x14bc576406d88ea))) (q (q (w 0x119423183f700e6 0x1f5400e882080e7 0x106c21c841902b6 0x7432687a4803b) (w 0x763ac86d707ba 0x1e621c842f00d9 0x1084200831b00d9 0x7423080790f4a)) (q (w 0x1d7c039835f06ce 0x9240b080530c7e 0x1d642d3808b178a 0x1f410f84f902d2) (w 0xfc02280210032 0x1e7410f801900fa 0x21c00ec02102d2 0x2ec0db403f8042))))) (q (q (q (q (w 0xfc124800702ba 0x76010801d00de 0x158a010c5c50125 0x2d7c26a403f8fd6) (w 0xa64278404597fe 0x1b6298867280a7 0x6940ac801f1041 0x1104073401f81da)) (q (w 0x55c02889de80df 0x3c0b7405180ee 0x2ce438f40778012 0x1f2c38e40798e4e) (w 0x21600384ae8103 0xeda043c0070769 0x1c4464089800e 0x27e003893e811f))) (q (q (w 0xdc2054c0070625 0x1c54240b7800e 0x30e00380ca8177 0x18a063c007124d) (w 0x1c5484063800e 0x33e00386428197 0x932069c00705f9 0x1c06b40d9800e)) (q (w 0x28e00380a281af 0x1cb2003c007036d 0x20a036c22d00da 0x264c04140df835a) (w 0x38e50f808281c3 0x20a072c8310105 0x177c04140e7908e 0x3be25f808281d7)))) (q (q (q (w 0x20a07fc53b0105 0x314c04141038a0a 0x41e5138082820b 0x20a084c6f50105) (w 0x25c041410b8426 0x43e1508082812f 0x20a089c3410105 0xccc04140238046)) (q (w 0x46e2b88082822b 0x20a06bc0d70105 0x2b940414121984a 0x4ae48a80828247) (w 0x20a098c5950105 0x7a4041413384b6 0xee01d80828277 0x20a01ec03d0105))) (q (q (w 0x14c0414045808a 0xae015808280a7 0x20a035c06b0105 0xbdc03b403f807e) (w 0x20e64d820280ef 0x1ad436086bb04c2 0x1344344413d803a 0x217432382cb0856)) (q (w 0x98464d86bb05ce 0x50e00e86ad027a 0x574003814100cd 0x1aec05e80078b8e) (w 0x4f40a182611936 0x7436040bd803a 0x153205ec021017a 0x1e209ec4cd098e)))))) (q (q (q (q (q (w 0x7145ae407981e2 0x13c03f8aa70c8e 0x5aa027c219027a 0x113c07e8375013e) (w 0xe3203fc5c5000e 0x1fe03f8007089e 0x1c740a280cf0ca1 0x10d4118409f82ba)) (q (w 0x6407ec6c10d6a 0x9c0a1c261017a 0xb240be8028828b 0x86409e82e71392) (w 0x15a40d485b08053 0x864135858b01e6 0x135c35a843501e7 0x1ab413086c1163e))) (q (q (w 0x2f400c86b70d4a 0x3cc2158006828f 0x1adc3528261163e 0x1b040a380f38d5a) (w 0x51405e801909ae 0x2f400c8996828b 0xe4c13440bd828a 0x2f20a2c58b0aca)) (q (w 0x6d411040bd8042 0x3c4099414b8b4e 0x53601081428267 0x1f461084b51779) (w 0x53605e814d1772 0x1dec3a980910ee5 0x943bb414f8ebe 0x5460eb814c804b)))) (q (q (q (w 0x54403cc0790d59 0x13e027814c82a3 0x172434080a30d39 0x1aec012828700e2) (w 0x96130873f0052 0x54402780810d61 0x1c60ba8098809f 0x53401285dd009d)) (q (w 0x10a012c1510432 0xaa408080f10306 0x5440128219027a 0x16443694025817a) (w 0x194036404382fe 0x13e0ae871d013e 0x864080807f0039 0x402027c0bd009e))) (q (q (w 0x1fc10c80bd003a 0x940a6804f00f2 0x9400c86ac804b 0x6464d404f8042) (w 0x8426b802904c2 0x1b02014c025009e 0x51a00cc01901e6 0x1fc00c404f8042)) (q (w 0xa401284d7009e 0x1aec041821e8033 0x305410340258d6a 0x145425981448053) (w 0x8845a281d10346 0x1b60da804f8a7e 0x1e603a8c2d13bd 0x10d40368b31009e))))) (q (q (q (q (w 0x1ad410f8c9b175a 0x645dc82610b4e 0x8400e80bd0286 0x16640614019804e) (w 0x6435586b5009f 0x20345a2406d803a 0x1b400c86ab1892 0x128a036c021003a)) (q (w 0x34c063407f8536 0x9c03640818442 0x20e0da8b4480db 0x1941ba807102d5) (w 0xa435a406582ba 0xa6010806d003a 0x31e40d880ff033d 0xf6624806d007a))) (q (q (w 0x30fa014c0270051 0x35c084804503e2 0x47c0028003020e 0x6409f80f7006e) (w 0x11c42d380c302ba 0x6409f86b5178a 0x9c00e86c10052 0x1ac14b803c808b)) (q (w 0x6409f810b1236 0x1b462480ff0076 0xa45e28019027e 0x30542498467132e) (w 0x329201dc6b500da 0x6409f86b300f2 0xec014806d003a 0x11400e86c10d6a)))) (q (q (q (w 0xee00e8647004e 0xc7401ec1cf0275 0xd5408b404580fa 0x227c0088bbb0b02) (w 0x1140b680f5019a 0xa6c2388b3102ba 0x42c02983e700da 0x2f1400c813f0076)) (q (w 0x165c45340458052 0x89427b80db0aee 0x68c26e827f04f2 0x1145dc81e3096a) (w 0x2cc418e8bc50536 0x4fc01d806d00fa 0x9fa022c0190052 0x5b2029c0f71916))) (q (q (w 0xa6c029807f007a 0x120401f403d978a 0x2f1414d805302da 0x2cc418e803d0c7e) (w 0x6409f806d00fa 0xa6c02284a30052 0x64014813f178a 0x1044065403d8076)) (q (w 0x5ac22788770152 0xf401fc5c9019e 0xa409f803b02ba 0x23c018403d8032) (w 0x113c14d84090696 0x2d941ba85c9016e 0xec0ae806d0b4e 0xc600c8029027e)))))))) (q (q (q (q (q (q (q (w 0x2f1401884fb0079 0xec00c8029027e 0xec0ae8031007e 0xc600c8029027e) (w 0x15143a0852d0f61 0x13dc1dc84671476 0x31f42e4808500ce 0xe3400e8129089e)) (q (w 0x4fc0ae808b0d62 0x1cc438e80190052 0xa9c00cc03100da 0xa6497864e803b) (w 0x62018c075036a 0x8ac00c403b8452 0xfe4c88018807b 0x62022c3bb0031))) (q (q (w 0x4bc00c40538576 0x1ae160801880cf 0x62036c2bf0031 0xb1400c407185ae) (w 0x1fe28d801880f3 0x62042c3870031 0xadc00c408b846a 0x26616a8018811f)) (q (w 0x6204fc2b90031 0xfb400c40a383f6 0x2f63618018816f 0x62065c3470031) (w 0x740ea40cd83da 0x34e6178018819f 0x6206bc0e30031 0x114c00c40db93f6)))) (q (q (q (w 0x3ce555801881c7 0x6207ac3690031 0x39c00c40e581ca 0x3de5d0801881cf) (w 0x62075c0eb0031 0x71c00c40ef81de 0x3e607c801881ff 0x62080c5130031)) (q (w 0x70c00c4107866a 0x40e08180188213 0x62085c01d1295 0x155400c41178a4a) (w 0x4a614a8018823f 0x62097c8d50031 0x2b2c00c406380c6 0x4f62b080188277))) (q (q (w 0x62016c02d0031 0x64c00c414383ea 0x4d609a8018828b 0x62087c10f0031) (w 0x44c00c405b80b6 0x51e37d80188227 0x62011c0230031 0x48400c411b8236)) (q (w 0x4c609880188243 0x6200ec01d0a39 0x3ec00c414d8fb6 0x2bc05885508033) (w 0x33a056c0e9015a 0x464187404b8096 0x20e0d18082815f 0x1dda067c7f505cd))))) (q (q (q (q (w 0x16ac04940fb98c6 0x41e1f38107022e 0x334040803101f9 0xd40634031820e) (w 0x20201ac7a10222 0xd401885a7036a 0x215a018c107019a 0x2dfc1738b3d178e)) (q (w 0x53c1638071019e 0x2cc09980fc806b 0x35c01a806d0422 0x20601880cd07ce) (w 0x2ee4598859100f9 0xc406b81d10102 0xd2040c0cd07ce 0x204035807108e2))) (q (q (w 0xf9c066803101ae 0xd608e807a8063 0x1b1c387868f017a 0xb1c0388b3b16fe) (w 0x10d4478809c80f7 0x14d40638647062a 0x1ec09880f90f42 0xd2040c03f0146)) (q (w 0xb1c03886a308da 0x199201ac6e90ede 0xd409880f90a6a 0x3e201ac0810d82) (w 0x169c08d80710a6a 0x20c32c408188e2 0x1d6436b87f50216 0xc404080350e1a)))) (q (q (q (w 0x26406f8640806b 0x1ac03c8189020a 0x28c01a80cb028e 0x7dc04640358062) (w 0x1924327865b0cae 0x3e406f85350c8e 0xc4037807b0262 0x1740aa4083806a)) (q (w 0x1d5c02880bf117e 0x1ba436087191946 0xd40a780830ede 0x15c03e4083807e) (w 0xd40418bb91662 0x92c4a44083807e 0x33c00f8061049e 0x2363ae87630e1a))) (q (q (w 0x2adc28c8add0102 0x20c35a874b0ebe 0xd401881d1007e 0x11c403d81128063) (w 0x33c018806b00e2 0x1ac163807108e2 0x4e43a640318062 0x35400d80c4806b)) (q (w 0x1c4c058815702aa 0x46411b86c70d56 0xc540f1406b807e 0x1dec0aa80c70032) (w 0x1b0401187770e32 0x14c051811900d6 0x15200cc03f0062 0x46407e8155008e)))))) (q (q (q (q (q (w 0x36200cc0190062 0x23c40ad831500ea 0x9421a803f01e2 0x46400c813f043e) (w 0x1d409440198062 0x34a023c157004b 0x6408a805580f6 0x11e08c804680d7)) (q (w 0x6600c814b00d5 0x1ae38985910e15 0x125c2b284670b79 0x14b429f85410b12) (w 0x16443ab40718512 0x2e403580710eee 0x74401f809f029e 0x35a035c0190062))) (q (q (w 0x2b400e408390b2 0x3ec0aa80ed00a2 0x15436087190eae 0x20c0358119029e) (w 0x156018801907ce 0x215c14480910e25 0x4a2035c511025e 0x1ae00c806b0046)) (q (w 0x494000835d0815 0x145c1ed804d087e 0x1c414480e90486 0x3a4025801b00de) (w 0x37438940018036 0xd40aa81570002 0x305403888428003 0x1ec00086ab0d76)))) (q (q (q (w 0x14402e4001829e 0x328c3ab8155117e 0x437486c10e32 0x15400c814f006a) (w 0x6018811900d6 0x10d418e88f10285 0x87c03e8b310b4e 0x600c8001027e)) (q (w 0x1d409480b5018d 0x1d8c35a811902ae 0x401880a30eba 0x43c06d810c8033) (w 0x10ac4f6401b807e 0x6c063885d0066 0xdc29a8abb01a2 0x1fd407b81b501ce))) (q (q (w 0x1d8c5e284710b4e 0xc4051801902ba 0x7200cc0010eba 0x93c0308add011a) (w 0x1c343af8ab7003e 0x11c3a5875d0ec6 0x2adc02080728037 0x3dc01c81290ebe)) (q (w 0x46423885a702c2 0x1b5c3ac875d0d6a 0x1e4400c801b0e96 0xc400086b50ec6) (w 0x93c00e40018042 0x166405d81148033 0x35c00180c28037 0x2692001c03f0036))))) (q (q (q (q (w 0x3dc2388697004a 0x42cc81b301d6 0x35a00dc6b507ce 0xf9c001801b037e) (w 0x4ec04140038002 0x4040a280e30736 0x401f800300c6 0xac0da86588007)) (q (w 0x3540a483150346 0x1d743b188290ebe 0x6e0008003009e 0xd402180490181) (w 0x14400c400d801a 0x343ab80fb06c2 0x1aca006c0c3002e 0x3435d86c111ce))) (q (q (w 0x239c10f400d829e 0x345dc807d1662 0x3600d80030002 0x1b5c3b180410e95) (w 0x3435a875d0eb2 0xc31f81350036 0x3d2000c0210002 0x191a001c0110132)) (q (w 0x17c173400d8052 0x1b4008c2c709c6 0x1d40da800c802f 0x60138000801b) (w 0x6612480671749 0x1fc0908535080d 0x765d98b448037 0xfac59e88cb0fe1)))) (q (q (q (w 0x36418a801d0206 0x3f4163800d05ce 0xfac06487f0803b 0x42400e806c803f) (w 0x7c18a80d8803b 0x742d38143036a 0x5c00ec1090002 0x13ba00bc01d00ca)) (q (w 0xcb43d080870136 0x345a2401d869e 0x1b409d8bb3004b 0x4040809300b6) (w 0x9427480d88053 0x9c014400d801a 0x400b80690242 0x3f462d892e802f))) (q (q (w 0x3cc2038bb30166 0x4400b807f0002 0x534238401180da 0x5ac0548b64802f) (w 0x5c2e3814d0282 0x482008c0790022 0xfc1e580010256 0x3f418a801e802f)) (q (w 0x23c1ce85c709ea 0x101c5d9803f0796 0x1fc00880170076 0x7ac09040178002) (w 0x7e01f83cb0002 0xec2038bb313ed 0x1fc000801f000a 0x5c002c03f0796))))))) (q (q (q (q (q (w 0x6d409140178022 0x19420385a71766 0x400f80050076 0xfc1e5801100fe) (w 0x4b40524005802e 0x9c4ea86470166 0x5c01385a6802f 0xf404580690036)) (q (w 0x40428005008a 0x38400140058022 0x1409e81470002 0x8443e3864e8007) (w 0x3940d180230022 0x1ee41a781850442 0xc00280cb0002 0x1c343f881cc8007))) (q (q (w 0x176a002c9050e1e 0x15fc09b80a7120a 0x135c00285c7140e 0x71401740118736) (w 0x4435580fd0c8e 0xfc04f807f0232 0x1b02008c0010006 0xc08c8011012a)) (q (w 0x171c00280fc8023 0xe6c00884d7073a 0x27c03f81190002 0x155a002c03f0006) (w 0xc08c800500b2 0x1942384005807e 0x400e812100ce 0x282008c03f0796)))) (q (q (q (w 0x5a4055842b000e 0x4408c855701e2 0xfc0018005027e 0x13fc01f800c800b) (w 0x1400180690242 0x241407e40078002 0xc08c80270166 0x3bc1244007800e)) (q (w 0x127a006c00100d2 0x2cc40338a750966 0x3401382491772 0xc029809f03a2) (w 0x1601f8005000e 0xc0578c9b01fd 0x640014007800a 0x31fa001c007000a))) (q (q (w 0x1ee2002cc4903fe 0x1462483cb007e 0x11ea002c0010006 0x2d1401681f30b52) (w 0x312405b8093023e 0xb45a24007810a 0x214003809703e6 0xc62480051912)) (q (w 0xbdc000c0210002 0x1600480008007 0x2003c2f10001 0x4c0004009801e) (w 0x3e1798000801b 0x2008c6cf0001 0x3400a40138e72 0x1092002c009000a))))) (q (q (w 0xc24005889507f6 0x49c1e083bd063e 0xd840ad8a390752 0x4c008830301e2) (w 0x321c3a08709195e 0x439886b100ee 0xe0018007000a 0x1cfc39880570e69)) (q (w 0x403b87410006 0x1c0448003804e 0x6d40014005801e 0x19540004003800a) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h24 h31 h32 h43 h45 h55 h56 h59 h61 h79 h95 h107 h109 h119 h123 h125 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have good : Claims4 f s2577759 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1126 u88 88),(R u34 Z2134 34),Z3632⟩,⟨Z332,(R (R Z1393 u95 95) u123 123),(R u126 Z2374 126),Z3934⟩,⟨Z575,(R u98 Z1730 98),(R Z2671 u20 20),(R Z4031 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1917 34),Z3015,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u1 Z102 1),Z1260,(R (R (R (R u43 Z2191 43) u47 47) u59 59) u171 171),Z3756⟩,⟨(R Z403 u88 88),(R Z1441 u96 96),Z2466,Z3958⟩,⟨Z630,Z1765,Z2745,Z4056⟩,⟨(R u82 (R Z916 u66 66) 82),Z1971,(R Z3121 u123 123),(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1293 18),Z2240,Z3868⟩,⟨(R u65 Z446 65),(R (R Z1497 u95 95) u125 125),Z2538,(R Z3979 u79 79)⟩,⟨Z704,(R u34 Z1813 34),(R u56 (R u24 Z2875 24) 56),Z4094⟩,⟨Z967,(R u56 Z2017 56),(R u127 Z3251 127),Z967⟩⟩,⟨⟨(R u65 Z237 65),Z1341,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R Z3913 u8 8)⟩,⟨Z518,(R u32 Z1618 32),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4007⟩,⟨(R u32 Z780 32),(R u45 Z1866 45),(R Z2962 u123 123),Z4138⟩,⟨Z1058,(R u43 Z2067 43),Z3491,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1178 u88 88) u119 119),(R u98 Z2152 98),Z3641⟩,⟨Z345,(R u32 Z1401 32),(R (R (R Z2430 u79 79) u107 107) u109 109),(R Z3940 u79 79)⟩,⟨Z607,(R u98 Z1736 98),Z2693,Z4037⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1936 98),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1267,(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),Z3774⟩,⟨(R u1 Z411 1),Z1452,Z2483,(R (R Z3963 u23 23) u79 79)⟩,⟨(R u45 Z634 45),Z1779,(R Z2751 u125 125),Z4060⟩,⟨(R (R Z940 u20 20) u23 23),(R (R (R Z1984 u47 47) u55 55) u167 167),(R u126 Z3216 126),(R (R Z940 u20 20) u23 23)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1305 18),Z2265,(R Z3898 u8 8)⟩,⟨(R u65 Z452 65),(R u32 Z1501 32),(R u34 (R u18 Z2557 18) 34),Z3984⟩,⟨Z721,(R u98 Z1829 98),Z2922,Z4100⟩,⟨(R u82 Z1010 82),(R Z2033 u8 8),(R u127 Z3296 127),(R u82 Z1010 82)⟩⟩,⟨⟨Z275,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u45 Z2330 45),(R Z3919 u79 79)⟩,⟨Z524,(R u34 (R u1 Z1663 1) 34),Z2636,Z4013⟩,⟨(R u32 Z787 32),Z1875,Z2969,Z4144⟩,⟨Z1065,(R u43 Z2080 43),Z3498,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1235,(R u98 Z2160 98),Z3661⟩,⟨(R Z352 u79 79),(R u32 Z1413 32),Z2453,Z3945⟩,⟨Z614,(R u98 Z1742 98),Z2700,Z4043⟩,⟨(R u82 Z902 82),(R u98 Z1943 98),Z3110,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1274,(R u43 Z2227 43),Z3823⟩,⟨(R u1 Z423 1),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2487,(R Z3968 u79 79)⟩,⟨Z652,(R Z1796 u107 107),(R (R Z2778 u22 22) u62 62),Z4080⟩,⟨Z951,(R Z2007 u119 119),(R u126 Z3222 126),Z951⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1322 82),Z2269,(R Z3902 u8 8)⟩,⟨Z497,(R u126 Z1533 126),(R u98 (R u82 Z2583 82) 98),Z3992⟩,⟨Z729,(R u98 Z1839 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4108⟩,⟨Z1023,Z2044,Z3321,Z1023⟩⟩,⟨⟨(R Z296 u66 66),Z1369,Z2342,Z3923⟩,⟨(R u43 Z531 43),(R u98 (R u65 Z1689 65) 98),(R Z2644 u123 123),(R Z4020 u23 23)⟩,⟨Z814,Z1894,Z2994,Z4150⟩,⟨Z1074,(R (R Z2116 u107 107) u109 109),Z3517,Z1074⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1248,(R u43 Z2172 43),Z3742⟩,⟨Z392,Z1429,(R (R (R Z2460 u47 47) u64 64) u176 176),Z3953⟩,⟨Z618,Z1752,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4048⟩,⟨(R u82 Z909 82),Z1955,Z3115,(R u82 Z909 82)⟩⟩,⟨⟨Z176,Z1285,(R u43 Z2231 43),Z3848⟩,⟨(R u65 Z437 65),Z1481,Z2512,(R Z3974 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1801 34),(R u126 Z2799 126),Z4089⟩,⟨Z961,Z2011,(R u126 (R Z3226 u125 125) 126),Z961⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1329 82),(R u45 Z2281 45),(R Z3909 u8 8)⟩,⟨(R Z510 u66 66),(R u126 Z1545 126),Z2598,Z4000⟩,⟨(R (R (R Z749 u31 31) u47 47) u143 143),Z1852,Z2958,Z4133⟩,⟨Z1051,(R Z2060 u120 120),Z3328,Z1051⟩⟩,⟨⟨Z318,(R (R Z1389 u95 95) u123 123),Z2368,Z3928⟩,⟨(R (R Z560 u79 79) u107 107),(R u34 Z1719 34),(R u56 Z2652 56),(R Z4026 u23 23)⟩,⟨(R (R Z827 u79 79) u96 96),Z1905,Z3001,Z4159⟩,⟨(R u82 Z1109 82),(R u34 Z2125 34),Z3559,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1167,(R u98 Z2145 98),Z3635⟩,⟨Z333,Z1394,(R u126 Z2375 126),Z3935⟩,⟨(R Z588 u140 140),(R u98 Z1731 98),Z2681,(R Z4032 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1918 34),Z3071,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u1 Z103 1),Z1262,(R (R (R u43 Z2192 43) u47 47) u171 171),Z3765⟩,⟨(R Z404 u88 88),(R Z1442 u96 96),Z2468,Z3959⟩,⟨(R u45 Z631 45),(R u43 Z1766 43),(R (R Z2747 u119 119) u125 125),Z4057⟩,⟨Z917,(R (R (R Z1979 u47 47) u55 55) u167 167),(R Z3122 u123 123),Z917⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1297 18),Z2242,(R Z3895 u8 8)⟩,⟨(R u65 Z447 65),(R Z1498 u125 125),Z2539,(R Z3981 u23 23)⟩,⟨Z718,(R u98 Z1826 98),(R u56 (R u24 Z2878 24) 56),Z4097⟩,⟨(R u82 Z998 82),(R u56 Z2019 56),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1344,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R Z3915 u8 8)⟩,⟨(R u43 Z519 43),(R u32 (R u24 Z1620 24) 32),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4008⟩,⟨Z781,(R u45 Z1867 45),(R (R Z2964 u123 123) u125 125),Z4139⟩,⟨Z1059,(R u45 Z2070 45),Z3493,Z1059⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1179 u88 88) u95 95) u119 119),(R u98 Z2154 98),Z3642⟩,⟨(R Z348 u79 79),Z1404,Z2435,Z3942⟩,⟨Z611,(R u98 Z1737 98),(R Z2695 u120 120),Z4038⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1937 98),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),Z1268,Z2223,Z3799⟩,⟨(R u1 Z417 1),Z1453,Z2484,(R Z3964 u79 79)⟩,⟨(R u45 Z637 45),Z1782,(R (R Z2752 u119 119) u125 125),Z4062⟩,⟨Z948,Z1999,(R u126 Z3218 126),Z948⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1306 18),Z2266,(R Z3899 u8 8)⟩,⟨Z455,(R u32 Z1503 32),(R u34 (R u18 Z2560 18) 34),Z3985⟩,⟨Z723,(R u98 Z1836 98),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4105⟩,⟨(R u82 Z1011 82),Z2039,Z3317,(R u82 Z1011 82)⟩⟩,⟨⟨Z276,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u45 Z2331 45),Z3920⟩,⟨(R u43 Z525 43),(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123),Z4014⟩,⟨(R u32 Z789 32),Z1881,(R Z2990 u62 62),Z4147⟩,⟨Z1069,(R u45 Z2083 45),Z3500,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1236,(R u98 Z2161 98),Z3670⟩,⟨Z380,Z1423,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3948⟩,⟨Z615,(R u98 (R Z1745 u66 66) 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4044⟩,⟨(R u82 Z903 82),(R u98 Z1944 98),Z3111,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1277,(R u43 Z2228 43),Z3842⟩,⟨(R u1 Z424 1),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2488,(R Z3969 u79 79)⟩,⟨(R (R Z666 u79 79) u109 109),(R Z1798 u107 107),(R u126 Z2787 126),Z4085⟩,⟨Z952,(R Z2008 u119 119),(R u126 Z3223 126),Z952⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1323 82),(R Z2270 u107 107),(R Z3904 u8 8)⟩,⟨Z498,Z1534,(R u98 (R u82 Z2586 82) 98),Z3993⟩,⟨Z735,(R u98 Z1840 98),Z2946,Z4109⟩,⟨Z1043,Z2046,Z3324,Z1043⟩⟩,⟨⟨(R Z298 u66 66),Z1370,Z2344,Z3924⟩,⟨(R u43 Z532 43),(R u98 (R u65 Z1692 65) 98),(R (R Z2645 u119 119) u123 123),(R Z4021 u23 23)⟩,⟨Z816,(R Z1900 u109 109),Z2995,Z4153⟩,⟨Z1075,Z2117,Z3521,Z1075⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1251,(R u43 Z2174 43),Z3745⟩,⟨(R Z400 u88 88),Z1430,Z2462,Z3954⟩,⟨Z621,(R u43 Z1754 43),Z2732,Z4051⟩,⟨(R u82 Z910 82),Z1958,(R Z3118 u123 123),(R u82 Z910 82)⟩⟩,⟨⟨Z184,Z1286,(R u43 Z2232 43),Z3849⟩,⟨(R u65 Z440 65),Z1490,Z2513,(R Z3975 u79 79)⟩,⟨Z671,(R u34 Z1802 34),(R Z2802 u120 120),Z4090⟩,⟨Z962,Z2013,(R u126 (R Z3227 u125 125) 126),Z962⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1331 82),(R u45 Z2283 45),(R Z3910 u8 8)⟩,⟨Z512,(R u126 Z1546 126),Z2604,Z4003⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R u45 Z1854 45),(R (R Z2959 u123 123) u125 125),Z4134⟩,⟨Z1052,(R Z2063 u120 120),Z3382,Z1052⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (R Z1390 u95 95) u123 123),(R u126 Z2369 126),Z3931⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 Z1720 34),(R u56 Z2653 56),(R Z4027 u23 23)⟩,⟨Z830,(R u34 Z1906 34),(R u126 Z3003 126),Z4160⟩,⟨(R u82 Z1119 82),(R u34 Z2128 34),Z3560,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1176 u88 88) u95 95),(R u98 Z2148 98),Z3637⟩,⟨Z336,(R u32 Z1395 32),(R Z2377 u109 109),Z3937⟩,⟨(R Z590 u140 140),(R u98 Z1732 98),Z2682,Z4034⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1922 34),Z3085,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u1 Z104 1),Z1264,(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),Z3771⟩,⟨(R Z405 u88 88),(R Z1446 u96 96),Z2470,(R Z3961 u79 79)⟩,⟨Z632,Z1769,(R (R Z2748 u119 119) u125 125),Z4058⟩,⟨Z937,(R (R (R Z1982 u47 47) u55 55) u167 167),(R u126 Z3214 126),Z937⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1302 18),Z2261,(R Z3896 u8 8)⟩,⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),Z2541,(R Z3982 u23 23)⟩,⟨Z719,(R u98 Z1827 98),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4098⟩,⟨(R u82 Z999 82),(R u56 Z2025 56),(R u127 (R u126 Z3291 126) 127),(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1349,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R Z3916 u8 8)⟩,⟨(R u43 Z521 43),(R u32 (R u24 Z1623 24) 32),Z2624,Z4011⟩,⟨(R u32 Z783 32),Z1868,Z2965,Z4141⟩,⟨Z1063,(R u45 (R u43 Z2076 43) 45),Z3495,Z1063⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1180 u88 88) u95 95) u119 119),(R u98 Z2157 98),Z3644⟩,⟨(R Z350 u79 79),(R u32 Z1406 32),Z2446,(R Z3943 u23 23)⟩,⟨Z612,(R u98 Z1739 98),(R Z2696 u120 120),Z4041⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u98 Z1938 98),(R (R (R Z3096 u59 59) u64 64) u188 188),(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22)⟩⟩,⟨⟨(R u65 Z126 65),Z1271,(R u43 Z2224 43),Z3810⟩,⟨(R u1 Z420 1),Z1464,Z2485,(R Z3965 u79 79)⟩,⟨(R u45 Z638 45),Z1791,Z2753,Z4063⟩,⟨Z949,Z2002,(R u126 Z3220 126),Z949⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1316 82),Z2267,(R (R Z3900 u8 8) u23 23)⟩,⟨Z486,(R (R Z1525 u22 22) u62 62),(R u34 (R u18 Z2561 18) 34),Z3986⟩,⟨Z725,(R u98 Z1837 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4106⟩,⟨(R u82 Z1012 82),Z2041,Z3318,(R u82 Z1012 82)⟩⟩,⟨⟨Z287,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u45 Z2333 45),Z3921⟩,⟨Z529,(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123),(R Z4017 u23 23)⟩,⟨(R u32 Z793 32),Z1882,(R Z2991 u62 62),Z4148⟩,⟨Z1070,Z2100,Z3505,Z1070⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1239,(R u98 Z2163 98),Z3689⟩,⟨Z384,Z1424,(R (R (R Z2458 u47 47) u64 64) u176 176),Z3949⟩,⟨Z616,Z1746,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4045⟩,⟨(R u82 Z906 82),(R u98 Z1948 98),Z3112,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1280,(R u43 Z2229 43),Z3845⟩,⟨(R u1 Z426 1),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2499,(R Z3972 u79 79)⟩,⟨(R (R Z667 u79 79) u109 109),Z1799,(R u126 Z2788 126),Z4086⟩,⟨Z953,(R Z2009 u119 119),(R u126 (R Z3224 u125 125) 126),Z953⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1325 82),(R Z2271 u107 107),(R Z3905 u8 8)⟩,⟨Z501,(R u126 Z1535 126),(R u98 (R u82 Z2587 82) 98),Z3994⟩,⟨(R (R (R Z747 u31 31) u47 47) u143 143),(R u98 Z1841 98),Z2947,Z4111⟩,⟨(R (R Z1044 u22 22) u23 23),Z2052,Z3325,(R (R Z1044 u22 22) u23 23)⟩⟩,⟨⟨Z300,Z1375,(R Z2355 u62 62),Z3926⟩,⟨Z541,(R u98 (R u65 Z1694 65) 98),(R (R Z2646 u119 119) u123 123),(R Z4022 u23 23)⟩,⟨Z818,(R Z1903 u109 109),(R u126 Z2997 126),Z4155⟩,⟨(R u82 Z1107 82),(R u34 Z2119 34),Z3524,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1254,(R u43 Z2179 43),Z3746⟩,⟨Z401,Z1436,Z2463,Z3955⟩,⟨(R u45 Z622 45),(R u43 Z1763 43),Z2733,Z4052⟩,⟨(R u82 Z912 82),Z1959,(R Z3119 u123 123),(R u82 Z912 82)⟩⟩,⟨⟨Z185,Z1288,(R u43 Z2233 43),Z3854⟩,⟨(R u65 Z441 65),(R (R Z1495 u95 95) u125 125),Z2525,(R Z3976 u79 79)⟩,⟨(R Z694 u142 142),(R u34 Z1810 34),(R u56 Z2871 56),Z4091⟩,⟨Z964,(R u56 Z2014 56),(R u126 (R Z3228 u125 125) 126),Z964⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),(R u45 Z2285 45),(R Z3911 u8 8)⟩,⟨Z513,(R Z1547 u96 96),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4005⟩,⟨Z777,Z1855,(R (R Z2960 u123 123) u125 125),Z4135⟩,⟨Z1053,Z2064,Z3385,Z1053⟩⟩,⟨⟨Z329,(R Z1391 u123 123),Z2370,Z3932⟩,⟨Z565,(R u34 Z1723 34),Z2655,(R Z4028 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1910 34),(R u126 Z3004 126),Z4165⟩,⟨(R u82 Z1120 82),(R u34 Z2131 34),Z3602,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1177 u88 88) u95 95) u119 119),(R u98 Z2151 98),Z3639⟩,⟨Z342,(R u32 Z1400 32),(R u127 Z2416 127),Z3938⟩,⟨Z594,(R u98 Z1735 98),Z2683,Z4036⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1932 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z115 65),Z1265,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3773⟩,⟨Z406,Z1447,Z2482,(R Z3962 u79 79)⟩,⟨(R u45 Z633 45),Z1778,(R (R Z2750 u119 119) u125 125),Z4059⟩,⟨(R (R Z938 u20 20) u23 23),(R (R (R Z1983 u47 47) u55 55) u167 167),(R u126 Z3215 126),(R (R Z938 u20 20) u23 23)⟩⟩,⟨⟨Z194,(R u18 Z1303 18),Z2262,(R (R Z3897 u8 8) u79 79)⟩,⟨(R u65 Z450 65),Z1500,(R u34 (R u18 Z2551 18) 34),Z3983⟩,⟨Z720,(R u98 Z1828 98),Z2912,Z4099⟩,⟨(R u82 Z1000 82),(R u56 Z2028 56),(R u127 (R u126 Z3293 126) 127),(R u82 Z1000 82)⟩⟩,⟨⟨Z244,Z1355,Z2329,Z3918⟩,⟨(R u43 Z522 43),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2630,Z4012⟩,⟨Z784,(R u45 Z1872 45),Z2968,Z4142⟩,⟨Z1064,(R u45 (R u43 Z2077 43) 45),Z3496,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3651⟩,⟨(R Z351 u79 79),(R u32 Z1407 32),Z2448,Z3944⟩,⟨Z613,(R u98 Z1740 98),(R Z2699 u120 120),Z4042⟩,⟨(R u82 Z901 82),(R u98 Z1942 98),Z3108,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1273,(R u43 Z2226 43),Z3813⟩,⟨(R u1 Z421 1),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2486,(R Z3967 u79 79)⟩,⟨Z650,(R Z1794 u107 107),(R u56 Z2756 56),Z4079⟩,⟨Z950,(R Z2005 u119 119),(R u126 Z3221 126),Z950⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1319 82),Z2268,(R Z3901 u8 8)⟩,⟨Z488,Z1532,(R u98 (R u82 Z2577 82) 98),Z3990⟩,⟨Z726,(R u98 Z1838 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4107⟩,⟨(R Z1021 u88 88),Z2042,Z3319,(R Z1021 u88 88)⟩⟩,⟨⟨Z288,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u45 Z2336 45),(R Z3922 u23 23)⟩,⟨(R u43 Z530 43),(R u34 (R u1 Z1669 1) 34),(R Z2643 u119 119),(R Z4018 u23 23)⟩,⟨(R u32 Z796 32),Z1888,(R u126 Z2992 126),Z4149⟩,⟨Z1072,(R (R Z2112 u107 107) u109 109),Z3506,Z1072⟩⟩⟩,⟨⟨⟨Z88,Z1247,Z2166,Z3691⟩,⟨Z386,Z1428,(R (R (R Z2459 u47 47) u64 64) u176 176),Z3952⟩,⟨Z617,(R u43 Z1751 43),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4047⟩,⟨(R u82 Z907 82),(R u98 Z1950 98),Z3113,(R u82 Z907 82)⟩⟩,⟨⟨Z172,Z1282,(R u43 Z2230 43),Z3847⟩,⟨(R u65 Z434 65),Z1478,Z2511,(R Z3973 u79 79)⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1800 34),Z2789,Z4088⟩,⟨Z960,(R Z2010 u119 119),(R u126 (R Z3225 u125 125) 126),Z960⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1328 82),(R Z2273 u107 107),(R Z3906 u8 8)⟩,⟨(R Z509 u66 66),(R u126 Z1536 126),Z2594,Z3999⟩,⟨(R (R (R Z748 u31 31) u47 47) u143 143),Z1850,Z2948,Z4112⟩,⟨(R (R Z1046 u22 22) u23 23),Z2055,Z3327,(R (R Z1046 u22 22) u23 23)⟩⟩,⟨⟨Z315,Z1381,(R u126 Z2367 126),Z3927⟩,⟨Z546,(R u98 (R u65 Z1695 65) 98),Z2647,(R Z4025 u23 23)⟩,⟨Z821,(R Z1904 u109 109),(R u126 Z2998 126),Z4156⟩,⟨(R u82 Z1108 82),(R u34 Z2122 34),Z3553,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1259,(R u43 Z2185 43),Z3749⟩,⟨(R Z402 u88 88),Z1440,Z2465,Z3956⟩,⟨(R u45 Z628 45),(R u43 Z1764 43),Z2736,Z4053⟩,⟨(R u82 Z914 82),Z1965,(R Z3120 u123 123),(R u82 Z914 82)⟩⟩,⟨⟨Z187,(R u18 Z1290 18),Z2235,Z3866⟩,⟨(R u65 Z443 65),(R (R Z1496 u95 95) u125 125),Z2537,(R Z3978 u79 79)⟩,⟨(R Z695 u142 142),(R u34 Z1811 34),(R u56 (R u24 Z2872 24) 56),Z4092⟩,⟨Z966,Z2016,(R u126 Z3229 126),Z966⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1334 82),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),(R Z3912 u8 8)⟩,⟨(R u43 Z516 43),(R u32 (R u24 Z1617 24) 32),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4006⟩,⟨Z778,(R u45 Z1860 45),(R (R Z2961 u123 123) u125 125),Z4136⟩,⟨Z1057,(R u45 (R u43 Z2065 43) 45),Z3488,Z1057⟩⟩,⟨⟨Z330,(R (R Z1392 u95 95) u123 123),(R u126 Z2371 126),Z3933⟩,⟨Z572,(R u34 (R Z1729 u2 2) 34),(R u56 Z2664 56),(R Z4029 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1916 34),(R u126 Z3010 126),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1121 82),(R u34 Z2132 34),Z3613,(R u82 Z1121 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
