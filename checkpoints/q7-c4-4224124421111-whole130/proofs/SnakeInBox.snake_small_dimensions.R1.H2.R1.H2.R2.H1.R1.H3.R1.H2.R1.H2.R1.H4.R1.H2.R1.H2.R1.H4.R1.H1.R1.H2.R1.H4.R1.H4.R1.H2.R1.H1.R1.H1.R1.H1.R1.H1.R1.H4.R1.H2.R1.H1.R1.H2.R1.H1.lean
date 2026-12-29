import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2526713 : Store4 := (node (node (node (node (node (lf 155655) (lf 3154468903) (lf 981902380739747986) (lf 3211591)) (node (lf 792721505079361672) (lf 12416622741) (lf 121510666338508) (lf 3539327)) (node (lf 101715631349911) (lf 4094124085) (lf 1974385) (lf 2031736)) (node (lf 56628540137479) (lf 113813212455051) (lf 208914457788476) (lf 56628540137479))) (node (node (lf 13356032135) (lf 7583703085) (lf 14832803989) (lf 3440987)) (node (lf 12013723795) (lf 100617327796375) (lf 1612345848116297766) (lf 126454038577176)) (node (lf 6107127827) (lf 696393) (lf 1666395641519685682) (lf 6107127827)) (node (lf 3288670247) (lf 14027432077) (lf 3211543) (lf 3288670247))) (node (node (lf 11476885643) (lf 1466419) (lf 1777753) (lf 3309929)) (node (lf 954862087519248530) (lf 8120639529) (lf 66528037642281) (lf 113261912113206)) (node (lf 121508719730837) (lf 127008023060679) (lf 136905641320661) (lf 121508719730837)) (node (lf 8560118009301034123400) (lf 62127843434573) (lf 3309867) (lf 8560118009301034123400))) (node (node (lf 139275) (lf 133603213631667) (lf 12765570287955625001034) (lf 3375481)) (node (lf 100615582834823) (lf 11584825526706189451290) (lf 7315677259) (lf 126457662455886)) (node (lf 2214797329) (lf 14564270279) (lf 136904835801273) (lf 2214797329)) (node (lf 7315234859) (lf 63228026216531) (lf 3473723) (lf 7315234859)))) (node (node (node (lf 1204363) (lf 96768768688294) (lf 1744981) (lf 3490127)) (node (lf 936845490254913672) (lf 16443154581) (lf 6376087631) (lf 102264245534736)) (node (lf 119307280490633) (lf 499757) (lf 1657386792259289136) (lf 136355548954736)) (node (lf 127005338443943) (lf 119860459298954) (lf 3195139) (lf 127005338443943))) (node (node (lf 92919001391241) (lf 91882494582086001678942224) (lf 12617996333166656897094) (lf 3318163)) (node (lf 14161436819) (lf 828762948696850582) (lf 128108608413863) (lf 102265050841116)) (node (lf 85232590957988797898440714) (lf 1745101) (lf 16309313747) (lf 85232590957988797898440714)) (node (lf 3288670217) (lf 8707854109071898132620) (lf 3408159) (lf 3288670217))) (node (node (lf 86321394720907) (lf 32439284424723) (lf 12691760790363645214744) (lf 3457387)) (node (lf 1677910023) (lf 136901614297269) (lf 136905372803303) (lf 126456051843126)) (node (lf 8117414157133615939724) (lf 127007486173319) (lf 134706416484532) (lf 8117414157133615939724)) (node (lf 3959808043) (lf 114912858316945) (lf 3162419) (lf 3959808043))) (node (node (lf 385035) (lf 1482805) (lf 14832853195) (lf 3219847)) (node (lf 118209782145159) (lf 1414162721943142426) (lf 199018181902378) (lf 119861129461846)) (node (lf 10805805208) (lf 15638077641) (lf 1121530463204868280) (lf 10805805208)) (node (lf 15906218155) (lf 12470404365078758055954) (lf 3375425) (lf 15906218155)))) (node (node (node (lf 188423) (lf 11745444006) (lf 14564368595) (lf 3359063)) (node (lf 3422740499) (lf 31339772796951) (lf 1859683) (lf 126453501706256)) (node (lf 7969822190145161576596) (lf 103916332548268) (lf 132506990739664) (lf 7969822190145161576596)) (node (lf 100617059360903) (lf 6241787981) (lf 3326211) (lf 100617059360903))) (node (node (lf 900812294652502150) (lf 132503030849705) (lf 119311441748167) (lf 3342691)) (node (lf 117108257235091) (lf 3825655861) (lf 127008761233574) (lf 126454307012636)) (node (lf 120407060603019) (lf 56630687899719) (lf 1099011914909499570) (lf 120407060603019)) (node (lf 11342766217) (lf 114912858300615) (lf 3178789) (lf 11342766217))) (node (node (lf 112711552835723) (lf 11289920813158069854226) (lf 119311441666201) (lf 3482023)) (node (lf 5838659603) (lf 136901614280857) (lf 136904835915945) (lf 119859250413626)) (node (lf 270363) (lf 1035945575462789254) (lf 66528305946681) (lf 270363)) (node (lf 96218878664843) (lf 132505178579089) (lf 3408183) (lf 96218878664843))) (node (node (lf 647215) (lf 4094107701) (lf 990912328639266970) (lf 3473789)) (node (lf 963870386017198214) (lf 12550824091) (lf 893005) (lf 1785946)) (node (lf 1417385) (lf 8560262142083443769480) (lf 1990843) (lf 1417385)) (node (lf 12684992653) (lf 118211795902611) (lf 3522881) (lf 12684992653)))) (node (node (node (lf 11208302727) (lf 62125695688745) (lf 14832836821) (lf 3539287)) (node (lf 5570453523) (lf 1396146124410372118) (lf 16242229475) (lf 100065759117336)) (node (lf 1269787) (lf 175925887434800) (lf 1990771) (lf 1269787)) (node (lf 819750800968704134) (lf 15906480331) (lf 3514795) (lf 819750800968704134))) (node (node (lf 614411) (lf 1080961229026328744) (lf 118761685926086) (lf 3457383)) (node (lf 117108525703317) (lf 66524279136281) (lf 62129454243881) (lf 100067235512366)) (node (lf 981886983818403986) (lf 12027736546106405347334) (lf 7852679221) (lf 981886983818403986)) (node (lf 15637815465) (lf 13960339658) (lf 3162407) (lf 15637815465))) (node (node (lf 112711552966797) (lf 133602945179827) (lf 1117012018962530504) (lf 3424627)) (node (lf 47832446984199) (lf 1531963) (lf 136904835670185) (lf 136351925076026)) (node (lf 1318945) (lf 5973352521) (lf 1693419988130136120) (lf 1318945)) (node (lf 95669055742090) (lf 1728595) (lf 3522871) (lf 95669055742090))) (node (node (lf 114910844559501) (lf 12685058227) (lf 6241869853) (lf 3408255)) (node (lf 84628054252200188107210760) (lf 4094124085) (lf 132507057627309) (lf 136354072559706)) (node (lf 1368103) (lf 50033081278475) (lf 7852630077) (lf 1368103)) (node (lf 1433647) (lf 120410953375891) (lf 3260741) (lf 1433647))))) (node (node (node (node (lf 141838208024582) (lf 1360113478899417126) (lf 1089988771796639890) (lf 3342663)) (node (lf 936836693155217544) (lf 16443187381) (lf 121510666338460) (lf 83572547584016)) (node (lf 101715094462601) (lf 4094124077) (lf 1657386792527921232) (lf 131956831289446)) (node (lf 10847144907794660253702) (lf 120410282221707) (lf 3129438) (lf 10847144907794660253702))) (node (node (lf 891803995751907463) (lf 3288670225) (lf 16443416725) (lf 3490139)) (node (lf 14161207443) (lf 828762948696850582) (lf 1612345848116068390) (lf 131951596797976)) (node (lf 3959644171) (lf 178126521466952) (lf 1666395090623021106) (lf 3959644171)) (node (lf 3825541159) (lf 15906611405) (lf 3490073) (lf 3825541159))) (node (node (lf 13624369291) (lf 32439284441139) (lf 66526426882133) (lf 3342697)) (node (lf 1237015) (lf 8120639513) (lf 13282160193960348811304) (lf 117659958689846)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 136905641320629) (lf 6936696433977169445004)) (node (lf 1400875) (lf 62127843434569) (lf 3457327) (lf 1400875))) (node (node (lf 139271) (lf 133602945163411) (lf 12765570287955625000986) (lf 3424633)) (node (lf 118207768879239) (lf 1414163272303001642) (lf 199018853187658) (lf 131955220676686)) (node (lf 270361) (lf 15638012103) (lf 136905574121688) (lf 270361)) (node (lf 4094042157) (lf 50033618214931) (lf 3506491) (lf 4094042157)))) (node (node (node (lf 9799024774) (lf 96768768688294) (lf 6241820755) (lf 3244369)) (node (lf 7674638256168252833928) (lf 9002857885867424759956) (lf 778331) (lf 113259361976336)) (node (lf 119307817394313) (lf 499741) (lf 132507057856689) (lf 119307817394313)) (node (lf 100616656707719) (lf 119860593516682) (lf 3227907) (lf 100616656707719))) (node (node (lf 110511187435657) (lf 97318524526737) (lf 12617996333166656897046) (lf 3514795)) (node (lf 7748434236364146507923) (lf 101167352037526) (lf 127558852821190) (lf 113260167282716)) (node (lf 102814874558611) (lf 14228750536) (lf 16309313715) (lf 102814874558611)) (node (lf 7046897705) (lf 1695823) (lf 3440927) (lf 7046897705))) (node (node (lf 112709673787531) (lf 63225878470707) (lf 136903762043093) (lf 3285391)) (node (lf 3691192343) (lf 101717107875993) (lf 132506789404873) (lf 131953610063926)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 136355885252788) (lf 8117414155484147122316)) (node (lf 3154468875) (lf 132505178595529) (lf 3277107) (lf 3154468875))) (node (node (lf 647179) (lf 3825639475) (lf 14698569931) (lf 3375485)) (node (lf 819738705199775878) (lf 12685107379) (lf 1941613) (lf 1753174)) (node (lf 10805805200) (lf 14027399305) (lf 136904768684216) (lf 10805805200)) (node (lf 12685025453) (lf 12470512451469814947858) (lf 3408193) (lf 12685025453)))) (node (node (node (lf 319495) (lf 1450033) (lf 14832804051) (lf 3408215)) (node (lf 5570224147) (lf 1396146674501828646) (lf 7718363235) (lf 131951059927056)) (node (lf 7969822186296669536392) (lf 4094107681) (lf 132506990739632) (lf 7969822186296669536392)) (node (lf 127005875364007) (lf 7315628109) (lf 3350935) (lf 127005875364007))) (node (node (lf 1138699) (lf 132503030849681) (lf 119311441748119) (lf 3359079)) (node (lf 99516339626131) (lf 3825655849) (lf 1908841) (lf 131951865233436)) (node (lf 120409073885339) (lf 56630687948871) (lf 2007157) (lf 120409073885339)) (node (lf 15637749927) (lf 114363102478534) (lf 3195173) (lf 15637749927))) (node (node (lf 95118293082253) (lf 11289920815357093109778) (lf 136903762043033) (lf 3539313)) (node (lf 3691175943) (lf 136901614182553) (lf 136905372803273) (lf 1523770)) (node (lf 270359) (lf 1646665) (lf 66527500640313) (lf 270359)) (node (lf 102815948431499) (lf 132505178546321) (lf 3424567) (lf 102815948431499))) (node (node (lf 9961593105863934033926) (lf 7852204085) (lf 1810525) (lf 3539325)) (node (lf 963870385950048390) (lf 12550758555) (lf 892973) (lf 126458467762266)) (node (lf 1482921) (lf 1663051) (lf 1794235) (lf 1482921)) (node (lf 15906349229) (lf 120410819158163) (lf 3547567) (lf 15906349229)))) (node (node (node (lf 13355786375) (lf 3288719377) (lf 16443449557) (lf 3342681)) (node (lf 10403094675) (lf 101717107957927) (lf 1982691) (lf 117657945423896)) (node (lf 3959660571) (lf 175925887434784) (lf 64329148555315) (lf 3959660571)) (node (lf 1035923583082487942) (lf 13758980237) (lf 3547567) (lf 1035923583082487942))) (node (node (lf 10403029131) (lf 1080961229026328720) (lf 118761685926038) (lf 3539303)) (node (lf 117110136316053) (lf 3825639449) (lf 66527500755017) (lf 1425454)) (node (lf 981886983818403978) (lf 118211393167559) (lf 8121131093) (lf 981886983818403978)) (node (lf 12416524425) (lf 13960339654) (lf 3211559) (lf 12416524425))) (node (node (lf 918828891648401546) (lf 102816485367955) (lf 977398781112287384) (lf 3309941)) (node (lf 84023517546404981246148614) (lf 33539064487979) (lf 1080992019110232232) (lf 117661569302606)) (node (lf 2214830105) (lf 7047094345) (lf 1693419987324829752) (lf 2214830105)) (node (lf 102266125508746) (lf 50033618231379) (lf 3211577) (lf 102266125508746))) (node (node (lf 114909770817673) (lf 12148170901) (lf 12839352759550854397980) (lf 3441023)) (node (lf 84122774184073) (lf 4094124077) (lf 16108069068) (lf 1884262)) (node (lf 30239724216359) (lf 6107521035) (lf 208914994790492) (lf 30239724216359)) (node (lf 26941189349415) (lf 133605092909203) (lf 3293509) (lf 26941189349415))))) (node (node (node (node (lf 1138823) (lf 97318524510375) (lf 1089990970819895442) (lf 3342667)) (node (lf 936845489248239752) (lf 12685058197) (lf 121510666272924) (lf 95667175669776)) (node (lf 119307280507017) (lf 4094124061) (lf 1657386792527921200) (lf 136354877866086)) (node (lf 10847144912192706764806) (lf 120410416439435) (lf 3162371) (lf 10847144912192706764806))) (node (node (lf 84122371432583) (lf 7583703081) (lf 9003002018649834406036) (lf 3539291)) (node (lf 12013756563) (lf 101167352135846) (lf 1612345298024710182) (lf 136349643374616)) (node (lf 6107127819) (lf 1679561) (lf 16443662547) (lf 6107127819)) (node (lf 7046766631) (lf 14832738445) (lf 3244315) (lf 7046766631))) (node (node (lf 13624500363) (lf 63225610018867) (lf 66526426882121) (lf 3359083)) (node (lf 1677910035) (lf 94300641405253634983526424) (lf 13282196222757367775272) (lf 119858981978166)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 136905641074869) (lf 8117288054694580748428)) (node (lf 3154485291) (lf 12396576851988690042896) (lf 3522863) (lf 3154485291))) (node (node (lf 385041) (lf 1089971177462849682) (lf 12765570287955624935450) (lf 3449251)) (node (lf 118209782161559) (lf 1414163272303001626) (lf 199018853187626) (lf 133054732320846)) (node (lf 270353) (lf 13490512009) (lf 136905574121656) (lf 270353)) (node (lf 11879686315) (lf 63227757748243) (lf 3522875) (lf 11879686315)))) (node (node (node (lf 1105927) (lf 11812593834) (lf 6241853525) (lf 3162451)) (node (lf 1204243) (lf 1499191) (lf 778327) (lf 119856431841296)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 132507057660081) (lf 6789122479188201341064)) (node (lf 127005875314855) (lf 1679437) (lf 3260675) (lf 127005875314855))) (node (node (lf 110512261177481) (lf 132503030849709) (lf 12617996333166656798742) (lf 3162467)) (node (lf 86321931657363) (lf 100617260679318) (lf 127558852821158) (lf 119857237147676)) (node (lf 120407060603027) (lf 1630279) (lf 16309182643) (lf 120407060603027)) (node (lf 11879653543) (lf 5302214727) (lf 3490079) (lf 11879653543))) (node (node (lf 95118293049483) (lf 63225610002451) (lf 119311441764505) (lf 3375473)) (node (lf 5838675991) (lf 136901614297257) (lf 132506789404841) (lf 136351656640566)) (node (lf 8117414157133615890572) (lf 963883583378350214) (lf 2039929) (lf 8117414157133615890572)) (node (lf 10994520702001000833034) (lf 114912858284177) (lf 3309875) (lf 10994520702001000833034))) (node (node (lf 385031) (lf 4094074931) (lf 14698569883) (lf 3391869)) (node (lf 963853893275631750) (lf 12685107371) (lf 925805) (lf 131955757547606)) (node (lf 10805772432) (lf 15638143177) (lf 1121530463204868280) (lf 10805772432)) (node (lf 11879686285) (lf 120410953392339) (lf 3440961) (lf 11879686285)))) (node (node (node (lf 581639) (lf 3288719405) (lf 16443416787) (lf 3424599)) (node (lf 3422773267) (lf 1396146674501828630) (lf 194621209362531) (lf 136349106503696)) (node (lf 7969822190145161576584) (lf 4094042145) (lf 132506990543024) (lf 7969822190145161576584)) (node (lf 127005338427527) (lf 14027432139) (lf 3449251) (lf 127005338427527))) (node (node (lf 221195) (lf 132503030833297) (lf 119311441649815) (lf 3408231)) (node (lf 117108525670547) (lf 3825655833) (lf 66528037642343) (lf 133051376877596)) (node (lf 120409073868947) (lf 47834057990151) (lf 8121131123) (lf 120409073868947)) (node (lf 12416589993) (lf 114363102478534) (lf 3309861) (lf 12416589993))) (node (node (lf 112710479126669) (lf 102816619602099) (lf 136903762026649) (lf 3359091)) (node (lf 5838659591) (lf 833265998702641304) (lf 136905372803241) (lf 126456320278586)) (node (lf 221207) (lf 5973286983) (lf 1693419988130267224) (lf 221207)) (node (lf 102816082649227) (lf 941365585509941392) (lf 3473719) (lf 102816082649227))) (node (node (lf 1187857) (lf 4094074901) (lf 6241869909) (lf 3359103)) (node (lf 1253401) (lf 846779546229620890) (lf 7584194637) (lf 131956025983066)) (node (lf 1482925) (lf 50033081294923) (lf 16242131130) (lf 1482925)) (node (lf 15906218125) (lf 133604958691475) (lf 3178821) (lf 15906218125)))) (node (node (node (lf 11208417415) (lf 7583703087) (lf 14564368533) (lf 3359067)) (node (lf 12013707411) (lf 101717107957911) (lf 1892455) (lf 119856968712216)) (node (lf 6107144219) (lf 175925887369248) (lf 1666395641519816786) (lf 6107144219)) (node (lf 1035927981128999046) (lf 14832771277) (lf 3383707) (lf 1035927981128999046))) (node (node (lf 11476770955) (lf 1080961229026295952) (lf 118761685827734) (lf 3178857)) (node (lf 117110136348821) (lf 8120639541) (lf 66527500754985) (lf 131953073193006)) (node (lf 981886983751221386) (lf 127007486189767) (lf 8121131061) (lf 981886983751221386)) (node (lf 15637881001) (lf 13893189830) (lf 3309863) (lf 15637881001))) (node (node (lf 918828892453707914) (lf 133602810945683) (lf 1794139) (lf 3342709)) (node (lf 100615582834835) (lf 33539064487963) (lf 1117020816129196200) (lf 119860592590926)) (node (lf 2214830097) (lf 7047159881) (lf 136905641238713) (lf 2214830097)) (node (lf 3288703019) (lf 63227757764691) (lf 3359035) (lf 3288703019))) (node (node (lf 114910844559497) (lf 16443154611) (lf 121510733455517) (lf 3473791)) (node (lf 101715094462613) (lf 4094124061) (lf 16108069036) (lf 1966192)) (node (lf 30239724199943) (lf 12175256455500821782538) (lf 208914994790460) (lf 30239724199943)) (node (lf 3288719403) (lf 133605361344659) (lf 3342661) (lf 3288719403))))) (node (node (node (node (lf 1204359) (lf 96768768688294) (lf 1089990970954113170) (lf 3408207)) (node (lf 936845490254913676) (lf 16443220149) (lf 6376087639) (lf 100065222246416)) (node (lf 101715094446217) (lf 499765) (lf 1657386792527724592) (lf 133057014022256)) (node (lf 100617059377319) (lf 113263389532298) (lf 3187075) (lf 100617059377319))) (node (node (lf 92919001325703) (lf 7583703057) (lf 1761367) (lf 3293533)) (node (lf 14161240211) (lf 101167352135830) (lf 128108608643239) (lf 100066027552796)) (node (lf 6107389979) (lf 1745097) (lf 134706483585203) (lf 6107389979)) (node (lf 3825606697) (lf 15906480269) (lf 3359007) (lf 3825606697))) (node (node (lf 909820593553113227) (lf 63225878454323) (lf 66526426882073) (lf 3391851)) (node (lf 47830433718291) (lf 101717107974297) (lf 13282196226605859799080) (lf 1490998)) (node (lf 8117414157133615939732) (lf 118211393151111) (lf 136355885498580) (lf 8117414157133615939732)) (node (lf 3959791659) (lf 132505178595533) (lf 3211569) (lf 3959791659))) (node (node (lf 647185) (lf 1089973376486105234) (lf 12765570287405265141786) (lf 3187075)) (node (lf 118209782145171) (lf 1414163272302936090) (lf 199018852991018) (lf 136353267253326)) (node (lf 88521223381137) (lf 14564335817) (lf 136905573990584) (lf 88521223381137)) (node (lf 12684992683) (lf 63228026183699) (lf 3350935) (lf 12684992683)))) (node (node (node (lf 73735) (lf 11812593830) (lf 7852499029) (lf 3293523)) (node (lf 1812111379) (lf 31339772796967) (lf 778319) (lf 1179664)) (node (lf 7969714099905612644488) (lf 103916399599773) (lf 132506789224625) (lf 7969714099905612644488)) (node (lf 127004935774343) (lf 6241755211) (lf 3293443) (lf 127004935774343))) (node (node (lf 900812294115631238) (lf 97318524493969) (lf 12617996332616565440534) (lf 3309923)) (node (lf 99516071190675) (lf 1515577) (lf 127558852591782) (lf 1277980)) (node (lf 102814874558603) (lf 47834058006599) (lf 133605898215603) (lf 102814874558603)) (node (lf 12416524455) (lf 12322848423588720623686) (lf 3522847) (lf 12416524455))) (node (node (lf 112710479093899) (lf 11289668611578937106450) (lf 136903762043081) (lf 3457393)) (node (lf 3691175955) (lf 136901614297241) (lf 136904835915977) (lf 113262180548666)) (node (lf 2214813719) (lf 1035941177416278150) (lf 66528306077753) (lf 2214813719)) (node (lf 102816082665643) (lf 132505178595473) (lf 3359031) (lf 102816082665643))) (node (node (lf 647175) (lf 7852171315) (lf 14698504347) (lf 3416479)) (node (lf 963870386017198226) (lf 12550824107) (lf 7584194637) (lf 136353804124246)) (node (lf 160532187676712) (lf 15638012041) (lf 1990875) (lf 160532187676712)) (node (lf 15906250925) (lf 133605092925651) (lf 3473729) (lf 15906250925)))) (node (node (node (lf 2617434119) (lf 3288719401) (lf 14295916693) (lf 3490135)) (node (lf 5570256915) (lf 1396146674501730326) (lf 1884387) (lf 85772107743256)) (node (lf 7969822190145161560200) (lf 3825606689) (lf 132506722107568) (lf 7969822190145161560200)) (node (lf 127005875298439) (lf 14832738507) (lf 3482023) (lf 127005875298439))) (node (node (lf 352267) (lf 132503030800529) (lf 118211661586583) (lf 3424615)) (node (lf 99516339658901) (lf 8120639543) (lf 62129454243913) (lf 136349911810076)) (node (lf 120409073868939) (lf 12027664488512367419398) (lf 7852679253) (lf 120409073868939)) (node (lf 11879653513) (lf 114363102478534) (lf 3326245) (lf 11879653513))) (node (node (lf 112711552868493) (lf 100617462112403) (lf 136903761928345) (lf 3391859)) (node (lf 5838921751) (lf 1116994424494424216) (lf 132506789159081) (lf 131953878499386)) (node (lf 1288081172622163990) (lf 7047028807) (lf 1693419988130267192) (lf 1288081172622163990)) (node (lf 102266259734699) (lf 1080978823225868432) (lf 3506487) (lf 102266259734699))) (node (node (lf 97316510998665) (lf 12416622771) (lf 6241869901) (lf 3383707)) (node (lf 84628054252200188107210772) (lf 1548349) (lf 7584194605) (lf 133055537627226)) (node (lf 12081004712) (lf 6107553867) (lf 7852630109) (lf 12081004712)) (node (lf 8707709976289488486540) (lf 133605361377491) (lf 3227973) (lf 8707709976289488486540)))) (node (node (node (lf 13355901063) (lf 3288702993) (lf 16443482325) (lf 3391835)) (node (lf 10403111059) (lf 101717107859607) (lf 1612345848116297798) (lf 1245208)) (node (lf 3959644179) (lf 175925618933792) (lf 1666395641519816754) (lf 3959644179)) (node (lf 1035927981531652230) (lf 15906513101) (lf 3244303) (lf 1035927981531652230))) (node (node (lf 13624254603) (lf 1080961228892078224) (lf 118211594469526) (lf 3211625)) (node (lf 810733705035423890) (lf 3825541145) (lf 66528037642313) (lf 102266795671606)) (node (lf 121508719730843) (lf 113812943986823) (lf 13724918087124272185396) (lf 121508719730843)) (node (lf 15637749897) (lf 1712209) (lf 3162411) (lf 15637749897))) (node (node (lf 918828892453732493) (lf 102816619585683) (lf 51133398278219) (lf 3252619)) (node (lf 118207768879251) (lf 32439015923739) (lf 1117024664621220008) (lf 1687630)) (node (lf 270365) (lf 14027399367) (lf 136905641107641) (lf 270365)) (node (lf 4094009387) (lf 63228026200147) (lf 3391803) (lf 4094009387))) (node (node (lf 114910844690577) (lf 12685090997) (lf 121510733389981) (lf 3506559)) (node (lf 119307280507029) (lf 499771) (lf 15906472108) (lf 1982578)) (node (lf 56628540203047) (lf 120410416455883) (lf 208914994659388) (lf 56628540203047)) (node (lf 3288719399) (lf 1089990970954121427) (lf 3162439) (lf 3288719399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a16113821d0d09 0xee2385c3670655 0x18ca386c3bd06be 0x19dc2d3470f8cee) (w 0x1c460ab85a78bd2 0x1c4e37d84b50e01 0x55a38ac6770bd1 0xf241dc4717824e)) (q (w 0x17c62cd85f08e33 0x1994331471b863e 0x1b4a38ec5ed0cc7 0x1144195471f824e) (w 0x1c8e25a85548e43 0x16762ce86750b05 0x19d2392c6770cc1 0x1c3c33047278cee))) (q (q (w 0x1ca625a8723093e 0x16d22eec6770bb9 0xc8c0b785fb0c52 0x18e62cb86388e57) (w 0x1c9c330472d894a 0x1c8c397c5830e4f 0x1cce33085568e63 0xef2392c7250b9d)) (q (w 0x6cc26f4735865a 0x1ce61a383bc8e6f 0xeec39dc3950e15 0x1cfe1ca83ba8e7b) (w 0x19d43a0c6770c99 0xf241e6832a8e87 0x1d1e2cd85ae8e8b 0xc7a3a4c17f0405)))) (q (q (q (w 0x19fc2c1474b843a 0x160c2cd86808cff 0x1aca2d7c5af0e9b 0xcb41dd474f85fa) (w 0x1d4e071843c8ea3 0xef239ec73d0779 0x122c3784755870a 0x1d660b2868e8eaf)) (q (w 0x16c42e4c6670b91 0x1372128c16f04a2 0xc623adc3630952 0xa0c2a5475d85fe) (w 0x86426085048a97 0xd7c1b3843c8433 0x140c3a086328ebf 0x1d06116820c8c67))) (q (q (w 0x17da2eec5dd0bd1 0x64c25645f78cbe 0x1d8e229856a8ec3 0x18223b2c2cb0219) (w 0x16542e946098c56 0x19b433785ea8b2b 0x187633b861c8ba7 0x177a2f1c5990bc5)) (q (w 0x178c31145df8cde 0x187630e866a8bc7 0x160a3b3c3450765 0x1d342ec467b8cf6) (w 0x1c8622687208e9b 0x4e22e1c5970b85 0x173a09cc13b0012 0x1c742ac413b8cee))))) (q (q (q (q (w 0x185633286148b9f 0x16aa308c6770c21 0x166c2e245ab8b2a 0x1da60e8820c8b8b) (w 0x19b23b5c1930559 0x16642d6476d8cde 0x16b622985668b33 0x1dbe36382b70e01)) (q (w 0x5bc2ed86690b65 0x1dc62fa83228bb7 0x164e0b785930b6d 0x83a2dbc1d50421) (w 0x19bc30f47738326 0x118c309c6130eeb 0x1de61a283ba8eef 0xa1421081410181))) (q (q (w 0xa160c982108283 0xeec1dc8351008a 0xc7438a86748843 0x1dee18586758b06) (w 0xb12251c4b50945 0x123437542c58bb6 0x1df624986fe8bb7 0x1bc2060c27b0181)) (q (w 0x8323bfc6af023a 0xfc421d478183aa 0x13723c2c44d0f07 0x1e1e28a851306d2) (w 0x1e2606e825f054d 0x1e2e1b3836d0a2d 0xef41b3839507ad 0x165c327478d8776)))) (q (q (q (w 0x1abc23c86f08f1f 0xc9c19483d68f23 0x198433b86448f27 0xc140e482e68f2b) (w 0x1e6610d831e8f2f 0x20232cc6650cb1 0x19dc32a479b807a 0x191638a86448cab)) (q (w 0xc2c2bf85d30635 0x1b140bf86f28ba7 0x195c33785d08cef 0x1c560de83708ba3) (w 0xb923cec1cf0419 0x16123cfc31b0bba 0xc2d887a18cce 0x7140e587a382de))) (q (q (w 0x1e9e33786568f4b 0x174628f85d10529 0x195e32b866f0c69 0x16162c385850005) (w 0xeea2c3c35f06a1 0x14d429047a9803e 0x156a3d6c24b0f57 0xee23d7c2970e4a)) (q (w 0x76a2c3c3bd0b0e 0xadc35247b183ca 0xf2c19546a5856a 0x166e2cd85e48f67) (w 0x12922f2c5350afd 0xadc18f47b582fe 0x165e2cb85ee8f6f 0x193a3dcc48f0dbd)))))) (q (q (q (q (q (w 0x199c2d845978b2e 0x1a3a306c16f0c1a 0x1944324464f80ca 0x832328c5e10c93) (w 0x8323ddc1e703d6 0x92c17247bd835a 0x139c32882e68f7f 0x19bc32347c18392)) (q (w 0xb9c32884e48c8f 0x1f0e20a84028ca3 0x127a3e2c59b05c5 0x86c34947c78966) (w 0x7e410e86938d7a 0x1a1634286928d7b 0x141a349c4ed0b01 0x199431b47c989da))) (q (q (w 0x19961a283bc8c6f 0xed23e5c4190655 0xcec1d947cd8042 0x1f46020820c8f9f) (w 0x13723e9c175047d 0x1f5628885150372 0xab23ebc347087d 0xa0c2a447d98482)) (q (w 0x83a3edc5630ad6 0x5c411d47dd847e 0x10c1dc423b847a 0x159c0de84da847b) (w 0x192427347df8ac6 0xa9c0d7819a8fc3 0x1e842fa47e3855a 0x1e8a2fac3230006)))) (q (q (q (w 0x19423d0c2430492 0xb419547e58392 0x1f9e1b0834c805b 0x120e24183290909) (w 0x1d4a242c0430779 0x6f42b347538e42 0x19434347e98ac6 0x55a35cc6b90fd7)) (q (w 0xa9a3f6c48d019a 0x19bc2d447ef84ae 0x160c39385588fe3 0x19e23f9c5350e4f) (w 0x160c23087f58eea 0xdd41bc85f48fef 0xda41af84ae8ff3 0x173e2e7831a8ff7))) (q (q (w 0x148a3fec3a309fd 0x109216fc4e905be 0x138a3ffc437086a 0xd94018480189da) (w 0x132428b401b8036 0x187e3f8861e86cb 0x1fc609384650e2e 0xf1419185f70c15)) (q (w 0xf8c1ed85f4878b 0x84c259851687b7 0x17de161831f0ab6 0x182e1bb811d08c9) (w 0x145c28881ef0ff9 0x2c0e881769007 0x55a402c1950312 0xd1421f48078236))))) (q (q (q (q (w 0x1ef63de82109013 0x193a405c3730771 0x1d3414a480d879e 0x203e2d781568e9b) (w 0x12b2408c049008d 0x66a409c18d099a 0x16bc38b4815835a 0x19e633c85828b5f)) (q (w 0x15ec336c66d0cde 0x17f62fe83228cdf 0x185a319c633093d 0x166c34046178c56) (w 0x20662c182e9102f 0x10ea2ecc5f30bb1 0xeca2f9c439003e 0x159a40dc32d077e))) (q (q (w 0x176414c481d859e 0x2086220856a903f 0x208e2f9834f0871 0x2096010801f0555) (w 0xa94153801d0335 0x20a606b8156904f 0xaaa3a1c7430b05 0x634256482b836a)) (q (w 0xd32417c4d1105b 0x20c625584ad0042 0x12c2419c3490961 0x158a39bc4ab0e6e) (w 0x49c17448358992 0x20de0d984da85d3 0xcb41db48398ad6 0x20ee0938464876f)))) (q (q (q (w 0x160a2fdc5fb0645 0xf1c1dc467d8cfa 0x12940d284c6907b 0x11542b3483f893e) (w 0x188e31586229083 0xa5240bc8170b05 0x205c172484381ae 0x160c3fa8462902f)) (q (w 0x211619983ae8feb 0x1442423c3450871 0x27406048498992 0x1e1606f87848183) (w 0xa38bc48b0e2d 0x1644001458f8b1e 0x16262c480028b23 0xa2c5c58b0005))) (q (q (w 0x16c40b740038b1a 0x16c62d9816e8b1b 0xc8a0b7c5b502dd 0x1a042c143238bf2) (w 0x168e31585a28b07 0x17fa2d9c6670c59 0x199c2dc45b58cce 0x16fe33385be8b73)) (q (w 0x16c22c4c6690b11 0x197c2c545b18cd2 0xe32580028b17 0x183a191c64b0645) (w 0x18a431345f98c52 0x163e314858e8bff 0x16422fdc6290bf5 0x6cc3ad45918bce))))))) (q (q (q (q (q (q (w 0x183e24688288bcf 0x1082313c48b0fe1 0x110c2fd4421800a 0x5542174629888a) (w 0x19ec3ba861508ce 0xddc422462b8cf2 0x192e27685028c5b 0x145a303c7750c0d)) (q (w 0x13fc0f7817109ba 0x66a333c7d50cbf 0xe041dc46698032 0xbf617e831a8d03) (w 0x1fda3adc7750cf1 0xd6439547f186ee 0x1c05187e28fef 0x21162ce85e89053))) (q (q (w 0x1732425c7430a0d 0xdfc1dc45cd8b1e 0x145c0f784fe909b 0xc242c9484f8a22) (w 0x214e2a0883490a3 0x215619a832f0be9 0x182a3a1c7430a05 0x28c200460b88f2)) (q (w 0x2116422831e90af 0x1c7618f871d0ab5 0x21a42cc1c70e55 0x1324401485b8426) (w 0x212e276884a90bb 0x84c2c084eb0a29 0x1474270857a90bf 0x2002270c76d08c2)))) (q (q (q (w 0x14d424987230f2a 0x171c03382288f2b 0x13d439548618b62 0x14cc2b344f789ee) (w 0x219617f867490c7 0x219e08e847908c5 0x1442414c0a91051 0x6ac26148698966)) (q (w 0x21b6276857a90d7 0x10f421c80a30809 0x21c626584aa90df 0xd0425548738682) (w 0xd8c1af851090eb 0xfac2fc862e90ef 0x84c33a43eb892a 0x21e6072843c8bf3))) (q (q (w 0x15621c3c399070d 0xfa2435c55510d6 0x26628f851d0132 0x20a1f4c0e3087d) (w 0xbfc2be487b8736 0xe4c1c784e290fb 0x22062c9864290ff 0x12b20e0c0290381)) (q (w 0x127a441c4b106c6 0xd2c21e486990d2 0x221e2f4831e910b 0xf6a444c0ad0155) (w 0x3543fc488b80de 0xb0411283188ff3 0x15fc29e853b09ee 0xd04437488d8b02))))) (q (q (q (q (w 0x132c4274341864e 0x984152488f864a 0x11fc23e832a9123 0x12ac01081989127) (w 0x9dc1334895895a 0x1cea44bc2ad0556 0xabc2b2473b8822 0xf94068842e9133)) (q (w 0x2276269832a9137 0x227e227844b0655 0x21d2450c4cf0955 0xd844184875899e) (w 0x115419548a38956 0x107c3ed48a588ae 0x10641ce870a914f 0xc9c26987da8e17))) (q (q (w 0x22ae17f831a9153 0x22b621e84a90555 0x60a457c2ff0639 0x16fc0e648b18b76) (w 0x196428e45bf8b1a 0xb242b3451d8cf6 0x22d614385489167 0x152245bc0290229)) (q (w 0x20a45cc4db02e6 0x150c45948bb82b2 0x22f61b3888e9167 0x213a45fc0530101) (w 0xdcc1db48c189a6 0x230e426832a876f 0x159a462c3450955 0x16c42e348c78a8a)))) (q (q (q (w 0xdcc1de42298452 0x1354264819a8b8f 0x232e11285929193 0x23362598751093d) (w 0x233e193833b10dd 0x10fa468c0b10155 0x88446548d387b2 0x235613582509197)) (q (w 0x17ee2fd865b0a7d 0x10ea32dc3970f95 0x144246bc3fb01ce 0x13243b388d98732) (w 0xe641dc48db878e 0x1ece1e387b291bb 0x230619583cb1181 0x11623e7c3cb0f9d))) (q (q (w 0x22c246fc3250652 0xe6432f48b18342 0x236646c884e8cbf 0x213a32fc65f0fa9) (w 0xf2c19283bb06c6 0x23861e783ba8797 0xef2471c5cb049d 0x12cc42748e588d6)) (q (w 0xee4196837f093e 0x65c419484f8776 0x65c1a484ae91cf 0x23ae1a483ba91d3) (w 0x211a476c4110809 0x23be1a2843d0146 0x23c6053809f1011 0x1cda479c29f0acd)))))) (q (q (q (q (q (w 0x15aa47ac4ab06da 0x228247bc4d105a6 0xf8421548a1867a 0x23ee1f0842891f3) (w 0x10ba397c72f0ab5 0xb9a309c4610c26 0x166c17345e38bc6 0x23fe2ec829691fb)) (q (w 0x144619583a30a21 0x22d2480c4c90955 0x106c2a44903883e 0x241e1438564920b) (w 0x2a484c76f0aad 0x243600e890b8146 0x1b32487c3470879 0xf241c449118586))) (q (q (w 0xc142c04913877a 0x10f4208873c922b 0x1f2248bc7d7068e 0x1c436045978b2e) (w 0xaf4183831a9233 0x85410b858c9237 0x484092858e923b 0xbe415d831a923f)) (q (w 0x85410b816e9243 0x249603386c09247 0x842493c2330419 0x1dda494c7bd033a) (w 0x8423bbc8fb07c2 0x1ec4108492b8042 0x974298492d841e 0x24be1c483b884bb)))) (q (q (q (w 0x12b2498c233041d 0x104442b49338312 0x24d61ca838890af 0x24de059812b028d) (w 0x1c7610e84b50e39 0x26e0a4809b0299 0x82249cc1b30339 0x7c402d493b8312)) (q (w 0x1f2202dc145028e 0xcf4195493d8426 0x1aec0bc8210927f 0x250e15686c69283) (w 0x27e238809f0015 0xed23f2c3050fc9 0x18e44344945868e 0x1e5c3f285e109d6))) (q (q (w 0x17863ab856f0efa 0x21a607380e90015 0x1ce404f49478bb6 0x1c2c3ab87b90bb6) (w 0x1ce64538562813f 0x229e3ed88b90fbd 0x5e4120824b1285 0x1c3c32a84a10a46)) (q (w 0x1caa45cc5030c9a 0x1cf24a1c5390a6e 0x9f413249498862 0x25361de87b89297) (w 0x253e21c890d0879 0x12c425981790f5d 0x15bc24d47af8956 0x1c0415c87af12a3))))) (q (q (q (q (w 0x30c226844b0d3e 0x1d544a386c70882 0x20243ab8345108e 0x211c39e87b90bb6) (w 0x1ebe3dc85db068a 0x1d5421f809f0765 0x1ee43ab85db0872 0x92c2b986d2813f)) (q (w 0x1c0415c80c3052a 0x1d544a386c7113e 0xdfc390869f087e 0x10e43ab87b9013e) (w 0x14d42ac49538bb6 0x254c220813b0cc2 0x1b1c44f87010572 0x1a7c21f8755128e))) (q (q (w 0x10e404f837f0e42 0x176c3dc87570dfe 0x1d5a04fc7570ade 0x20342f049538ade) (w 0x1ee408c812d0d5e 0x17863ab85730da6 0x8321d8c3b10cbd 0x143627f850d03d2)) (q (w 0x197e0b8822d0f0d 0x24a415382af0b9d 0x199c286865f03b6 0x1abc35d815b060a) (w 0x11c4052812d0bc2 0x14d439486fd0762 0x110444f84190e02 0x1bfc19d832d0876)))) (q (q (q (w 0x1bec4a9877d0652 0x2c3c2869f0f5e 0x176c3dc809f068e 0xec63ab85730da6) (w 0xae629a82b90ba1 0x17542b186390f8d 0x14362e882950a66 0x14cc24f86570a3d)) (q (w 0xabc2b585670966 0x92c15c87010a1a 0x30c21a89470d8e 0x1a7c2b986d30762) (w 0xcb43ab800b0f0a 0x1ee42ed809f068e 0x1bec4a9877d0dfe 0xc1435742b98f5e))) (q (q (w 0xec6239847d0afe 0x66c286c50f0419 0x8f415281b3106e 0x1b1c1d884710082) (w 0xd1c28f82410496 0xcec15c83850dfe 0x1e9c3ab85db0f72 0x12cc24f86350eda)) (q (w 0x27c19689530efa 0x15ac43187af0df6 0x1aea2bfc5db0896 0x70c0e485cf841a) (w 0x11c423e86ae8ba3 0xb9a2eac1190236 0x18ec2cd84e50af2 0x17422f0c6350c8e)))))))) (q (q (q (q (q (q (q (w 0x1f7c2f083b90a1e 0xe1437d84b3093e 0x174629987b90eae 0x1aec3c7893d0419) (w 0x13b42be87e50ce2 0x250425245e1860a 0x19ac2cd870f0f2e 0x19435d46578ce6)) (q (w 0x6d40bb822d0cbf 0x195c2be84eb0a26 0x178437e83cf0d1e 0x8f435783bf060a) (w 0x151423880410262 0xcb42b187390a66 0x1ebc37d89530efa 0xe142bf85d50896))) (q (q (w 0x1d5c2ed87b9013e 0x3f405f46578572 0x11c421281310502 0x127c31a876d0762) (w 0x195c259855d0ba2 0x1df4196857f0baa 0x243d786fb12a6 0x27c19d82b9070a)) (q (w 0x112c21d87570f72 0x12f430640bf8bb6 0x127c04c81c7048e 0x1c3c32a82e705ca) (w 0x19cc33583050b36 0x123423e83b10d5e 0x14d4204875708ba 0x5e4108865e8133)))) (q (q (q (w 0x84c45740fd894a 0x1e5c35d820d0763 0x3f431d85f10b36 0x1bf41e7868f02ba) (w 0x8f435783bf0bc2 0x26423880410262 0x175405f87010a6a 0xae41c285730da6)) (q (w 0x1ebc37d87570efa 0x1bfc3dc809f065a 0xcec461809992a6 0x1ee43ab85db013e) (w 0x12e425b8942817f 0x2fc1df86330bc2 0xc1432881c3038e 0x1df41c686ff065a))) (q (q (w 0x13b42b986d30df6 0x27c19d80990656 0x1d5c3d789530bb6 0x4b400540bf8f72) (w 0x224c23880fd8262 0x264195837f068e 0x1ee42ed809f0676 0x2fc37e42b98eae)) (q (w 0x1b4c15c86af0236 0xdfc41e87570ae6 0x27c19d80990656 0x2663ab87b90bb6) (w 0x1d5c1f6873d0f71 0x27e04c85db0862 0x1b4c38984ed1171 0xfb41ec8573114e))))) (q (q (q (q (w 0x1d5c04c83f70dfe 0x1df437d86fd0bb6 0x25341a284370df6 0xfdc3dc83bf078e) (w 0x2641f6832b013e 0x1ee41dc87570bb6 0x2fe19d83bc813f 0x27e2ed87b9013e)) (q (w 0x27c3ab846b0131 0x27e476843c8133 0xeea15cc0a10015 0x1cec21e43f7926a) (w 0x13cc2be44bd8776 0x10ec1b0834e8abb 0x77c3d1457f887e 0x89c2cb88ae8ba3))) (q (q (w 0x17560c8892c8b2f 0x6622edc1930555 0x178625584b10366 0xd1c3eb84110879) (w 0x18ce1e7868e8c1b 0x18d610e821b0dfa 0x178231dc3450961 0x99c1534651868a)) (q (w 0x225c0cd8173035e 0x27e04f843e8cab 0xf5a32bc24b0a41 0x1e9c29043d7873a) (w 0x197e2e282028a43 0x2022333c24b0525 0x12f61a28665097a 0x155a338c4111291)))) (q (q (q (w 0x86c457470f8a6a 0x1cee1df85068e53 0x12b23abc17f0df5 0xc04171477d8992) (w 0x5e43ec47af8486 0x1f1e3e385628f73 0xd423ecc36306a1 0x124c28f47e586c2)) (q (w 0x1c4032868a901b 0x1d5e3ab86c68d17 0x1aba41ec0d70855 0x1a2c35d48638236) (w 0x1f163e285829173 0x163c2e048c385fe 0x15c413241cd839a 0x64410845c185ea))) (q (q (w 0x24f61cf84fe926b 0x8a4a0c5130a2e 0x220c1a649438692 0x6d40d78208928f) (w 0x253620984009293 0x83a4a9c43d0801 0xeba4aac1b5035e 0xfec2bf43af86ee)) (q (w 0x25660c882ac92af 0x27a4adc5350dc9 0x2842e0409f8ae2 0x124c364495d85ea) (w 0x25860ca821092bf 0x12b24b1c195041d 0x20da4b2c5710936 0x259e2b2856706da)))))) (q (q (q (q (q (w 0x152420d83271071 0xe443fb483992ce 0x140c0f181a704e2 0x140e282857d0af6) (w 0xa921eac32907a9 0x12d428247f7840a 0x25ae015810e92d3 0x1192289c4c90a25)) (q (w 0xf4c195496d86ee 0x21bc003834e92df 0x13b43a14971880a 0x6f41b684de8e87) (w 0x724272436d8ac2 0x25ce26884ac8ac3 0x19f24bac0430279 0x184a396c4930e5a))) (q (q (w 0xda426f461387c2 0x1c04223869e92ef 0x149c054826692f3 0x143426d452784fa) (w 0x25e437544db86d2 0x25ee13e82a48a1b 0x25f621c83631045 0xaac15280a104cd)) (q (w 0x26060e1820692ff 0x260e4bf82eb0549 0x6e44c2c1b3041d 0x1f6426d83ba930f) (w 0xc941c4870c89b7 0x262626a89408fb3 0x45a02ec03f00b9 0x2494343498b816e)))) (q (q (q (w 0x215e2198856924b 0x24da41dc48b1075 0x123441e4937861a 0x23e624388f8907b) (w 0x18b24acc0e912b1 0x122c433462d8912 0x182e244860a90cf 0x2622246c48d1135)) (q (w 0x123c315489b82e2 0x3bc00380f0891f 0x3c624388fa81df 0x27a315c44f119d) (w 0x12243f8409f8ae6 0x1dde24387768fe3 0x136a243c4870c25 0x167c03944db8f7a))) (q (q (w 0x124c25040738b16 0x84402287b08b3f 0x24e2309c3b9041e 0x76a3d8c0210952) (w 0x13fa467c04503d2 0x61c0bb48fb864a 0x12cc4a04939841e 0x26361a7843c9313)) (q (w 0x259a26ec8fb09b9 0x1f641a848fb8326 0x12b444184de931f 0x2646029808689bf) (w 0x1592262c8810989 0x1e443bb48818992 0x159413e82a68eef 0x265612c849a9327))))) (q (q (q (q (w 0x1baa4a3c9470961 0x265e37f86f111f2 0x1d024ccc37709d1 0xdbc018499b839e) (w 0x267e07282a6933b 0x5da4d0c19309bd 0x10542a449a384aa 0x269e29a8706934b)) (q (w 0x229a0efc1df0b7d 0x12d42ab45bf883e 0xc3412a82f49353 0x224400e82a69357) (w 0x268c15349ad84c2 0x1f2a4d7c01d0316 0x1f2e21d843f06c2 0xd9e1b483670ad5))) (q (q (w 0x26c613082550a91 0x83a4d5c12f1355 0x13744a049b3830e 0x26d607382a689bb) (w 0xee24dbc1930549 0x19b42f249b9808a 0x2416482856a8cdb 0x92c14a49bb8aca)) (q (w 0x26fe12b82a4937b 0x22524e0c11b0d59 0x124c37948958992 0x1b7c1bb86f09387) (w 0x270609389c0938b 0x1a6a313c3770c4d 0x1afa34dc0d70196 0x47435449c78392)))) (q (q (q (w 0x1a6406686c29393 0x58434740cd8d36 0x1a6e032868882c3 0x160a361c37309cd) (w 0x5fc382465f8cbe 0xf3c28b49cb8d9a 0x273e06b8296939b 0x174610180370ba1)) (q (w 0x1b7a2a5c41b0a95 0x87418e49d180e2 0xad40b1831a93a7 0x68c139816e93ab) (w 0x37c071800a93af 0xb4416480ea93b3 0x12024edc009000a 0x27760a3814300aa))) (q (q (w 0x195a4cbc617132d 0xadc422465787c2 0x178e2f18464908b 0x277e0fa81ef010d) (w 0x21424f0c4730291 0x232c32e4851860e 0xaaa139c2730a7e 0x14644bf49e381c2)) (q (w 0x20ce0ca883293cb 0x137a00bc0170305 0x15f24f3c4ad130e 0x13924f4c5050a9e) (w 0xe1448649eb8c92 0x27b61c283b8921b 0x21924f7c1230b09 0x6244b949f18426))))))) (q (q (q (q (q (q (w 0x144c0f4894092e7 0x23f647e858293e7 0x8c44fac22d02ed 0x27e60c4820e93ef) (w 0x16324fdc0d30b09 0x2642ce49fd8b72 0x280620e814c93ff 0x205a501c9ff0bd1)) (q (w 0xf5c1dc4a058496 0x13642b643d78e1a 0x15b610e886489b3 0x12842528357098d) (w 0x1e2c1d1832a898f 0x47c4f74a078a2a 0x27ea504c58d13df 0x7243e249fb819e))) (q (q (w 0x1b4034858e8f8b 0x281e20c8a069417 0xa12506ca0b02dd 0x13e444e4a0f8386) (w 0x25ba508c5150a2e 0x284e508896f87a2 0x219250ac1c905c5 0x25446a4a178132)) (q (w 0x17e246ac2e705c6 0x286617f85f98132 0x286e4b3827d1071 0x2a50ec4930a45) (w 0x6f44164a1f81ba 0x288610e8674905b 0xb3c26784570ad5 0x19e432384e888af)))) (q (q (q (w 0x190c2634a238926 0x9fc15245938b26 0xd542aa4a2584f2 0x282c4914a27893e) (w 0x28ae0c3897e9453 0x1e72129c5cd04a5 0x169409445cd8456 0x83c35d41298b16)) (q (w 0x84c0bc81ff0b17 0x94e04a82528b4b 0x1e761598223063d 0x1632516c03d0295) (w 0x7ac2894a2f8562 0xdbc0174a3183e6 0x28ce20f89b086df 0x1e662ce85e90f31))) (q (q (w 0xf3c26a82370a2d 0x1a944888698946b 0x1a9611789b28d33 0x5da488c2d10acd) (w 0x1a1a51bc235046e 0x86c51cc695056e 0xe1a51dc31d0636 0x108c0604387808a)) (q (w 0x1acc08e86f48183 0x28fe03886ba947b 0x23f2520c18d12fd 0x49c17f886503fa) (w 0x290e264856a90cb 0x1ba637480d70d89 0x2642522c1210be9 0x1540414991846a))))) (q (q (q (q (w 0x3840cb8942948f 0xefc0454943804a 0x14003813c9493 0x29361e789909497) (w 0x20a527c1270d7d 0x1540a24a518056 0xea404d897494a7 0x11f405c814494ab)) (q (w 0x295e05b810c88fb 0x36a45bc2cb116d 0xd6c2fd40db8b42 0x17ee10e88448b43) (w 0x2966097812b0015 0x52252dc0490105 0x150c2b34a5594aa 0x13b43714a5d85a2))) (q (q (w 0x2986186817694bf 0x298e36082b70dcd 0x299622a80b90221 0x512334c1b10cd1) (w 0x22020f8c31103e2 0xf742fa4a678a86 0xba60e482e894d3 0xdee092837b08cd)) (q (w 0x167a0f2c1e502ed 0x1c43714a6b82fe 0x1f403b83a894db 0x5760ae86ae80ef) (w 0x11a537c0710dc1 0x23d421e4a71872e 0x29d61ce848094e7 0x19434681270d11)))) (q (q (q (w 0xe040234a7782ae 0x29ee1dd868a94f3 0x1eca53ec13108e1 0xd141dd843d0822) (w 0x1fcc3834a7f9012 0x29ce1a28a729503 0x211c1a0890d0ecd 0x231447a873712ee)) (q (w 0x290239bc4df068a 0x2a04384490d82e6 0x2a061a2843c9483 0x99a541c4b50e5d) (w 0xe641da4a8584fa 0x2a1e26689408733 0x1f9e00f84350fcd 0x10ea3f7c0dd0fdd))) (q (q (w 0x2a26072899f0a5a 0x66a4bfc83912fd 0x269c4064a8b8042 0x19c34a4a8d8e0e) (w 0x1c5c3564a8f8dce 0x13b43374807900e 0x6340dc84ac9523 0x2a561c2800a9527)) (q (w 0x13f427d839f13bd 0x2a5e021858689f7 0x204043836b0061 0x26760df899c86d7) (w 0xdea1d7c489075d 0xb244c9437b8916 0x1226244896c8917 0xf524b6c2351425)))))) (q (q (q (q (q (w 0x2a3438143d5864e 0x13b428249938e12 0x2a360f481769427 0x13863ba87a709c1) (w 0x1aca54cc41108e1 0xc471415b82b6 0x137626e87868007 0x17920aec15d0d1d)) (q (w 0x56c351478788e6 0x25044c284dc82b7 0x26160c3820691c7 0x28aa54dc603066d) (w 0x13dc2814a2b82e6 0x29cc0d987368a07 0x6120d9c8c50c76 0x16c412885bb0002))) (q (q (w 0x61612082e88003 0x1292128c0510751 0xf6419685230f72 0x24b2174c43b087a) (w 0x97c4da45bb82f2 0x1ee60e781768e6f 0x1c72539c2631369 0x874101471d8586)) (q (w 0x97c07387e28407 0x2a7e2b986f4953b 0x2a8615680a9112d 0x2a8e05681670219) (w 0xdaa552c1670285 0x181c1d7416982d2 0x152e2a585308c0f 0x2632553c4230295)))) (q (q (q (w 0x263620283270822 0x287202fc3c700bd 0x26342bf4a1d87c2 0x26ce11889b2931b) (w 0x19524c2c2311309 0xb41b846559052 0x152c4da402d89ae 0x135e1f28a6886e3)) (q (w 0x1ee22a5c3cf13d9 0x1ee61078211036a 0x245a414c49b0961 0x10143eb49ed81d2) (w 0xaa2534c0070c1a 0x18ec29784af06da 0xd8e1b1834e8553 0x14121b6c8ef0015))) (q (q (w 0x20b4486452f843a 0x23be08080ea905b 0x1afa2dfc5bf0fbd 0x228a3cbc6a70f2e) (w 0x6b444d48a38992 0x225426484ad1137 0x24360ea8928912b 0x1222554c3890779)) (q (w 0x1d6c24446078c0e 0x2ab60f6823e9557 0x149421e88ef0acd 0x23be42e8823069e) (w 0x10f429685e70559 0x19c346452d8876 0x29d22f3c0990b5e 0x217c3ae43d587aa))))) (q (q (q (q (w 0x167417f85e90cd6 0x2a24167852c8b3b 0x1dbc2ce485f81ca 0x27c428a459d8132) (w 0x25f420984810746 0x200c239859d10ba 0x27c604c875907aa 0x1d6429680c30bcd)) (q (w 0x284411688b88bcf 0x22cc4be81770826 0x1b7c2f3885d09aa 0xf561ea880313e2) (w 0x28fa0b0c1610d3d 0x25b400281db124e 0x25f41fd841311de 0x11cc2ce885d09a6))) (q (q (w 0x200c36f83d50ae2 0x292c4ce808289a7 0xb54140827f13ba 0x14942408567074a) (w 0x217426a897d0826 0x120c2b884730b3a 0xe96269880307aa 0x159c269c2d102ed)) (q (w 0x25f4209852512da 0xe942ce885d09aa 0xe961ea84731006 0x181a292c6270de1) (w 0xcb4378859d824e 0xe7424084130872 0x11cc36f83a5077e 0x179e209896c874b)))) (q (q (q (w 0x149629680c30a49 0x22cc4be85e702ed 0x1b7c292885d09aa 0xf541d2880308e6) (w 0x14960b1869e87ab 0xe94401885f07aa 0x1bc42ce86de874b 0x12042098439065a)) (q (w 0x11cc1d283bf073a 0x20ec30e8692874b 0x1bf437889c505fe 0x1b4c1d2847307ab) (w 0x17c41d843a58ae2 0xe7441d8a070c4a 0x11cc24086f1138a 0x11cc1ea83a50832))) (q (q (w 0x14b604c875a8763 0x1aea2cec15f0d59 0x281c2f182330392 0x1d641ce82ff024e) (w 0x11cc24086f1138a 0x1a5a1cec0990832 0xe741ea45e382c6 0x1b4c1d284730762)) (q (w 0x32c388439d8ae2 0x1dca065c09913aa 0x2aac36f43a58466 0xb3c4cf43b18132) (w 0x178e0af85e287ab 0x15b22f3c4ed0df9 0xddc400456d8132 0x18761a187528c0f))))))))) (q (q (q (q (q (q (q (q (w 0x43a313c15f0d5d 0xc6234bc0ad01be 0x1a6418f4711843a 0x19d604c86748eb7) (w 0x1a1a401c30b0d6d 0x2a1a41dc69102fe 0x654258485d82e2 0x754005485f8696)) (q (w 0x104c20c88229173 0x1c0c0bf86ca91df 0x19ee04c867a933f 0x1fd2422c0991089) (w 0x215c15347f58132 0x208c477897090af 0x256c37349d5873a 0x2564073800a92b7))) (q (q (w 0x9043cf4959855a 0x64c2ed82ad055e 0x55e04c81568f3f 0x1192214c0990851) (w 0x26423144658132 0x118604c846088c7 0x10ba216c0990859 0x264215442f8132)) (q (w 0x119e04c84668857 0x1fca3bdc0990ef5 0x2643a647f38132 0x1c9e04c87268e9b) (w 0x19e22c1c0990b05 0x26433f46798132 0x19f604c867c8cff 0x203a40cc0991031)))) (q (q (q (w 0x264461480f8132 0x1d0e04c87429187 0x1472396c0990e59 0x264398451d8132) (w 0x19be04c866e8e63 0x205a336c0990cd9 0x2643e248178132 0x212e04c884a8f8b)) (q (w 0x197a4f8c0991445 0x26447e465f8132 0x219604c886491fb 0x28822fdc0990bf5) (w 0x2645024a078132 0x288604c8a82940b 0x2a42511c0991481 0x2644034a418132))) (q (q (w 0x292e04c8a76900f 0x1382397c0990e5d 0x2643cc44e18132 0x26604c85ae8f33) (w 0x16be44084c91209 0x182a482c2a10421 0x185c2164a758a5a 0x215e42b853094ef)) (q (w 0x2722541c8d90771 0x131a4e4c1570e2e 0x82c35d4a8782f2 0x2a260e781f68417) (w 0x20d452182831349 0x2a460248144934b 0x2592555c28305a9 0x1aea44dc4c91136))))) (q (q (q (q (w 0x274c1098aaf8ee6 0x25ec2b34ab1863a 0xd244144ab38592 0x95c4da4829832e) (w 0x1e0e073878284af 0x942487c0e9121d 0x14c544425189f2 0x1e411f49b5861e)) (q (w 0x2ad60da8a2a9513 0x25ee164897b1101 0x2ade002800901d9 0x70255cc3f91011) (w 0x7060c684cd0596 0x2aee42481ef06c9 0x55a262c1ab0989 0x23e06280f7011e))) (q (q (w 0x43c55ec70b0115 0x2b0603c814c957f 0x1604561c9ff0cd5 0x17c4335888c958b) (w 0x223617f858313fe 0x2b1e0a681090105 0x1540a281090115 0x2b2e0e188fc9593)) (q (w 0xef2566c1c91031 0x7544824acf87ee 0x2b4647d8206920b 0x17e1dc805f008d) (w 0x644569c25f0015 0x12c256ac2ab054e 0xf843fa4ad78326 0x2b6e1f0846695b3)))) (q (q (q (w 0x173a30fc61f08cd 0x79c0bb4add8386 0x79e2b3827f0fd2 0x1b5a56fc2d309a5) (w 0x26e40234ae18496 0x1226311848895c7 0x10ba4b8c97107fd 0x20c2572c46702aa)) (q (w 0x27fc4434ae78992 0x118e1f08462910f 0x221a574c3e1085d 0xbf43574aeb855e) (w 0x1dfc40742fd8da6 0x201c4e486d095db 0x1a7c3bf80ca900f 0x280c18d40cb8d8e))) (q (q (w 0x2bbe0028aa89393 0x1932578c6590cf5 0x12aa579c50913fe 0x203a57ac83106be) (w 0x58c3f64af781ae 0x2bee30b842e95f3 0x221a57ecac30af9 0x148433c4aff843a)) (q (w 0x119c1bd8a448a43 0xcbc3ba847708ea 0x123c33c87f1066a 0x10ba197c3e106ee) (w 0x145219ac467075a 0x86c33a47f1879e 0x1a4e56186928437 0x22ea3f0c7e10cf9)))))) (q (q (q (q (q (w 0x3843b248bb804a 0xc3c5304027804e 0x1541e8808a8ecb 0x241e13f8906948b) (w 0x29862b18aab0ad5 0x2bf2555c6490cf9 0x2a41324b0189da 0x83c28584ac9607)) (q (w 0x1cce4ff8732960b 0x19ea304c6090cfd 0xddc3f04b078c6e 0x2c1e58384a08fc3) (w 0xf84584c37708cd 0x195a585c6c50d82 0x35c41e89bd0aa2 0x196430a86250bb2))) (q (q (w 0x1e8a2a8c3e10c42 0xb9c01b8011038e 0xb9e33c85df101e 0x17da310c6090c59) (w 0x17f22fbc5e90cc2 0x19fa312c3c30782 0x195e199862d94ee 0x3c0f182750f45)) (q (w 0xc7c04780f70352 0xbfc562400f81f2 0x3de29a866e811f 0xee41dd83610cb5) (w 0x5dc13f82a681f3 0x264a0d4c1871346 0xabc15382411436 0x160c32c85f10636)))) (q (q (q (w 0x1aca0f1c2f70cf6 0x15c40f1827582be 0x6a60c981a9061e 0x18dc32c82e90dd9) (w 0x1a8c33d8441088e 0xabc16387091446 0x268c0bb82a70592 0x2bc44c941e38e0e)) (q (w 0xbd4120829b1436 0x1c1c24981e3039e 0x64c38181870ae2 0x234c37641a98352) (w 0x1cb456c87f5065a 0x8ac0ae877a83c7 0x73c359820d0426 0xa6e0c881a914b2))) (q (q (w 0x15c423c81e30e0d 0x46438181370dea 0x1c244d385d283c7 0xb1c164815b0ae2) (w 0x11e456a86b3055e 0x78c00581350dea 0x64c0bc829b02ee 0x6a452c86b3030e)) (q (w 0x6a6155815b8322 0x6a412a815b0f71 0xb1c16581768353 0x56c0d482ac83c7) (w 0x17a4007831a82b7 0x203c01a85a30b32 0x3e0b1867f13fe 0x16dc4ac86ed088e))))) (q (q (q (q (w 0xa7c15780c30e12 0x78c351815b053a 0xb24166817682c7 0xa7c3dc416382c6) (w 0x58e0b1817502b6 0x1acc0d4c15f101d 0xa8417a811914b2 0x56c49a80c30422)) (q (w 0x1acc51e81a883c7 0x61c0ad80c30eca 0x15cc0f182eb054a 0xb0c00741a982c6) (w 0x3e35186ed088e 0xa9415c80e101d2 0x58c0ea87090186 0x3a0f1c1a902b6))) (q (q (w 0x64400580dd0e6e 0x75438480c303c6 0x3e0d4815b02c6 0x268c12a89871375) (w 0x24d400e81cf054a 0x78e007816302b6 0x124c28e83e1153d 0x64c47d87030a66)) (q (w 0x56c0f182b9054a 0x15c4383800f02c6 0x3e0ad88690dda 0x3e00781d50351) (w 0x13a20adc15f0ef5 0x1ba4216415f9556 0xadc36c40f181e2 0x1bd409386d682c7)))) (q (q (q (w 0x78e40f85828353 0x206214dc1c31185 0x8c449d42cb8496 0x15f4207853e85d3) (w 0x27fc33582ff011e 0xb9417c858c85d7 0x28ba0aac15513f6 0x554407874d13de)) (q (w 0x5562c1859b0f42 0xacc1b0c06b00de 0x17a418e831f05f6 0xb6c18d44e993fe) (w 0xb6e0d081a70526 0x21ea29fc4ed0d85 0x59c4b54395872a 0x16de0708a1e8b47))) (q (q (w 0x2b022e9c12b0285 0x27d410446b380fe 0x842361c255130a 0x287436d473785de) (w 0x1b6e36e86e50dc2 0x1f22372c4930df5 0x2b3c36d47b9843a 0x12c4038867b0cb2)) (q (w 0xccc57446db8936 0x1761cd805c8feb 0x15cc39b86db0d75 0x7c07482a10482) (w 0x1b0a36dc26115a6 0x229407646c383aa 0x203437b4819913e 0x47440686b48def))))))) (q (q (q (q (q (q (w 0x47437946b58dee 0x203c3d386b50d62 0x159c29986270cf2 0x9542d780c30482) (w 0x1ad62b9829d04c2 0x143c12883810d15 0x13e4241896d03ee 0x1ad440c832900a2)) (q (w 0x5dc0e9800504be 0x1b0c35d89bb09aa 0x9844c185730db6 0x14612a82a1053a) (w 0xca44b68a790d15 0x7de00285671032 0x7dc5198aa71361 0xbc44c18051009a))) (q (q (w 0x13540bb81d30d76 0x95412f82611376 0xa8436d829d0d86 0x1bf42f3852e809b) (w 0x7de48286da80a3 0x159c128c4150809 0x4bc548425f91da 0xbc60ac86270eb2)) (q (w 0x1ad60ac80810eb1 0x142361c49b0c75 0x27fc32689bb0966 0x98435d8255053a) (w 0x221a026c04d03ee 0x90440b40518426 0x55a0fbc0c3054e 0x115416a42618e8e)))) (q (q (q (w 0x25b42a088531102 0x13120b8c17102ea 0xca4554429d86b6 0x13161648a6685ab) (w 0x9642a188571165 0x1e2c22d46db8592 0x106e4408a430836 0x9ac0d38a0d0d75)) (q (w 0x116c3b986c688b7 0x1b2a22dc2b50426 0x1aec3b986cd0836 0xad422d8221042a) (w 0x84c07a84270586 0x1f34155441b855e 0x1041428a9688b7 0x1cfe39f83bc8def))) (q (q (w 0xcaa3c5c1190289 0x2a2c1dd47cd8e7e 0x7de0fb880e901b 0x10fa026c04d0555) (w 0x20661a283fb01ce 0xef240fc23113f1 0xa9241ec34706fe 0x135428b404d809a)) (q (w 0x62c166804c90af 0x1fbe16387ee90f7 0x702459c0071539 0xc9430e41c1846e) (w 0x234e19388ee8c3b 0xb2054c0a90875 0x59c564402d864e 0x3c621380f0864f))))) (q (q (q (q (w 0x16ba154c2a91011 0x28405445af82ea 0x1bde00286f68153 0xaa2016c3d30059) (w 0xd409442a9868a 0x4a619f832a806b 0x144c1b281711279 0xc0e181855c82e3)) (q (w 0xf4e35b860b0df1 0x119c230811913c1 0x182e29389668abb 0x1bec37f86e5160d) (w 0x23ee15a89c891df 0x4f409c803b0299 0x4e60f881468077 0x6660cc81ad10b9))) (q (q (w 0x6e649981b91275 0x20aa0f8c1271611 0x179c3f0482b835a 0x189a42ec6f10dbe) (w 0x2422482c1590292 0x242637e87010e26 0x1c220b1c1630d7d 0x22aa499c6cb056e)) (q (w 0x24f637c8935856e 0x1a5a4b5c0df1545 0x37c05546978e42 0x261616885ac9307) (w 0xc2e17f830b0d51 0x10a201dc03b028d 0x16d431e49938666 0x2140b3801a934f)))) (q (q (q (w 0x9043b5401b810e 0x146424884990a46 0x26c606b86c88933 0x144620c870b0a21) (w 0x19d242bc23110ad 0x2b42e946858d0a 0x27862998a408ba7 0x23e44fac6170cfd)) (q (w 0x29cc2af853091f3 0x125c1b888d704c6 0x235c13183fb1032 0x39416788ac86e3) (w 0x20663d883ba8abf 0x43a34dc69b0d75 0x1aa2456c1150502 0x2704368811d024e))) (q (q (w 0x1aa60e488fc823b 0x1a72445c06b1115 0x59434648d7856a 0x283652786c493f3) (w 0x63444881bd095d 0xc6c4e989329123 0x1bd450e870293a7 0x8ea383c6ed0e0e)) (q (w 0xe7211dc1ed0106 0x1c4ab4a1f8ade 0x22a628c88a892af 0x288e0d581a30941) (w 0xd96289839f06c9 0x197c2f4828f0eb9 0xbfc0e489ff0f8a 0x28ce24986d4945f)))))) (q (q (q (q (q (w 0xdba520c1c90e91 0xb3c4f141bf837e 0x278e1f08ae486df 0x940dd825505ad) (w 0x6ee01182ad0556 0xb5e37e86e51001 0x116e1da801f08b5 0xe22414c5711051)) (q (w 0x141dc851509f2 0x265e4cb867e89f3 0xab2327c64f0d75 0x644567801f0e6e) (w 0x1cde2b980050c9e 0xaac15681bd1345 0x1c0438e869e837b 0x149428686fd0df6))) (q (q (w 0x1aec39b83cf055b 0xab615686ba8e3b 0x149428689ff0bed 0x1c7415687010d3e) (w 0x188c4f186fe855b 0xcb41b9867f0c2e 0xf3c1dc83cf0776 0x1bac2b986f10e6e)) (q (w 0x107409445f78ae2 0x9c45b802311be 0x22411d8239035a 0x1cfa094c02501c2) (w 0x116c0028389104a 0x17c4109831f055e 0x4a40ac85730b06 0x6b615687370bee)))) (q (q (q (w 0x24ba02ec05d0771 0x6b4042805d00ae 0x15cc002812902ce 0xab439b80250bee) (w 0x8743898af280af 0x15c1df805d8dfa 0x265a02bc6bb0bee 0xf3c4bb850d1122)) (q (w 0x30c4a188e90ae6 0x15c1a481970376 0x15e02b88eb0e6e 0x221c15789a30549) (w 0x83c10985cd0a4a 0x1cdc02b81910d4a 0x268c16382a28253 0x173409480e103ca))) (q (q (w 0x64410886a5041e 0x159a02bc73700ae 0x45408981670182 0x30422a873c8183) (w 0x3841538737004a 0x30602b82cf104a 0x286c1e78a3709f1 0x13441389af04aa)) (q (w 0x21ec39b8573135a 0x8d427c412980ae 0x31c13041ad879e 0x24742e4824f012a) (w 0x2724146870704da 0x1bb433c87a70b06 0x8743518887043a 0x5dc0d68571110e))))) (q (q (q (q (w 0xb6409482af0592 0x149435d887b0ae6 0x31e39b80570182 0x31a094c5710935) (w 0x149457540c79052 0x644107804d0426 0x15e02b80c1018e 0x1e603f80790285)) (q (w 0x140c880571259 0x159c211832a8183 0x1cfc452811306ce 0x30416780e1101a) (w 0x64010818b032e 0x15b437e401986de 0x27bc57c40218da6 0x1a8c36b8921123a))) (q (q (w 0x221c2cc85f1043a 0x1aec006867f0b06 0x6b602b86d2818f 0xbec2c689ef0fd9) (w 0x1bf449082bf140e 0x6b4063800d0d3e 0x19fc2cc80190dd6 0x160c2f880c10d76)) (q (w 0x1324474400d80ae 0xabc45586d2818f 0x6ee02b85830be2 0x29a211cc95111cd) (w 0x1443488850552 0x22bc0d6423b832e 0x87428486530be2 0x30435d88e90966)))) (q (q (q (w 0x8e411d80190a4a 0x31e06386fd018e 0x31e06383bf11d5 0x6b645585a70e2d) (w 0xaaa11cc0050ba9 0x236426a880d0f52 0x6ec06080c70772 0x1bca0ddc0190a4a)) (q (w 0x27b40dd423b90ca 0xf1c44f890e8377 0xbfc10d42558376 0x1b4c31a8a168437) (w 0x30400c86bb0a4a 0x15e0dd825500ae 0x1f5c155860b054d 0x31e02b80c701d2))) (q (q (w 0x1e34011807d0775 0x30448780e9068e 0x30602b8191041e 0x724455864509cd) (w 0x31c36985e7055e 0xdcc1bf88ed0ae2 0x15c0038745128a 0x227c074860d0fae)) (q (w 0x31e06086bb121e 0x3406380c10c9d 0x114c487400d80ae 0x3600685250032) (w 0x1d4c3a283951289 0x18340ac8025068e 0xb1c52b401981c2 0x43c20c86b280af)))))))) (q (q (q (q (q (q (q (w 0x7ac04187450172 0x1162060c8bf00a6 0x22dc01180b9067e 0x3040bb818b004e) (w 0x9400c862700ae 0x38400681590eb2 0x1448640198a4a 0xe040258ae2804f)) (q (w 0x5cc3e9404b847a 0x1c9c206857a80af 0xc6442885fd0a76 0x12fc4ff866b0bd2) (w 0x3064ff864d0a0a 0xaf416085530a05 0x9ac04882e6818f 0x272440b880f0446))) (q (q (w 0xeea0c5c2ff142e 0x6ee1a288c50a1e 0x18ec328801d122d 0x8f61fd825c8447) (w 0xfbc12ac3450f99 0x1974175425d908e 0x230c465851b04c3 0x192427687af09ca)) (q (w 0x2c042c1859b0cfa 0x232c13042a385fe 0x205c0a7829484c3 0x17c415882431156) (w 0x53e17f85830bb2 0xa8c28d85a10a09 0x1e3c3d784e51186 0x160c2cd867d0c92)))) (q (q (q (w 0xe4417f8b01081e 0x2162153c4ed011e 0xacc1c882a706b6 0x1e3c3ae884b0a0a) (w 0x103c2c185f10cfa 0x13b404782ff1602 0x87456e82a2811f 0x53c36c808f0426)) (q (w 0x18c4f7414f8db2 0x248450442a382ae 0x9f40268266854f 0x209c2b3819b0152) (w 0xafc44342679486 0x24c23342a9842e 0x19fc3118121101e 0xb1e1028940855b))) (q (q (w 0xcd2168c2d10515 0x1daa175c3e301a2 0x114567433584ee 0x1143ec433f877a) (w 0x27ca1adc3510b0e 0x206410743678992 0xbfc558436f8a2e 0x272416e874c86ff)) (q (w 0x153c4e442dd901e 0x1dcc12c89f68723 0xd40ab4395936e 0xf8e4ff8660806b) (w 0x23d2206c5350aaa 0x15bc37f441d8922 0x116629a8b008847 0x26da22dc5710dfd))))) (q (q (q (q (w 0x18241d744d58482 0x89c0b28a16875f 0x155c18b850889f3 0x1e3c1c885048a07) (w 0xc7456185ef0afa 0x145e11989cc8723 0x153e2208a6112f1 0x154e47e83150cbd)) (q (w 0x1be22b6c24b1185 0x10bc1f0869d088e 0x14642ba442d885a 0x149e293843a888f) (w 0x19d22b7c9570dfd 0x9d636b874f04ea 0xf0c28483170e5d 0xf0e4ff864d097e))) (q (q (w 0xaf416084f713d1 0xaf62fe88cb0632 0x12fe1f085350a39 0xb9609382ff05c9) (w 0x13d623b84f50cdd 0xde6092837908cd 0x29f2175c12105d5 0x78a27bc3851126)) (q (w 0x78e165824b0402 0x1bfa12cc2590dfd 0x14c437f42cb8a86 0x150e28c85468a63) (w 0x126a2a3c5190a91 0x14a437f449b8a32 0x14ae29586fe8a53 0x1012132c51904c9)))) (q (q (q (w 0xfbc37f44058a32 0xfd61fa86fe87df 0x100a1ffc51907fd 0x146420344038a32) (w 0xff61fe86fe880f 0x1bfa1fdc3fb0dfd 0x98c37f45418a82 0x152628c87c284c7)) (q (w 0x21ba2b8c5190fb5 0x214c37f45758a32 0xd0628c83408af7 0x225a2d0c5190c55) (w 0x146445345a78a32 0x175628c88b48b93 0x240a2fbc5190e71 0x146441c45fd8a32))) (q (q (w 0x182e28c897e8c13 0x28aa0d9c5190365 0x146432a460d8a32 0x18d628c8aa08c57) (w 0x2632322c51914d1 0x1464416464f8a32 0xe761ce86fe8ca7 0x256a2dfc5190b7d)) (q (w 0x14644d246558a32 0x16be28c85ae8cbb 0x25c2351c5191569 0x14644a546b38a32) (w 0x131626286fe8ddb 0x26ea0b8c1710dfd 0x146412f46f38a32 0x1c1e28c88ec84bf)))))) (q (q (q (q (q (w 0x1b0a38ec51911dd 0x146412846c38a32 0x1b6e36d86fe84a3 0x1bfa39bca1f0dfd) (w 0x8f437f437186e2 0x97612e86fe847b 0x2a12133c51904cd 0x146458147398a32)) (q (w 0x146628c89968ea7 0x1bfa1cac3950dfd 0x77418e46ff94ba 0xa442c682fb05c2) (w 0x166c2f882b30562 0xb863a786d683bb 0xf5407284530a4d 0x19fa1eac2cf0b5a))) (q (q (w 0x155a244c4790912 0x11042b445279312 0x8bc11581768e9f 0x1ea6125874c8f1b) (w 0x1b023d7c0411459 0x124c4f547c38fc2 0x1f4e37087cd8cfa 0x19243f089c309c9)) (q (w 0x1f5e0e184eb0cfa 0x230c17f851b0af9 0x19ac32484e51466 0x1f5c2b989ff0cfa) (w 0x70c3e981c309d6 0xca4201451b89d6 0x7a43fe84ff08e2 0x21f23e9c0410012)))) (q (q (q (w 0x19ac27587d78a6a 0x2acc4d047d993fe 0x169c21a8a8d0a16 0x1d8456b8653041e) (w 0x75c004849b0326 0x2cc0a545a783d2 0x1df410283668fb7 0x1b642b686cc8fdb)) (q (w 0x58c17f8afc8adb 0xb1e16384ac9033 0x15b429a88190e65 0x169c3f682c70966) (w 0x13ac22384fd0fa6 0x146c24d83870386 0x52a1c3c1e903ae 0x1f84368456d817a))) (q (q (w 0x6c34545a78d9e 0x3dc40185808037 0x1a2e3c889ff0cd6 0x142c35d85730036) (w 0x6642f084ad099a 0x146c24d84eb112a 0xe7c0ea803d000a 0x7a41c384fd09fe)) (q (w 0x15cc275868a8037 0x99c3f3848a8d17 0x13244808ae70592 0x204c546868b1026) (w 0x13f427f83250036 0x141c381d503d2 0x29ea133c49b0a36 0x84c4a080850952))))) (q (q (q (q (w 0xa9435d81790cbe 0x52c05b82810062 0x6c4098a8d04ce 0x13fc27e8325073e) (w 0xbb417781d50ffa 0x14020803d070e 0x146c24d81e90386 0x3dc1e986548037)) (q (w 0x19fc31187910cde 0x1f6c3f6857309d6 0x2a3428589630016 0x126c0ec82c7099a) (w 0x13fc1d384fd0a36 0x76c17982ed0ffa 0x1be200dc1e90036 0x1f8435540318fc2))) (q (q (w 0x189c18d41d988f2 0x7642c086730be2 0x1ff414087af0616 0x75c4aa8a8d04fe) (w 0x6c22d81e903b6 0x23f20ecc4eb0386 0x1b4435683051382 0x9fc14087af03b2)) (q (w 0x75c0e18955151a 0x108c0f481db0ffa 0x1fda0ecc01b08b6 0xe5454684dd04b2) (w 0x13f422d81d71366 0x84c471426783d2 0xc16368875d05df 0x1104061843d0dd5)))) (q (q (q (w 0x18bc2ad82970c52 0x125425981790f62 0xc1424e82c7160a 0x176432484e50922) (w 0x160c33e85e90cc2 0x70c27586c513fe 0x13fc1c684fd03ae 0x99c22d842303d2)) (q (w 0x14c2182c01b03b2 0xa5c12080c312a6 0x14cc22087c30526 0x160c2ab855b0bb2) (w 0x1ec425380090846 0x12cc285820f02f2 0x13f40eb81c309d6 0x13fc194845b03b6))) (q (q (w 0x6c0ec826703d2 0x169a0ecc661060a 0x250410983058eba 0x70c27585e903b2) (w 0x7a427e845b0846 0xc120ecc9ff0036 0x7642c185f105de 0x13f40eb81c309d6)) (q (w 0x6c22d842303d2 0x13ac15b87c283b3 0x76415782670386 0xadc36242ef8036) (w 0x764157826705de 0x1b9a0ecc01b0846 0x70c27581d90062 0x1b6a018c01b0846))))))) (q (q (q (q (q (q (w 0x99e26281d9892e 0x84c1578a030609 0x2a3416583671102 0x13fc1cf81d710ae) (w 0x108c0f484fd0062 0x13ac0e1801b08b6 0x142c44c830485df 0x160c10785f10426)) (q (w 0x70c27582ef033a 0x99c16581db000a 0x116c0eb8857151a 0x13f401884ff073e) (w 0x6e00d842303d2 0x7a427f83c711b9 0x1cb4358401b8036 0x75e39686d48063))) (q (q (w 0x6e0f4801b09f9 0x26e04d813d0291 0x7a6283829d0a09 0xa7636a8a6b0d7d) (w 0xc62165c24b1599 0x7ac18842ef9406 0xd9e17f89c8860b 0x1fc43d8839909fd)) (q (w 0xe1e10783cf139a 0x1c121ccc87710e1 0x164a1cfc6d91482 0x1dbc17e43a7842e) (w 0xa5400b829287a7 0x122e1e3884c802f 0xf761ee840f0a39 0xffa253c98702ed)))) (q (q (q (w 0x104c1ff44cd8822 0x20d414181768a17 0xa0e118822d1486 0xc6a28dcaff0df9) (w 0x2bec33f4581856e 0x2b9c45188a88b4f 0x195627687cc8c5f 0x19120fbc2af03ed)) (q (w 0x15cc20340e981d2 0x1cd4217464588b6 0x1f7c47986c28cdf 0x1a2e3a283b48ce7) (w 0x292c30fc1270c3d 0xc7a355c68d0d12 0x17a43d281fd0576 0xaa4156815f00da))) (q (q (w 0x1aac22d849313fe 0x2c34883850d1a 0xf6403283730d06 0x1b0c3fd825c8553) (w 0x1a5416189c884bb 0x116c17a82f704be 0x19414f86830d56 0x114021825d0542)) (q (w 0xf64154836d070a 0xef41dd816106e6 0x28c219890f01ca 0x187c38b42a98186) (w 0xbdc17a868906db 0x157230fc68d0cea 0xf64233811d02da 0x18c153452d8a5a))))) (q (q (q (q (w 0x1d1c18f8157057e 0x1b4417d85830be2 0xbdc17a852d0d3a 0x58433a406382c2) (w 0xa8430f803f00c6 0x10c10682130422 0x243c0058385008a 0xaa435d80a30866)) (q (w 0xef41b980e502c2 0x242a031c0c307b2 0x146a150c433121e 0x8441e786bb0a4a) (w 0xa7c15780e50776 0xef4150804500c6 0x19643728522853f 0x97415282410cf6))) (q (q (w 0x9761f7843307b2 0x1bf437d84b50e39 0x5e441b85690e02 0xa8433981b28543) (w 0x126c20a843304ba 0x1d141e783cd07de 0x18e031829f0776 0x10aa12ec11d101d)) (q (w 0x1bac33d86150a1a 0xf6406180ed001a 0x3b62db80630146 0x1d6402484850289) (w 0x51214fc62702b2 0xa7a150c03f0086 0x1d544a68401082e 0x1bc41b686d2853f)))) (q (q (q (w 0x191414f83d90186 0x3b41b980a300c6 0x18e0768755077a 0x1bac19683d90b4d) (w 0x18e03184370186 0x2392076c1671521 0x18c05180f3003e 0x1a1c535869082cf)) (q (w 0x27fc2f48a3a853f 0x7c57742a78d76 0x1004194806301e6 0xef20b3c0a302ce) (w 0xaa62358167086e 0xaa415fc437159d 0xf3619f821086db 0x83220ac5c708c1))) (q (q (w 0x126c32881bb067e 0x118619f89288857 0x67a215c42b033e 0x276c2d6446b8ca2) (w 0x6242e681b302ee 0x11ae00e846b004e 0x3b4235862704b9 0x10ac3c983bd0086)) (q (w 0x253c00e80eb0776 0x28c12880630186 0x15d420984170936 0xaa40b38433086e) (w 0x5641508626803b 0x292c07688068087 0xa8615083bc84bb 0x474215c1e30da5)))))) (q (q (q (q (q (w 0x9740ac86c70542 0x1aec33f8599090a 0x30c00280eb079a 0x15d420984170146) (w 0x741548433086e 0x59a08ec06302ce 0x476154811d057e 0x10cc21b82d50ae9)) (q (w 0x105212ec2a902ce 0x564150859d0f22 0x28e215fc67f0c46 0x40414b84b30ad2) (w 0xa8435c883b053e 0x4640328aed01da 0x176431b82bf101e 0x3ac35d85830cf6))) (q (q (w 0x47412e8005004e 0x105c209801d0c76 0x30c2ba82510936 0x10cc03180a307b2) (w 0x760b382a9086e 0x3ec52d410188b6 0x292c23086ba823b 0x976002867f0b32)) (q (w 0x9541b485291189 0xeec1f7874504ba 0x7415480c30202 0x4060318167086e) (w 0x741f787450eb1 0xcaa12ec10102ce 0x1a2c1c0803f14a2 0x741f7825d0eb2)))) (q (q (q (w 0x140758167086e 0x18c08081590146 0x108a00ec16706da 0x1cf2031c4010806) (w 0x14c2051c435089a 0x10141ce4101892e 0x13c538814882cf 0xca423f816684bb)) (q (w 0xa8605b8142853f 0x9ca154c22b1369 0x1a4c4e48675081e 0x10c43f242739602) (w 0x211c00e8a80857f 0xda646d889f05ab 0xdb6449812d028d 0xb541a2873f113d))) (q (q (w 0xb5438587668703 0x10064b78514879b 0x103e1138165110d 0x15ba20ac3ed0655) (w 0xcee1fd843f0676 0x1f2a1f8c3f111a1 0x13e43694415882a 0x2ae2218c68f0dfa)) (q (w 0x24d436b40e781ce 0x274a219c6cb0e12 0x163221ac9ff0bd2 0xa5c14989fb04da) (w 0x85410b81ff00d2 0x19ec21a88450b2a 0x9b649987090d96 0x289a230c0c30979))))) (q (q (q (q (w 0x7dc4e4446b8976 0xb0e16182fc83ef 0x279217ec11b03ed 0x16ac0ab4485937e) (w 0xfdc3324157852a 0xb5422981b2852b 0x9d40fe88fc87ef 0x235213ac2e10dae)) (q (w 0x166c18e831b034e 0x190c26142e18be2 0x12ee02a8aa4863b 0xa644eb81810b1d) (w 0xa62261c0d71086 0x2d402d44f98b76 0x2d606f843a80b7 0x1aec4cf88ff0b05))) (q (q (w 0x59c4a6450d8d96 0x6660cc819e82cf 0x2022065c5e30195 0xee20cfc2d50e0e) (w 0x64c3b0820f0a1e 0x146c2a5869a8a37 0x14a61c284230936 0x1aec2a587590435)) (q (w 0x108c24d83850a36 0x15cc2a5868f0a52 0x1421385868437 0xb0c34f451b870a) (w 0xb0e44f844d0e02 0x30c40788630da5 0x17c4161843b0a53 0x13dc0ae83ed0b06)))) (q (q (q (w 0xee43d983c707da 0x146c37587cf0a96 0x5762b983850436 0x9d210dc5f90fa1) (w 0x1aec08c815d140e 0x86e313830b0436 0x279c41781d10fb9 0x8fa13ac2850326)) (q (w 0x46c47e42c38d46 0x83c0bc803103ae 0xcb40e181d10586 0x1ef4556820c8063) (w 0xef413a8031008e 0x1a14211849b070a 0x86c185862702ba 0x189c50386fc8063))) (q (q (w 0x9d60ae86bb0616 0x146e1c280050b0d 0xfb423885290f95 0x14b619583850a36) (w 0x14b40c985f9041d 0xc413a87190e1a 0xe14185821b0c4e 0xfb43a284308063)) (q (w 0x7431a81930a36 0xe1438683b909ee 0x86e018815d0846 0x2fe1c280bf09ed) (w 0x1405f801d0c55 0x12aa05fc51b0846 0xcf445083b312ee 0x1e4c076897884eb)))))))))) (q (q (q (q (q (w 0xcb425484290ac6 0x105c20883bd0772 0x7420185490c6a 0x9d427b889307b2) (w 0x126c329867f0c2e 0x108c1c280090dd6 0xc410d80bf0262 0x86c05f866502ba)) (q (w 0xc62b983850062 0x199400280411251 0x1c0205fc031070a 0x1c2c2fb815d8cda) (w 0x13dc238830b08e6 0x1c343d9850f07da 0x2fc01384230772 0x86e1c286650062))) (q (q (w 0x189c13ac30b0ce9 0xe1438688930767 0x100e01880270426 0x17243ac87c90865) (w 0x11c41f682bf0e8a 0x27fc2f8864d0806 0xef4002821b0b06 0x108c1dc83bf0e1a)) (q (w 0x2fc0188665004e 0xf4a05fc213070a 0x1e4c27b808102b2 0xf41dc870d07da) (w 0x5cc0d786090362 0x25042c185f1033a 0x7441de820f0f62 0x108c05f80051252)))) (q (q (q (w 0xc41c28665004e 0xc6c1138a388437 0xbfc2c185f10cea 0x160c2f881d70866) (w 0x182410d87450eb2 0x1ec40d781731282 0x2fc1078179033a 0x14211892903a2)) (q (w 0x9c1dc83bd065a 0x2fe01883850cca 0x1b2c35f85970d0d 0x4dc09883b2833b) (w 0x11c20d7c7d10426 0x243c983d700c6 0x2fc031c3850772 0x1ec44a041d7835e))) (q (q (w 0x35c363421b841e 0x18641d9c42f057f 0x44c34c43d38dd6 0x19741e9871b055e) (w 0x2f41ec801d0822 0x143c163805f09ee 0xcb40bb821b0426 0x108c24d8031077a)) (q (w 0x207c01783b90f66 0x1438680bf0b0e 0xe140d7854b0eb2 0x17c116876880bf) (w 0x7440f6804680bf 0x11c3de8a8883db 0x1c2c54c421b83da 0x50c2f18274858f))))) (q (q (q (q (w 0x79c2b388ad0502 0x1f42a280f3058e 0x129c11f874500fe 0x81425689e709a2) (w 0x84c0f6821b007a 0x142c383b90012 0x126c01880bf0ae6 0x17c0d783850846)) (q (w 0xdac23e862683cf 0x153c31641ed82b2 0x224c05e80ed019a 0x1ec08840bd8dd6) (w 0x3cc0b480bb0226 0x2f418589c9055e 0x1c343a282c703da 0x1ec42b983b9065a))) (q (q (w 0x20140c483bd0062 0x2fc2c38009041e 0x79c106803d000a 0x169a01ec385035e) (w 0xf40eb407b81ae 0x109c031403d80be 0x21142e4839e80bf 0x15cc238819d0ce2)) (q (w 0xee41eb83bf0f26 0x108c2c185c50e1a 0xe1402f86eb0cca 0x1aec35e87590062) (w 0x20d4153405f807a 0xc2c29484150a36 0xf40188893083e 0x15cc1e3870d0eb2)))) (q (q (q (w 0x17c1dc87b3058e 0x1c3c34a4063870a 0xabc4ff86610f32 0xc2c0a3816d0226) (w 0x12cc0df82a705ee 0xfb428d84ad0cba 0x18c238801d082e 0x108c16381990936)) (q (w 0x17c1dc87b30ae6 0xc41c280050eb2 0x1b4a02fc03d0d76 0x19ac2f386af122a) (w 0x11c427b847313fe 0x17c2a583850ae6 0x185c1d986ea80c7 0xcb43a2867f07da))) (q (w 0xc41c283bd0772 0x1c3403183d900be 0x1cb4348405f870a 0xcb421180651076) (w 0xc41c2854b077a 0x31c03d0d76 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,17531416866987303042629638),(6,136903090692231),(7,1080966727188471920),(11,767611684168065468537604784168),(12,113811735502881),(13,1941675),(14,14161666199),(16,131953877966880),(19,1035930730847658123),(22,72845750544066088493457553),(24,120410416275595),(26,708128905442145289531753119750),(29,544759510679549847462585991314),(30,120410416210059),(33,990903528384978977),(37,936862535705043083),(38,1121499123901980838),(40,11878727712),(43,131953543487632),(45,4462657536921223530864991035064458),(46,1117024664418910255),(47,120410416038027),(49,1085493968732020875),(57,2877899250978227568646),(59,71334740848004539675189385),(60,63173310847859545213141137),(61,47834259308599),(71,4427727516887469686832),(76,50031738748950),(77,544759510679549847462585925770),(79,968382784086392978),(81,977399330532171927),(84,118761685672083),(90,972895731106128019),(96,36574175493933735849885736),(99,7708226809830834997905606192988217),(101,981884784795123772),(102,117659959230487),(109,118477903405421912725274630),(115,8523382168583600005267),(116,8043748803868984664179),(118,66496713050082214595928203),(119,117659959230615),(120,103371201177185291808202822),(123,66528171884636),(124,121510599196879),(126,120407060603014),(128,1099004767009914994),(142,515031419168469552435939123339),(148,1859771),(156,66497783078335928956305556),(157,3383607),(160,121508719665298),(167,1116994970223255607),(170,17833685179344264362016774),(171,2066283061724913549334),(173,393245),(174,136347160117308),(175,6577274922),(176,10201727009),(177,1116994974383554617),(179,8154442781860782784658),(183,222104838832168),(184,75264524642085775422398578),(194,1414228695392411695),(197,32437740716049),(207,69823509831548701609443443),(212,1080983769819512859),(214,409860005442093078),(217,74962256293718162583183475),(220,1040455770481967273),(221,8892371099301170503857),(222,8597025012095827361942),(223,128102769434758),(224,8892371075658583056529),(230,17531121683048928624328710),(236,9187514496480701751410),(238,1072173342002614473207792746519),(239,18438258805648117498970122),(241,4243016879570935824406),(242,98967926169768),(244,7464223873909382567510261274902572),(248,1558295504352829499),(251,824191721117319194),(257,1360149213027319846),(261,96768433111086),(268,13577348635934796931113),(273,8523413693780991590574),(276,33851841631294956146851856),(284,102266863739015),(285,8486484114704213336096),(286,9003029039695694815346),(296,1103501769634365555),(297,34456525915544701768908806),(298,1040449725651345608),(299,968375087236817043),(300,100617462112370),(302,61964384996721368115658891),(303,9187460449436949430387),(304,36271980955053816499568689),(305,100617327632498),(306,819754100241612915),(307,9187564036076602826866),(310,9150666024533581226016),(313,540494635031035936),(321,9187564043225642967215),(322,127005875364010),(330,8523377664983972757642),(333,11476099122),(334,886434588225968631786351575087),(335,66801084584032741841150098),(336,56826191963904516446953612),(337,14352854951277199802385),(340,8707705472140105195665),(342,50032745381907),(348,98416425255046),(350,63145794518835847095676071233095958580),(351,12214525975),(353,594267440659900176538755268723),(354,36269877760486248263516184),(357,517946396431999002),(360,75264635128894884081246356),(362,127008090284239),(363,1630435021939433546),(365,792375319070627035314632597536),(366,265743168031686678),(367,916185041101049062167285293083),(368,1072090530620873365907048841248),(370,172629432950834),(371,18136064244229308351201298),(372,1085494515534741673),(373,12766687180113188610067),(375,4026990640),(376,990894732291956769),(382,824191721117319197),(385,208914994389037),(386,103916332548273),(389,12483526717),(398,15053047625036465766440),(401,220457719136328),(403,4462667441652123926058495919726737),(407,63228026216527),(410,8523229028602338467990),(413,8486470658337264525426),(415,119860660584619),(416,8523377665534265466995),(429,69521278372141447976935558),(432,2914851306263646896160),(433,1049465170840576134),(434,1121528813870227632),(435,3959881760),(436,1121528813870309583),(438,66196068168295132548989075),(439,8892267506062165672111),(440,968387731620257906),(444,1558295504352829451),(445,190221619183627),(447,11806956639300933345312),(448,136904701567183),(451,72845418403579824480551057),(456,4464621031973259182112),(458,8892371076209278574706),(460,1085497268072366281),(462,995415378846400626),(466,1085494516071653521),(467,59485386977857125768472550465236992038),(471,50033148420166),(472,113255872421914),(475,114363101438023),(481,4464621020979418177569),(482,3099417838839076028432),(485,16174932169),(486,1040453024387555530),(490,1121514517198987417),(493,27506272503542194532073478),(494,517967839459205205),(497,377),(500,968389381894381703),(501,34458149440711615975153682),(503,118211795902578),(504,64987621918987124745617555),(506,117112149532786),(507,72544072590571531473723507),(509,118211661160562),(510,120410684416114),(511,981902380739747955),(512,1085497266796888209),(514,981901281160478835),(515,981902380672106611),(518,66528171851864),(519,7583760401),(525,69818676072946879896428562),(526,9150666051478663774307),(528,64685206127272410331078795),(529,1794162),(532,1540279456911474758),(533,6862706739616824901654),(534,846825948315481241548315213846),(537,96723216235197071279128608),(538,9150666024530091565088),(547,14631256179),(555,1121523314298642585),(556,66528171925564),(557,1532018),(560,127008023109655),(561,12765664863547799822362),(562,1558296054712582170),(563,1558295504352788506),(565,113652235457531251960594505),(574,66196547657538609962229900),(577,14832844956),(578,6863017558367844589683),(579,34760011924705551143452694),(580,50033080901658),(581,132505849684173),(582,1540294300318351379),(583,3357699279667998572614),(588,111834013960417611940257874),(589,1859699),(593,13208413754460270542886),(605,61964384938171274156474513),(606,127008023109782),(607,544998783407841367),(609,6287836686234260446678971253407754),(610,9187564043223428407410),(611,891425031574052344718489354278),(614,981904030141407347),(617,1121498023584923801),(618,1040432681274695731),(619,34759827421229969580310534),(620,9187577545777181294761),(621,70428415458710187276583046),(622,9150670554525783654568),(623,9150666051479267508390),(624,15385107038258634383442),(628,355816809846669344),(634,63779258458189),(636,93698613997134985776480278),(637,131957301444753),(641,931042135182645058132087799841),(645,995415378779332723),(646,72544035498902454085812246),(648,1085495068377948360),(649,1121528814205984944),(651,1085495067438080145),(652,981902374229180438),(653,1035948325181448331),(654,63779392733266),(656,63779392602162),(658,1245217),(659,113647919167146770964578360),(661,15235178610),(663,1657386792527921199),(671,199025228652586),(672,136905641074802),(673,136355885252723),(675,134704402956403),(680,104878779481598909382877239),(681,2176927492972508094490),(686,856711332602670283501880361034),(687,75264229494199290384801945),(688,1630362445313171503),(694,66498779238556251163148428),(695,8486470661086043594866),(696,1121523865061326963),(698,8043753311868605218931),(701,9187564043225643262066),(703,8486470663288824971398),(704,1441218405239021600),(705,432),(706,213856219643910),(707,1035945575932575878),(708,216055242899462),(709,11812519982),(710,213308745809960),(711,222652312666118),(712,224851335921670),(713,7261399777570449922909246547361830),(714,3449143),(716,3514655),(717,3547451),(719,1612351895497400358),(720,9187460451637516640371),(721,65289410557456870878118033),(722,401447),(723,47834259308566),(726,1121530462063755417),(727,9187564043223495450739),(728,216057524879400),(729,3187043),(730,3187015),(732,3186983),(735,75264487744115471537471603),(736,56826413423925238221193362),(737,3481903),(738,3547439),(739,13893156939),(742,102816082665617),(743,11812552750),(744,6125438744705404038538038238920710),(745,56826413324833400894414988),(746,134704403030131),(748,3547447),(749,1040432681274695830),(750,2629947),(751,3416379),(752,8523413684433464967302),(754,1711434386572542012),(755,1966189),(760,3547457),(761,118761685926023),(762,3099395317538511470598),(763,1121523865396904051),(765,544997681010171936),(766,134705007009907),(767,3318109),(771,1630365194092503119),(772,75264487744095128156168307),(773,616566683599636299254683041907),(774,6863017558368448749683),(775,1288077325875019802),(776,3383639),(777,936862534430220454),(779,3514711),(782,118210990121095),(784,463920795237351503),(785,3514715),(786,1837530776011939919),(787,1277985),(788,1824024375511933004),(791,75264524642109967228846195),(793,132505178595344),(794,7785363769252576936051),(795,3449191),(796,3481959),(797,1040455773166624934),(803,3416427),(804,3481963),(805,202317723664464),(807,569518312461471699435135221875),(809,8523413677836462268531),(810,63229502742570),(811,463919145969901590),(812,3449203),(813,121510599155912),(815,26391433527334),(817,3449209),(818,127008023109834),(819,11437499272096421175334),(820,126455515504777),(822,66528171753532),(823,12618505302596712546326),(826,4026925088),(827,8486484158686758821927),(828,416),(829,420),(830,424),(831,428),(832,114363102503051),(841,7584055356),(843,64987289796530653948436616),(844,136351656902713),(850,100617059377297),(852,32989308641306),(857,569518312498392242719450267763),(858,96766419599393),(877,9187496482082192269426),(882,15435980899),(884,981902378725490711),(886,1103481976277581939),(889,1121523862913581171),(891,7896138809287613046923),(895,1121515066619011186),(901,14832836817),(903,1693419988063158328),(904,1441214007192518703),(905,136354877808745),(906,65289669010057027776749704),(907,1288079525166710806),(908,113813212446865),(911,12482994203),(912,119311441690777),(913,13872496542763753201752),(914,3088695),(915,66528238829624),(916,1441184319505956881),(917,3099395317540793450536),(918,63228831383590),(919,66527433523256),(920,544999334170386520),(923,121510464962674),(924,1103484175300837491),(925,1657439569421631536),(926,119311240388806),(928,132502896615594),(929,7584153680),(930,116562259992721),(931,3547423),(932,11142297321521979711530),(933,1441214006924009504),(934,30790016974870),(935,1121530463204606041),(936,13960339527),(937,950359589014364275),(939,126456051392551),(940,1179681),(941,11807033199947459985440),(943,118211527385238),(944,1044962122311065775),(945,1121523864993988761),(946,103916399558813),(948,96768768712843),(949,1040432131183337622),(950,3416445),(951,16644489273),(952,213310893555784),(953,127005875372207),(954,3416411),(955,539789009478551783297469956122),(956,127008023118031),(957,3221487645),(958,1121528813870399654),(959,14631010331),(960,102816149790859),(961,972895731307700371),(962,118211795427475),(963,1711489362556772412),(964,842274297670213779),(965,8117288054694178029595),(966,98967926202513),(967,3481969),(968,14631010397),(970,4464630041924179001418),(971,94907539848284707880296474),(973,6494024117452704669832),(974,1441182120080048145),(975,571983612963129055019895357466),(976,17833685210871661313736710),(977,1918659564040838266886),(978,1918673076490464280582),(979,3416435),(980,517946396499173398),(981,1666398390298755122),(982,13651135613327402033207),(985,132505379938511),(986,13208332681418425950255),(987,1441218404903419936),(988,202317723467823),(989,12685009069),(990,11745444009),(991,11585073225236054728730),(992,3984830019282997207066),(994,32989308665903),(995,108208048433055081740124230),(998,63229167198250),(1002,9150670557827942711496),(1003,1711434386572673083),(1004,130300249006139),(1005,66497856869814173953056908),(1007,9187577558973267247304),(1009,8486326530506415587462),(1012,136905573990569),(1013,100065222246447),(1014,9187564043226314039467),(1015,100617461899411),(1016,1085497266461343889),(1017,66528171720760),(1018,103367400792108542871592982),(1020,225331384385924658206475477010),(1023,73752592532275843088703636),(1024,199019188731978),(1028,1040449725517127830),(1029,13960339531),(1030,8486439136440018600103),(1031,2147696662),(1032,7453250304037310570635),(1033,1085494518957400233),(1034,1035925232752582790),(1035,32989308665882),(1037,113813010128967),(1038,1121530462130856089),(1039,132506654728361),(1040,136904768421977),(1041,8486475169637500305608),(1042,109413756493959),(1045,100617193595030),(1048,8560329705974331457736),(1049,1040455772629491847),(1054,986406529787338887),(1055,891425031574052344718489616454),(1056,1121530461929537689),(1057,1396163716999209010),(1058,66524144861216),(1060,1121528814205984976),(1061,7583957040),(1063,108207753172555520635887714),(1064,27448025128),(1066,26297235985448724523532298),(1067,1121528812326477993),(1069,936836693155217457),(1070,131956026753066),(1071,1040455773166362759),(1072,33852837768987384746442792),(1074,50031738871840),(1075,190221619183645),(1077,931039717331005828323848421448),(1078,208914994831452),(1081,1085494518957662409),(1082,1121523315976626377),(1084,972895730301067417),(1087,199018182058061),(1088,1121530463808970936),(1089,127008761258150),(1091,3758489632),(1092,63475173277808086433841299),(1093,3357699280217754402888),(1094,544997683493404731),(1095,132506654998729),(1097,121510733349021),(1098,9187564043226314096814),(1101,1121528813870080169),(1102,1121528814004502732),(1103,136903762043084),(1104,1121523315976560841),(1106,136903761952921),(1108,1121528812863561843),(1109,175925820325920),(1110,7969808679346279465096),(1111,175925820260384),(1112,14462706747891402465286),(1113,8486470650642897944723),(1115,65288746528717261354746001),(1116,842269349062525062),(1117,7674534665130150518817),(1118,132506655072457),(1120,1121528812595175628),(1121,3959832618),(1122,1044962122311327951),(1123,1121515068766748853),(1124,9187564044322335940742),(1125,224857711607857),(1126,13208918209852317950050),(1127,130305752514731),(1129,1035949424760234190),(1131,981868287690743863),(1134,130306088231117),(1135,136354006221005),(1136,132505044304017),(1139,1040455772629557383),(1141,127007553347719),(1144,1040449725315375251),(1147,1121523315305160857),(1148,517963990832963606),(1149,32989040082969),(1150,32989308600346),(1152,1121528813870399686),(1154,990895282450432033),(1155,136904768463029),(1156,13873068568094002561140),(1160,1121530462130839705),(1161,8043721782272227156106),(1163,118211392749703),(1164,113261911916591),(1165,175929981050912),(1166,213308745850927),(1167,222657211752454),(1169,222104838873135),(1170,113261912653878),(1171,132502896590993),(1172,1035927981598785670),(1173,109413152407687),(1174,102266326794378),(1176,132502896558225),(1177,1117024661197946937),(1178,1441218405171912736),(1179,8117409665079062012051),(1180,824257699667894444),(1181,1040428282691272873),(1182,96723216136065094663987232),(1183,1040448076048335047),(1184,132506721845420),(1187,8523413693231168536710),(1188,101716571013289),(1196,7932924208295196278922),(1198,56826413423925238221193367),(1199,1035927977571672118),(1200,127005338452103),(1201,127005405601927),(1202,127558852501670),(1203,9187577558973266985127),(1204,13577348635934797389872),(1205,64986551913254707258335368),(1206,1121528812594897041),(1207,132505379938449),(1209,1121523315976298665),(1210,981896331680506002),(1213,9187564043223428407462),(1214,8597218685024632193230),(1216,96768768655403),(1217,64987511238522682488291475),(1218,1121530462063730841),(1219,15637799081),(1221,65288783476248604570755208),(1223,69521278372141447976665222),(1224,8892267487368991449233),(1225,12618036865563303231567),(1226,124806852157619),(1228,1630356947285434410),(1229,132503701938349),(1230,128103306305670),(1231,8855473083357954695207),(1232,74962256293718160435437736),(1233,842273747646120104),(1235,2957639),(1236,13872496542763753201720),(1237,6899906541816393212043),(1240,1035927976699158551),(1241,132503433502889),(1243,1040432681274720431),(1244,114363102224523),(1246,11437499272096421175318),(1250,14631419979),(1251,837769589873303595),(1252,4026990624),(1253,9150620988537844391975),(1255,1396163716999208998),(1256,1687599),(1258,69521389070625237620080840),(1260,118207768879242),(1261,1121498024188764299),(1262,539805937133561809179447034001),(1263,1067467472507240593),(1264,16442597468),(1271,213858971246598),(1272,63228831416362),(1274,343),(1276,119856431841313),(1277,213858702778378),(1278,162181455118376),(1279,413),(1280,66498926925102680015872140),(1282,517946946456313882),(1283,62126433886240),(1285,27179474962),(1286,981886985562406939),(1287,127005875363883),(1288,9187564032779745624237),(1289,202317723664432),(1290,1414163272303001647),(1291,3959816224),(1292,11878752288),(1294,13651108585133172252722),(1296,544997684231733304),(1297,1612345298024603689),(1298,103916131229862),(1300,28590591041554),(1303,32439284400175),(1304,1121528813870096557),(1305,1035930176594927674),(1306,1121528812259319953),(1310,1080983767806246939),(1311,1425487),(1312,11142297323721472737327),(1313,1121528813870317752),(1314,72845344589573134576918664),(1315,7674768860558251925640),(1316,6493974569610130817105),(1318,8892262983769364078737),(1321,66498483964537087903039633),(1322,39216688545572550453213186462837874828),(1324,102814874558598),(1325,7674566196924947456136),(1327,131955220652110),(1328,9187523502580377649304),(1329,1117005969499996217),(1330,75263491412736369298186390),(1333,13208386727914703872047),(1334,131955220676655),(1335,126457662455855),(1338,6107553821),(1343,1085494518219399318),(1345,132506722107599),(1347,891425033308082321392344514600),(1350,130304208887976),(1351,136353267449976),(1353,1040455771018895529),(1354,986402131471908998),(1357,15052930516600733884422),(1367,127005875372078),(1368,11806956639300933353504),(1371,117657945956491),(1372,8523382168583599734931),(1373,1121528813870252205),(1374,66801158213357756927279240),(1375,4482848325663525781442146834940040),(1379,4462667441651496664702395689869452),(1381,94012271190042),(1382,32438948847642),(1383,119860660584586),(1384,616567892894381787608568422570),(1387,1040455772025577647),(1388,517964540790104090),(1389,12765664862997775466522),(1390,11811536939),(1391,136901614207129),(1392,8855274888140710928435),(1397,12415533088),(1401,62129386946608),(1402,8560329705974331482318),(1403,47832447057946),(1407,62126165450784),(1408,7785553980),(1412,1558295504352829466),(1413,856720401243530424248489656346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526713,get4 s2526713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57c30284ef06f9 0x271c35f85910ac2 0x35c068895f0d96 0x1e5a05ec6790c8e) (w 0x160c2cd81310232 0x1aec018805f026e 0x2a6c39640bf807a 0xa740bf8591096e)) (q (w 0x3ce16586d70daa 0x4405e80bf019e 0x108c33d880f0c6e 0x464019845d0756) (w 0x4dc031803d0d76 0xa6205ec03100be 0x5fc07980bf849a 0x17640f186d500da))) (q (q (w 0x54c33d86370b06 0x1b1c211851b084e 0xcc1d58063017a 0x46401e86bb0062) (w 0x10aa031c05f026e 0xf435d81370232 0x199437586c701ae 0xc402f838500c6)) (q (w 0x90405540318846 0x138c0f081cc807b 0x1aea02fc3771332 0x64c4bd4063925a) (w 0x3ce12082e4817b 0x221c18482c10b19 0x27fc2f4891b0cea 0x205c148880e82d3)))) (q (q (q (w 0x66626680aa8313 0x1b2a0cec2cf0221 0x16bc4a041af95c2 0xcd42ed41cd8992) (w 0x1efc2ee858083af 0x1bc2c480da83c3 0x1aea06dc06b0e2e 0xbdc50241e393a2)) (q (w 0x7b6115875883cf 0x83607180251159 0x148210dc5890c01 0x28c16a422b8496) (w 0xe8404040a3897a 0xd0c38a40898112 0x154029832b02ee 0x149445d875884eb))) (q (q (w 0x43c05c8274853b 0x1d64012820d022a 0x56414e852501c6 0x9452342758c4e) (w 0x56439086270eb2 0x149213ac52504ea 0x792012c759004a 0xa761078211036a)) (q (w 0x11b4202845b0135 0x17cc0038005120a 0x6d40bb81eb0742 0xcac044820d022a) (w 0x38c08780b90c3a 0x9d43138525004a 0xcac14f81590eb2 0x1d14003861d0be6))))) (q (q (q (q (w 0x564071810f0172 0x1d643138525004a 0x17435d410f84ea 0x43405b8177045e) (w 0x1d64313852502b2 0x9fc0da8176841b 0xd2c04481eb041a 0x38c01283bf02b2)) (q (w 0x11344b7872108a6 0x9d43ac8525021e 0xa7e1f48524841b 0x12d4510831715e5) (w 0x1c0422083bf054f 0x11344b786fd08a6 0x9d43ac8525021e 0x2dc1828088858f))) (q (q (w 0x940ac813d028a 0x143ac83a10c4e 0x1c8400382750e16 0x1472044c525021e) (w 0x2242118535083a 0xa7c1ec82c70df6 0x25bc2298701041a 0x1d64292810f089a)) (q (w 0x63c011408984ea 0xefc15386fb0696 0x114c3808441004a 0x11343ac896f0dfa) (w 0x14940718275021e 0x224186830f02ee 0x188c2ae40238c4e 0x10fc1ec83770cfe)))) (q (q (q (w 0x1bc415386fb0696 0x110407183bf0ae6 0x25bc37e84530e02 0x1d6422687450dbe) (w 0x1c841d081590046 0x1494087862704ea 0x1b1c1158162804b 0x12bc14f819707b2)) (q (w 0x155437d84b30696 0x19843f98535054e 0x9404d842313fe 0x25bc1d086fd0046) (w 0x114c22687210e02 0x1d6408784410e16 0x9d41df85250c4e 0x1162011c159000a))) (q (q (w 0x124098814905ee 0x963ac862702b2 0x2261fc812d08e1 0x12cc0838a490e85) (w 0x1c0422985710b5a 0x7cc20086fd004a 0x2dc2ea83050622 0x4c4076847d0292)) (q (w 0x108c044800b0092 0x189c292802302b2 0xa6c02340898eb2 0x92c3ac86270092) (w 0x11e011800b0da6 0x1b1c072875f0105 0xac0248159008e 0x1cdc3ac85251126)))))) (q (q (q (q (q (w 0x2c09880890062 0x168a023c6270046 0x37c05688930e42 0x1494044847f008e) (w 0xc12023c7590c4e 0x1240768149016e 0x38e42586fc8113 0x2041df896f0426)) (q (w 0x11f4195802b0106 0x14940ac80490706 0x1a5a083c7590c4e 0x43e23f88930056) (w 0x43c0a382790271 0x2c05683f91306 0x14940118159020e 0x11c07e87590c4e))) (q (q (w 0xee2023c0230c4e 0xbfc33640fd8e8a 0x43e49386ba820f 0x4c650283130f51) (w 0x11c37883bf075d 0xaf209cc32d0dbe 0x14ec2f4864d0cd6 0x1c9c4ff83c30a7a)) (q (w 0x114c3808441056e 0x83a09ec2ff0a4a 0x1aec0eb81930f1a 0xddc27681270f82) (w 0x4f436386f10eb2 0xbfc37e82a70df6 0x149422987010882 0x11343ac896f077e)))) (q (q (q (w 0x4f62928721071a 0xbdc17782130d69 0x3fc363803b056e 0x4f408280e501be) (w 0x1b4c313804702b2 0x1c2c22987010dbe 0x3fe29287210742 0x4c209ec3ef0871)) (q (w 0x10e406184130f16 0x2e409e8159087a 0x21e4363896f031f 0x1d6431380490a4a) (w 0x1c44109820a832f 0x51417b804105de 0x8364ff85e90076 0x69417d817d0f41))) (q (q (w 0x1e3457983190d76 0x3ec04080330426 0x56437e820d016e 0x189c02486d30a4a) (w 0x1d344ff85e90eb2 0x1c0415b829702f2 0x160c2ec86c70186 0x276c4c5417d877e)) (q (w 0x2c220d2c78d00fa 0x20407d81450232 0x1b7c2928159034a 0x28fc3ac86270092) (w 0x1bc433f862302fa 0x65c29288790dbe 0x10f436980230016 0x3fc21c816707b2))))) (q (q (q (q (w 0x1240c780470272 0x1d6431380230016 0x3fc43c86c70da6 0x10f2040c5250272) (w 0x4e407f808101be 0x150408040818a4a 0x672080c3ef01ff 0x40450286c701ca)) (q (w 0x56417f82e50482 0x177c09386270172 0x40629282d50cf2 0x5e422483550945) (w 0x70c46582070c36 0x205c47e872f04de 0x140c1098315062e 0x17438986bb0a12))) (q (q (w 0x198431b81010e02 0x49c4ff867b0c9a 0x102416a86fb0dfa 0xf241e787450e42) (w 0x1d6436986f101ea 0xefc02384270a4a 0x233c493405d8102 0x17430940818faa)) (q (w 0x20437e84a302f2 0x18dc1dc83bb065a 0x1c0402e87590cf6 0x2a43f140818df6) (w 0x4061fd843a8153 0x1b1c157817f0cce 0x37c05680a90222 0x2a635d802302b2)))) (q (q (q (w 0x1b1c07281850fc5 0x12404382131482 0x20435d80a90016 0x160c2ef85c50bb2) (w 0x1d6401181590cf2 0x1bc4369862700ba 0x2a040c6fb008e 0xc940158a5b0d2e)) (q (w 0x56431380810153 0x20602e87590046 0x1f8a09cc2ff0d51 0x1bc4369802301e6) (w 0x12c00580df008e 0x1134195805d0eb2 0x19e42ef802308a2 0x216c52040f38102))) (q (q (w 0x160c2e280f30d8e 0x1bec36981590d76 0x1144226832b00aa 0x204313805d0eb2) (w 0x8f43ca86fc81e7 0x7b404d8177050e 0x125c1b980290466 0x1c64041808701f2)) (q (w 0x564025800b01e6 0x1bec22080470046 0x113419580550e02 0x189c02e875908a2) (w 0x2a2040c5250102 0x189c02e802302b2 0x1eb4363409b8eb2 0xd3c411887907b2))))))) (q (q (q (q (q (q (w 0x1e9c29280230136 0x1b4c38080810cf2 0x1cc43ea86fc8137 0x13ac04d844108a2) (w 0x149402e85350fae 0x27fc33587010da6 0x37c2b7409b8df6 0x3ce18b89688153)) (q (w 0xf6433f862303e1 0x11c37886d30afe 0x3e601180810dbe 0x188c37883d91611) (w 0x41441141678cfe 0x464041802b02ce 0x12407c811d028a 0x5643ac86df0016))) (q (q (w 0xe74313805d0046 0x149404d80a9008e 0x278437e40818102 0xac0bb8a4d0fbe) (w 0x14940ac8a5b0052 0x26e23987590c4e 0x26c00580df0201 0x114c011839d0dfe)) (q (w 0x25b426940a98a4a 0x37c05687850222 0x15144c240f988a6 0x2c04d804b1182) (w 0x16842df8a3501f2 0x114c3ac86270046 0x26e05481590a4a 0x39415787a90d8d)))) (q (q (q (w 0xd8c327856b0186 0xc9401585750d2e 0x2a404d89d511a6 0x114c3ac86270046) (w 0x1d8a04dc1590a4a 0x1ea4157825f12fa 0x193c06180e50d8e 0x1aca054c4530046)) (q (w 0x2b43c2857f0b46 0x189c01180a901be 0x2a629284530eb2 0x10ec19580a714a5) (w 0x3e606f80ad0f0a 0x10f4128832d0f8d 0xa1c18241018876 0x40c07d85ad0076))) (q (q (w 0x124c33d86370202 0x2c0248a5b010e 0x8c05485a101f2 0x114c37d87590c4e) (w 0x564369809b0a4a 0x2a6023805d0102 0x7bc05c80770655 0x2240bb814d12ea)) (q (w 0x21c014802b060a 0x564005804914b6 0x1de3ac86270a4a 0x3e606f833b01f1) (w 0xec080c305010d 0x3e403b41038092 0x8c04d80a90dfe 0x1b4c3ac8627008e))))) (q (q (q (q (w 0x56402e852508a6 0x9fc08040778102 0x10ec08880a70286 0x2b406f805d02b2) (w 0x26e08387008103 0xf341ce808108a6 0xcac3698055072e 0x11cc03b8785008e)) (q (w 0x29e22885a28103 0x119c271840b07d5 0x19e4311864708ca 0xddc1d484eb0cfe) (w 0x234004849d0716 0x2a636f86f10232 0x1dac07cca050d8d 0x1b4c05489d10d76))) (q (q (w 0x46405288f105ee 0x20402a8145029a 0x56421380a70656 0x1e1406f805d008e) (w 0x189c3ac80ad00ee 0x17dc2af80f88103 0x11cc378812702ba 0xb541ce86d305fe)) (q (w 0x10ea052c077008e 0x2e42028a5b01f6 0xec13f8102814f 0x10ec20280b90222) (w 0x174023815901ca 0x20400587590c4e 0x79a054c0a50046 0x29c0a2803b0232)))) (q (q (q (w 0x1b4c02e804702b2 0x8c040800b0092 0x1b1c05287590c4e 0x1ffc09e40a78152) (w 0x3e611986ba8153 0x13ac27d80fb8f82 0x444054832b0752 0x5dc1bb828704fe)) (q (w 0x21c014802b03d6 0xec08c82f70106 0x1740ac81450086 0x1b7c02386f10da6) (w 0x2c024807705aa 0x1d6431380230102 0x45201dc0a7014a 0x22e014808b036a))) (q (q (w 0x12402e81590201 0x1d6401180810016 0x29e313803b016e 0x5dc19581ef14a9) (w 0x20c04380290056 0xec05b80b9014e 0x1d640058049014a 0x11c01181590c4e)) (q (w 0x2b1a015c08100ba 0xee3ac862702b2 0x114c3808473020d 0xec32d83cd073a) (w 0x1b4c228807700ba 0x2040058049008e 0xac3ac86270046 0x1e1c04483268077)))))) (q (q (q (q (q (w 0x189c0ac86790eda 0x3ec27e40898eb2 0x4641d4837709d6 0x1bc41ce80ed0086) (w 0x1b7c3ac86270092 0x12402183a8814b 0x222021c7590c4e 0x2943ec8043027e)) (q (w 0x20c043810903d6 0x12401d82f704aa 0x1b4c005832b0e02 0x114422986270eb2) (w 0x564040802b089a 0x1dc02e80470046 0xee22d802b8a4a 0x10e05b830d0285))) (q (q (w 0x2e42b9825d0901 0x4bc0e981490286 0x14c18785d30016 0x1494015802302b2) (w 0x2af2023c7590c4e 0x170407288b71056 0x56401580430292 0x8dc522405d8052)) (q (w 0x1dc22c86fc80ef 0x56422987210e02 0x11c0bb80290076 0x189c17b87590a4a) (w 0x11643f487008103 0xa403b86fd0076 0x1d6402381770a4a 0x22da03bc1590c4e)))) (q (q (q (w 0x151c03b408981ca 0xbc203bc03b0652 0x14942fe85470172 0x6d435a40a58c4e) (w 0x14940148159022e 0x47404540a78eb2 0x29c05c832b06be 0x17417b808100ee)) (q (w 0x1d64004804702ee 0x1494313812f0086 0x2422045c1590056 0x153429a80250682) (w 0x1362012c6fd0076 0x1984012870105a6 0xcac045802d13fe 0x29405380b90282))) (q (q (w 0xbdc040808900ee 0x2401d875900ba 0x189c097804302ee 0x11c0ac802b0a4a) (w 0x8dc1df80e2804b 0x943cd80830426 0x4bc02181770052 0x189c292802b02b2)) (q (w 0x2afa012c0470eb2 0x5dc014896b036a 0x37c0568043028a 0x564012800b0256) (w 0x189c292802b0046 0xfc2012c0470eb2 0xa4195817704b6 0x4ac06f80ad0b46))))) (q (q (q (q (w 0x15400587210d2e 0x1d6402380250092 0x8c0ac85250c4e 0xd2448940238056) (w 0x262002c00511d6 0x16d419c402581ae 0x176427c40298ee2 0x484407402b8b06)) (q (w 0x4c00a872c805b 0x11e06b82988077 0x1aea02ec24b0531 0x73c35d4077845a) (w 0x20e17f88fa8103 0x22637c832f0dcd 0x28c42bd84191401 0x1aea029c05312da))) (q (q (w 0x215c35d408b8e82 0x176c0eb829c814b 0x163c2de40a78326 0x1c7c37840a98306) (w 0x38e32989a081bf 0x12cc2ad87250ccd 0x3b6264851681cb 0x1cb202ec0d700b9)) (q (w 0xcbc36240fb8b4a 0x1b1c06f860e8203 0x40e375867f0b32 0x9ca082c60f1615) (w 0x42637e810785fe 0x41e35f81070d95 0x2222088c261011d 0xff413180dd025a)))) (q (q (q (w 0x4764fe8016822b 0x2472090c21505c1 0x84c2e7413d9236 0x50606180a6827f) (w 0x5260c98931151d 0x37c0a0c141101d 0x1c0449a86c682bb 0x5742c185f10da6)) (q (w 0x22c414b415d947e 0x1dbc2c482ff05de 0x1b1c06b806f00d6 0x1dd417585830bb2) (w 0x1bac33f86170cf2 0xbfc56541678046 0x8cc0b381930412 0x49c3ac849d03f2))) (q (q (w 0x1bc40ae86d3147e 0x5260a48a3e82bb 0x13520bec0c30f3d 0x177c0d682e5055e) (w 0xbfc0be87170b52 0x24d4360417d824e 0x2620c1c6cf0dce 0x5f435d418588c2)) (q (w 0x27220c7c86502fb 0x1b3c17f818f14c6 0xcfc142419782ba 0x6960c786d2833b) (w 0x1a6440480c30359 0xf1c3d9872107de 0x111c36982d50ef2 0x6b20cbc1a5032e)))))))) (q (q (q (q (q (q (q (w 0x1c0436382b701ae 0x65c36981a50dd6 0x6761a2819c832f 0x3920cbc1970de1) (w 0x18ec462844102f2 0x4e435d40e585aa 0x1b4c09383a5035b 0x6d60cb87590de2)) (q (w 0x73e1198991070d 0x189c1e78159035a 0x1b7c3698127036a 0x65c378875902ba) (w 0x65e1e781ce82bb 0x6d603881410d75 0x1bc20bec07102f9 0x5520e7c6d3031e))) (q (q (w 0x34c422806b044a 0x92c0f0815705f6 0x1b1c3b787010dfa 0x57436981270dbe) (w 0xdfa0abc6f1039e 0x69437a85830be2 0x1b4a0d2c15d0da6 0x6940ab8103030a)) (q (w 0x21542d341038de2 0x124424c83dd0186 0x78c01186eb01c6 0x1b1c06b813082af) (w 0x119c1bc837502ae 0x185c31187a705d6 0xf8433f867915b2 0x1b7c36986f101be)))) (q (q (q (w 0x40c01186eb02ba 0x38c24884be82af 0x542218028830b 0x1c42d388f906aa) (w 0x19fc3118467071e 0x54c014cad907c2 0x1bac24e81850d76 0x19ba0c2c7010046)) (q (w 0x119c2eb83730c2e 0x1dbc06b8551137a 0x37c1f081850d8e 0x57436987010de2) (w 0x55c08180230dd6 0x55e05386ba8207 0x6d42c185f10865 0x6160ae86e30352))) (q (q (w 0x5f6373817d0db1 0x1b1415b83670da1 0x232c0b441a98df2 0x246c24a86310b66) (w 0x17c424e83771002 0x63c36741b58b06 0x19e40be8647036a 0xe420bec103030a)) (q (w 0xbfc276820f0426 0x28fc37c86d10326 0x5f60c2817d0dba 0x164431884950c0d) (w 0x1ac0378377055a 0x6a20c7c6790c8e 0x63c0c141a982fa 0x5f42c185f10352))))) (q (q (q (q (w 0x5f6081849d030a 0x28c14a800901d5 0x1bf20c2c005097a 0x28c34c418f82ba) (w 0x614207868e8147 0x1b1a051c3450146 0x63c05186eb004a 0x9636981a502fa)) (q (w 0xb7406184bd0dd1 0x1b4437c86c5056e 0x960be81a5004a 0x49c17f8a0f11f9) (w 0x2adc51282a08147 0x29c3c680410092 0x64c107892d050a 0x6b405186d28083))) (q (q (w 0x28fa051c6d3024e 0x28c36e89f90082 0x94313802302b2 0x1b4c03881668147) (w 0x94051849d0dbe 0x110c1e240a38de2 0x1cbc57984ef088a 0xbe400084c10432)) (q (w 0x1aa42a9831305f6 0x1aec10e81c9159a 0x37c4ff864d0082 0x1b4c38087590dfa) (w 0x1bac0ac815d093a 0x59408186270046 0x28c14683ab004a 0x1cc019892c8003)))) (q (q (q (w 0xbec3d040a783f2 0x1aec388806902f6 0x273c0bc8013014e 0x1d342f885d90492) (w 0x1b4c37e876f0b06 0x1bac36380d702ca 0x28c1d580010046 0x28fa000c15d004a)) (q (w 0x4f450b4025874a 0x472051c06d13de 0x29e17d82f9044a 0x13a4110822506c1) (w 0x11cc17f85e48207 0x224c1a9888c823b 0x1ea209ec62708e6 0x576363876f01ae))) (q (q (w 0x1aea0b3cad70d75 0x26c369417b8042 0x10dc31a409b88e6 0x5260a486e682fb) (w 0x11c414280451259 0x23f2022c11902fa 0x17a40e482ff0146 0x64c02240a393fe)) (q (w 0x28c35d814115ae 0x404d849b0292 0x2b5c412834c808b 0x28c38786bb055e) (w 0x11441884b30e02 0x1b4c24d89ff0cc2 0x132c57a888e808b 0x11624d804510e6)))))) (q (q (q (q (q (w 0x69c15881c710c1 0xbfc45587c51186 0x1b64366824b09d2 0x27fc2f481830a02) (w 0xb04114409b808a 0x14d4455891b0606 0x19ac2f4806700e2 0x26c3698a1713fe)) (q (w 0x27fc2f485010306 0x38c0f14045808a 0x1c22033c0450936 0x1b9c36c86cd0206) (w 0x16e403880168137 0xbec17c81a10b1a 0x6bc42285810cce 0x17a437186cb1266))) (q (q (w 0x5e33d859513fe 0x211412580a70b01 0x5c363876f0bf6 0x17a42ca809b0da6) (w 0x11403389ff0cf6 0x5743754017893a 0x19e01186d3008b 0x19c01280e3147d)) (q (w 0x126c00b87590dbe 0x91c20d82c4802f 0x1dcc35d87c5042a 0x285c4558213034e) (w 0x1bac4ff85e905fe 0x239c005808d01ce 0x4018849b051a 0x2ae400540258db2)))) (q (q (q (w 0x88c14c88330186 0x1b34018863b02f2 0xbec0e382e28137 0x48c00982b302aa) (w 0x1bac02e860f1086 0x16642ca859b0136 0x19fc33d85830496 0x436c80250d9a)) (q (w 0x39c00540258936 0x21aa04dc8e70062 0x18fc08d847b0642 0x16c417385ff0c52) (w 0x15f4160839302de 0x22ac48d866d0606 0x2c04682ff0a6a 0x239c369809b0dd6))) (q (q (w 0xc424d845d093a 0x160c2f885010002 0x944ff866b0cc2 0xadc072409b802e) (w 0x26c36980450d8e 0x9600b849b004a 0x126c01280e302f5 0x1dbc1258842808b)) (q (w 0x165402286d30d8e 0x940d986eb0cf6 0xf2012c0170936 0x15419587c507e6) (w 0x51c0a2833d05ee 0x27fc335811d0776 0x56402080dd0d76 0x149405686d30046))))) (q (q (q (q (w 0xf3c475800b025a 0x19c31380310eb2 0x9438080170002 0x1160a886a8807b) (w 0x2b4096814705ee 0x64020800b0d76 0xf437e8067027a 0x1b4c38086270eb2)) (q (w 0x940ac80230a4a 0x5e00080170062 0x600b84230001 0x2a00bc3a50d75) (w 0xec43784025822a 0x19e4c086ba807b 0xcc1b982ad00e5 0xeac0fc8acf077a))) (q (q (w 0x71c27984e48137 0x21fc205872a8147 0x246c2358303034e 0x18dc32389c90cda) (w 0x14742f486610cd6 0x19ec33c82ff142e 0x1c0437d853513fe 0x29e00086e50da6)) (q (w 0x32406280610b1d 0x5bc2c682290546 0x1aea056c1a70576 0x8e435d40c58422) (w 0x38e05384228193 0x210c092818104a5 0x1afc0b1860f139e 0x29c00086d50da2)))) (q (q (q (w 0xbfc06f81f6814f 0x49c49e40e58da6 0x36c36240e7941a 0x24401b801100e6) (w 0x205c47e86a90312 0x3d4073818b101e 0x1b4c17f88ab0d32 0x17a433f8599084e)) (q (w 0x29a008c0e513fe 0x1b1a039c6d91236 0x1bac03980e70c1e 0x17a42cc85950022) (w 0x3944ff867f0cf6 0x161449181688023 0x17a448d80691416 0x38c008407393fe))) (q (q (w 0x111422180c68023 0x29e29a87311352 0x1ac32b844507b5 0x1bac233815300de) (w 0x11143fc40c78046 0x31c22f89930b4e 0x185c175847708ea 0x1bac199867f0c46)) (q (w 0x1b7c378803d0046 0x70c49381ac818f 0x36e3ac82ff11fa 0x1c8c510857701e5) (w 0x11141e2874281c7 0x1a4c23b847501c6 0x36c37e84b505fe 0x193433080c70756))))))) (q (q (q (q (q (q (w 0x59401186eb13fe 0x1b4c00086fb0de2 0x31e00880df0e02 0x15f40d689270bcd) (w 0x1d644ff866b0a6a 0x54417f88fd0386 0x108c00886d30e02 0x89418f4011818e)) (q (w 0xb2412b40c78566 0x38e4b6817681b7 0x77445540e790ae 0x2642f4806b13f6) (w 0x37c36389ff0b06 0x39436986df0de2 0x84c15781cc8133 0x27fc2f488af1156))) (q (q (w 0x39622788a881bf 0x1d82079c2cd0c19 0x440f184c90936 0x1414465862481eb) (w 0x12cc29b85390c96 0x126c2f387610afa 0x1e3c2f5876d0dbe 0x1b4c17f8ab10bde)) (q (w 0x3d60f180f50dfa 0x7e405683d50d3d 0x28c0f185010da6 0x17a450b88ab0dca) (w 0x19fc2cc86d313fe 0x70c2998ad0815b 0x19542be8213055e 0x179c17f8a171156)))) (q (q (q (w 0x2b437e80710d76 0x27fc33585e90dbe 0x1bec33c86470da6 0x1bea056c01101ea) (w 0xccc3698a1701f6 0x2b437d86df0dd6 0x2b604c842301ea 0x5c207ac49b0c5d)) (q (w 0x108c04c40fb8466 0xa640d180a88133 0x2a612589bd023e 0x95208ac39b0295) (w 0x210208dc2d50896 0x24ac494411d8a82 0xf3c1b7411f877a 0x91c18087c4824b))) (q (q (w 0x33c10d8336825b 0x1e92069c0d701a6 0xa64036824d048a 0x2d209ec67b0b2a) (w 0x61c35d40b587f2 0x5160c886ba8283 0x1aea0a3c1950d75 0x75435d41498462)) (q (w 0x5760c986ba82a7 0x1aea0b1c22f0d75 0x74435d4165840a 0x5c63c086ba82d3) (w 0x1aea0bdc1f90335 0x1eec35d417d8842 0x6163de86ba8307 0x17820c3c9290d75))))) (q (q (q (q (w 0x24ec35d418b83f2 0x6464a486ba831f 0x1aea0c9c1f91191 0x261c35d4195850a) (w 0x68626d86ba8337 0x1aea0d1c7610d75 0x173435d41a58d4a 0x6a64d086ba834f)) (q (w 0x1aea0d6c1f91165 0x7e440a41af9366 0x71e0fc8668836b 0x1aea0e6c1f91129) (w 0x217c35d41cf92e6 0x74e4b186ba83a3 0x1aea0eac9590d75 0x207c35d400f801e))) (q (q (w 0x77617486ba83af 0x1aea0f0c9610d75 0x24e435d41e38dee 0x7ae4db86ba83cf) (w 0x1aea0f7c1f91019 0x7e411141b98372 0x9e01386ba83e3 0x1aea0fbc3950d75)) (q (w 0xa0c35d42059172 0x82641986ba840f 0x1aea106c78d0d75 0x1da435d420f9336) (w 0x8863f686ba8423 0x1aea111c2a90d75 0x7e428642258586 0x2f605e86ba83f3)))) (q (q (q (w 0x1aea076c0ed0d75 0xac35d4229853a 0x7b60f686ba8057 0x1aea092c1250d75) (w 0x3cc35d40e781ce 0x26e04d86ba81e7 0x1aea08fc11f0d75 0x67435d40fb81f6)) (q (w 0x65e0cb86ba833b 0x1baa020c0410d75 0x11142fa422b8046 0x47444e856a845b) (w 0x3e4092422f914a 0x8c64528910824b 0x229452188f709a5 0x7444f84388467))) (q (q (w 0x7648b8347107a 0x1b5c32a81c3030d 0x61e00e828d0daa 0x1a7a11bc4530169) (w 0x61c00582370106 0x760188011003a 0x2a40aa84930145 0x1d1c06b860f0246)) (q (w 0x19e432385830bb2 0x17a450b88c305b6 0x92c2c185d913fe 0x20c06c802a8107) (w 0x7437586d30496 0x40c36f401d8062 0x74369802b8dfa 0x166c17286f0803b)))))) (q (q (q (q (q (w 0x1b4c125801d0b06 0x130c0918130803b 0x8ac2c185d901ae 0x191c05180838496) (w 0x148c1f2851f0cf2 0x92c33d86590926 0x7437d86d30456 0x36618381de803b)) (q (w 0x1b3a081c4930e05 0xdcc1d683bf076a 0x1ed440087b9065a 0x193436a8a330dae) (w 0x191c33d863713fe 0x230a098c01d0cf2 0x61e12581558392 0x2a200ec01d0262))) (q (q (w 0x35c30781230026 0x21d408d401380ba 0x17400986ea80bb 0x17643a3849b0056) (w 0x1b4c000849d0b06 0x84c56e4001803a 0x53a009ca171186 0x1b4c17f86fd08b2)) (q (w 0x23c18b8842803b 0x17641158b010a72 0x1bf412582ff0b06 0x4369801d0a9a) (w 0x13b418481e88003 0x92c0aa8000803b 0x19340f440018da6 0x281c4ff82b10612)))) (q (q (q (w 0xae2fd821d15fe 0x153436980010211 0x90c421405d8022 0x1bf42f381110562) (w 0x153411585830bb2 0x17400086d30022 0x71410a87488003 0x27ec126874c80bb)) (q (w 0x190c26381810b1e 0xc24428816f0b1a 0x27fc2f4831b060e 0x1dea047c67b0c6e) (w 0xec01a84c3043e 0x1bac50e80d707ca 0x147c29185330b5a 0x19642c185d90e8e))) (q (q (w 0x4a01ac0610cf6 0xe9a009c6d30496 0x17a418d8887060e 0x2a633d863713fe) (w 0xac4088c2b30b25 0x1b540bf805d0152 0x171400085011466 0x61c33d86370b06)) (q (w 0x4e008854d0026 0x147c29183e50105 0x8ac37d84930146 0x191c33d86590026) (w 0x4e369824b0cf2 0x1452041c0771421 0x28e11783c711ba 0xabc051842311ad))))) (q (q (q (q (w 0x84c00980010132 0xbfc0c48127142e 0x1b4c4ff85e91156 0x15427f40998022) (w 0xefc28a89df010e 0x1b7c21186f10c42 0x1d6437d819701f2 0xa3411581590c4e)) (q (w 0x4e04c80130002 0x1b4c00982ff0089 0x214418e40138132 0x21e07d8758808b) (w 0x4c00080df0da5 0x3b43ac40998022 0x126c04c80230c5e 0x26600080110026))) (q (q (w 0xd92051c3670da5 0x22f42a0832b1432 0x28c1578a431102 0x4c00080110da6) (w 0xa3404c80870132 0x21e00880010026 0x13ac2898213145d 0x19e432386d30ac2)) (q (w 0xa3404381cd0922 0x600880130002 0xb7c56d40138d8e 0x19ec32c867f0c46) (w 0x21e1f086790c8e 0x173c1dc82130e75 0x195440081c306e6 0x1b5c36a8a3309da)))) (q (q (q (w 0x19e432389ff0c9a 0x76c0ba860a8133 0x22ac10982af0b9e 0xc44ff85e9142e) (w 0x440098099088e 0x28e2a681068133 0x1b4a076c21103cd 0x4404c854d0212)) (q (w 0x1fc22a81168133 0x1d1416780bb00fa 0x26e455b81e5044a 0x654031858b02d2) (w 0x126c31d80f302ae 0x4404c801302ba 0x400880a300fb 0x5dc29581ce80ff))) (q (q (w 0x2adc16781eb04b2 0x55c0ca806302d2 0x1fc0ae8423033a 0x1f6008807d0132) (w 0x173c3f781ed02ed 0x27c437881c3152a 0x124c2c38373010e 0x6401185250df6)) (q (w 0xd6c567407f8456 0x5dc0f682110b9e 0x69403f84230db6 0x8c00884970eb2) (w 0x1f436380190da6 0x10431340878002 0x1b1c01181590eb2 0x1f404380418002))))))))) (q (q (q (q (q (q (q (q (w 0x21e4c78ace80fb 0x39444f88c70655 0x227c3c1832a8133 0x2c408940a381ca) (w 0x3743798547037e 0xb3c452881d0fde 0xc2c17e86ae8163 0x2c40b686d300b6)) (q (w 0x11a423783bb079e 0x2304051858706a2 0x111c018800b0796 0x4c064807d0022) (w 0x16e03e84470916 0x6bc0bb807701d9 0xdc400540b180fa 0xfd407f40bb810e))) (q (q (w 0x20c05281768193 0x99c13180c90f66 0x2c405d40a58846 0x44006842304ce) (w 0x16e009807d00b6 0x18c2c5850f02f9 0x126c0d1863b1106 0x4c02d815d00fa)) (q (w 0x2ee24d877c80c7 0x7dc00880bd0451 0x4c02d815d00c6 0x1fc369405b80fa) (w 0x16c363801101e6 0x57405d40638002 0x1b1c03e801100c6 0x29400540638002)))) (q (q (q (w 0x108c13380b10082 0x1b1c0318011001a 0x106000807d00b6 0x1e9202dc3bf076d) (w 0x84020406380da 0x76138801c8043 0x1d141dd804b127d 0x37453280fc80fb)) (q (w 0x56400680310016 0x1fe29282cf0eb2 0x10437881270271 0x14fc37e40a58da6) (w 0x19e432380a500fe 0x72400986270022 0x8601086d30082 0x9629280310049))) (q (q (w 0x19434483cf109d 0x18dc01086d51466 0x1fc203fc0410cf6 0x28a450b40a589d6) (w 0x1fc005808d025a 0x1040088013001a 0x29434640318062 0x219439487cd0426)) (q (w 0x1b4c0e4823b142e 0xc401089ff0bd2 0xf3c54140318082 0x37c02080650d12) (w 0x8401880110992 0x1fe1e386808063 0x72417f8121142d 0x10401880010b06))))) (q (q (q (q (w 0x202c4f840318da6 0x47413380e2814b 0x1bec0e480a5004a 0x14941678627001a) (w 0x963ac8a35079e 0xa2402a89070299 0x2204288823302ee 0x132455d84571486)) (q (w 0xb3c1e78a35004a 0x149431387590da6 0x4401080410026 0x2b4010c03102b2) (w 0xb2411440138026 0x1ce43a78656804b 0xa9424284b30186 0x124c0bc849f0556))) (q (q (w 0xccc29282cf0e5a 0x1bec33e86390dbe 0x1b1c00880210456 0xaaa018c0010026) (w 0x19a020c0e1028a 0x90412c88c3041a 0x2c042998967054a 0x149416786d305fe)) (q (w 0xc400980010d8e 0xbfc50a40558022 0x149416782a50482 0x80a033c6790bbe) (w 0x19a052c6d30392 0x170c02a80a502f2 0x4c36386d30cfa 0x4a02ac0110002)))) (q (q (q (w 0x26540bb40678eb2 0x1044a381ed02c6 0x840ae8aaf03d6 0x19c37e80550046) (w 0x4c3638525059e 0x2742020c0110002 0x3d2020c0410042 0x4400980230042)) (q (w 0x39a018c0410062 0x1b7c038842303b2 0x8bc1e8811d0042 0x43638525059e) (w 0x4c3ac80410062 0x7040bb40218022 0x149401084c500a6 0x1b1c3ac80310c4e))) (q (q (w 0x4008801302b2 0x4616c80018082 0x1c12009c5730001 0x1f32010c7090caa) (w 0x2018c6fb0bce 0xc34000404184b6 0x15609b800080a7 0x2033c1350001)) (q (w 0x4bc00040a58266 0x2c61798000815b 0x205dc12b0001 0x4412740bd85ea) (w 0x37e22d80008193 0x2070c2ed0001 0x54c00040818102 0x396187800081c7)))))) (q (q (q (q (q (w 0x2073c7890001 0x24dc00040ed82e2 0x27e04f800081e7 0x207ac95d0001) (w 0x259400040f98b82 0x3f64d1800081f7 0x207fc9ab0001 0x29640004107834e)) (q (w 0x44e0d680008213 0x208bc89b0001 0x3c000411b8eca 0x1360268000801f) (w 0x208ec1bd0001 0x440014027804e 0x48610280008007 0x2091c20f0001))) (q (q (w 0x4a400041278446 0x17e008805e8253 0x362000c0430001 0x4401a40438022) (w 0xd60c281768023 0x244049895f0a45 0xdcc08f40d9819e 0xb340a0804c823f)) (q (w 0x4b624987048257 0x2422097c6550d91 0x1c044ff86610a6a 0x4ce0e1885c8263) (w 0xcfa098c13101bd 0x70c08f4135865a 0x34c31e883e823f 0xab402f413793f6)))) (q (q (q (w 0xc408f82d68273 0x47e33e864901be 0x1b9442e804304e5 0x1ac03782ad00be) (w 0x31c08f86df138a 0x160c33e85f10c92 0x1bf436381310a9a 0x37a02fc0130de2)) (q (w 0x2b3c19685a707c2 0x222a013c22b004e 0x195c24783590782 0x1b7c4e283330c42) (w 0x17c11580d7004e 0x1b1c37e86fb0de2 0x66c26e40278026 0x1c0442282131282))) (q (q (w 0x247a02fc6c70246 0x12944078641002a 0x441478291098e 0x23c15782b50d3e) (w 0x153406f86e500c2 0x17c431c879d00be 0x1bc434785830cfa 0x140400986c70df6)) (q (w 0x4943ac8027024a 0x271409c4011804e 0x1b7c372806b00de 0x5633e86490de2) (w 0x9e008801301be 0x35c30b87f501bd 0x1bec37886df0cfe 0x44013822b0d8e))))) (q (q (q (q (w 0x13c407b40118026 0x3242e5832308ee 0x147c23583df07ce 0xa3429a891b0a3a) (w 0x27fc33085830be2 0x19ec32c867d0c72 0x9e37286f10df6 0x1b9401384bf0455)) (q (w 0x4400986f10e02 0xec04d402781be 0x1340bc872d065a 0x1d408381770592) (w 0x684483405f8256 0x3f407181e3017a 0x4ac0838177010e 0x1ae0118759001a))) (q (q (w 0x1be19483c70105 0x5dc164807f0131 0x1d6090812b0116 0x124c03fc8cd1505) (w 0x19d451180428107 0x19f431c8227081e 0x1b94030800f0062 0x1d4005400f8df6)) (q (w 0x1bc0bb4031801a 0x4ac01880db0146 0x3fc03b81768063 0x10e005812101da) (w 0x1abc0218009010d 0xc437583e110ce 0x188c02f868f001e 0x1ac37d86f10cfe)))) (q (q (q (w 0x9c009812b001a 0xddc247400f8022 0x1bc436f833307c2 0x3c00a822b0df6) (w 0x150a007c0df0026 0xbdc020828b07e2 0x5dc4ec80af055e 0x5243ad831f0cea)) (q (w 0x17a407180810426 0x4bc365401193fe 0x6dc0d8820a802b 0xc64368a3c804f) (w 0xbdc021c13f0ce9 0xf8403d405f817a 0x18637586f10d8e 0x4c24d81b3026a))) (q (q (w 0x4ca035c0df001e 0x1ae035806f8026 0x6e4021811b0c4d 0x1ac05e812905ee) (w 0x4340b04043801e 0x17c43b7831e80eb 0x1de035813f0b06 0x176426f8179008d)) (q (w 0x904007849b0b06 0x1dc363822b0086 0x274050807480f7 0x644013826502c6) (w 0x56403d8173031e 0x1ac021800f00ee 0xd1419f402781be 0x162c254833e8087))))))) (q (q (q (q (q (q (w 0x1d6040894100d7 0x121c06188ad0199 0x237c0b587910de2 0xe6c1cb87db0dd6) (w 0x143c1dc83730712 0x59419f80fb065a 0xe64021802f00ea 0x38c009801b01c2)) (q (w 0x2040eb8177024a 0x9c24d82090242 0x404360402f801e 0x44330852680ef) (w 0x744090808113fe 0xadc29a849b001e 0x463638701004e 0x1b043628a750d4d))) (q (q (w 0xadc1f1870e80f7 0x12cc04486eb00ee 0xe6400886eb1062 0x9c00780130036) (w 0x1bc2008c02f0936 0x1b7c009801b865e 0xbe1158759024a 0x17c008c0270022)) (q (w 0x3b415c8a7e80bf 0x21e00781d10376 0x774044c08b02ed 0x1442e7408b801e) (w 0x2a3c0878925056e 0x17c0088087021e 0x1eda028c0270936 0x35c14c813b0bd2)))) (q (q (q (w 0x3b40bc82130d8e 0x22c020800b018a 0x3c0f086eb0482 0x9c02f80510e02) (w 0x37c013802f0022 0x203a013c0b10023 0x1bc2017c6eb057e 0x183c2d4877508c6)) (q (w 0x14637587910d8e 0x15402fc1e10015 0x4402ac00f00ce 0x2b402f4067804e) (w 0x11e407b405f8176 0x2bdc36586c509da 0x6cc375805f0d5e 0x4408c800f0e02))) (q (q (w 0x21e033849b004e 0x84c084815b0d5d 0x41437581d10b9e 0x9c0088119001e) (w 0x188c2cc80670936 0x173a043c0870cfe 0x424028408b804e 0x78402a808b0376)) (q (w 0x9c04380110232 0x1ada028c49b001e 0x211437c86e70912 0x22c109805f00f6) (w 0x464007805100ce 0x189a028c0270022 0x3c0f080558212 0x37c02880270022))))) (q (q (q (q (w 0x6a45498aae8023 0x9e00780110252 0x198c216870f0ddd 0xc7c2f485ed0c22) (w 0x4c3ac80750426 0x251c06e82af002e 0x2c0f581d50186 0x12cc08e832d003e)) (q (w 0x204c256816701fa 0x57404080e30936 0x6540078011004e 0x4606f800f0022) (w 0x15ac22089f501e1 0x66453040178dd6 0x5c56f828101de 0x38c0358acf065a))) (q (q (w 0x2040e781770082 0x3c00880130086 0x15141ff40178936 0x7e020828b0156) (w 0x5e090801700dd 0x151419584bb00ad 0x10400f828b01de 0x4541c4401f8166)) (q (w 0x1e405583b90a16 0x7c56f805701de 0x38400980410166 0x159c2998030803f) (w 0x185c33580f10882 0x1bac33f89ff005e 0x7c57580130f22 0x73c0bb812101c6)))) (q (q (q (w 0xcb444182130102 0xe0424d81650962 0x1bc00780170022 0xf8450986f4802f) (w 0x193403b80d70b4e 0x84c259832d13fe 0x12b425880130dd6 0x51c10481d103a6)) (q (w 0xb4200fc49b001e 0x14c1b689dd0a8a 0x189c29287590166 0x10400780111142) (w 0x5c037802782b2 0x73c0bb801f0242 0x20400780110936 0xfdc07540178162))) (q (q (w 0x60c0bb401f833e 0x5c09481b901f2 0x196c2b64031801e 0x12a41de873d007e) (w 0x1bb413b85650ace 0x22840dc811b017a 0x32a01fc0c50252 0x110428c404385ee)) (q (w 0x10c05e827b084a 0x8c406685450906 0x8fc03e83290a8a 0x5d400580ed007e) (w 0x6e400f84070062 0x5c00780110252 0xe0400840318026 0x2084078403f801e)))))) (q (q (q (q (q (w 0x19fc4438617055e 0x314567832d0952 0xfc37585cf0426 0x4c00b800f0022) (w 0x3e2018c0310012 0x49c0b6403f8236 0x1640a1814b0746 0x4421d8453113e)) (q (w 0x11c03b404381ca 0x5e42c185d9008f 0x27402186eb128e 0x2f407a82410ea6) (w 0x6e401f817701ca 0x4c00b800f0936 0x1dfc01e403f8062 0xc401f80438f22))) (q (q (w 0x904023403f8026 0x82c408823e80a3 0x27c0a584a90cb6 0x16b444f80eb009e) (w 0x159c2b284cf0016 0x11a027c00f0022 0x13c375894702f2 0x9f413b85830bb2)) (q (w 0x2f4120804104f6 0x5cc009800f00a6 0x5c01f812902ea 0x4c01880430062) (w 0xbc478801e8063 0x464007849b0026 0x1e4401e401f8062 0x4c0848119005f)))) (q (q (q (w 0xd200fc031003e 0x2f2018c759020e 0xc400f403580a2 0xc6007801703c2) (w 0x14943ac80490001 0x56401386270016 0x8ac02980348003 0x44a381790026)) (q (w 0x189c007849b0046 0x7c01885830bb2 0x154007801703c2 0x3c00b81e1003e) (w 0x45c044400181be 0x3c06f849b0442 0x9f413b8880802f 0x1bac3bb86f0803f))) (q (q (w 0x464084802f06d2 0x81c220801f017a 0x5c0ba89071282 0x3ec110832d028e) (w 0x132424d80131202 0x3c008800101be 0x574012804c8003 0x600780110002)) (q (w 0x3e4cf8933139d 0x460ac81430c4d 0x19dc4d881510051 0x87410187491396) (w 0x1b1c115867d0b86 0x17ec13640178002 0x7e200fc021002a 0x35c00980171266))))) (q (q (q (q (w 0x400a801f0456 0x6ac29740178386 0x23400f84ed0f4a 0xbdc13880f900da) (w 0x27fc326843515fe 0x413680170002 0x13b4389852e802f 0x3c4ff864d0002)) (q (w 0x165400b822b0d8e 0x3e2007c0010cf6 0x1d242e881c3011a 0xac4036801d02fe) (w 0x281c57f80c705ee 0x27fc32685e9043a 0x246200bc67d0b86 0x2004100872d00b6))) (q (q (w 0x864af80150f72 0x19e432380170d92 0x5e2a689ff0c9a 0x8e12282b10525) (w 0x40c02e81110151 0x18e42ca8023004b 0x267c33e867b0b86 0x400b86cb0e06)) (q (w 0x2007c00f0a9a 0x93403140178eae 0x8c10182990566 0x406b8017139e) (w 0x19f42e186c70456 0x3c37e867b0b2a 0x5e0ff8844801f 0x1943488a3514dd)))) (q (q (q (w 0x24744fd8296804f 0x16545318023108a 0x8e03480710cf6 0x155c2ac835d0089) (w 0xadc2f486610b02 0x196406c80728053 0xadc14b806d0cf6 0xbe0bf867b0b2a)) (q (w 0xcb403888e10dcd 0x4b403287b50d2a 0xbe33e8639005e 0x14d442282170051) (w 0x27fc280802f0e0a 0xe43d140298002 0x1f340af803b09e6 0x3c01486c68063))) (q (q (w 0xcdc0d589ce806b 0x1ed425084c706ae 0x1904301849302fe 0xc201cca0b0b22) (w 0x2541358a230f4a 0x4dc40782970532 0x124c535872d06ae 0x5fc036807100d2)) (q (w 0x19f431c854d0a02 0xc6000867b0b2a 0x42c1a880b50711 0x2140038009133a) (w 0x2a340fa89df01f2 0x2a0c28a832903e6 0x8d44b683b90776 0x1a440bb83cb079e)))))))) (q (q (q (q (q (w 0x1c403280270dc2 0x3c01a80010062 0x1fac1e78082800f 0x1b2433e86391232) (w 0x3c00080070013 0xadc51184c6800f 0x282c32085010926 0x5fc14b8299049a)) (q (w 0x18e411586c701ae 0x433d85950cfa 0x1e003800f0df6 0x4f2007c35701a5) (w 0x72c25c807101a6 0x19f431c8a6b06ae 0x9b4013c17f0e5a 0x9c101401f803e))) (q (q (w 0x9e0bf867d0b86 0x5fc00f854d004a 0x19f431c85c304d2 0x1d2c15b801c803f) (w 0x7c381821d140e 0x7e4ff864d0bd2 0x7c36480210d95 0x27fc33e864d0c92)) (q (w 0x197a00fc0070002 0x264375402182fe 0xd606780be804b 0x282c25d848d0049) (w 0xc24350816f016e 0xad415986b105ee 0x221c3bd8675055e 0x1a441e783bb065a)))) (q (q (q (w 0x403880650dc2 0x9633f861704d2 0x248c0ff80351415 0x1c1348029004a) (w 0x433d8595003e 0x1b40388038804b 0x15340bf8501006a 0x19f431c8021006e)) (q (w 0x4012867b0b2a 0x28a2014c01f0052 0x19ec2ca8269006a 0x94003802902fe) (w 0x400f80090002 0x1b415987a48013 0x5fc01089cf006a 0x19ec2ca822b0df6))) (q (q (w 0x1b1c00382690002 0xc5c4e740078012 0x165411586fb02fe 0x1b1c00380010cf6) (w 0x3c25040078012 0x19f431c81030f6a 0xc4017400982fe 0x22007c0010df6)) (q (w 0x1a437d800f004e 0x1c08c8071101e 0x206c25240098002 0x8040fe850706e6) (w 0x1b2c00a84ed1002 0x19ec31b89ff0c9a 0x1b244af86790c8e 0x3c1e7807e801f))))) (q (q (q (q (w 0x19403886870d82 0x18dc004895f0d92 0x8a004c0010cf6 0x3e03886e7002e) (w 0x1c45368a5f0055 0x560008009093a 0x2400a81cd001d 0xce2007c0010936)) (q (w 0x1bc41aa802d0436 0x35c1d5851900c2 0x4c03680690dd6 0x3c24d81f1093a) (w 0x2636380010012 0x3e166818d0099 0xcda00ac9d10001 0x167c2638357134e))) (q (q (w 0x124c03681ff0e5a 0x5e33d8637042e 0x16c4026863f150d 0xc2418382af1446) (w 0x18dc2a68675110e 0x2543d5401f8cf6 0x203c0368073012e 0x1482010c67b0cb2)) (q (w 0x2722011c0910126 0x1343e682af0af2 0x18fc263817903f6 0x18dc2a685390b62) (w 0x7c10b82150cf6 0x281c10e801c804b 0x27fc326854d15fe 0x7624e86fd0002)))) (q (q (w 0x132403286331505 0x7600a8001003a 0x1340bd81730c11 0x9e0008aff055e) (w 0x1f3419884f109ad 0x7f400b851d0e5a 0x40c00f802503fe 0x1a403680270e06)) (q (w 0x342a683ab0002 0x145427584e6802f 0xabc443821303fa 0xee40c98373009a) (w 0x5c03286331506 0x433c8647003a 0x360048015001a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,46),(1,1992482575180009390086),(2,1040451374582734983),(3,126456052269171),(4,12214755360),(6,16711049248),(7,136904701305001),(8,846761402274250785),(9,219),(10,206),(12,113811735502881),(13,119854485659727),(16,544998779984805910),(17,63779392118803),(37,936862535705043083),(38,136901547188390),(57,544961395582713862),(62,1040448076047851659),(82,14698127515),(83,940948082461281421100401352791),(86,10537361547),(96,36574175493933735849885736),(111,114),(115,101167351931027),(116,8043748803868984664179),(121,990891434562527379),(137,1035946124077326383),(141,12684951709),(197,8523413684433464639535),(218,1035925232282550319),(227,126455045496879),(247,8486439136439615938607),(268,13577348635934796931113),(277,704545),(278,299608391316660265001536274438),(281,9187564043224837619865),(362,127008090284239),(445,190221619183627),(518,66528171851864),(532,1540279456911474758),(556,66528171925564),(563,1558295504352788506),(582,1540294300318351379),(589,1859699),(607,544998783407841367),(624,15385107038258634383442),(634,63779258458189),(658,1245217),(705,432),(723,47834259308566),(739,13893156939),(760,3547457),(779,3514711),(785,3514715),(787,1277985),(812,3449203),(828,416),(829,420),(831,428),(858,96766419599393),(882,15435980899),(936,13960339527),(940,1179681),(1060,1121528814205984976),(1122,1044962122311327951),(1141,127007553347719),(1165,175929981050912),(1279,413),(1306,1121528812259319953),(1373,1121528813870252205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x14d4010802300e5 0x1ca00bc06d0dde 0x7601080d101aa 0x1c0416a84410819) (w 0x7e24d88c50966 0x7c380801d002d 0x5e00a800d0002 0x1b401180030a3d)) (q (w 0x1b9448d85350042 0xa3400580330e02 0x19ec32c85830be2 0x400980e90226) (w 0x2400a800d002e 0x1bc425f86ea8007 0xc00987010dca 0x1b7a001c00d002e))) (q (q (w 0x4c001822b0036 0x36167804c8013 0x19fc31185c708cd 0x126c002818a802b) (w 0x1b1c06b85a7065a 0x1bc41f087590012 0x4c001822b0002 0x2b405c8010800b)) (q (w 0x46c005807d0092 0x6400782cf01ce 0x189c3ac8009000a 0x302002c0030a4a) (w 0x13d410c821d0626 0x193429a84ed08b2 0x1438086fd13fe 0x4c00180010de2)))) (q (q (q (w 0x169c1968014800b 0x6d402486b4801f 0x4640074011838e 0x24363800701ae) (w 0x4c37883e1000a 0x2a00ac0030456 0xb3c00680e70022 0x2400080150032)) (q (w 0x14943138759000a 0x29c38040118006 0x193437d86fd0022 0x144ff866b0cc2) (w 0x2a002c0030456 0x5dc02583a301e6 0x28d44248abb0466 0x8b2005c3cf11d6))) (q (q (w 0x169c246842901aa 0x11dc3a8867f0c2e 0x188c1bd84e108ea 0x8ac1f0867f0cf2) (w 0x1c0400986f10a6a 0x1d641e781590016 0x149431380050012 0xf84007400b8006)) (q (w 0x35c08c80a50de2 0x2411586c7000e 0x1e001800b0c4e 0xf3c51a81ef0019) (w 0x1bc437284be801b 0x1c00687010026 0x8ac00085250016 0xc00287590012))))) (w 0x1be 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h7 h15 h31 h32 h48 h55 h59 h61 h62 h79 h95 h96 h112 h117 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u53 := (R (R (R Z4136 u48 48) u112 112) u117 117)
  have good : Claims4 f s2526713 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u7 Z1141 7),(R Z2112 u97 97),Z3644⟩,⟨(R Z400 u71 71),(R u82 Z1328 82),(R (R Z2376 u112 112) u126 126),Z3886⟩,⟨Z597,(R u62 Z1507 62),Z2859,(R (R Z4139 u48 48) u112 112)⟩,⟨Z937,Z1882,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z937⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1197 32),(R u98 Z2161 98),Z3737⟩,⟨(R u65 Z446 65),Z1381,(R (R Z2616 u55 55) u59 59),Z3934⟩,⟨(R u15 Z631 15),(R u34 Z1720 34),(R (R Z2935 u59 59) u61 61),(R u15 Z631 15)⟩,⟨(R u18 Z971 18),(R u98 Z1944 98),Z3424,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1235,Z2223,Z3799⟩,⟨(R Z510 u66 66),(R u32 Z1412 32),Z2665,Z4038⟩,⟨Z716,Z1780,Z2994,Z716⟩,⟨Z1021,Z2014,Z3524,Z1021⟩⟩,⟨⟨(R u15 (R u7 Z302 7) 15),Z1274,(R Z2297 u61 61),Z3858⟩,⟨Z546,(R Z1468 u31 31),(R u53 Z2706 53),Z4108⟩,⟨(R u15 Z782 15),(R u98 Z1827 98),Z3117,(R u15 Z782 15)⟩,⟨(R u18 Z1083 18),Z2076,Z3594,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1177 u95 95) u119 119),Z2117,Z3686⟩,⟨(R Z404 u71 71),(R u82 Z1334 82),(R u63 Z2396 63),Z3902⟩,⟨Z606,(R u62 (R u32 Z1515 32) 62),(R (R Z2884 u55 55) u64 64),Z4163⟩,⟨Z950,(R (R Z1903 u97 97) u117 117),Z3319,Z950⟩⟩,⟨⟨Z184,Z1205,(R Z2191 u59 59),Z3756⟩,⟨(R u65 Z452 65),(R Z1391 u123 123),Z2630,Z3945⟩,⟨Z643,(R u98 Z1739 98),(R u125 Z2955 125),Z643⟩,⟨(R u18 Z982 18),Z1955,Z3462,(R u18 Z982 18)⟩⟩,⟨⟨Z275,Z1247,(R Z2245 u48 48),Z3806⟩,⟨(R u15 Z517 15),Z1424,Z2678,Z4044⟩,⟨Z721,Z1791,(R (R Z3016 u114 114) u126 126),Z721⟩,⟨(R u53 Z1038 53),Z2041,Z3553,(R u53 Z1038 53)⟩⟩,⟨⟨(R u15 (R u7 Z314 7) 15),Z1288,(R u125 Z2310 125),Z3868⟩,⟨Z558,(R (R Z1473 u31 31) u61 61),(R (R (R u53 Z2726 53) u55 55) u61 61),Z4114⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1837 98),(R Z3121 u123 123),(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1109 82),(R Z2086 u33 33),Z3614,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2145 98),Z3716⟩,⟨(R u1 Z420 1),Z1344,Z2488,Z3912⟩,⟨Z614,(R (R Z1548 u96 96) u126 126),(R (R Z2906 u119 119) u128 128),Z614⟩,⟨Z960,(R u34 Z1916 34),Z3327,Z960⟩⟩,⟨⟨(R Z191 u66 66),Z1215,Z2198,Z3774⟩,⟨Z489,(R u32 Z1395 32),(R (R Z2646 u119 119) u123 123),Z3955⟩,⟨Z653,Z1754,(R Z2962 u123 123),Z653⟩,⟨(R u82 Z999 82),Z1985,Z3488,(R u82 Z999 82)⟩⟩,⟨⟨Z283,(R Z1259 u17 17),Z2258,Z3830⟩,⟨(R u15 Z525 15),Z1436,Z2682,Z4055⟩,⟨(R u15 (R u7 Z726 7) 15),(R Z1796 u97 97),Z3087,(R u15 (R u7 Z726 7) 15)⟩,⟨Z1052,Z2053,Z3574,Z1052⟩⟩,⟨⟨(R u15 (R u7 Z320 7) 15),(R u18 Z1299 18),(R Z2324 u111 111),Z3877⟩,⟨(R Z563 u79 79),(R u125 Z1492 125),(R u62 (R u53 Z2761 53) 62),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u82 Z906 82),Z1850,(R u127 (R u125 Z3163 125) 127),(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),Z2094,Z3619,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1189,(R u98 Z2154 98),Z3724⟩,⟨(R u1 Z426 1),(R (R Z1367 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3923⟩,⟨Z618,(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2912,Z618⟩,⟨(R Z964 u81 81),(R u98 Z1937 98),Z3337,(R Z964 u81 81)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1230 u96 96),(R (R Z2217 u111 111) u123 123),Z3789⟩,⟨Z498,Z1404,Z2654,Z4017⟩,⟨(R Z667 u79 79),(R Z1769 u33 33),(R u62 Z2972 62),(R Z667 u79 79)⟩,⟨(R u82 Z1009 82),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3498,(R u82 Z1009 82)⟩⟩,⟨⟨Z293,Z1265,(R Z2270 u112 112),Z3837⟩,⟨Z532,Z1447,Z2693,Z4063⟩,⟨Z777,(R u34 Z1810 34),(R (R Z3094 u59 59) u64 64),Z777⟩,⟨(R (R Z1072 u81 81) u117 117),Z2064,Z3579,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z395,(R u82 Z1319 82),(R u62 Z2339 62),Z3882⟩,⟨Z590,(R u32 Z1501 32),Z2795,Z4131⟩,⟨Z917,Z1867,(R u62 Z3195 62),Z917⟩,⟨Z1129,Z2103,Z3637,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1151 u31 31) u55 55),(R Z2114 u97 97),Z3651⟩,⟨(R Z401 u71 71),(R u82 Z1329 82),(R (R Z2378 u112 112) u126 126),Z3895⟩,⟨Z599,(R u62 Z1509 62),(R (R Z2880 u55 55) u64 64),Z4154⟩,⟨(R Z940 u17 17),Z1887,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z940 u17 17)⟩⟩,⟨⟨(R Z139 u71 71),(R u32 Z1199 32),(R u98 Z2163 98),Z3739⟩,⟨(R u65 Z447 65),(R Z1388 u95 95),(R (R Z2619 u55 55) u59 59),Z3936⟩,⟨(R u15 Z632 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2938 u59 59) u61 61),(R u15 Z632 15)⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),Z3437,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1236,Z2226,Z3800⟩,⟨Z512,(R u32 Z1413 32),(R Z2670 u50 50),Z4039⟩,⟨Z718,Z1781,Z2995,Z718⟩,⟨Z1023,Z2017,Z3540,Z1023⟩⟩,⟨⟨(R u15 (R u7 Z305 7) 15),Z1277,(R Z2299 u61 61),Z3860⟩,⟨Z547,(R (R Z1469 u31 31) u61 61),(R (R (R u53 Z2721 53) u55 55) u61 61),Z4110⟩,⟨(R u32 (R u15 Z783 15) 32),(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u18 Z1087 18),Z2077,Z3595,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1178 u71 71) u119 119),(R u34 Z2122 34),Z3691⟩,⟨Z405,Z1337,(R u63 (R u15 Z2398 15) 63),Z3906⟩,⟨Z609,(R u62 (R u32 Z1516 32) 62),Z2898,Z609⟩,⟨Z951,(R (R Z1904 u97 97) u117 117),Z3321,Z951⟩⟩,⟨⟨Z185,Z1211,(R Z2193 u59 59),Z3763⟩,⟨Z455,(R (R Z1392 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z3949⟩,⟨Z650,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u125 Z2956 125),Z650⟩,⟨(R u18 Z985 18),Z1958,Z3463,(R u18 Z985 18)⟩⟩,⟨⟨Z277,Z1248,Z2252,Z3823⟩,⟨(R u15 Z518 15),Z1428,Z2679,Z4046⟩,⟨Z722,Z1792,(R (R Z3017 u114 114) u126 126),Z722⟩,⟨(R u53 Z1039 53),Z2043,Z3559,(R u53 Z1039 53)⟩⟩,⟨⟨(R u15 (R u7 Z315 7) 15),(R u18 Z1290 18),(R u125 Z2319 125),Z3873⟩,⟨(R Z559 u79 79),(R u125 Z1480 125),Z2753,(R (R Z4115 u48 48) u112 112)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1838 98),(R (R Z3122 u123 123) u128 128),(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1113 82),(R Z2088 u33 33),Z3615,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1182,(R u98 Z2148 98),Z3718⟩,⟨(R u1 Z421 1),(R (R Z1363 u31 31) u59 59),(R u53 Z2499 53),Z3914⟩,⟨Z615,(R u32 Z1618 32),(R (R Z2907 u119 119) u128 128),Z615⟩,⟨Z961,(R u34 Z1922 34),Z3328,Z961⟩⟩,⟨⟨Z194,Z1218,Z2200,Z3784⟩,⟨Z491,(R u32 Z1399 32),Z2647,Z3957⟩,⟨Z654,Z1763,Z2965,Z654⟩,⟨(R u82 Z1000 82),(R (R Z2005 u111 111) u119 119),Z3489,(R u82 Z1000 82)⟩⟩,⟨⟨Z287,(R Z1260 u17 17),Z2259,Z3832⟩,⟨(R u15 Z529 15),Z1440,Z2690,(R (R Z4056 u48 48) u112 112)⟩,⟨(R u15 (R u7 Z729 7) 15),Z1799,Z3091,(R u15 (R u7 Z729 7) 15)⟩,⟨Z1057,Z2056,Z3575,Z1057⟩⟩,⟨⟨(R u7 Z323 7),(R u18 Z1303 18),Z2329,Z3879⟩,⟨(R Z564 u79 79),(R u125 Z1493 125),(R u62 (R u53 Z2762 53) 62),Z4127⟩,⟨(R u82 Z907 82),Z1852,(R u127 (R u125 Z3166 125) 127),(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),Z2097,Z3620,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1190 32),(R u98 Z2157 98),Z3732⟩,⟨(R u65 Z437 65),Z1369,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3929⟩,⟨(R u15 Z621 15),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2921,(R u15 Z621 15)⟩,⟨(R Z966 u81 81),(R u98 Z1938 98),Z3339,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1232 u96 96),(R (R Z2219 u111 111) u123 123),Z3792⟩,⟨Z501,(R u32 Z1406 32),Z2655,(R (R Z4025 u48 48) u112 112)⟩,⟨(R Z668 u79 79),Z1777,(R u62 Z2977 62),(R Z668 u79 79)⟩,⟨(R u82 Z1010 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3500,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1267,(R Z2271 u112 112),Z3848⟩,⟨Z536,Z1452,(R Z2696 u114 114),Z4103⟩,⟨(R u15 Z778 15),(R u34 Z1811 34),(R (R Z3096 u59 59) u64 64),(R u15 Z778 15)⟩,⟨(R (R Z1074 u81 81) u117 117),Z2065,Z3582,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨Z397,(R u82 Z1322 82),(R Z2351 u48 48),Z3883⟩,⟨Z593,(R u32 Z1502 32),(R (R (R Z2800 u114 114) u117 117) u126 126),(R (R Z4135 u48 48) u112 112)⟩,⟨Z922,(R u53 Z1872 53),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z922⟩,⟨Z1130,Z2106,Z3639,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1156,(R Z2115 u97 97),Z3670⟩,⟨(R Z402 u71 71),(R u82 Z1331 82),(R (R Z2379 u112 112) u126 126),Z3900⟩,⟨Z600,(R u62 Z1510 62),(R (R Z2881 u55 55) u64 64),Z4156⟩,⟨(R Z941 u17 17),Z1893,Z3317,(R Z941 u17 17)⟩⟩,⟨⟨Z172,(R u32 Z1200 32),Z2166,Z3741⟩,⟨(R u65 Z449 65),(R (R Z1389 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3938⟩,⟨(R u15 Z633 15),(R u98 Z1735 98),(R u125 Z2944 125),(R u15 Z633 15)⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),Z3445,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1239,Z2231,Z3801⟩,⟨(R u15 Z513 15),Z1418,(R Z2671 u50 50),Z4040⟩,⟨Z719,Z1789,Z3007,Z719⟩,⟨(R u53 Z1027 53),(R Z2033 u48 48),Z3543,(R u53 Z1027 53)⟩⟩,⟨⟨(R u15 (R u7 Z308 7) 15),(R Z1285 u81 81),(R Z2300 u61 61),Z3861⟩,⟨Z548,(R (R Z1470 u31 31) u61 61),(R (R (R u53 Z2722 53) u55 55) u61 61),Z4111⟩,⟨(R u32 (R u15 Z785 15) 32),(R u98 Z1829 98),(R (R Z3119 u123 123) u128 128),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u82 Z1103 82),Z2080,Z3596,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u34 Z2128 34),Z3697⟩,⟨Z406,Z1341,(R u63 (R u15 Z2401 15) 63),Z3908⟩,⟨Z612,Z1532,Z2901,Z612⟩,⟨Z952,Z1905,Z3323,Z952⟩⟩,⟨⟨Z186,Z1212,(R Z2195 u59 59),Z3765⟩,⟨Z486,(R (R Z1393 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z3951⟩,⟨Z651,Z1746,(R u125 Z2957 125),Z651⟩,⟨(R u82 Z997 82),(R u7 Z1971 7),Z3465,(R u82 Z997 82)⟩⟩,⟨⟨Z281,Z1251,Z2253,Z3826⟩,⟨(R u15 Z519 15),Z1429,Z2680,Z4048⟩,⟨Z723,(R Z1794 u97 97),Z3071,Z723⟩,⟨(R Z1044 u17 17),Z2044,Z3560,(R Z1044 u17 17)⟩⟩,⟨⟨(R u15 (R u7 Z317 7) 15),(R u18 Z1293 18),(R u125 Z2321 125),Z3874⟩,⟨(R Z560 u79 79),(R u125 Z1482 125),(R u62 (R u53 Z2755 53) 62),Z4120⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u98 Z1839 98),(R Z3123 u128 128),(R (R (R Z828 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1114 82),Z2091,Z3616,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1184 32),(R u98 Z2151 98),Z3719⟩,⟨(R u1 Z423 1),(R (R Z1364 u31 31) u59 59),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3916⟩,⟨Z616,(R u32 Z1620 32),(R (R Z2909 u119 119) u128 128),Z616⟩,⟨Z962,(R u98 Z1932 98),Z3333,Z962⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1224,Z2205,Z3786⟩,⟨Z492,(R u32 Z1400 32),Z2652,Z3958⟩,⟨Z663,Z1764,(R u62 Z2966 62),Z663⟩,⟨(R u82 Z1007 82),(R (R Z2006 u71 71) u111 111),Z3495,(R u82 Z1007 82)⟩⟩,⟨⟨Z288,Z1262,Z2265,Z3833⟩,⟨(R u15 Z530 15),(R Z1441 u96 96),Z2691,Z4059⟩,⟨(R u15 (R u7 Z735 7) 15),(R u34 Z1801 34),(R (R Z3092 u59 59) u64 64),(R u15 (R u7 Z735 7) 15)⟩,⟨Z1063,(R Z2059 u112 112),Z3577,Z1063⟩⟩,⟨⟨Z353,(R u18 Z1305 18),(R u62 Z2335 62),Z3880⟩,⟨Z565,(R Z1494 u95 95),(R u62 Z2767 62),Z4129⟩,⟨(R u82 Z910 82),Z1854,(R (R u125 (R Z3175 u117 117) 125) u126 126),(R u82 Z910 82)⟩,⟨(R u82 Z1121 82),Z2100,Z3632,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u32 Z1191 32),(R u98 Z2158 98),Z3733⟩,⟨(R u65 Z440 65),Z1370,Z2594,Z3930⟩,⟨(R u15 Z622 15),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2933 u59 59) u61 61),(R u15 Z622 15)⟩,⟨(R Z967 u81 81),(R u98 Z1942 98),Z3341,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1233 u96 96),(R (R Z2221 u111 111) u123 123),Z3793⟩,⟨Z504,(R u32 Z1407 32),Z2656,Z4030⟩,⟨(R Z670 u79 79),Z1778,(R u62 Z2978 62),(R Z670 u79 79)⟩,⟨(R u82 Z1011 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3505,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1271,Z2276,Z3849⟩,⟨Z541,Z1453,(R Z2697 u114 114),Z4104⟩,⟨(R u15 Z779 15),(R u34 Z1813 34),Z3112,(R u15 Z779 15)⟩,⟨(R u18 Z1077 18),Z2067,Z3589,(R u18 Z1077 18)⟩⟩,⟨⟨Z398,(R u82 Z1323 82),Z2362,Z3884⟩,⟨Z594,(R u32 Z1503 32),(R (R (R Z2801 u114 114) u117 117) u126 126),(R (R Z4137 u48 48) u112 112)⟩,⟨Z934,(R Z1874 u33 33),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z934⟩,⟨(R u7 Z1132 7),Z2109,Z3641,(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1176 u71 71) u95 95),(R Z2116 u97 97),Z3682⟩,⟨(R Z403 u71 71),(R u82 Z1332 82),(R u63 Z2394 63),Z3901⟩,⟨Z605,(R u62 (R u32 Z1513 32) 62),(R (R Z2883 u55 55) u64 64),Z4162⟩,⟨Z948,(R (R Z1901 u97 97) u117 117),Z3318,Z948⟩⟩,⟨⟨Z175,(R u32 Z1202 32),Z2170,Z3747⟩,⟨(R u65 Z450 65),(R (R Z1390 u95 95) u123 123),Z2624,Z3944⟩,⟨(R u15 Z634 15),(R u98 Z1736 98),Z2948,(R u15 Z634 15)⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),Z3460,(R u18 Z981 18)⟩⟩,⟨⟨(R Z244 u71 71),Z1242,Z2233,Z3803⟩,⟨Z516,Z1423,(R Z2673 u50 50),(R (R Z4041 u48 48) u112 112)⟩,⟨Z720,Z1790,(R (R Z3012 u114 114) u126 126),Z720⟩,⟨(R u53 Z1032 53),Z2040,Z3546,(R u53 Z1032 53)⟩⟩,⟨⟨(R u15 (R u7 Z309 7) 15),(R Z1286 u81 81),(R Z2302 u61 61),Z3866⟩,⟨Z554,(R (R Z1471 u31 31) u61 61),(R (R (R u53 Z2724 53) u55 55) u61 61),Z4112⟩,⟨Z814,(R u98 Z1836 98),(R (R Z3120 u123 123) u128 128),Z814⟩,⟨(R u82 Z1107 82),Z2083,Z3613,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1180 u71 71) u95 95) u119 119),(R u34 Z2134 34),Z3704⟩,⟨(R u1 Z411 1),Z1343,(R u63 (R u15 Z2402 15) 63),(R (R Z3909 u48 48) u112 112)⟩,⟨Z613,Z1534,Z2904,Z613⟩,⟨Z953,(R u34 Z1910 34),Z3325,Z953⟩⟩,⟨⟨(R Z190 u66 66),Z1214,(R Z2196 u59 59),Z3773⟩,⟨Z488,Z1394,(R (R Z2645 u119 119) u123 123),(R (R Z3952 u48 48) u112 112)⟩,⟨Z652,Z1751,Z2958,Z652⟩,⟨(R u82 Z998 82),(R Z1979 u55 55),Z3467,(R u82 Z998 82)⟩⟩,⟨⟨Z282,(R Z1256 u17 17),Z2257,Z3829⟩,⟨(R u15 Z524 15),Z1430,Z2681,Z4053⟩,⟨(R u15 Z725 15),(R Z1795 u97 97),Z3086,(R u15 Z725 15)⟩,⟨Z1051,Z2047,Z3572,Z1051⟩⟩,⟨⟨(R u15 (R u7 Z318 7) 15),(R u18 Z1297 18),(R u125 Z2322 125),Z3875⟩,⟨(R Z561 u79 79),(R u125 Z1491 125),(R u53 Z2756 53),Z4122⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1841 98),(R u127 (R u125 Z3162 125) 127),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1115 82),Z2093,Z3617,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1187 32),(R u98 Z2152 98),Z3722⟩,⟨(R u1 Z424 1),(R (R Z1366 u31 31) u59 59),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3918⟩,⟨Z617,(R u32 Z1623 32),(R (R Z2910 u119 119) u128 128),Z617⟩,⟨Z963,(R u98 Z1936 98),Z3335,Z963⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1227,Z2211,Z3787⟩,⟨Z497,(R u32 Z1401 32),Z2653,Z3959⟩,⟨Z664,(R Z1768 u33 33),(R u62 Z2971 62),Z664⟩,⟨(R u82 Z1008 82),(R (R Z2007 u71 71) u119 119),Z3496,(R u82 Z1008 82)⟩⟩,⟨⟨Z289,Z1264,Z2269,Z3835⟩,⟨(R u15 Z531 15),(R Z1446 u96 96),Z2692,Z4061⟩,⟨(R (R u15 Z747 15) u31 31),(R u34 Z1802 34),(R (R Z3093 u59 59) u64 64),(R (R u15 Z747 15) u31 31)⟩,⟨(R (R Z1071 u81 81) u117 117),(R Z2063 u112 112),Z3578,(R (R Z1071 u81 81) u117 117)⟩⟩,⟨⟨Z391,(R u82 Z1316 82),(R u62 Z2337 62),Z3881⟩,⟨Z588,Z1500,(R u62 Z2768 62),Z4130⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u53 Z1866 53),(R u62 Z3194 62),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1126,Z2102,Z3635,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u32 Z1196 32),(R u98 Z2160 98),Z3735⟩,⟨(R u65 Z443 65),Z1375,(R (R Z2615 u55 55) u59 59),(R (R Z3931 u48 48) u112 112)⟩,⟨(R u15 Z630 15),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2934 u59 59) u61 61),(R u15 Z630 15)⟩,⟨(R Z969 u81 81),(R u98 Z1943 98),Z3385,(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1234 u96 96),(R (R Z2222 u111 111) u123 123),Z3794⟩,⟨(R Z506 u66 66),(R u32 Z1411 32),Z2664,Z4034⟩,⟨Z707,Z1779,(R Z2989 u50 50),Z707⟩,⟨(R u82 Z1012 82),Z2011,Z3517,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z299 u66 66),Z1273,Z2281,Z3854⟩,⟨Z542,Z1464,(R Z2699 u114 114),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u32 (R u15 Z780 15) 32),(R u98 Z1826 98),Z3113,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u18 Z1081 18),Z2070,Z3591,(R u18 Z1081 18)⟩⟩,⟨⟨Z399,(R u82 Z1325 82),Z2364,Z3885⟩,⟨Z595,(R u62 (R u32 Z1504 32) 62),(R (R (R Z2804 u114 114) u117 117) u126 126),(R (R Z4138 u48 48) u112 112)⟩,⟨Z935,Z1880,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z935⟩,⟨(R u7 Z1135 7),(R Z2111 u97 97),Z3642,(R u7 Z1135 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
