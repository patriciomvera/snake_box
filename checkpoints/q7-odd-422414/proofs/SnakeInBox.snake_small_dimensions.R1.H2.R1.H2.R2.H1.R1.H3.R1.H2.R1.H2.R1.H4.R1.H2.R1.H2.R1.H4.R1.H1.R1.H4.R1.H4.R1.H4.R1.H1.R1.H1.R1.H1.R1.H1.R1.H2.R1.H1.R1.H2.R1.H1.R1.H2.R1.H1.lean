import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2076481 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 16644874360) (lf 548871) (lf 548871)) (lf 32438747504683) (lf 15705145547) (lf 9298262528114529304756)) (node (lf 95118293049483) (lf 97318524526737) (lf 14564368533) (lf 3162411)) (node (lf 47832446984199) (lf 100617327796375) (lf 53332555800609) (lf 100065759117336)) (node (lf 10625756950164750401552) (lf 1135011022429913260) (lf 68726792478797) (lf 136351119769646))) (node (node (lf 2617434119) (lf 129205167055019) (lf 15906513101) (lf 136905574121656)) (node (lf 96216999387271) (lf 92484965266054652776169490) (lf 53332287348809) (lf 3162443)) (node (lf 48932092846089) (lf 8120639513) (lf 1876069) (lf 100066027552796)) (node (lf 1482925) (lf 598083) (lf 15906709713) (lf 12482986042))) (node (node (lf 84122371432583) (lf 12684992683) (lf 6510223377) (lf 139104597409980)) (node (lf 936845489248256136) (lf 8929061900174174208146) (lf 119311240331416) (lf 3342697)) (node (lf 10537361555) (lf 32439015923739) (lf 127558852821190) (lf 12215148598)) (node (lf 96218610196615) (lf 6912794631) (lf 63779392602162) (lf 16643981379))) (node (node (lf 5033517067) (lf 26391433527310) (lf 16242082003) (lf 3162391)) (node (lf 14161436819) (lf 16443187381) (lf 53332555816989) (lf 102264245534736)) (node (lf 990895282651873428) (lf 8389107771) (lf 16712016041) (lf 16241680498)) (node (lf 7046766631) (lf 13490512009) (lf 68727597867061) (lf 16241279066)))) (node (node (node (node (lf 1204359) (lf 133056342933606) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 6241755211) (lf 66528306077753)) (node (lf 112711552868493) (lf 11879702673) (lf 9003002018649834406036) (lf 3309875)) (node (lf 100615582834835) (lf 100617260679318) (lf 53332488683552) (lf 10201284632)) (node (lf 811043) (lf 4094107697) (lf 13429788191944442740780) (lf 12214517814))) (node (node (lf 9597689991) (lf 8633859947400709554314) (lf 15906480269) (lf 2072701)) (node (lf 783705509597364358) (lf 100617462112403) (lf 48934106505241) (lf 3178841)) (node (lf 119307280507017) (lf 101717107875993) (lf 958565) (lf 10469720092)) (node (lf 1368103) (lf 1745097) (lf 15839592656) (lf 126456320278586))) (node (node (lf 92919001391241) (lf 11879686285) (lf 14027399313) (lf 3162371)) (node (lf 3422740499) (lf 4094074931) (lf 51133398278171) (lf 3285391)) (node (lf 102814874558603) (lf 32438948806682) (lf 127008761233574) (lf 704547)) (node (lf 127004935774343) (lf 13423403142) (lf 134706483585203) (lf 827478))) (node (node (lf 13624254603) (lf 97318524510351) (lf 7852433491) (lf 3326231)) (node (lf 117108525703317) (lf 9002857885867424759956) (lf 53332555767837) (lf 9664462864)) (node (lf 1269903) (lf 8389107765) (lf 1925227) (lf 16912769148)) (node (lf 11879653543) (lf 15638143177) (lf 139104933028083) (lf 1876064)))) (node (node (node (node (lf 1335443) (lf 136355146301546) (lf 1335443) (lf 1335443)) (lf 90068884478223274941366282) (lf 5436448781) (lf 66528238960696)) (node (lf 1140973575) (lf 1466419) (lf 48384350765126) (lf 3350935)) (node (lf 12282159251) (lf 3825655833) (lf 63229100089443) (lf 126454038577176)) (node (lf 1859747) (lf 4026990640) (lf 139104127639757) (lf 15369420854))) (node (node (lf 11208351879) (lf 4094009387) (lf 5033746447) (lf 68727262249020)) (node (lf 2951695242168969052168) (lf 133602810945683) (lf 66526963769417) (lf 3318163)) (node (lf 972878684850667656) (lf 136901614182553) (lf 2007269) (lf 126454307012636)) (node (lf 30239724199943) (lf 1876181) (lf 129757943038128) (lf 138550948364346))) (node (node (lf 900812294115631238) (lf 15906218125) (lf 63227757764691) (lf 3260675)) (node (lf 10134659219) (lf 7852204085) (lf 414381199000682522) (lf 3252619)) (node (lf 1286173) (lf 103366643826858) (lf 13282128667113555558440) (lf 786467)) (node (lf 127005875298439) (lf 7047028807) (lf 133605831098546) (lf 16241279062))) (node (node (lf 11476885643) (lf 96768768688270) (lf 7852499029) (lf 3178789)) (node (lf 954862087519248530) (lf 31339772698647) (lf 105181121517887267174711324) (lf 128652524994576)) (node (lf 53328528777241) (lf 103916399665309) (lf 59380809154602) (lf 11677646894)) (node (lf 12416589993) (lf 1663051) (lf 139104664576181) (lf 16643981408)))) (node (node (node (node (lf 4764803079) (lf 138555109113976) (lf 4764803079) (lf 4764803079)) (lf 102815948431499) (lf 14832738507) (lf 136905641238713)) (node (lf 9961448974183116652550) (lf 32439284424723) (lf 1777753) (lf 3260741)) (node (lf 31338296188951) (lf 3825639449) (lf 133606435250403) (lf 138548666662936)) (node (lf 1482915) (lf 581699) (lf 16980484269) (lf 136351656640566))) (node (node (lf 13356032135) (lf 3288702989) (lf 4966629390) (lf 139104664527037)) (node (lf 114910844559501) (lf 133603213598867) (lf 103972048137830297449857048) (lf 3309923)) (node (lf 50031738724379) (lf 1531963) (lf 57181517660198) (lf 138548935098396)) (node (lf 88858040197222780681601030) (lf 6912811079) (lf 64329148424243) (lf 827459))) (node (node (lf 2885804043) (lf 26941189349391) (lf 102157552558725185994768402) (lf 3293449)) (node (lf 12013723795) (lf 12148170901) (lf 1810525) (lf 85771570872336)) (node (lf 121506572230805) (lf 1548349) (lf 15638257833) (lf 15436374118)) (node (lf 8486322021408760414342) (lf 5973286921) (lf 66528306159669) (lf 827482))) (node (node (lf 9887652997286160605194) (lf 3288719405) (lf 16443416787) (lf 3309861)) (node (lf 30238247673863) (lf 30790016876566) (lf 121510263619740) (lf 85772107743256)) (node (lf 2214797329) (lf 139100906021021) (lf 129758144512170) (lf 15369355310)) (node (lf 15637881001) (lf 6107521035) (lf 136905641074869) (lf 15705350250))))) (node (node (node (node (node (lf 548875) (lf 16912449637) (lf 548875) (lf 548875)) (lf 58827026571307) (lf 13691871370) (lf 9298276040562678857908)) (node (lf 112710479093899) (lf 11879702701) (lf 16443482325) (lf 3309867)) (node (lf 10256632912558071889926) (lf 101167352135846) (lf 53332555735073) (lf 102264782405656)) (node (lf 319523) (lf 1135011022429913244) (lf 68726792478765) (lf 138550143057966))) (node (node (lf 4764917767) (lf 129204361715851) (lf 14027432077) (lf 136905573990584)) (node (lf 11745239183) (lf 92487031301390908245950482) (lf 66526963769431) (lf 3244369)) (node (lf 84122774184073) (lf 94300641405253634983526424) (lf 827491) (lf 102265050841116)) (node (lf 1876141) (lf 630851) (lf 15906709681) (lf 12483035194))) (node (node (lf 92918464454791) (lf 11611234445) (lf 53331750363153) (lf 139104597278908)) (node (lf 936845489248239752) (lf 8929061901273685835922) (lf 136354006204568) (lf 3244397)) (node (lf 10537361547) (lf 32989308665898) (lf 127558852821158) (lf 12482723875)) (node (lf 127005338443943) (lf 98531217821732469624815622) (lf 63228495937586) (lf 16912449603))) (node (node (lf 9597722763) (lf 26391433494542) (lf 14228807826) (lf 3211543)) (node (lf 7748434236364146507923) (lf 12685058197) (lf 68725718605901) (lf 9664225296)) (node (lf 990895282651873420) (lf 68723570860085) (lf 15638012073) (lf 16643981347)) (node (lf 3825606697) (lf 14564335817) (lf 112434528969722038816768052) (lf 16643981402)))) (node (node (node (node (lf 1335431) (lf 136354877866086) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 7315497035) (lf 66528305946681)) (node (lf 918828891648401546) (lf 11879686289) (lf 48934106587207) (lf 3309881)) (node (lf 10268893319) (lf 1515577) (lf 53332488618016) (lf 10201333784)) (node (lf 1368227) (lf 4094107681) (lf 16980484331) (lf 12214550582))) (node (node (lf 11208302727) (lf 8633913990596238000266) (lf 5436432455) (lf 68727329366109)) (node (lf 44532435656719) (lf 133602945179827) (lf 66526426882073) (lf 3293529)) (node (lf 828746454143238280) (lf 136901614297257) (lf 1876195) (lf 10469769244)) (node (lf 30239724216359) (lf 1876169) (lf 15839592624) (lf 128655343566906))) (node (node (lf 110511187435657) (lf 15906250925) (lf 114912656949392) (lf 3187075)) (node (lf 5570224147) (lf 7852171315) (lf 51133398212635) (lf 3277173)) (node (lf 12550627475) (lf 103916399648939) (lf 1908841) (lf 1335382)) (node (lf 100617059360903) (lf 1646665) (lf 134156727894226) (lf 1876054))) (node (node (lf 10403045515) (lf 97318524477583) (lf 6241853525) (lf 3244315)) (node (lf 117110136316053) (lf 1499191) (lf 68725987057741) (lf 9664503824)) (node (lf 1237135) (lf 8389107757) (lf 59930565173291) (lf 100067235512366)) (node (lf 12416524455) (lf 14564270217) (lf 136905641320661) (lf 15435874400)))) (node (node (node (node (lf 89070240874630) (lf 138554169589866) (lf 89070240874630) (lf 89070240874630)) (lf 102816082665643) (lf 7315628109) (lf 66528238829624)) (node (lf 3154255887) (lf 32439284441139) (lf 48384350765078) (lf 3178821)) (node (lf 12282159239) (lf 8120639543) (lf 106993846205060452603936802) (lf 128653061865496)) (node (lf 10773348927599370633250) (lf 4026990624) (lf 139104127639725) (lf 126456051843126))) (node (node (lf 13355835527) (lf 3020251149) (lf 5369315398) (lf 68727262117948)) (node (lf 114908697059465) (lf 102816619585683) (lf 53332287234073) (lf 3162467)) (node (lf 972878684850651272) (lf 833265998702641304) (lf 1892455) (lf 128653330300956)) (node (lf 56628540203047) (lf 125358554317000) (lf 1990771) (lf 704579))) (node (node (lf 900812294652502150) (lf 8707709976289488486540) (lf 63228026200147) (lf 3293443)) (node (lf 10403094675) (lf 7852236853) (lf 50583642456090) (lf 3187075)) (node (lf 3394471143134332141588) (lf 103366643826842) (lf 13282196222757233557544) (lf 1335392)) (node (lf 6715398561535624495238) (lf 5973352521) (lf 2007157) (lf 16643981398))) (node (node (lf 13624369291) (lf 96768768655502) (lf 7852433429) (lf 3195173)) (node (lf 1237015) (lf 30239992635415) (lf 139103053717661) (lf 133050571571216)) (node (lf 2214830097) (lf 139100906021045) (lf 58830449360938) (lf 11677679662)) (node (lf 11879653513) (lf 6107537483) (lf 134706483601589) (lf 16912449632)))) (node (node (node (lf 1543626759) (lf 129205167038635) (lf 15906480331) (lf 136905641107641)) (node (lf 9731956875) (lf 63225878470707) (lf 53332287348821) (lf 3293509)) (node (lf 48930482233367) (lf 8120639541) (lf 1053968771944571042) (lf 10469269532)) (node (lf 1417385) (lf 614467) (lf 15906480301) (lf 138550679928886))) (node (node (lf 7305658333200028598407) (lf 7315267629) (lf 1712209) (lf 139104664395965)) (node (lf 792713258540826760) (lf 6863008549520194945170) (lf 136903762026649) (lf 3342691)) (node (lf 50031738707987) (lf 33539064487979) (lf 57181517430822) (lf 11677319203)) (node (lf 88859811084653856798556166) (lf 56630687899719) (lf 63228563054643) (lf 15435874371))) (node (node (lf 5033287691) (lf 26941189316623) (lf 102158438002440724053245970) (lf 3326217)) (node (lf 14161207443) (lf 16443154611) (lf 53332555817045) (lf 10939924496)) (node (lf 121506572230797) (lf 4094124085) (lf 136904835915977) (lf 15704342563)) (node (lf 1384489) (lf 14027399367) (lf 68727329415253) (lf 1876058))) (node (node (lf 86321394720907) (lf 3288719401) (lf 14295916693) (lf 3326245)) (node (lf 47830433718279) (lf 30239925518358) (lf 138553297895580) (lf 10200834072)) (node (lf 53328528744465) (lf 139100905971869) (lf 129758144315562) (lf 126455514972206)) (node (lf 15637749897) (lf 7181262859) (lf 139104664330421) (lf 16241279077))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16913309820) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831877675) (lf 1679437) (lf 2039929)) (node (lf 95118293082253) (lf 97318524493969) (lf 14832803989) (lf 3162419)) (node (lf 10256777027746147745798) (lf 101167352135830) (lf 53332287299617) (lf 10201096216)) (node (lf 352291) (lf 1135011022429847708) (lf 13429788191944845590572) (lf 102266795671606))) (node (node (lf 4765048839) (lf 129205167022219) (lf 15906611405) (lf 136904768684216)) (node (lf 11745222795) (lf 92487031319405306755432466) (lf 53332287348761) (lf 3162451)) (node (lf 119307280507029) (lf 101717107974297) (lf 860261) (lf 10469531676)) (node (lf 1876149) (lf 11953940565911115726914) (lf 15906513073) (lf 12483076154))) (node (node (lf 92919001325703) (lf 15906218155) (lf 12396644407632368042000) (lf 139104060407996)) (node (lf 1204243) (lf 1482805) (lf 136354006106264) (lf 3309933)) (node (lf 12550643867) (lf 32989308665882) (lf 1044962122311188646) (lf 12483584058)) (node (lf 100616656707719) (lf 127007083520135) (lf 134706483716307) (lf 737366))) (node (node (lf 10403029131) (lf 25841342136334) (lf 16242073746) (lf 3277079)) (node (lf 86321931657363) (lf 16443220149) (lf 68725718605853) (lf 9664380944)) (node (lf 990895282651824268) (lf 68723570860061) (lf 136904835670185) (lf 16644333688)) (node (lf 7046832169) (lf 15638077641) (lf 112434676543674628493180980) (lf 16912449626)))) (node (node (node (node (lf 1204363) (lf 138553901154406) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 6241787981) (lf 66527500640313)) (node (lf 918828892453707914) (lf 11879653521) (lf 48934106587159) (lf 3277117)) (node (lf 12282175639) (lf 3825655861) (lf 53332220182560) (lf 10201374744)) (node (lf 1400995) (lf 4094042145) (lf 15906726093) (lf 12214599734))) (node (node (lf 13355786375) (lf 1417261) (lf 5436432399) (lf 68727329366077)) (node (lf 44533509398543) (lf 102816485367955) (lf 66526963769429) (lf 3244381)) (node (lf 972861642219094152) (lf 136901614297241) (lf 1908965) (lf 10469810204)) (node (lf 56628003282983) (lf 1745101) (lf 15839396016) (lf 133053390143546))) (node (node (lf 110512261243017) (lf 12684992653) (lf 1728595) (lf 3195139)) (node (lf 3422773267) (lf 4094107701) (lf 50033349713947) (lf 3309941)) (node (lf 12550627467) (lf 103916399648923) (lf 66527500755017) (lf 737315)) (node (lf 127005875364007) (lf 5436416071) (lf 134156727894194) (lf 15435874390))) (node (node (lf 11476787339) (lf 96218744414351) (lf 7852466261) (lf 3326235)) (node (lf 810733705035423890) (lf 31339772796967) (lf 53332555702301) (lf 15369109520)) (node (lf 10335993998) (lf 8389107741) (lf 59380809351242) (lf 102266258800686)) (node (lf 11342766217) (lf 15638012041) (lf 136905641320629) (lf 15704342624)))) (node (node (node (node (lf 1105927) (lf 136355683172466) (lf 1105927) (lf 1105927)) (lf 96218878664843) (lf 3984911095072614334476) (lf 66527433523256)) (node (lf 3154239499) (lf 63225610018867) (lf 48384350666774) (lf 3195205)) (node (lf 819738705199775878) (lf 66524279136297) (lf 106994141352965631956762658) (lf 133051108442136)) (node (lf 1384611) (lf 4026925088) (lf 130307900154029) (lf 128655075131446))) (node (node (lf 11208417415) (lf 7315234859) (lf 5369315342) (lf 68726725247036)) (node (lf 97316510998665) (lf 133603213631667) (lf 66526963769369) (lf 3228003)) (node (lf 1269787) (lf 1116994424628740264) (lf 57731273482279) (lf 133051376877596)) (node (lf 56628003266567) (lf 1630279) (lf 64329148555347) (lf 737347))) (node (node (lf 1812045835) (lf 1433647) (lf 63228026216531) (lf 3326211)) (node (lf 12013707411) (lf 12416622771) (lf 50583642390554) (lf 3219847)) (node (lf 3394471143134332141580) (lf 103366643761306) (lf 16712016103) (lf 1876131)) (node (lf 8486322024707362447522) (lf 7047094345) (lf 68727597867123) (lf 16912449622))) (node (node (lf 13624500363) (lf 96218677297294) (lf 14564368595) (lf 3227941)) (node (lf 30238247673875) (lf 30790016974886) (lf 139103053652125) (lf 136349106503696)) (node (lf 53328528777233) (lf 103916399599773) (lf 130307900334251) (lf 11677728814)) (node (lf 15637815465) (lf 7181279307) (lf 139104933028053) (lf 15435874405)))) (node (node (node (lf 2617368583) (lf 129204227498123) (lf 13758980237) (lf 136904835801273)) (node (lf 96216999387275) (lf 63225610002451) (lf 66526426882133) (lf 3342661)) (node (lf 48932092846103) (lf 3825541145) (lf 1089997568963535010) (lf 10940022812)) (node (lf 1482921) (lf 680003) (lf 139104127393965) (lf 12482797626))) (node (node (lf 1122313) (lf 7315365933) (lf 6510223437) (lf 139104127525053)) (node (lf 936828446616682632) (lf 8929061901273753084066) (lf 136903761928345) (lf 3211625)) (node (lf 50031738707979) (lf 33539064487963) (lf 56631426072614) (lf 11678277678)) (node (lf 88859811120682653817520134) (lf 6912925767) (lf 63779392733266) (lf 15704342595))) (node (node (lf 2885902347) (lf 25841409253391) (lf 102158438020455122562727954) (lf 3244301)) (node (lf 12013756563) (lf 12685090997) (lf 53332555817037) (lf 95667175669776)) (node (lf 846763051944411276) (lf 4094124077) (lf 136904835915945) (lf 15704809578)) (node (lf 3288670247) (lf 14564270279) (lf 68727329415221) (lf 15435874394))) (node (node (lf 95117487743115) (lf 3288719377) (lf 14832836821) (lf 3162407)) (node (lf 47832447000599) (lf 101717107957927) (lf 138553297830044) (lf 10939990040)) (node (lf 6509830169) (lf 139100905906333) (lf 129207784521898) (lf 128654538260526)) (node (lf 8560118009301034123400) (lf 99740291233316286277107722) (lf 9298276040563618513076) (lf 16242221170))))) (node (node (node (node (node (lf 1138823) (lf 128658296356966) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 5436448843) (lf 66528306077785)) (node (lf 112710479126669) (lf 11879702697) (lf 16443416725) (lf 3277107)) (node (lf 10268893331) (lf 101167352037526) (lf 53332488683600) (lf 10201251864)) (node (lf 417827) (lf 1135011022027194524) (lf 13429720636300764741676) (lf 12214362166))) (node (node (lf 2582715319200744800263) (lf 6862972516324592599178) (lf 14832738445) (lf 1121530463204868280)) (node (lf 11745222791) (lf 102816619602099) (lf 66526426882121) (lf 3293523)) (node (lf 101715094462601) (lf 136901614297269) (lf 893029) (lf 10469687324)) (node (lf 1026919682631073954) (lf 1679561) (lf 15638077617) (lf 15369453626))) (node (node (lf 110511187370119) (lf 12685025453) (lf 14027432081) (lf 1139544861982818492)) (node (lf 1812127763) (lf 3825639475) (lf 51133398278219) (lf 3342701)) (node (lf 102814874558611) (lf 32989308600346) (lf 127558852591782) (lf 548899)) (node (lf 127005875314855) (lf 15436677319) (lf 134706483716275) (lf 786518))) (node (node (lf 11476770955) (lf 97318524510375) (lf 1744981) (lf 3293463)) (node (lf 99516339658901) (lf 16443154581) (lf 68725987057749) (lf 9664413712)) (node (lf 1269911) (lf 4094074909) (lf 9150634525732254580904) (lf 16912449571)) (node (lf 7046897705) (lf 14027399305) (lf 112434676557187076642734132) (lf 827488)))) (node (node (node (node (lf 1335435) (lf 133056611369066) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 7315529805) (lf 66528238960728)) (node (lf 1171471) (lf 797232803100295312) (lf 48934106488855) (lf 3326269)) (node (lf 100615582834823) (lf 3825655849) (lf 1859683) (lf 15369175064)) (node (lf 1466531) (lf 3825606689) (lf 15906726061) (lf 12214640694))) (node (node (lf 10134610055) (lf 3288703019) (lf 5436399631) (lf 68727262249052)) (node (lf 2951695242168969052172) (lf 133603213615283) (lf 53332287332377) (lf 3293533)) (node (lf 972878684850667668) (lf 136901614280857) (lf 1941733) (lf 15369207836)) (node (lf 56628540153895) (lf 1876173) (lf 15570960560) (lf 136351925076026))) (node (node (lf 900803498022609030) (lf 15906349229) (lf 50033618231379) (lf 3227907)) (node (lf 5570256915) (lf 3825639445) (lf 50583642456138) (lf 3342709)) (node (lf 837755303000948874) (lf 102816351084699) (lf 66527500754985) (lf 1335386)) (node (lf 127005338427527) (lf 5973286983) (lf 134156727763122) (lf 15704342614))) (node (node (lf 13624270987) (lf 96768768688294) (lf 5973385237) (lf 3293473)) (node (lf 954862087250813074) (lf 31339772796951) (lf 68725987057693) (lf 126453501706256)) (node (lf 2214830105) (lf 95509714816837451367415836) (lf 59380809351210) (lf 11677491246)) (node (lf 15637749927) (lf 8560262142083443769480) (lf 139104664576213) (lf 16241279072)))) (node (node (node (node (lf 2617319431) (lf 138554706460786) (lf 2617319431) (lf 2617319431)) (lf 129204361732267) (lf 14027432139) (lf 136905641238745)) (node (lf 3154239495) (lf 63225878454323) (lf 47834259308566) (lf 3227973)) (node (lf 1253401) (lf 66524279136281) (lf 106994141370980030466244642) (lf 136349643374616)) (node (lf 1417379) (lf 3758489632) (lf 16980484301) (lf 133053121708086))) (node (node (lf 13355901063) (lf 4094042157) (lf 5369282574) (lf 139104664527069)) (node (lf 114908697043081) (lf 133602945163411) (lf 103972048106303450790821912) (lf 3260771)) (node (lf 32437539397651) (lf 1116994424494424216) (lf 57181517660230) (lf 136349911810076)) (node (lf 56628540137479) (lf 5839069255) (lf 64329148555315) (lf 786499))) (node (node (lf 1812062219) (lf 26941189349415) (lf 50033618214931) (lf 3350935)) (node (lf 10403111059) (lf 12685058227) (lf 50033282596890) (lf 83572547584016)) (node (lf 103914386186389) (lf 102816283967642) (lf 15638257865) (lf 15435874339)) (node (lf 8486285992611741450374) (lf 7047159881) (lf 66528306159701) (lf 786522))) (node (node (lf 7453250302387237781643) (lf 1450033) (lf 14832804051) (lf 3260709)) (node (lf 47830433718291) (lf 30790016974870) (lf 138553297895628) (lf 138548129792016)) (node (lf 6509830173) (lf 139100906021037) (lf 129758144512202) (lf 11677769774)) (node (lf 12416524425) (lf 7181393995) (lf 139104933028021) (lf 15704342629)))) (node (node (node (lf 4764852231) (lf 102816082649227) (lf 14832771277) (lf 136905574121688)) (node (lf 9731956871) (lf 63225878437907) (lf 48934106603545) (lf 3162439)) (node (lf 48932092911641) (lf 8120639529) (lf 1089999767986790562) (lf 95667980976156)) (node (lf 1876137) (lf 811075) (lf 9298226494919463764140) (lf 12482953274))) (node (node (lf 9740205152083657170950) (lf 11879686315) (lf 6510223433) (lf 139104597410012)) (node (lf 936845489248256140) (lf 8929043885775664726162) (lf 136354006204616) (lf 3309929)) (node (lf 10404224881745549475850) (lf 33539064422427) (lf 128108608643239) (lf 12214255651)) (node (lf 100617059377319) (lf 5839052807) (lf 63779392733234) (lf 16241279043))) (node (node (lf 5033385995) (lf 26391433527334) (lf 133604958691475) (lf 3162383)) (node (lf 14161240211) (lf 12416622741) (lf 68725987057755) (lf 100065222246416)) (node (lf 990878240020267148) (lf 4094124061) (lf 16712016073) (lf 16241279011)) (node (lf 3825541159) (lf 15638012103) (lf 68727597867093) (lf 15704342618))) (node (node (lf 112709673787531) (lf 3288670225) (lf 16443449557) (lf 3326247)) (node (lf 47832446984211) (lf 101717107957911) (lf 53332555800657) (lf 95667712540696)) (node (lf 6509830161) (lf 851282596235411612) (lf 1941613) (lf 133052584837166)) (node (lf 1400875) (lf 129206375243915) (lf 9150688575524852891828) (lf 16643981413))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150240dc3e30765 0x7ac182481d8a32 0x105c40d481f8612 0x208e11082749043) (w 0xd52412c1b304bd 0x72c183482783fe 0x3cc1824829821e 0x14f40d483089057)) (q (w 0x20be1048260905b 0x20c60c782b90025 0x19c4342c6d30d09 0xbd2151c1930546) (w 0xd841c848338626 0x20de1708602906b 0x16aa41cc02b00a5 0x15ea41dc57f0506))) (q (q (w 0x20fe138883d80de 0x1902420c2d50575 0x16a2421c241048a 0x17a42e748458b16) (w 0x21263a58012908f 0x4a3a7c74f0025 0x1d4c009484b8ed2 0x1d163a280128ea7)) (q (w 0x19ec1d286570d39 0x213e0e6826e909b 0xecc3aac7550025 0x14bc298863e90a3) (w 0x1d063a0801290a7 0x21563c483130fa5 0x1e6242bc1cd0611 0x21663c687890946)))) (q (q (q (w 0x1fc242dc1ef034d 0x69a42ec78d0626 0xe923a5c7cb0e96 0x14c4320485f8d26) (w 0x1da40d348618a5e 0x195c33d4769900a 0xb3c34e86578326 0x17a431142cf874a)) (q (w 0x14c42f6885a8cf7 0x216e0c586230c4a 0x14ac431c5310b99 0xd4c038835090cb) (w 0x149430887fe90cf 0x1dd410f875290d3 0x5340a5874e90d7 0x21be110826e90db))) (q (q (w 0x15e2438c5e90b99 0x155440648738a32 0x21de22a84d290eb 0x1f3243cc5e90c3d) (w 0x165c2d6487b8aaa 0x70c2ac854690fb 0x22060e6854690ff 0x1f72441c1cd04e9)) (q (w 0x221e404888588aa 0x22261b0835f0e71 0x1eb2445c36d0729 0x4a446c73506be) (w 0x564078488f8e7a 0x1fb2448c0d3090a 0xb6407848938a22 0x225e10f8270912b))))) (q (q (q (q (w 0x16ba0ebc18b03ad 0xf942b3489983de 0x188244dc5ad0b56 0xc1244ec52d0a62) (w 0x2286084889f8566 0x228e1f183e90b5d 0x22963b884a30f01 0x1cac3f984e50fad)) (q (w 0x904127857a914f 0xd9410483469153 0x22b613e83969157 0x22be033806d0175) (w 0x16aa458c1f91135 0x68419a48b38afe 0x7c414748b58336 0x1e2c0d987dc916f))) (q (q (w 0x7fc14883509173 0x167e297859e9177 0x22f616a82dd06a5 0x19c445fc6d30c91) (w 0x82c460c193000a 0x152c30842038406 0x23162eb86129187 0x14f2463c4b50c25)) (q (w 0x120407848c98352 0x23361f580509197 0x192632586490009 0x1702325c5d30c61) (w 0x8fc11548cf8baa 0xc44189871691a3 0x7560c581d491a7 0x23563d782090f01)))) (q (q (q (w 0x231a46bc3130ed5 0x6cc29e48c7862e 0x644295851c91b3 0x1c4039857c8a3b) (w 0x16b41f2844a91b7 0x1bc2be48dd8b56 0xc4c1cb48df80da 0x238e2c5857891c3)) (q (w 0x190a472c5d30b7d 0x18fa473c5d306b2 0x23c13048e98b16 0x23b614d85c291d7) (w 0x190a477c47f0bfd 0x23ce26c88f18ba6 0x23d632282e50c7d 0x23de120824704e1))) (q (q (w 0xd1247cc1e904e1 0x8242b848fb8536 0x23fe2bf864491fb 0x16a2480c5570b51) (w 0x120c32249038afe 0x1a9636986a4920b 0x152c29b49078d26 0x1a8636986a09213)) (q (w 0x16bc485c54b0c29 0x243e0d482f8921b 0x159a488c47d0765 0x244e2d485ad03ea) (w 0x245623f83eb0765 0xc2248bc24706fd 0x66c19b49198522 0x247623b83b29237)))))) (q (q (q (q (q (w 0x187c31282e10c01 0x24862558612923f 0x9d2491c29106ad 0x7ac0eb49258446) (w 0x4a493c309060a 0x22fc34946fd8dfa 0x2302349c3a5000a 0x180a45fc2930532)) (q (w 0x4a31dc63b05ca 0x14c448f4195832a 0x143c2e649298c3e 0x24b615a83089257) (w 0xd5a497c54b0c41 0x21340c94931856a 0x24ce23f863e909b 0x1f3249ac5e90c7d))) (q (q (w 0x4e439349378366 0x14ac28d49398f8a 0x24ee1ee83c88a37 0x13ee27d83ad09f9) (w 0x188a27ec4830b95 0x1e0a49ec61f03f2 0xad42e8493f8c86 0xaa615483049283)) (q (w 0x133a4a1c5d50c25 0xfe4349494589be 0xf6c2a3494787e6 0x14642e5494987ca) (w 0x25361b683929297 0x253e3c584550f11 0x1a4a4a8c5550b5d 0x16ba4a9c457089e)))) (q (q (q (w 0x185413b89558a96 0x15ca4abc321072e 0x8540d3495987ee 0x256e0e781c30026) (w 0x228c2d5859b0765 0xb6c172835092bb 0x258626f84d492bf 0x18d247cc8f904e9)) (q (w 0x7a42d74963871a 0x164c301496583a6 0xbf40d3862512cf 0x174416d8965038e) (w 0xf6c23185430b96 0xf2449d83a907be 0x69a4b2c5190af2 0x25ae2f989698b1e))) (q (q (w 0x25ac2e682ab12d1 0x69a4b6c1ef0766 0x172c2e882db12ce 0x25b41d4855b08c6) (w 0x15042a481ef03a6 0x259428c87790e7a 0x1cf42be857907fe 0x259600685190ef2)) (q (w 0x174411285f30575 0x1cf428c89650b96 0xa4417b4967801a 0x25be04d816c92db) (w 0x1b724b8c0f30929 0x23c0b6497382fe 0x2ec2d280bc92eb 0x11040bf850c8b4b))))) (q (q (q (q (w 0x1dd44b786dd12ef 0x1dd41de88a512e2 0x259c4b8c77b0ee2 0x25ee07e849492f3) (w 0x14da4bec58b0f05 0x25fe35886b90a2e 0x188c49e82d512d1 0x12ec07e86fe9303)) (q (w 0x26161de8983892a 0x173c4c084990ee2 0x1dac3bc873d0bd6 0x25e64b389790ef6) (w 0x14c0fd81f70c41 0x260424c8982930f 0x1de439e85eb0b9e 0x138428449838ed6))) (q (q (w 0x50c3b9871f1313 0x26360bb871e9317 0x50c38f498f8286 0x263c4c5499182e2) (w 0x260c4c5c775114a 0x1dec4bc8771077a 0x894498496792ce 0x260e2ac854292f3)) (q (w 0x17cc0d3898f838e 0x14644b285cb043a 0x143210ec7790e7a 0x137c4be4965887e) (w 0x1ec2d2497d8a12 0x5c436e871f0136 0x261c3b9897d02f6 0x126425d87750dfe)))) (q (q (q (w 0x1cf42f585cf1302 0x259c10e89710ef2 0x26444be877282e3 0x126425d87750dfe) (w 0x1cf42f585cf1302 0x5c60b8898b0ef2 0x3f410ec3bd0929 0x1dec24c89848b4b)) (q (w 0x173c3b885191302 0x1cf43bc85eb0b96 0x10e421f894692cf 0x4040b6808f086e) (w 0x22943b9849501e6 0x119c3bb873b0ede 0x3141de87750ee2 0x1dc43bd873d0026))) (q (q (w 0x261626f862e92e3 0x1dca4c3c4ef0a11 0x17bc3c18775130a 0x3744c5c5cf0ba6) (w 0x5c4009857f12e2 0x89a4b3c9670e7a 0x17442be8831048a 0x1dac15b898a92e3)) (q (w 0x15fc4b8851912ce 0x100c39e81710026 0x1c7a0b8c171075a 0x137c270878306f2) (w 0x24fe26f893f12cf 0x5f43b9897d0ee9 0x126425d86ff0eea 0x1cf42f585cf1302))))))) (q (q (q (q (q (q (w 0x3cc09749718ef2 0xca418349818dfe 0x137c28441c5838a 0x24fe26c893e9317) (w 0x174c2f789850f05 0x1a7634e83a4930b 0x10cc3488991887a 0x15340dc89470cfe)) (q (w 0x14dc29e84570a9e 0x26142e5850f0922 0x119c3bb873b0ede 0x542bf8773077a) (w 0xa340d341b98ee2 0x163c04f80410182 0x10ec22086ff0dba 0x1cf424a850701fa))) (q (q (w 0x24fc15783bd0ef2 0x4aa33fc57f130a 0x3cc36e86ff0082 0x25f424a817f02fa) (w 0x19fc15d884105b2 0x1cf43b989850b9e 0x1dc41de80090afe 0x1e0445281b905d6)) (q (w 0x1dec0b889710eea 0x69c0e489828373 0x7240cd896a8393 0x6e428c85cb0be6) (w 0x5c63bc873d02e2 0x187a0dcc93d12d1 0x89441841c98b42 0x25a621d84328cff)))) (q (q (q (w 0x188a4b5c17d0a11 0xd941a24971865a 0x260e1a8876c92fb 0xeca4c9c32b0c49) (w 0x1de40b889958b1a 0xc1401a81d682e3 0x126428349978606 0xd641b089829333)) (q (w 0x266e1de84909307 0x7c4183499d914a 0x1bfc252896a933f 0x1cf431181b9065e) (w 0x137c3b8847908ea 0xecc3b9858b0f06 0x26740b887790b1a 0x1dec0b88771089a))) (q (q (w 0x36c18241b98eea 0x26860f58624933b 0x15f24d1c55d0a86 0x71c2a149a5844e) (w 0xaac2e649a78aba 0x1a5c1d249a98bda 0x150c01c83c88d2f 0x152c4d6c5411357)) (q (w 0x26c62aa861e935f 0x15224d2c4031349 0x269400383c903a6 0x15640d382ab055e) (w 0x11e42e68519135a 0x1cf42c7858d0766 0x6e428c81710ef2 0x6e62e9863282e3))))) (q (q (q (q (w 0x26962f682ab0b9d 0x172a4d9c69b0749 0xb6c30149b58a1e 0x16b24dbc5cb0ba2) (w 0x7842a949b9888e 0x69a0f0c5370a7a 0xb5c45485a90ac2 0x173c3208419083e)) (q (w 0x1a6a4ddc5e9126a 0x16a41d2854b12fe 0x124421d843f089e 0x1cec3b783bd0a0e) (w 0x10142b485b30eee 0x26ec3c1877509be 0x1cf43bc81710766 0x145c0f0497f8ee2))) (q (q (w 0x1a6c35886b90d7e 0x25fc250849b074a 0x1dbc3ba8771077a 0x15a42d987770e76) (w 0xecc30284050ef6 0x20ac46b497f8ef2 0x5fc1c984950616 0x18fc32285c706b2)) (q (w 0xef428384df0f06 0x1dd436e8771114a 0x105c20f84470aee 0x25fc3c089130876) (w 0x1de41d9877b02e2 0x241e48383a49057 0x2662415c82b0ee5 0x152c2d4861f0876)))) (q (q (q (w 0x143c0b883bd0a6e 0x1dc441585eb0b96 0x25fe3ba84df0ef6 0xfc44ccc13909a9) (w 0xddc454876d1377 0xb5c49e871f034e 0x190426c847d09e6 0x1cf44bf8783126a)) (q (w 0x17ac2e781710ef2 0x100a4bfc7731056 0x15e42bb89bd80ea 0x161c11e8632937f) (w 0xe9434d86b10d8a 0x1dbc283843f087a 0x8f626f85690eee 0x137c34dc63f0f05))) (q (q (w 0x270e28389c189b2 0x2294489843b0ee6 0x5c44bf87790eea 0x143c1f88576938b) (w 0x119c11e8984938f 0x1dcc2f787830ba6 0x20ac4e28775114a 0x1364285423d92fe)) (q (w 0x25fe2a585aa9057 0x89a4c2c3bd0865 0x183a4e2c34b0482 0x1e044d688a50a96) (w 0x21cc1d689bc9393 0x8f40b885190aee 0x1db41b08632937b 0x1cf42ae81a70436)))))) (q (q (q (q (q (w 0x26b416d85d30ef2 0x19143c189b709be 0x174403a89c50b96 0x10643ba873d10e6) (w 0x1de44de83b30ee6 0x8f40b885190aee 0x1cf62aa85a8847b 0x26f618280350605)) (q (w 0x20e24e2c3470ed9 0x35444a483983da 0x146e0c8851a912b 0x74a160c18f0581) (w 0x14c42ff41d38316 0x180629886008bff 0xafa28fc1910a3d 0x63411342bf831e))) (q (q (w 0x8ae0c6822a844f 0x762114c18d0451 0x63c16141d98316 0x17f629885fc8587) (w 0xaea15ec18f0579 0x14c441b42bb831e 0x180e2988602906f 0x21022b3c52d0acd)) (q (w 0x14c448a4841831e 0x23be29888ee922b 0x18ea468c18d11a1 0x614108463b8906) (w 0x154629285508423 0xf0a2f2c5290bc9 0xe6c1fe43c38732 0x154e292855287fb)))) (q (q (q (w 0x178a2f3c5290bcd 0x61c15245e38a52 0xa860c382a0854b 0x16222c2c5270b09) (w 0x149c2c345898a4e 0x11761ce845c8b0f 0x116a22cc39d08b1 0x614107445b873a)) (q (w 0x6f60c181bc841f 0x14520ddc1830375 0x62428945158312 0x145e0c485168a27) (w 0x712492c0a51249 0x61c15141c5821e 0x256e0c6895a8547 0x251a101c1850405))) (q (q (w 0xe744a949478736 0x25ee252897a92a7 0x12329c6530009 0x193400246558caa) (w 0x193e32780048c9b 0x64a002c6510009 0x19cc0c946518ce2 0x19ce33a81928ce3)) (q (w 0x64a33ac6770325 0x1a541d241938cf2 0xe9634c83a48cef 0x1a7a33cc6d30d65) (w 0x1b4c32f46958da6 0x198636986608cbf 0x1a0233ec6d30cf9 0x1b5432646818da6))))) (q (q (q (q (w 0x19c636a86708c9b 0x1ad233bc6d50ced 0x1b4432746998da2 0x19ce36886728c9f) (w 0x1ada34bc6d10d2d 0x1b24002469f8d92 0x19d63648674800b 0x19621d2c6c90749)) (q (w 0x1ac433346598d62 0x19be358866e8ccf 0x1aaa353c6b10d4d 0x1ac435746ab8d62) (w 0x194e35886528d5f 0x196a358c6b11365 0x1a44334465b8d22 0x19b6348866c8cd3))) (q (q (w 0x1952347c6910d1d 0x62c00946558d22 0x6660cc80128317 0x4a0c8c1910025) (w 0x63c009418d831a 0x65e0cb8012831f 0x4a348c7590025 0x1c7400946b38ec2)) (q (w 0x1ade3b280128d6b 0x4a364c75d0025 0x2c0d340138db6 0x3e00781a68017) (w 0x1452008c011034d 0xe7c28941a7873e 0x14561cf85168a27 0x144a0d3c523034d)))) (q (q (q (w 0x148c28a45138a46 0x145e295851e8a2b 0x1ac228fc5310c75 0x261231dc4a7093a) (w 0x4e44be46d187ee 0x1b5607085cc8da7 0x1b6e007800b031d 0x1b562e586d508c5)) (q (w 0x133a38ec35f0725 0x10942d6475987ee 0x1d861e9884c8ebb 0x1d962a6854f1099) (w 0x249a4bec0710451 0x8a2493c00901b6 0x26161ab83530482 0x582344c6530d11))) (q (q (w 0x15c4a949b3828a 0x13f623b84fc9397 0x27362e684790ba1 0x16a42d7824b0b3d) (w 0x27460a28352939f 0x26c24e9c36b0cad 0xedc34949d58bd6 0x4440c849d7877e)) (q (w 0x11344da49d98226 0x2776287856c93b7 0x118a4d7c50f135d 0x74418349df81b6) (w 0x278e0f2865693c3 0x3c008800b111d 0x279622685ce911f 0x135a4f3c009029d)))))))) (q (q (q (q (q (q (q (w 0xa4449549e9826a 0xadc08883049257 0x188429f830293d7 0x27be13b839493db) (w 0x10da4f8c5550b5e 0x10ca048c0910782 0xd9431943c1876a 0x1b4c2dc84d293e7)) (q (w 0x3a40b049f58c66 0x27e607e849293ef 0x251a4fdc0310315 0x174c2de49fd876e) (w 0x1ac435f49ff8a1e 0x161c35886c49403 0x280e35e85508d8b 0x13944f94a058ce2))) (q (q (w 0x281e2aa89ac93e7 0x188a504c58f0b55 0x18cc1858a0b8ba6 0x139409c89f4941b) (w 0x283e1de853693eb 0x1a6e2e985d50d35 0x1912493c0e1124d 0xb942ff4a1185ca)) (q (w 0x4d414883529427 0x18fc5098644942b 0x285e20c85769427 0x9dc22389730729) (w 0xd644b9c5ab0b52 0x28662cb84d90c8a 0x141c50dc43b0b51 0x124250cc5971432)))) (q (q (q (w 0x113435881a70776 0x19442e581930cf2 0x15b4102850f0636 0x24fc2bf876d0ae2) (w 0x1dbc3bb84dd1382 0x15421ddc77f0e76 0x172c35e851b0a66 0xf5421e844d0cee)) (q (w 0x17bc1dd8507099e 0x79c50c83b308ce 0xfdc309860f0a96 0x1dbc3bb87790efa) (w 0x15e21ddc77f0ee6 0x17144b3837d044e 0x13844e086450e3e 0xfc42674a1989b2))) (q (q (w 0x244c21d89c2943b 0x5c43bc85190b8a 0x286450e49c3847a 0x270c4df857707fe) (w 0xeec0b8823d089a 0x1dc43bf87730f02 0x124409d89d68777 0x172c148844d068a)) (q (w 0xecc106850f139a 0x1db41ac85710ada 0x24fc321857f0b2e 0x136426e84711382) (w 0x1cec3b787770ef2 0x16221ffc3f70ba6 0x15cc49fc56d046a 0x1a5c28786c313af))))) (q (q (q (q (w 0x113c21f843d0b96 0xffc2678507089a 0x1e0c3b7877707ee 0x285c4df43ff8ba6) (w 0x1df40b889c311d2 0x1dc41dd85d307fe 0xeee3bf87830ee6 0x223a4e1c57f13b9)) (q (w 0x15644b9488f8ef2 0x17c41ac837d111e 0x13642cb89c10c8a 0x14224eec4e10e3e) (w 0x241c22d4a1982ee 0x13644b38644920f 0x174063865492cf 0x287e1fb857109ae))) (q (q (w 0xedc1df84dd0d3a 0xfdc2488493099e 0x162c1d9877d08ce 0x1ddc3bc857f0b2e) (w 0x124a510c73b0ede 0x184c18583211302 0x2704509869b090e 0x115451085b309b2)) (q (w 0x141a34dc7750f02 0x260624884cf0856 0x1dd43b884550d36 0x7e00f83c28d37) (w 0x184c30781e70aa1 0x1b0c4eb85110b6a 0x114c33b86970d7a 0x1e0a1e1c3f70eb2)))) (q (q (q (w 0x11544c0469b8d36 0x1dd434d83ba93af 0x13d41d9469b8ee6 0x28963228a2389e6) (w 0x1a6a513ca1d0aed 0x1b1a34dc775114a 0x11543b84a298cae 0x162c3be8a2b8eb2)) (q (w 0xdec3204a2d8f06 0x183c0bb85d30e3e 0xa34145854b111e 0x110436e85ad0b52) (w 0x1e0c28485070876 0x24ce23e8932945f 0x1e043ba8a2d145d 0x26d42b64a2d8932))) (q (q (w 0x17bc23a89b587ee 0x5c42cb877d0766 0x12fa518c7790afe 0x1dfc5188a339266) (w 0x1dcc34d8783145a 0x1dc422a8a20945b 0x28844998a129443 0xeea510c4990b66)) (q (w 0x28b426c8a210932 0x1e0c3b987750d36 0x1a6e0be86fe8777 0x141c21f843d0785) (w 0x28860be83928787 0x161a516c1dd0325 0x162c5174a318d86 0x152c4814a2f8f06)))))) (q (q (q (q (q (w 0x1754307862f146b 0x28be283843b145e 0xb340f385830325 0x1ac4307862f0c66) (w 0xf0c22985d51286 0x10f4517877d0eb2 0x1ddc4528507087e 0xf0e3c0873b0ede)) (q (w 0x16fa229c2db06a5 0xea45094a2f8a1e 0x287c3be43bb8776 0x1cec3b7857f0b16) (w 0xefc1db869d0776 0x1dc422a84930922 0x13642d9876f0eee 0x137c3c184db09ba))) (q (q (w 0x116a1ddc8a50786 0xf0e4a28961019e 0x116e1ef83db0b51 0x284e2d683e50b55) (w 0x10ca50fc277072d 0x14da00fc435003e 0x14644db4a378856 0x135402b8438936f)) (q (w 0x14f401089470c92 0x217c35c8515092a 0x115c283843d0d62 0x28e61de8981089e) (w 0xf2c4db8a3b8ef6 0x15a42c581710752 0x1cec3b787770ef2 0x260422683bb0efe)))) (q (q (q (w 0x10e251ec8a50ee2 0x28fe1df84950036 0x17421f843d12a6 0xfdc26a85710a0e) (w 0x1ddc2bf8a3d0efa 0x22943b889810e76 0x28e428c877a947b 0x8f41d383cb137e)) (q (w 0x1cec3b787770ad2 0x28e64c0844d0efe 0x10e42b983bd034d 0x192402b805d1483) (w 0x1ac442f86b9147e 0x1354283843f087a 0x28f451c877d07ee 0x1dc44c08457089e))) (q (q (w 0xeec39d876f0eee 0x14642bb4a39914a 0x185416885e4947b 0x29160e385469487) (w 0x2722521ca430c1d 0x1ae435883cb07fe 0xfdc2b6850f034e 0x1ddc2bf858b0efa)) (q (w 0x1e0c26d84dd0ede 0x1dc43bd877f09be 0xffe1dd8a39114a 0x156446b845b1489) (w 0x17bc44786130766 0x27041be837b0ba6 0x13643bc83ff0c8a 0x1dfc4ee84e10e3e))))) (q (q (q (q (w 0x22943bd84df0f06 0xeee3c083bb1472 0x15fc2c585710ef9 0x259c1ac89c487ff) (w 0x254c02c83ff0c8a 0x28fc2198439087e 0xef424884c70992 0x1cec3bb87710776)) (q (w 0x137c3c184dd09b2 0x17321ddc8a51472 0x102421943ff8be2 0x32c22e4781881a) (w 0x1ac222ec491092a 0x1ab427848a5887e 0x11342e546ad8d2e 0x10cc02d83fc91af))) (q (q (w 0x107405e405b886e 0xeee1dd877287fb 0x2706309838b0c65 0x150a4e2c5d30b99) (w 0x26fa1efc54907be 0x272628c8a3d0832 0xd5c1aa82d7057d 0xf8c1f4884493bb)) (q (w 0x29160a483549473 0xd841ca4a47844a 0x292e22684909493 0x10ca526c60b0c65) (w 0x86c1aa4a4f8916 0x294e1df894694a3 0x147252ac5d30c25 0x162c42289bf0aae)))) (q (q (q (w 0x296615a830294af 0x27121ddc3bb0ee9 0x239c1c949c58a1e 0x195c36748e78c26) (w 0x2976185839294b7 0x27c452fc43b0a15 0x16c350885e93e3 0xe601c81d280b7)) (q (w 0x1502350c5970c7d 0xb0201cc5430072 0x2986184830705aa 0x188a531c11303a2) (w 0x299e1858a658932 0x1882534c3930a12 0x157c1d94a6b8616 0x139c24d850694db))) (q (q (w 0x15041ee89ac94df 0x12f425d83b294e3 0x29d6241891e94e7 0x206e23e841f1035) (w 0x247e1d4855f123d 0x189412381f1111d 0x155432285ab0bee 0x223a53bc58b11d2)) (q (w 0x287c5094a7985ba 0xd841c94a7b8616 0x29fe193862094fb 0xddc3224a818bee) (w 0xdcc3214a838b26 0x37415f4a858bee 0x2a261a88a8786aa 0x2a2e3288681041d))))))) (q (q (q (q (q (q (w 0x26c2546c2b30611 0x14cc28985bd0ba6 0xfcc35886b908aa 0x14ea547c76f0eee) (w 0x174c010861f0a96 0x15fc063862f128e 0x14741de8577092e 0xfc42698a8f0ef6)) (q (w 0x275c250849b128a 0xeec39d877708aa 0x1e0c26f85690efe 0x188a547c7750ee6) (w 0xa9c1a94a91864e 0x2a3c3b84a9386e2 0x2a564d1888e951f 0x223c11f8a1d0af5))) (q (q (w 0x136431285f703e2 0x29dc2aa89b10b56 0x1dcc1dd84550b16 0x28763b88a8f0efe) (w 0x189253bc55d1325 0x162c2b085ab03e2 0x2a660248130952f 0x23a411f85f7111d)) (q (w 0x15e420b84190b5a 0x162c54b8577137e 0x223c198869a9537 0x287428e8a9a953b) (w 0x15e250ec3bb151e 0x143c4df4a8f8a1e 0x1df4515877e9537 0x1dd43c1877309be)))) (q (q (q (w 0xdf44474a2b943a 0x15541dd4a9f86f6 0x14dc1de87709543 0x1dfc550877b0a22) (w 0x2a8e2a58a1d0efa 0xf0254ac5991529 0x2a542d485410876 0x2a5630f85f70783)) (q (w 0xcb4552ca210dfd 0x16fc19d829b0ed6 0x187c31285d30616 0x15cc2bf89670eda) (w 0x2a543bd85110ada 0x1df41fb85170efe 0x28ac3ba8773143a 0xf023b5caa30776))) (q (q (w 0x28743be83f70a2e 0x2a8c30f85f70ee6 0x1db21e0ca2b0776 0x16fc148834106ae) (w 0x4d40ff861f0ba6 0x1dec28884d50ae6 0xeec551876b0782 0x28743be83f70efe)) (q (w 0x275c3b843c18ee6 0x137c1e084990efe 0xd74328476b8ee6 0x259e21d85ae8edb) (w 0x5b250ec0371275 0x2a560798a2b826a 0x24cc1ac89730765 0x1de451c858b0c8a))))) (q (q (q (q (w 0x1dcc3b889d709b2 0x1e0c1e084990efe 0x29c23b5caa10ed6 0xf04550876b0a2e) (w 0x11544cd476b8eea 0x1dac3bd87710ef3 0xf043bf87730932 0x1dae28c8a708783)) (q (w 0x2a424b9c43b0b59 0xa2c36e49d78bda 0x1b7621d84410b5a 0x2a4615a821b06a1) (w 0x24d2551c9a30071 0x5c62ad81711392 0x166c553c28b0b61 0x2aae1b089f09553))) (q (q (w 0x13843218a9f0e3d 0x93c321471f89b2 0x263654f898c955b 0xd4a4f0c10f13c1) (w 0x10f44e54a9f856a 0x28fc4b08439087e 0x1df41de83f70a0e 0xfa42aa823d0ef6)) (q (w 0xf041dd873b0eee 0x137c3b88981089a 0x28ea4e5c4990eea 0x15a411e876b0796) (w 0x16cc39d876f0eee 0x1dd44c0844d0782 0x1ae4520476b8932 0x254c358805d00ae)))) (q (q (q (w 0x28fc4b0843f087a 0x1dac3be83f70a0e 0x1dc44c0844f1396 0x1cec3b7877709be) (w 0x12643ba83c10b66 0xef452585ca9303 0x173a4e5c77b0a36 0x1dca51dc5ed055e)) (q (w 0x266a4c0c7831302 0x5c411e877b089a 0x5c63b8849907d2 0x1dac520c4d911d1) (w 0x26041dd85e902e2 0x5c63b987710782 0x113421d89031369 0x12643ba87590a0e))) (q (q (w 0xf044c083bb0bd2 0x1dae55081710efa 0x190c19883591549 0xc2c3b584d90e3e) (w 0x17a43ba8aa10c42 0x272c1e089810776 0xeec2f484990ee2 0x1dcc0b883c11302)) (q (w 0x18bc21d890282e3 0x1d6238fc4df0a0e 0x1dae3be851b11ae 0x1a6e447832f0d35) (w 0x8f422685c5144d 0x8fc2e38982847b 0x29ec50989bf153a 0x17b426f823d074e)))))) (q (q (q (q (q (w 0x1ac22e2c3c10776 0x133c250849b07e6 0x172c35c844d0922 0x143c2d985690a2a) (w 0x15c00e8692911f 0x113c22b843f087a 0x1d6436889610872 0x235e1de84df07ee)) (q (w 0x18bc2bf855f0479 0x235c3be888f0ba6 0x1dec1de85370a76 0x1dbc3bb854b1542) (w 0x137c1dd83c10e76 0x187c1dd423d8eea 0x1714312473b82e2 0x15fc31981710776))) (q (q (w 0x8f439d85d30c5e 0x25a22e2c77509be 0x15fc38f85a90916 0xbd238fc4df0c5e) (w 0x1c7c3ac47778522 0x174c2e2877d07ee 0x8f43ba84df0e76 0x8f63b987830ee2)) (q (w 0x19022e2c0850175 0x1a6c4c6871f8b32 0x187c2aa876a8d37 0x8f41e081710bd2) (w 0x1b7453c473b8776 0x1dca36ec58b0c82 0x1a6c28586dd0e76 0x17a4311893d0eea)))) (q (q (q (w 0xeec1e08171047a 0x190c1278a788d37 0x188c34d84d9126a 0x5c411e85e9127a) (w 0x194a0b8c3bb0782 0xad44cb423d818e 0xf0607f82f68777 0x194234dca9b0a6d)) (q (w 0x27d236ec5150cf2 0x914113473b86ca 0x1dee1b588c08ed7 0x75a3bec4790765) (w 0x179a3c1c5610aaa 0xb2e2de85c30596 0xb2a447c5f50765 0xa2c2d642cb8a26))) (q (q (w 0x27e2481c58f11af 0xcb45514981894a 0x7cc02849838c4a 0x162c51c8a3283e7) (w 0x26d62ea8632931b 0x14e24e5c3a909f1 0xa8a2a7c54f035e 0x1b342f149f5858e)) (q (w 0x106448849f98d62 0x289e2f585ca9223 0xeca519c0cd0c91 0x28e62c58a391266) (w 0x12fa525c1f10b5d 0xaea53cc3a7075a 0xae41ab4a7b85ae 0xa8634382a09537))))) (q (q (q (q (w 0x170a343c5551305 0x1ac436649838522 0x2a76251850c8d9b 0x1892519c0571465) (w 0x15ca550c55d0662 0xc6c32b4aa3834e 0x2abe22a8492954b 0x1852558c4550921)) (q (w 0x20c41a94ab3871e 0x1a1634282a4956b 0x190a55bc5f70c45 0x206c30f4ab98bee) (w 0x18dc30f4abb8c7e 0x2afe2f88642957b 0x16a2560c5f10c81 0x2b0e2cb863f0c2e))) (q (q (w 0x1882562c47f0c01 0x4441604ac785ca 0x194a564c303060e 0x4e42694acb87f6) (w 0xd406d818a959b 0x9cc0e7851a959f 0xde43904ad18442 0x2b4e26f84e10f36)) (q (w 0x8e4208846f059d 0x2b560aa815303c6 0x98256bc1410e81 0xc843cc4ad983fe) (w 0x2b76110835695b7 0x15f256fc0350319 0x7fc1384ae18a32 0x2b961fb84d495c7)))) (q (q (q (w 0x2b5a573c4410a15 0x8941ab4ad78286 0x2bae25a850895d3 0xe4a576c3210725) (w 0x18ca577c31b06d2 0x2bc61b4839305a2 0x2bce13c827b0ca1 0xe4a57ac40f0b11)) (q (w 0x21f257bc35b0632 0x9ec0c9487d888e 0xb5c1ab4af984f2 0x1d0257ec35515f7) (w 0x2bfe3c88011001e 0x2bfa580c4e109a5 0x11d42e54aff8016 0x2841394b0388fe))) (q (q (w 0x2c1e144844a960b 0xd52584c28904e1 0x14645814b0b8442 0x14fc2d38272961b) (w 0x2c3e14182708b4f 0x190a588c47508c5 0x234413a4b1385ae 0xa2413948d184e6)) (q (w 0x2c5e0e18542962b 0x100a52dca5b0bc9 0x2c662be85790836 0x130e26183a90989) (w 0x2bfa262c6cd1485 0xae41a946cd8f22 0x2bfe0f781d89487 0x2c6e15785ed0b99))))))))) (q (q (q (q (q (q (q (q (w 0x2c761a8814d0451 0xd4258fc1c304dd 0x16b2590c35501ba 0x9340454b23848e) (w 0x22aa592c15f02c2 0x29d430f48ab8272 0x2c9e14d85be94eb 0x170a594c2db057d)) (q (w 0xa0c44d4b2b9246 0x105c2254b2d8336 0x91c16b8386965f 0x2cce06c818e9663) (w 0x17442e582db0575 0x2cde10f89dc966b 0x9d259cc1cd060d 0x16aa59dc18d0316))) (q (q (w 0x7bc0e94b3d848a 0x1c2259fc5410a92 0x82412f4b4182fa 0xd7c0b983949687) (w 0x2d1e2878572968b 0x1dae2be876b0aed 0x13e25a4c3e90a8d 0x190c3208b4b884a)) (q (w 0x2d3e14d85c0969b 0x2002491c1ff1245 0xa6c17a4b51913a 0x2d5616d864096a7) (w 0x2d5e1cf85231181 0xbd45acc2570685 0xc4019854896b7 0x44c088884896bb)))) (q (q (q (w 0x1c006811496bf 0x2d8e0ff88ea96c3 0xc1c18181131665 0x2d9e0d987ea96cb) (w 0x150a5b4c5cf0fdd 0x10ec4aa4b6b8aaa 0xa4c1b1834292ab 0x41c085874e86c7)) (q (w 0x2dbe2ce864496db 0x187a4cac8a31329 0x14443ef4b719212 0x2dd628885be96e7) (w 0x1b525bbc55f0b51 0x2dee5818b798bd2 0x1b6c2c983770c81 0x187c42082d50a5a))) (q (q (w 0x3845bd8623127a 0x2dee2f485cd0b96 0x106e2bc841b0af9 0x98a5bec3bd086d) (w 0x2d9c3c64b7f8366 0x2e061b6872a96cf 0x1b525c1c1f10c41 0x163c2bc4b859606)) (q (w 0x1c1e48b3e970f 0x2e1a5c5c4031713 0x14b436d8b8d8436 0x24f430f884105aa) (w 0x172c0708b850c46 0xd841a14b858b9a 0x83c3298682971f 0x3c00586b2841f))))) (q (q (q (q (w 0x2c3a246838ffa 0x9ba5c8c7a7001e 0x3c005818d0316 0x9bc03589fa9727) (w 0x445c8406b84e2 0x2e460a6835493f7 0x2e4a5cacb2100d5 0x2e541aa4b938022)) (q (w 0x17fa5cbc213172b 0xc225ccc6410906 0x20da5cdc1cb021e 0x167a41bc5cd139a) (w 0x2e762d585af0842 0x2e7e05280a70331 0x9cc10a80a70319 0xd4a5d0c28304de))) (q (q (w 0xf225d1c3570482 0x93c1a84ba587be 0x14642a14ba78af2 0x2eae16e83509753) (w 0x9ba5d6c0df0b9d 0x2a0a5d7c1f103d6 0x2e661bb85931732 0x2a225d8c3b50a91)) (q (w 0x11dc2314bb386ee 0x190c5dbc5cf176b 0x241648285fe9773 0x2342556caad0c7d) (w 0x5b25ddc275042e 0x16645964bbd84da 0x84c47b8354977f 0x2eae16a8baa9783)))) (q (q (q (w 0x1ce2482c9050bf9 0x1d4a5e1c4df09c2 0x2f163d1814d0296 0x112a5e3c18b0611) (w 0x12d43844bc9875a 0xb541844bcb8fc6 0x1e8c2708722979b 0x2f462708720979f)) (q (w 0x7625e9c58b0b55 0x9c413780a703d6 0x195c35d81a697ab 0x2f661fb843297af) (w 0x4a5edc3f70869 0x2f7605380a3014a 0x14325efc3750021 0xafc1a94be18882))) (q (q (w 0x2f9610c835497c7 0x1f925f1c8bd17c5 0x2f9e5e1872909de 0x2325f4c5e90c81) (w 0x2fae05d80c10846 0x232e09888cb0255 0x254a5f6c10b008a 0x5b25f7c3f907e6)) (q (w 0x22a5f8c14b020e 0x2fce0ae8161084e 0x15f25fac2211631 0x174c4f24bf78442) (w 0x229e5f388a693cb 0x290a5fcc221175d 0x73c1394bad975a 0x7045824bfb96ba)))))) (q (q (q (q (q (w 0xbc01a827297fb 0xc1c1818bff9666 0x288c20f84f89803 0x85c5c34c038906) (w 0xf6400b803e980b 0x5c32c8192802f 0x5e05780b10466 0xd4a057c3a91791)) (q (w 0xb6c172895f00e2 0x914125826e8467 0x9cc036822a8cb3 0x7ac0cd8baf1793) (w 0x171c28e4c0783e2 0x302e025812c9813 0x10dc1ec8019007d 0x6622080b10a1a))) (q (q (w 0xfe2c58a1111d1 0xf663208c030c89 0x1902508c5550b55 0x1432601c5f706e6) (w 0x162c3204c0d8876 0x304622483b2981f 0x15ba609c37b0c85 0xf7440e4c158412)) (q (w 0x15742a14c1787d2 0x306e41b83049833 0xe1260ec4d90c89 0x191a1c1c3830342) (w 0xe5a1c2ca2306fa 0x14f260fc17d0622 0x62c5b24c218a22 0x128c255870a9847)))) (q (q (q (w 0x1c5c25287f0984b 0x12d43834c27984a 0x3841604c298f8e 0x14ea615c2db0b92) (w 0x30a43e94c2d877a 0xfdc4094c2f984e 0x30ce16d83029863 0x30d63f684a50e25)) (q (w 0x30de38a84a50fdd 0x20fa61cc06d04dd 0x30e4139483f8446 0x194214808a9873) (w 0x30ee0b081650c8a 0x2e74310847f1329 0x7bc13949958c4a 0x15845ce4c3d83ea))) (q (q (w 0x227e088889e987f 0xd4a44bc0a5112d 0x30ba620c14b055a 0x2e4a621c4990c4a) (w 0x3116295851b0386 0xec429684c10c3d 0x2cca623c3ab0a62 0x31261a98355043e)) (q (w 0x270626f89c11315 0x1352625c5910c89 0x17e41d94c4d89c2 0x31460738132989f) (w 0xe52629c5fb0765 0x315e1af8c5582ee 0x3166539832f18a1 0x316e083810b0e81))))) (q (q (q (q (w 0x10a4043837f0c89 0xfa41f6813298bb 0xeb42604c5f8ace 0x30a2631c3a718c3) (w 0x43462d4c25984a 0x2aa62238aa89853 0x2efa36dc0110db5 0x85c5874bbf8346)) (q (w 0x247e1d5891e98b7 0x2e625abc18916ad 0xe744834b998342 0x298e0048a62920f) (w 0x83a4fcc52913f1 0x5dc4c3420f830a 0xe160d1838498cb 0x30fa5f6c19d17d9))) (q (q (w 0x69462c4c3f8336 0x25760d1895c98b3 0x31723b2c5250ec9 0xae45d640898112) (w 0x2cb60d18b2c975b 0x2fb259bc00d166d 0xe9c52b4bed8012 0x2bb60be8aec94af)) (q (w 0xe52044c4270111 0x1e9c4fd4c5d86be 0x273430185cc93f7 0x31a60e58a6098cf) (w 0x26aa635c44f128d 0x14e24d5c81d0a32 0x1c4f34c6d8a22 0x31be22086f693cf)))) (q (q (q (w 0x8aa638c4410db1 0x31ce1378c39048a 0x2fa63ac3a70b3d 0xaa263bc22b00ce) (w 0x152c5044c798222 0x31f620b840298f7 0x112a63fcc730b55 0xb5c1824c6198c2)) (q (w 0xebc29789be9903 0x75a642c52b1907 0x16aa643c2c10012 0x2032644c52d0a5e) (w 0x213c5964c8b877a 0x226a646c24f0482 0xc1a647c1cd037e 0x31d42b3402f805e))) (q (q (w 0x124426385068acf 0x324606f85d098eb 0x324e08882b70611 0x1aa64ac51b0b99) (w 0x4440c64c9780e2 0x326e63c80109933 0x294138807102d9 0x327e27086e6993b)) (q (w 0x89a650c4fd0da9 0x15e4651c57700ea 0x1d411f8226994b 0x2b2251ec873147a) (w 0x15543104ca783d2 0x2d940e5818a9953 0xc12656cc9b1957 0x2cea657c62105b6))))))) (q (q (q (q (q (q (w 0x4435b4cb18022 0x2004659c00b001e 0x2e965d28548996b 0x32de3eb8aaf0f8d) (w 0x17543ea4cb98fde 0x10a44e74cbb8fa2 0x3cc0b64cbd8b52 0x330610b826e997f)) (q (w 0x232661c3ed00a5 0x35c1a9408d8852 0x25f64be835281af 0x20da662c5750b55) (w 0x16643224cc7856a 0x319c0e3851a9993 0x16f2665c2b514b2 0x241438f4ccd88aa))) (q (q (w 0x9141a84ccf8b32 0xeec0f48a5899a3 0x1ff42ea88048777 0x17543414cd39002) (w 0x3c00886b71096 0x642669ccd30016 0x14ac005800f0022 0x335e15386da99ab)) (q (w 0x2a2a66cc0110315 0x1860c280610462 0xba2346c6750d19 0x335a23cc47b08f2) (w 0x2a2e1ab835506ea 0xc1266dc2b506a1 0x337615a8a59006a 0x188a66fc9050c81)))) (q (q (q (w 0xba670c5f508fa 0xf8c312402f8062 0xa9c3004ce387ca 0x159c5ce4601856a) (w 0x33960e683028acf 0xc1418381c719ad 0x33a60e38ba499cf 0x134c4f2c9e50c65)) (q (w 0x33b61de853c99d7 0x1884677cac50c49 0x33ce14d82f699e3 0x33d65d58baf19a9) (w 0x33de193832b19a9 0x1bf267cc37306a5 0x2c387800f0022 0x2c3644cfb8e1e))) (q (q (w 0x33f63fc8011001e 0x33fe19481bf060d 0x3406008800b0319 0x340e31086390b55) (w 0x1882682c5550071 0x1de43cf4d078bd2 0x154a684c7a90f42 0xfdc3eb4a019402)) (q (w 0x65c0ec8c389a17 0x343e30c871e9a1b 0x1c52688c6190b55 0x1d3a575c7ef15d6) (w 0x344e35a875309c2 0x3c008800b0ea5 0x584032808a9a2b 0x8ac1384d1782ca))))) (q (q (q (q (w 0x346e00380311a33 0x345268ec00f0025 0x443414d158fd2 0x1e640d9880a8d07) (w 0x348605382749a3f 0x20cc29c85d31255 0xabc1ff492b8c22 0x349614c82fa9a47)) (q (w 0xb440c94d27818e 0x1fba694c52903be 0x62a695c7f30be2 0xd4172823301ae) (w 0xb6c1708303060a 0x34be2f687ee9a5b 0x1c2c61783210c25 0xc142e987f1021a))) (q (q (w 0x582698c2e105b6 0x1cac1d9815d084e 0x32e462189f30ab6 0x1fcc08681670fae) (w 0x34c42fb85ed0bf2 0x265c0798d2d0f46 0x174c0ce87e9060a 0xb8417382e505b6)) (q (w 0x13640b088a693e7 0x34c63f983610c66 0x17dc3f7885d19e5 0x174c0b38d310be2) (w 0x27cc3c682e705ca 0x217417b4d3181e6 0x59c1a94d338f1a 0xb9416d8d310f46)))) (q (q (q (w 0x57404384f69a63 0xa6c6974d3582c2 0x18441eb85509a6f 0x15463f8885d0c26) (w 0x17dc50885551329 0x195c3f586c10aa2 0x9dc0ee82790366 0x1f9c3f4826104ca)) (q (w 0x174c16281a10ea2 0x27cc3c6877505c2 0xbec69b885c8aa3 0x34ba69bc78d05f2) (w 0xa642898d330b7e 0x64c32b86530d76 0x1edc10382090402 0x174c16287510fce))) (q (q (w 0x34dc0d981b10356 0xa6c5c74d2f8f1a 0x17dc2f687f30fde 0x33cc41a8d2a9a67) (w 0x154412d8d3310ba 0x1e343ba8d371a5e 0x4bc6174d2b93e6 0x1fc442e86130932)) (q (w 0xb8417385d31a5f 0x1caa699cd3113e6 0xe4469bc36d028a 0x341269cc2f904b6) (w 0xbb43f585bf0a1e 0x1dd40ce825f0366 0x104c2c34d3b8f1a 0x195c31986310d8e)))))) (q (q (q (q (q (w 0xc3c69d82790712 0x1fcc3f785511a72 0x15a469985f70bda 0x257c1a981ff0452) (w 0x1f9c69587a30466 0x174c16281a10ea2 0x1e343ba82e505b6 0x17b4697423393e6)) (q (w 0x34c417082e70ba6 0x24c374441393e6 0x2f142a8812b0082 0x1e8c4af835303fe) (w 0x115438585c10536 0x104c3f787c701fa 0x1e3469882330fae 0xb6c2e9877513e6))) (q (q (w 0x8ce17082e705ca 0x2d4a209c455169d 0x299229ac6110a6a 0x2cc02845518ba6) (w 0x14b430f40b387ce 0xfdc40345878a62 0x27ce21b8435077a 0x2d3e44b889f1955)) (q (w 0x2c22695cc3916c9 0x68448d4d2f8146 0x1f1c617850c9237 0x34ce0e082729a63) (w 0x5b269cc3f70f89 0x34f60538d3b8216 0x1b762ea85e10db9 0x1b7269fc2211729)))) (q (q (q (w 0x1b7631986350476 0x64c305823b0c61 0x14043588aef0726 0x12c425686dd09d6) (w 0x182e27386b08477 0x2e5236ec36913a5 0xa143a549d3849e 0x139c34e4d418502)) (q (w 0x12c44b24d4389d6 0x182e275860a9a8b 0x2f5a6a3c5b31591 0x26b25ebc5d50bc2) (w 0x6f26a4c54107b6 0x7612f8261003a 0x21220dec3db0791 0x33c4834d4b828e))) (q (q (w 0x194433e801c920f 0x1f4465d8b26803b 0x353609a8960964f 0x353e328867d0375) (w 0xf226a8c22304e1 0x354e1ef854916ba 0x350c526ca4d0a11 0x2bbc1c98d450cae)) (q (w 0x2936526839295df 0x21226aac0a71091 0x70c60c4d578396 0x28c26adc5191ab3) (w 0xa0c3a54a318ce6 0x9dc41a4d5d850e 0x22ce2a588b29abf 0x2b3a6b0c58f0e95))))) (q (q (q (q (w 0x146c139816d107e 0x1b942e685cf0146 0x5fc09a85d30afe 0xe4c67586330c6a) (w 0x1f143e3827709be 0x2b3e3cf8361106a 0x152c4a28a370a0d 0x1884287844d0932)) (q (w 0x174c2e685cf0c46 0x1f143e384df0c66 0x1f34567830b10aa 0x5b251bc79f06c2) (w 0x118a567c1070282 0x25126b1c5d1139a 0xfdc4f2c4df13ca 0x2b3c6b185190f9e))) (q (q (w 0x359637287270146 0x5f40bf81770e0e 0x1f143e383610726 0x2aae26f8aaa9acf) (w 0x2aac0bf81771ac9 0x359c42a83110e0e 0x1e2451b87c50f8e 0x9c251bc79f06c2)) (q (w 0x2e3c52481ff04ee 0x142c22086e49acb 0x1f143e380a309be 0x1e243e8829b1aca) (w 0x7a40ec4d678f3e 0x5b413a82710216 0x5fc38386e50146 0x1f1c09a81ff02fa)))) (q (q (q (w 0xa6c1b08345171e 0x1f446b3879f0f12 0x3cc0d482fa9acf 0x28c6b4c16d04ea) (w 0x1f4c555817f0dca 0x4d40ff84df136a 0xd145c787c50f8e 0x28dc3e8829b1ace)) (q (w 0x28de3cf83610f12 0x27e2555cbc9163d 0x18cc20783d308e6 0x142431a850b02a6) (w 0x13943e2447389de 0x29cc4ea83b293f3 0x359e4a884470892 0x12da239caf108e5))) (q (q (w 0x10d431983d308da 0x23c1fb84df1316 0x1aac1088d650f8a 0xc3432881930d02) (w 0x1741c98313061e 0x29241a28b8f045e 0xa4412a87490f92 0x12de3c4811706c2)) (q (w 0x12dc38383111441 0x28dc3e383610f12 0x7fc6b444b78f3e 0xd841a28b8f026a) (w 0x1e7c0bf86e50146 0x12dc51b82910f12 0xdf43a544b78f8e 0x15645e946ab86f6)))))))) (q (q (q (q (q (q (q (w 0x19145098a22946f 0x15fc60e4d658b32 0x35b62e988c29ad7 0x35be1f683e70b5d) (w 0x29cc0f7859118e5 0x35c6198893d1a0e 0x4bc095802b1199 0x2bfa6b9c2dd05c6)) (q (w 0x30bc3094d758062 0x1aac55f874a9aef 0x35e62708acc957f 0x142a234c4690bcd) (w 0x7746a74d7b89ba 0xa6c4198cf30042 0x238429a835b06ba 0x1d243e487d310aa))) (q (q (w 0x1e243e8829b0b7e 0x158453986248a6b 0x1d2a6a7c3310b2e 0x1f2c6a78d7d8b32) (w 0x37406a81609aff 0x2cd2161c2c31b03 0x190c2e38c2b1b02 0xa1455f42c38586)) (q (w 0x35c43554abf8502 0x1f2c2f489350c86 0xe4c13b88551857 0x1f4425b87d5072a) (w 0x35c63cf87890536 0x1c1c6c0c3110725 0x10e26b8c7891ae2 0x6a41fb82fb0046)))) (q (q (q (w 0x844138826f011e 0x8bc32886810c92 0xd0c187830d03fe 0xd1409e813b0726) (w 0x1ecc3e289ef072a 0x1e243cf87490f92 0x1f1a108cd7104aa 0x4d41a2422f82fe)) (q (w 0x35c607381610d03 0x360e383817d0f8d 0x1aac3a5829b1ae2 0x2afc14082850fa2) (w 0xbe255fc22f0dca 0x30ac42a8347152a 0x9cc0d4827103fe 0x2afc11786e50146))) (q (q (w 0x1e2425b87d50422 0x35c61088d830f3e 0xa6c13881ff0685 0x28c55f8d710fa2) (w 0x1e7c108822f0dca 0x84625b87d50f12 0xa1c2fb824b0e95 0x1e2413b88e10fa6)) (q (w 0x12dc3ea86450c86 0x35ea55fc21106b2 0x195c34e8d71887a 0x12c4256861103ca) (w 0x1f4c42a88e10c26 0x1d243e487b31856 0x1e7c1ad835d0f12 0x190c2e987c70f8a))))) (q (q (q (q (w 0x1f541088359157e 0x17dc6bf4abf896e 0x19142e98abf0a6a 0x12dc3ea82550c86) (w 0x14d63cf821106b2 0x2afe3838311143d 0x174c2f48d770fa5 0x30ae25b87d50c86)) (q (w 0x7fc6bbc13d0691 0x1944324826f0f8a 0x3e45a981a903ba 0x1f1c17b8c1f01ea) (w 0xc443a487c90f66 0x2afc61587d10536 0x1e2429a87070622 0x8441ad835d06b2))) (q (q (w 0xb8409540f58f3e 0x5943218167016a 0xa143a580e702c2 0x12040b240b58502) (w 0x1b9405a8d8281f3 0x15d462240b5845e 0x7761228d630be2 0x77429acb530fa1)) (q (w 0x191413982710352 0x1e241618acf0c86 0x360c3cf84b70faa 0xe2c37280a3016a) (w 0x8441ac80f5045e 0x1c9a05ac4b70faa 0x1e7c05a80f598ba 0x5dc3e341dd84ee)))) (q (q (q (w 0x77605a872703ba 0xe4a108c5e90c85 0x5dc1af8abf90aa 0xb7465481d89857) (w 0x31cc1bf8d1b033a 0x17a449a88e9049e 0x35ee47d87d09a37 0x1f543c48c2b1a36)) (q (w 0x774393835f096e 0x1f1c3cf80b51272 0x7741088d7a83bb 0xd7c49c87c71856) (w 0x1e243cf80b50e4e 0xe5a05ac4b70faa 0xa2437241dd845e 0x15c268dc27703ba))) (q (q (w 0xfdc41984d50682 0x162c63987cf0352 0x346c3cf8a130afe 0x1f4c26c87cb1446) (w 0x346c61587269a37 0x12dc3ea878910aa 0x1e7c3e287c7016a 0x17dc53581dc9857)) (q (w 0xa1c144874b0dca 0x288c13b855f0506 0x315c39341dd8f96 0x284a0eec27703ba) (w 0x288c2af88a3157a 0x8e43b04a6b8f96 0xc3c186846f0822 0x54c0aa850b0a12)))))) (q (q (q (q (q (w 0xd7c0bb8393072a 0x77453587271272 0x2d426c87c71856 0x1e7c3a487c90f66) (w 0x2d625b87d50f12 0x5560fc8bd3180d 0x138428541dd9afa 0x189423f895c8473)) (q (w 0x21ec5088ca9132a 0x192a208c7cd0f96 0x11be4398b850afe 0x99429e82090a29) (w 0x1984082801b0046 0xa4c14c8af30cf2 0x6cc17a82f916a6 0x192e22389be896f))) (q (q (w 0x137c31a857f0b5a 0x250a3b0c5190f8a 0x1d843e88b270476 0x1d243e487b30ad2) (w 0x20d413b87c706c2 0x1f1211dc7cd0faa 0x2bcc33c81a712b2 0x8245c783630536)) (q (w 0x1b9413d823b0f9e 0x1f1c51084b704fa 0x20d43e4874906c2 0x1dc43e988550faa) (w 0x8ee3cf8789016a 0x14e44c583d70aa5 0x18142d985150f8a 0x10dc21f85528ec3)))) (q (q (q (w 0x96408280230a76 0x23ec5c782fb1a4e 0x1b043b087d10536 0x2bcc32b86790cc2) (w 0x9ec13c830d0622 0x1d243e48a490726 0x1d860d9860506c2 0x1f1414c813b0689)) (q (w 0x80404b86510c92 0x98c187830d040e 0x1f243d9883504be 0x29ae0d983610e92) (w 0x5f4535838f096d 0x15a43b087490f92 0x25c32447618f9a 0x99414c8af300ae))) (q (q (w 0x97c5c78363068e 0x1ecc3b087cf0412 0x6cc1b087490f92 0xf442a947618f9a) (w 0xd121e8c5390a7a 0x104214cc2991a4e 0x29241c982770616 0x1cf2535c7d506c2)) (q (w 0x1894539858d088e 0x2af629987cb10f6 0x3582593c8350616 0x10445088331065e) (w 0x5f43838b2704ee 0x14cc535817f0dca 0x97a208c7d50ec2 0x29ae5c7883505da))))) (q (q (q (q (w 0x28440d3857f1829 0x29ac13b8af30cf2 0x8245c783630536 0x1d243e484110f9e) (w 0x8ec3ea87610a66 0x1dc43c4879f0f8e 0x10941d9423b816a 0x11ba208c5ad1146)) (q (w 0x168c01c446f8a32 0xbd23b0c519147a 0x18c218ac3150356 0x141a4e2cc15138a) (w 0x8241a14b278962 0xbec0478cbe9857 0x15fc5084d1b84c6 0x2bb425b83909a4f))) (q (q (w 0x1d243e487d310aa 0x12da6b0c7890f8e 0x30aa6bdc3911442 0x2dec43887cf0522) (w 0x152c29c850f1afb 0x1e240d985e90c42 0x36162a58bd29aff 0x8c131853b04ee)) (q (w 0x8040c986530036 0xd0c17d87cf040e 0x35fc3e8829b1856 0x35ec185830f061a) (w 0x1d243e487b30532 0x35843c481b30f8e 0x8ec05a87710f3e 0x1f3c2c588729ac3)))) (q (q (q (w 0x6c13281ff0412 0xa4c0c98667020a 0x20cc17c827b04f2 0x1f2414c8aed0722) (w 0x1dc43c4879f0e92 0x14d43e3823b016a 0x1f1214cc7890f3e 0xd1c45f8535827a)) (q (w 0xe4413c82570686 0x1e7c3a487c90f66 0x1dc43c481ab0362 0x95c1c84d7b816a) (w 0x1f346bd82989aff 0xa666b087d310aa 0x15fc6c3c2771421 0x1f3c104856f04be))) (q (q (w 0x35f66be850f0a32 0x26c26c4c5970765 0x35f43e64d8b94e2 0x1f3c2c888729afb) (w 0x1c1c61581ff14e6 0xc4417683430cf6 0x1e243e58d7b0616 0x1dc411d87cd1afa)) (q (w 0x170a6bdc79f016a 0x144c234c5bf08d2 0x194432b86790d9e 0xbd26bec30f061a) (w 0xd0c1008d7d1afe 0x35ec3e8829b1856 0x1e243cf87490f92 0x8ec31480b50ee2))))))) (q (q (q (q (q (q (w 0x14645bd4d7b8c0a 0x35846bd82989aff 0x25ac23885e48533 0x1b3c25b84b5118e) (w 0xcec12f827b0cae 0xd740d9883316a6 0x25445f44b786b6 0x99412f801b04f6)) (q (w 0x1ecc41982f90676 0x231e1ae87490f92 0x14642e68d6d0a85 0x35b620585889ac3) (w 0x35843e785730ade 0x195c36382910676 0xd6c3a4835d0f92 0xf7c51182c29af7))) (q (q (w 0xd643e585191ac2 0x1e7c14c835f0e4e 0xb0e11d88550fa6 0x15cc1a4805f0479) (w 0xbdc16187cf0412 0x194433c81a71af6 0x6a40d881ab0326 0xd6c1ae85b3118e)) (q (w 0x1f4c42a84b70f9a 0x8ec31487c70532 0x1e7c3c480b50ee2 0x8f63d987c90e92) (w 0x116432982071aed 0x16fc2e185d70196 0x2bd42b842c38d4e 0x45c0be805f1a62)))) (q (q (q (w 0xd2406381050ca6 0x1b1c16185130412 0x194432b86670cf2 0x2d4c18a81b10326) (w 0x8f43e8829b05ee 0x1d243e487b3096e 0x18a405a87710f12 0xd6c1ae87c70476)) (q (w 0x21543e9879f0532 0x1b542c5851a80bf 0x17a45f4821109e6 0x11c426941058a66) (w 0x32c2e085e70f8a 0x81c19f801b0ca6 0x195c12f82630d9e 0xbec18783890326))) (q (q (w 0x4143e8829b16a6 0x1d243e487b30366 0xd6c1ae83590c52 0x6e302835f0e4e) (w 0x143c28c8c150f9d 0x8442bf84f30daa 0x32e3e685e917d2 0xbd41c48b431af9)) (q (w 0x1f12082c29b06ba 0xd2429a86530276 0x1b3c23485130412 0x64c32886570cf2) (w 0xa6c08281b10356 0x1ecc00d80cb0fa2 0xd6431487490f92 0xd7c393835b06ba))))) (q (q (q (q (w 0x1e7c14c805f0c0a 0x8ec05a87710f12 0x17e4a489008037 0xaea05ac20104bd) (w 0x17bc321410581c2 0x8f62c585ac8477 0x1f3a14cc47d0821 0x143c47242c39856)) (q (w 0x1f3c2c588e30c82 0x10461a481ff0412 0x2b3c41f8d5704e5 0x1b94393857f0146) (w 0x9dc11781770c6a 0x2bb43838835149a 0x6c3e3879f06c2 0x2e3c5ee8ae288b3))) (q (q (w 0x9dc1178291056e 0xfdc41a8a4d13ca 0x1e7c1b084590f9e 0x1f143e384df0036) (w 0x14cc00f44598fa6 0x1ac40fd840b1136 0x3a424c84b1025a 0x10ec22383b30a0e)) (q (w 0x16b450985ab0d2a 0x17842bf8af315f2 0x18d437287270bbe 0x9dc13e81770c66) (w 0x1f243d98835149a 0x2bb438387490f96 0x12de3e383610fa6 0x5b44b7809f1091)))) (q (q (q (w 0x1c1c08684b68a6b 0x1dc43e284df15da 0xd843e3801b08b2 0x11663e9879f0faa) (w 0x1f443e284df1369 0x179e26f87c4896f 0xd843e38459096d 0x11663e9879f0faa)) (q (w 0x14d2333c5191749 0x29340bf86e50d02 0xc1414887c509be 0x1f1c00d89eb021a) (w 0xc2c3cf87d506c2 0x1f4c22c83210e0e 0xd843e387d3096e 0x1d2a22cc79f0faa))) (q (q (w 0x1d2a25bc3270656 0x92c2bd46818ac2 0x166c53648c7847e 0x3042472c5ad0b5e) (w 0x29b64728a4d888e 0x265a571c0410181 0x15fc31a4af58556 0x292413b8a5f0b5a)) (q (w 0xd843e387c509be 0x1d2a608c79f0faa 0x1b946abc28d0516 0x358613b82610126) (w 0xd1c1a180cd13e9 0xa2c2408a6c93eb 0x1043a581310256 0xaac0a18849038a)))))) (q (q (q (q (q (w 0x4344f583050a6a 0x1c9c38386e5065a 0x30440bb817d02fe 0x6c22c87c70f96) (w 0x35ee0a18caa9aef 0x15ea0dcc1b914d1 0x34bc2d68a13165e 0x2ffa6bec2170b1e)) (q (w 0x73459c83031872 0x2b3c6bd816c97ff 0x15e26bdc10d0146 0x2e3c0ff86350afe) (w 0x1e7c1b08abd0a3a 0xc1414887c70bce 0xb0c00d832d021a 0xc14148879f06c2))) (q (q (w 0xb0e00d832d021a 0x1dc2515c08f1455 0x1b941968d7b0586 0x5f40bf87270e0e) (w 0x11646bb8c1102ee 0xb0e3e3801b0faa 0x1d2c66782831919 0x300222cc3250652)) (q (w 0x190255ecc8f107e 0x30462f88c0185ba 0x9ba0aac28702a9 0x323e1418217191e) (w 0x1d2c600c2e11801 0x35de3e5858b191e 0x30bc6c6cc0d12ad 0x363e3e387d30e0e)))) (q (q (q (w 0x173c182847713bd 0x146a4efc2ab0be2 0x364615583ff19ca 0x1d2c695c1bf1a55) (w 0x36446ae8bff177e 0x364e28885c29b23 0x1b9419284411a61 0x6c3e382891aba)) (q (w 0x31cc0e6851a9a63 0x304616a8c1107fe 0x16b46caca1307b1 0x1d2c0ee8c8d1b2f) (w 0x5546bb87cb1822 0x11646c74c118036 0x116600d8d311822 0x88c0e6851d11c5))) (q (q (w 0xfc65589df124a 0x323c1438d5d1936 0x24963e5858b157a 0xe5c286827712cd) (w 0x16fc2a586090c0e 0x6a43e685110a72 0xc141838b390522 0x36443e88d8f021a)) (q (w 0x6c3e389250f9e 0x116616184590fa6 0x18641c2871d0e4d 0x35740ee85ab1426) (w 0x1e7c1858327096e 0x286439341dd8036 0x188c26c8a230932 0x2a042fb803f0abe))))) (q (q (q (w 0x249600d87cb1aba 0x191a4b3c3590729 0x14241ca84d906b2 0x17dc2d186230932) (w 0x6c13b8d5d1502 0x14e40d48c7293bf 0x144428484d90c7e 0x152c31187d10932)) (q (w 0x146c54085f71352 0x1f3c00d8bff0f9a 0x2c0c15b8462957b 0x17a42e6867b0b96) (w 0x14e42cc897e9823 0x14440d481bf0e96 0x2af460887d11592 0x6c5ff87cd0a36))) (w 0x15846564abd8f9e 0x24942d5883f1afa 0x6c3e387cb0b16 0x107f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,9135377725378476221837874714749569226125850320910),(12,653661658964874032559232786446),(13,12483739734),(14,16949685320931284596141119062757670946),(15,12027736550504988753992),(23,101167351849095),(28,8560329705972183711912),(31,139103993299125),(45,2150183033198864495656684560629826),(47,129757875871910),(48,247610677466957843638193053736),(53,792729753094414482),(68,9334975841487306236045),(70,1067447680156934282),(72,56630217678855),(87,14295900304),(89,941344690694856838),(90,265738769448411174),(101,5132066197312616961117213856063535),(107,846779546229465235),(122,702608824829607968),(124,8117544790661948219532),(130,950361788171845811),(170,1139512972722692265),(184,1425454),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(211,194621209362531),(220,9187041551993266470944),(221,10847144907794660253702),(222,14027382918),(226,100616656593031),(228,1121530463540412625),(233,819750800968704134),(234,1035927981531660455),(235,1035923583082487942),(236,1035927981128999046),(238,76473745406945249918107680),(240,108807751447820059793752134),(249,900817241917956230),(257,2170465435547780508135207559380998),(263,163425616307353245215308726278),(264,1139547611231649980),(270,56630755123222),(275,837765199746654346),(276,1053937981860438154),(277,1053944578930204810),(279,5771632657),(281,134702322532448),(284,436899197002973213),(285,1139544311153205436),(286,139103993200816),(332,1026942225639669936),(336,14757656497436332810258),(337,282280554095039643588122443794),(338,11289920815357093109778),(340,828762948898046099),(349,837769598330101906),(350,1089973376620331187),(351,1089971177462849682),(352,1089973376486105234),(353,16912957526),(357,7545932871587363591546438876299346),(359,16617053857906804222971012032785301525),(394,544965794837422121),(433,562982392705753130),(449,138551150198940),(450,9335151509361906786461),(466,14794739153262386675778),(477,73450729886136926427553966),(480,391843957598208019),(481,836885249695074570996701364298),(488,13282196221657587449894),(492,9335115476167445512380),(495,127008761258150),(510,7674768884196946591880),(511,1139544311555596466),(520,626454483635062785630267629594),(521,4280162589091381600311),(525,129207784546474),(553,1103485275349622938),(556,1116994973914021920),(557,15839338695),(558,102158438020457321854566470),(564,112434676557185976996626482),(567,616567590478671111846506766396),(569,20771621605571397517263396546982158362),(572,7859263338288086687922),(603,1121498024323154006),(609,16644776088),(610,20605488388510002600252167781001789506),(637,16913244316),(638,133605831188693),(649,194620672491619),(650,194621209395299),(651,16242262243),(653,15705358563),(654,16242229475),(655,136355885326525),(666,693636815786221654),(679,544992186337779753),(680,136901546647641),(681,1621361843598065704),(691,623996741945458425264772317352),(706,1639378441399517228),(707,16711983320),(708,1639378441399271468),(719,1135037413930401964),(722,463919145969704985),(723,8597223194671170576526),(738,6494033123002691993736),(753,13724918087124272185396),(754,13724936101522781667380),(755,68725987057750),(766,1135043461982863540),(767,1117027414004367540),(768,9298262511619103187123),(769,1135043461982617780),(773,122408351372412926619615298),(797,122408203798455938494070850),(804,14351864145614343323654),(805,1062978719844016273),(806,14499438098204019736582),(807,14647012050793696149510),(808,14315123789751604543522),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,130303873360038),(813,3350793),(815,3186959),(816,3186967),(819,1094503917570801798),(820,3350807),(822,3350811),(823,3318049),(824,14499591230488700059682),(825,14647165183078376472610),(826,14794739135668052885538),(827,14499591248083033849922),(828,3187043),(829,1139547611231617208),(830,3186983),(831,8966176068551625236614),(832,1121524412400894038),(833,8929251051358054056050),(834,14352080331592878678034),(835,9187519004480590168217),(836,11326598117525976858630),(838,11695686131284848214050),(839,3350845),(840,1035908187906162790),(841,2028448957264014187361744988487686),(842,3187015),(843,14647165200672710262850),(844,3252579),(845,8707921660860506628166),(846,15052993570294320398402),(847,3285347),(848,139104597278925),(850,3187027),(851,3318099),(853,1139514620849135702),(854,2515266406971510306941989988876316),(855,3318109),(856,14942313105852063088706),(857,1089951383434608754),(858,702641815480746012),(859,1116972981198831736),(866,269902968788159846498022473772),(868,1053922586415644778),(870,819754099772031030),(872,481941791085092944),(873,562999985160208413),(874,134156727894228),(877,1026919683100868776),(878,15089999657227509891106),(894,684627416971264024),(910,32439351377949),(911,139104597016749),(925,563013181447299101),(926,136905037242576),(928,819735405792378934),(930,837749804301860922),(933,98967590600790),(935,80273610948698),(937,80273610948704),(938,125903880405126),(940,58830046847058),(942,121509995192496),(944,601709892007830704716929941672),(946,2454431560583041301546289728946210),(948,1135006073687965820),(949,8670987639222433071242),(950,117269494126185788209430562),(955,98410049232934),(956,517970588104065111),(957,20771215838526198904225245767401553926),(958,1103507267192979656),(960,6241755206),(961,1121524411998199942),(1037,125359158403281),(1038,1094503917638443206),(1039,100617260703894),(1040,1026940026280878283),(1041,1058448728514674830),(1042,463901001410535466),(1043,103366643630123),(1044,828762948495417479),(1045,121502545084448),(1046,6752310054181652938822),(1047,481917598943272974),(1048,1094477525801844870),(1049,66524144877606),(1050,68723436617776),(1051,9298276039463032791218),(1052,109962371203209),(1053,127555094290541),(1054,1062978716085379211),(1055,76473745627622182019784790),(1056,837771247731761298),(1057,139104596893867),(1058,139103993397456),(1059,1139547611231568050),(1060,80273610948694),(1061,1134987379708313724),(1062,2028448957264014187371642338213922),(1063,1040432131049119914),(1064,7822338331537795268742),(1065,16980418780),(1066,136351656362041),(1067,1040432131183337622),(1068,136351656386614),(1069,9187573042176412975271),(1070,136351656443961),(1071,14315123807345938333762),(1072,16980418748),(1073,133606032556210),(1074,16309330098),(1075,103366643826827),(1076,136347227299896),(1077,6899852479376994861102),(1078,102814740168794),(1079,1058448728581857446),(1080,1139547611231699122),(1081,1094504467595583658),(1082,1135044010932404326),(1083,517964540790104090),(1084,1139547611231748312),(1085,136904834859094),(1086,139101979672721),(1087,127006881996969),(1088,1044962120432017583),(1089,1040432130981970062),(1090,1035891143059628115),(1091,1089997560506671187),(1092,138548934582331),(1093,68722698223645),(1094,1089973374874959933),(1095,9335174032309725266120),(1096,121508115734677),(1097,1053905541636317280),(1098,116560246309013),(1099,102816149790859),(1100,114361021833383),(1101,9150648036531136495784),(1102,16711983288),(1103,102816686727315),(1104,842274297670213779),(1105,14564270256),(1106,122407429021691294629068866),(1107,16912711773),(1108,129206173802669),(1109,4612167953619255418909),(1110,30789479956497),(1111,792727552393306248),(1112,74962108728774972057002160),(1113,11812053097),(1114,136351858475181),(1115,833263249520951440),(1116,1035927975893524519),(1117,103366642786347),(1118,102816753819802),(1119,16616688732438838669006218255830958086),(1120,2028404384168011861222355525255174),(1121,128101225758776),(1122,544998782736703544),(1123,129206173704365),(1124,91816133935174),(1125,55617229232785142051913864),(1126,977373487780929670),(1127,563016481592983602),(1128,8633913992245169733770),(1129,136349642858551),(1130,9150422825756194070571),(1131,129756332138641),(1132,463924642386993199),(1133,129207784136843),(1134,129756063727760),(1135,129207784038539),(1136,66524144861216),(1137,139103993348266),(1138,9187505485984589807789),(1139,9335043359741414146080),(1140,139104597401820),(1141,78618302996522),(1142,517967838720778295),(1143,1117027414004408500),(1144,139102986403957),(1145,139100838338653),(1146,139104060407989),(1147,103915594293390),(1148,96218677321870),(1149,517946946456313882),(1150,486447588594638895),(1151,139102986403949),(1152,129757875929289),(1153,129206576324753),(1154,9150688575525389566132),(1155,282280555275775397087943393307),(1156,128100017651782),(1157,128101225529400),(1158,936845487637200952),(1159,91812979466262),(1160,1026942225639629000),(1161,9150648036531136757960),(1162,134704738697353),(1163,851282596235452572),(1164,100616455241779),(1165,136351858401432),(1166,1026942225236984008),(1167,1135044011537137865),(1168,544999332425170969),(1169,102814672379947),(1171,1035943925054292115),(1172,9298280542513307254996),(1173,73446708122085549928800294),(1174,1094477526070509718),(1175,136905573728361),(1176,1094477526070542490),(1177,139104060383445),(1178,1139547611231781084),(1179,1035875196986581031),(1180,85767678812187),(1181,14564253830),(1182,136905573990569),(1183,110016824859400576166346795),(1184,1094498968359362743),(1185,563016481593032760),(1186,563003285842837578),(1187,247615514018863101733507317766),(1188,127007620407462),(1189,1099011915513651410),(1190,68723235094557),(1191,100063276326966),(1192,136904701509808),(1193,2028466291749516060052333485178886),(1194,11812020305),(1195,936815248852385817),(1196,58830449500202),(1197,69823878608786598065922194),(1198,1044954424790089901),(1199,134702725243050),(1200,563003285842771994),(1201,563009333223628833),(1202,53332220125216),(1203,12683968544),(1204,14026358854),(1205,53332488683545),(1206,98410049232918),(1207,84672462856331),(1208,1121530462130856089),(1209,15839133777),(1210,10335993871),(1211,6510280721),(1212,8966176068551893532811),(1213,436896997308817433),(1214,70729097265498520043225259),(1215,15839133801),(1216,436896998114123801),(1217,98414009008210),(1218,8633918497494601515146),(1219,563003285641101341),(1220,436899197539844125),(1221,563003285842886688),(1222,139104865837273),(1223,127008761110697),(1224,123314123386402266510065730),(1225,1121523865061089449),(1226,623997044176904320623836528812),(1227,8486331036855090659496),(1228,414381198463688733),(1229,56630755123282),(1230,950360688727310483),(1231,824256049930616982),(1232,1121523865060974759),(1233,1121523315976634537),(1234,1121529911972389045),(1235,1121523315976364201),(1236,1121529913046130869),(1237,1094503917638443208),(1238,127558852821192),(1239,127007015641187),(1240,136905574113496),(1241,990895284665163924),(1242,563016481593065532),(1243,623996742166823858302160109778),(1244,129756130836625),(1245,914281307998478365),(1246,101167352135815),(1247,129758144512204),(1248,4612231017760484450392),(1249,130307362480202),(1250,601692660903840130614291816495),(1251,129758143471691),(1252,1094504467595583709),(1253,121509726724252),(1254,133605831123122),(1255,1135035764528775372),(1256,103366643826845),(1257,8744598960837414461610),(1258,1121529913381945557),(1259,1121529912375042229),(1260,124806851911818),(1261,134156726853715),(1262,8929066404872709161106),(1263,5132066180085276547768283900330016),(1264,1040432681274515591),(1265,123616539322239865447612450),(1266,73448811145482248806547516),(1267,102265051635847),(1268,85218258731082),(1269,133603012305043),(1270,75264635322574957228515506),(1271,11878760480),(1272,9187518933553767743520),(1273,8634112104443983560718),(1274,2312442300960211771139970346336296),(1275,8117526762517462991001),(1276,68725718564893),(1277,837768498281513018),(1278,2028466291749552949036331521163270),(1279,134705409056850),(1280,297137347420983308888509530152),(1281,1765468785135386664),(1282,259998239548003133278107533346),(1283,136904701657288),(1284,129208186962093),(1285,136903694680181),(1286,9187451394952519974969),(1287,57181517660247),(1288,136905037242544),(1289,15839338672),(1290,103366642786331),(1291,1062978719844114637),(1292,53332488683549),(1293,15839592529),(1294,14564253847),(1295,11878727712),(1296,53330340937753),(1297,1139536064882999453),(1298,9335115476166841434269),(1299,1121529913046376658),(1300,13466573562360965169186),(1301,10066550799),(1302,122105197364106410166902818),(1303,124802355322930),(1304,269902968788123804504984715298),(1305,117570471157442691406618630),(1306,13959536745),(1307,1139539913844588713),(1308,1139539913643598028),(1309,1121529911972421813),(1310,73450951463264431780536494),(1311,48384350699527),(1312,139104597401693),(1313,1094478076094660755),(1314,846779545692643467),(1315,1058449279075721355),(1316,68723436552224),(1317,127557308981417),(1318,125358554357905),(1319,400868201162473546),(1320,1058449279075852442),(1321,2028466291749552949036883760136210),(1322,134698295296056),(1323,1139543762403983561),(1324,1094477526137757862),(1325,2515308503280075497716417898545186),(1326,12415631392),(1327,114905475416096),(1328,8929061901822569136274),(1329,1089998115900416135),(1330,136905573728345),(1331,136905572950073),(1332,9187577480348923559968),(1333,4611951761045194137642),(1334,9187505485982442299537),(1335,563003285574426704),(1336,127558852821209),(1337,1121521666105114777),(1338,76171514204269013838307544),(1339,1121523315305275561),(1340,16644776141),(1341,851282596369686674),(1342,68723436617760),(1343,1121530463204597941),(1344,1139547610493149365),(1345,1139539913106481325),(1346,1139547609687875765),(1347,73146948904729977818603690),(1348,8929070911221921120426),(1349,68915671624569631903293594),(1350,842273746773524627),(1351,129758144053347),(1352,8966176069101918019757),(1353,842273747780214938),(1354,9529679895),(1355,1139547610694746281),(1356,7969822195092963901585),(1357,1094477525197996179),(1358,544988887064903712),(1359,1094478076094898330),(1360,1121523315305160857),(1361,13060808273374600577066),(1362,123617129618052972596756514),(1363,1062977069368320145),(1364,127557107556497),(1365,579425760714622238660811366566),(1366,139104597278893),(1367,517963990832963606),(1368,517963990832963654),(1369,544992735422455841),(1370,8965964399367460831366),(1371,1139547609419415733),(1372,1139547609687883957),(1373,76473745668182069678473425),(1374,42041886266101433971883058929659985952),(1375,1116992768917864480),(1376,1139544312226742453),(1377,9335174018565091754189),(1378,1135041812513890484),(1379,1121523863249158325),(1380,8929061902373466046630),(1381,122407687177019236001398790),(1382,414381199000559645),(1383,86321931640974),(1384,68613440138143526198296711),(1385,57128644878783260614418486),(1386,9135411188751258165245873797788206449078548275226),(1387,819741454247182390),(1388,94011465785358),(1389,1116992766971658265),(1390,1058448728716075162),(1391,770207355635908746),(1392,1094503917571096746),(1393,7674638252319962153095),(1394,58830046847002),(1395,53332488224785),(1396,1058448728715903115),(1397,8928908745346887942176),(1398,66526963531801),(1399,20771641853318679109685450570840948768),(1400,68725651185696),(1401,14315123789751940145186),(1402,73450729872625577655386280),(1403,32439150051353),(1404,14905419600110645796898),(1405,851283146058317978),(1406,102816485294234),(1407,1049465169229701254),(1408,436899197137166362),(1409,133605831155925),(1410,792729752825897095),(1411,941364485729689775),(1412,96218677125262),(1413,1058449279075868826),(1414,1094503917571219669),(1415,96218878656654),(1416,14564352146),(1417,1139544860908757171),(1418,96218408689806),(1419,1044962122311000233),(1420,129207784259722),(1421,1121529913046163637),(1422,70729097265498520043225243),(1423,1040428282691272873),(1424,103366643761299),(1425,129756332269741),(1426,66498447057536491931697290),(1427,544988887400448073),(1428,1103514961828012178),(1429,6899847980174138949714),(1430,1117022465396433069),(1431,114912589840528),(1432,1135011021960126620),(1433,98416425255046),(1434,8966135548799832473746),(1435,8929066404873044705419),(1436,1040432681274695830),(1437,788210208669253766),(1438,127555161399467),(1439,8523413684433464967302),(1440,83569394008097),(1441,481917598943272998),(1442,32438814482449),(1443,124801751007274),(1444,1040450824424702118),(1445,130306960687260),(1446,1139544860371943580),(1447,842274297670402223),(1448,15369437304),(1449,517946396499173414),(1450,1139540460714762419),(1451,29922832695026112912244742),(1452,2213875028714240466983),(1453,18136064262251954406039599),(1454,127008760782983),(1455,100615448510550),(1456,100065759912075),(1457,94017841135663),(1458,101167352037514),(1459,1035927976296177703),(1460,1098993769745629280),(1461,136904701657254),(1462,84122774093914),(1463,1139531665762648237),(1464,9187577545770603921478),(1465,1053905541636317274),(1466,522480785875066930),(1467,136905037054153),(1468,1139547611231699156),(1469,9335174031210683580598),(1470,56630687957006),(1471,463901001410535438),(1472,85770296361021),(1473,1121530463204548777),(1474,9187577560622870315190),(1475,129207784284330),(1476,8523413685532976595083),(1477,69823804929912089393676462),(1478,129207784399021),(1479,68723436568618),(1480,103366643761291),(1481,8412526042313250930856),(1482,846779546095444138),(1483,846779546095444141),(1484,9335169527061300076717),(1485,824256600088977543),(1486,1135035764528513196),(1487,99517547561103),(1488,96218878623890),(1489,102816283992218),(1490,127008760971398),(1491,8670987630975558983850),(1492,1094503917638443174),(1493,102816753819818),(1494,1099011912359174291),(1495,101716571013289),(1496,127008760971335),(1497,76473487157030168680571050),(1498,14832787602),(1499,1099011914573693074),(1500,9335151513209392218258),(1501,6862977020473640075402),(1502,788223954242453654),(1503,1139547060603052205),(1504,842269349196808334),(1505,1134992874514653275),(1506,85221144526906),(1507,6752310054184538947718),(1508,70729023428980979902275750),(1509,1116976276981891161),(1510,833266548525547670),(1511,837755298839748666),(1512,6715317457704702402614),(1513,139103993397424),(1514,8486335539904828006570),(1515,2535600817310809674953263623241762),(1516,58829979648070),(1517,58829979648014),(1518,96217066496016),(1519,68915745429565822809120915),(1520,53332219789329),(1521,73146948904731627220058258),(1522,846779545893945483),(1523,138548934877277),(1524,1139547611231781052),(1525,53199082445646305766228104),(1526,828755250638954631),(1527,247615514129579596624601300998),(1528,102814606057614),(1529,56825859908998741122744458),(1530,1058470169796796554),(1531,1058470170803527855),(1532,1058448729185837225),(1533,1040455770549117063),(1534,792729753027223687),(1535,1040432681274704047),(1536,139104060121269),(1537,1139547610761617589),(1538,129207784300717),(1539,1053944579802652841),(1540,134705611301043),(1541,7969898747490334834833),(1542,114905475383328),(1543,139104597401788),(1544,9335174031210079256759),(1545,1139544860908757149),(1546,486447590205251631),(1547,1094503917571219657),(1548,1121523315976249510),(1549,76171477315281164491440278),(1550,139104060145757),(1551,53330005327897),(1552,517972787932479526),(1553,828762946549137542),(1554,10201538649),(1555,136349643120727),(1556,84122774093878),(1557,481918149437308975),(1558,57181517570086),(1559,16644243545),(1560,1135035757280059467),(1561,1103483076057931942),(1562,1053925882802675799),(1563,1089954680358510679),(1564,96768768655499),(1565,76472675504789025985822864),(1566,128104850071694),(1567,1135044010999939241),(1568,103366643851411),(1569,127555698098265),(1570,70730536080009972552138919),(1571,16711983256),(1572,6936818041062713122950),(1573,1139539913106628796),(1574,436899196600295450),(1575,9187582055974079889589),(1576,7969822201690302128264),(1577,9335156008563756302517),(1578,53330340872221),(1579,53330273763357),(1580,9187397382547679944840),(1581,129204361732238),(1582,32438814507037),(1583,74961998034774438123348116),(1584,977396031527518352),(1585,14564303000),(1586,68725987016733),(1587,9298276039463032750258),(1588,73146875099735434166681735),(1589,2028466291749516055548733857873926),(1590,517972787999858726),(1591,1134986279256858705),(1592,702640713217220636),(1593,8744810635517526139046),(1594,29319808829440773958754374),(1595,579418809391159452893722058894),(1596,101167352160403),(1597,129204428841065),(1598,14027415690),(1599,8634121163876014088358),(1600,851281496925184150),(1601,15772459234),(1602,1925349),(1603,599232499111751435999570624679),(1604,1876144),(1605,1135033558256771143),(1608,1094498966211616915),(1609,133602945056915),(1610,1099011915446534322),(1611,792729752087707787),(1612,824252750187544710),(1613,8412544060559849750675),(1614,96768768524427),(1615,648571678896660496),(1616,134156727894237),(1617,71335294344893546842390699),(1618,8707921672960638042284),(1619,73146875104243433854083241),(1620,136905574113464),(1621,828762948495360138),(1623,9187523484988258820246),(1624,564555066033151200969620537478),(1625,9150611980242568675448),(1626,1116991675178483832),(1627,63228361768982),(1628,133047350132758),(1629,1135040155125456982),(1630,1135035764528775309),(1631,10335928343),(1632,1058442681200779430),(1633,1049431082355728518),(1634,1058473471016042667),(1635,76171477315281164759933111),(1636,139102986404013),(1637,5111781311830583955540573393682601),(1638,522480785270988887),(1639,9335169527058145902765),(1640,1067456478330634413),(1641,76171477310752275358351477),(1642,124806650757288),(1643,8412557571359201657000),(1644,68915413320611904489603206),(1645,1094478076094898346),(1646,1094477526137757831),(1647,9335169527061367193780),(1648,1139547609755197624),(1649,136903225057464),(1650,1040432681274720431),(1651,69823878640316744065187990),(1652,1040455771018829958),(1653,73448811145479500027363354),(1654,56631426211878),(1655,76171514217785310546690228),(1656,9298280542513306992820),(1657,517946396499173398),(1658,8375664084311025746090),(1659,1121521114201645228),(1660,1139513522210095258),(1661,810742502202212376),(1662,1053941280395296874),(1663,824254950418882710),(1664,8412526040113959207050),(1665,9335174025160282276016),(1666,9187519004478308466856),(1667,1139547611231748280),(1668,1035930176594837562),(1669,7181434955),(1670,569507430690109531080629567622),(1671,9335174025709970989229),(1672,1121531013228863664),(1673,702641815480746077),(1674,98967590600800),(1675,66498447197157976588845200),(1676,70729023428980979902038154),(1677,5681844900173059579942),(1678,564555065922452710034360025104),(1679,9150620988537844391975),(1680,96218677297287),(1681,1139544311555645621),(1682,265742617134940179),(1683,136904701247597),(1684,14905496164052754554914),(1685,828762948562706601),(1686,134702725259445),(1687,11745443985),(1689,792729753027199111),(1690,76170148901971942800785553),(1691,842258350858829885),(1692,7181353035),(1693,84672664158343),(1694,96217603448967),(1695,1058449279075877039),(1696,810745251450986582),(1697,123315045737123898500644930),(1698,66526963638304),(1699,6863017558368784269427),(1700,127558852821201),(1701,6899789433930282745942),(1702,698126668229468234),(1703,9335174027911678468249),(1704,1058442681200525451),(1705,127008760971407),(1706,788210208736362582),(1707,98967925956694),(1708,1121523315976298665),(1709,9187573052624927580329),(1710,98967926202454),(1711,97315168149560),(1712,810745245477494826),(1713,133605830836370),(1714,9335079425377979179165),(1715,75264598429087359028109457),(1716,6457126122406921297970),(1717,139100838273117),(1718,1639378441399263276),(1719,13490323593),(1720,53332421484576),(1721,57128423454842468250599568),(1722,1049465169229701263),(1724,436899197137412125),(1725,6789226074074728571025),(1727,9335174031210683621558),(1728,32989040082969),(1729,10201251873),(1730,139103992938601),(1731,136905037242417),(1732,1139541013155184840),(1733,1121530463204991202),(1734,544988887131619353),(1735,136349643096096),(1737,517972787932577842),(1738,9335115476167445414064),(1739,1139540463399174320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076481,get4 s2076481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77441f89df1579 0x77616187c708b2 0x341c10883e91445 0x7743b844598cf6) (w 0x20fe1858a1e83bb 0x1f2c41f88b117a5 0x91c667483f8b16 0x7c451e88b18e96)) (q (w 0xe4a492c58b1802 0x284c1ec89df86b2 0x162c41f8925047a 0x20fe18582550f96) (w 0x24960ce8af50035 0x249428e8ca311c5 0x162c41f82550342 0x1912492c1dd0586))) (q (q (w 0x10ec4b38abd9056 0x1f1c3a581f5108a 0x2bd613b82c30b16 0x238c38f85c7132d) (w 0x2bd40cd823f048e 0x6c0ee82c304aa 0x1b9413e896695eb 0x23a42f783b3088e)) (q (w 0x66c1ec837f1446 0x2bd411e889b1426 0xb0c2c5883f0f96 0x333a57ac92503ba) (w 0x15dc03a82270482 0x249457a851d11c6 0xb0c2c581dd04aa 0x2bd615583fe924b)))) (q (q (q (w 0x3d63e58a2301e9 0x3d4646c4491201 0x3d62c58277051e 0x136407a8a5f0479) (w 0x1e7c0ce81a1007e 0xb0c0ee82550f8e 0x1d2c12083d881eb 0x21cc11e8a371426)) (q (w 0x28f62c587cb147a 0x28f400d883f194d 0x95451e88b104aa 0x238c29f8ac89163) (w 0x284c3a583d90482 0x22c411e8bd3146e 0x162c49280f5147a 0x20fc12a801b0f96))) (q (q (w 0xfba07ac2c303ba 0x158c026843b0932 0x1d2c285850908b6 0x19142f884d91446) (w 0x302026c7cb0c82 0xa3402481fd0b42 0x6a402680930dca 0x97c3938359011e)) (q (w 0x82462e8395105e 0xfbe00d83290f3e 0x179241fc9f50725 0x22c6308861508da) (w 0xfdc1fa84ad09e1 0x16bc21d850b0a1a 0x15fc2b888b10a96 0x195c02686af0d9e))))) (q (q (q (q (w 0xd6c1c4872715f2 0x9e441f835906be 0x1d2c0ed83ef04ee 0x6c17587490f92) (w 0x16cc3cf82090c52 0x76e04986e4809b 0x226c13b828b105e 0x1e7c3e5819b0b32)) (q (w 0x6c57a804c87df 0xfd65148588809b 0xe5c1ae835b063e 0xee434b44f1872a) (w 0xecc361853708ce 0x1b942c4854b088e 0x9e42d585ad1426 0x102c278827704fa))) (q (q (w 0x144460a85730afe 0x363c1f7804d0fa2 0x1d243e587c90f66 0x1f3410487d30c52) (w 0x1f3c28d87c70f3e 0x30546b68572809b 0xe5c18f801c87df 0x1f241ca835d06b6)) (q (w 0x1f4c00d82eb0e92 0x76299879f0412 0xd0c1a381370545 0x1f24162837b0e4e) (w 0x1e7c104801b05d6 0x143c60a41378b66 0x71c2d585430afe 0x11242d744f18ab2)))) (q (q (q (w 0x165c48e46af8aae 0x4dc2e786410c86 0x13c43a582ab0be2 0x1abc00d879f0f96) (w 0x165c2f783b2826f 0x1c9c51186450c86 0x20fe3e5835906be 0x1f1449c84d915c9)) (q (w 0xdf41d985ef0c7e 0x16642d683d9088e 0x1e7c3e5883f026e 0x24e43cf41378d5e) (w 0x288c0738160907f 0x1d2c09a883f0d56 0x6c3e584f1068e 0x22c6357879f0412))) (q (q (w 0xecc14885fb05d1 0x59409a80870822 0x1e7c19280e702c2 0x10463e58a230036) (w 0xd64355883f068d 0x288c0b1491d8f3e 0x22c409a883f010a 0x1e7c10487cb068e)) (q (w 0x121c2ff483f8d5e 0x1664042838502ca 0x1c9c51184110e96 0x263c48e883f06be) (w 0x4dc3e885171b1e 0x9ec13c86e50d5e 0x1f2c00e827704fa 0x1e7c3e782090036)))))) (q (q (q (q (q (w 0x77416180f5009a 0x162c4b38be8803b 0x1c9c11f8d64809b 0x1d41ac835f044e) (w 0x14744718577072a 0x162c3cf87cb009a 0x1f1411c8726809b 0x10ec2b083d90d56)) (q (w 0x9dc11e8bd31426 0x9543e5858b009a 0x116438f84b6809b 0xfd207ac7cb0bd2) (w 0x15cc12f840b035a 0x3d43e88511182a 0xd741af835b0e4e 0x1d243e4839506b2))) (q (q (w 0x1e7c10486290036 0x6c52e8c10826f 0x102c3638588835b 0xa5c60a85730cae) (w 0x6b43e885111856 0x82431487490f92 0x4dc13c827b0f3e 0x1f4428883ee835b)) (q (w 0x1c9c32b80f50d8e 0x6b41ac835f06b6 0x82409b827b04f2 0x1f3402687cf0a36) (w 0x6c3cf87490f92 0x20842bd404d8c52 0x358425b81ff0c4a 0x17d455e87cb048e)))) (q (q (q (w 0x21145e9843b1576 0x155454087cb0b16 0x1d2a07ac01b009a 0x9dc508859909e2) (w 0x1554540879f072a 0x26b209bc7cf0036 0x15043a5859908b6 0x1c9c0658517134e)) (q (w 0x3d409b835906be 0x13429985551502 0x7400d87c70f3e 0x14d200ec2c303ba) (w 0x12409580e502ae 0x13608686ab0652 0xc940e58d4104e5 0x5b40a18d7b1092))) (q (q (w 0x32e08680a3159e 0xa2c14685f10e95 0x288c509844914ae 0x1f2c2c586410c8a) (w 0xd2207ac01b009a 0x6a40b681351232 0x824417825f011e 0x39449380e2826f)) (q (w 0xd1c14881350a6a 0x1c9c09b838d1856 0x4340bf86e502ee 0x1f1c00d817d0e0e) (w 0x6b63b8879f0412 0xeca0eecc8d1449 0x4d42cb8a2313ee 0xe341a381dd0d5e))))) (q (q (q (q (w 0x8240d6813704ee 0x1e7c3e580f50f9e 0x32c3b8804d021a 0x5f4383817f0dca) (w 0x1f1c00d81770e4e 0x156c25e8624809b 0x14442b940cb865a 0xb0c026801c81eb)) (q (w 0x195c36083d0803b 0x6b61fb88fc809b 0x16aa113c1bf1591 0x175439c42c3932a) (w 0x20cc3cd43858e6a 0x102e189839287df 0xc4c39044118f36 0x12de123838688b7))) (q (q (w 0xa92278c98b0f15 0x137c3f142a58d12 0x84c5ce45899032 0x1aae13e88e08d13) (w 0x151a363c21f1489 0x14646b1483f876a 0x2c0078bc69163 0x262a47eccd70022)) (q (w 0x9041c349198946 0xd5248ec35306ae 0x249e1278925848a 0x125a49cc5610d99) (w 0x5c24cac399073a 0x23c0d4825b04e6 0x33415249a784ee 0x9fc1cb42a5830e)))) (q (q (q (w 0x14224fbc30f04ff 0x1a341b74a258932 0x28a61ba83528d1b 0x23622cac5950af5) (w 0x15841614a3d877a 0x37c5884a45851a 0x126443a862494af 0xdb42394abd8a12)) (q (w 0x29a61728a6888e7 0x1ca257aca730c45 0x28425e1cbc309de 0x9925e3c24f048e) (w 0x86c2ca4c1180ba 0x124c2a885c098bb 0x150a2a8c2f70616 0x2052646cca90b8e))) (q (q (w 0x128c37a4c8f88aa 0x2a72651cae70a12 0x2a72653c73718e2 0x329c277881918de) (w 0x15543c94ca39946 0x32b61f68050994f 0x62c4bc8ccb19a9 0x32324bcc3031ac6)) (q (w 0x157468a4c8d8aaa 0x34c628c8b1b0a86 0x35860b8827d0729 0x188423e83e90981) (w 0x137c3194d6d8c46 0x158414685ae9aef 0x35f614082709af7 0x234e4698adb0e01))))))) (q (q (q (q (q (q (w 0x32a4312847f0c01 0x11043734adb8aaa 0x6fc4cf82729b1f 0x34060078d009b23) (w 0x17dc6ccc32f0c45 0x8445a58be89b37 0x367649e8cd49697 0x288c1d985970c89)) (q (w 0x18942fa855f1b3f 0xdcc68a4da18c46 0xa3436d4da386ee 0x162c4084da58516) (w 0x36a62c586f09b4f 0x36ae26c88f10b81 0x36b6194832511f9 0xc12668c37719a1))) (q (q (w 0x9145434dad9b5a 0xef46104a878342 0xd426d8c1b31b5f 0xa342d5497d92fa) (w 0x1a0a6dac5611b67 0x34042bc46838ffa 0xddc5284db799aa 0x24961bb892494a3)) (q (w 0x146c6dcc59114e5 0x341c25d855d0daa 0xabc36d8331127a 0xafa6ddc52f0bd2) (w 0x165c0068a731b36 0x249429783550452 0x9f404982609b7b 0x370622a87589b7f)))) (q (q (q (w 0x2fa43f684d90fde 0xddc52889250c8a 0x37161bb8cc89b87 0x1b7a6e3cd4f1b69) (w 0x9f46e4c6f50626 0x7f26e5c3950726 0x347c024828d0ab2 0xbec65a830b0352)) (q (w 0x1e6414882af05ee 0x184c47985089b9b 0x3c0c583029b9f 0x249466f4dd18016) (w 0x21841a986db056a 0xec427c8852924b 0xddc49243b1875e 0x1a446d786c8924b))) (q (q (w 0x66c4924daf8d66 0x34c24380f0924b 0x1bdc26f86e681e3 0x375624388949ba7) (w 0xd5a229c37108a5 0x2be26ebc6db1a02 0x166468a4dd98d62 0x13e26edc7e91a9e)) (q (w 0x1a726eec5ad088e 0x3772274c4ed09d2 0x1c7c2cc8dc50906 0x1d643de44ed8516) (w 0x195a6eec39d0f6a 0x10f4426436786ce 0xad428c8c1a9bbf 0x378e6688dac9bc3))))) (q (q (q (q (w 0x135426780cf0c91 0x379604b8095085a 0xca41468899060d 0x379e66b8dac9133) (w 0x98a6f4c30b0c49 0xd6c4fb8261002e 0x5e13e83950a1a 0x28f24c8c49b1321)) (q (w 0x10ec5be4deb8a1e 0x1ea40d48c2c9bdb 0x366c2a585551592 0x37be19686250cf6) (w 0xd126f8c89d08b1 0x162c3994df38522 0xd641af888d17d2 0x33261be8cc89beb))) (q (q (w 0x29ca6fbca731b35 0x71c5644df9888e 0x14a4292860e9bf7 0x13a455283929bfb) (w 0x2a962868509087e 0x235e6ed88d71a29 0xe5c0d4830b060d 0x6b46d44dff84c6)) (q (w 0x136c3584da98afe 0x15543124e0189ba 0x358c43381909c07 0x1a42702c2b519ba) (w 0x992703c807148e 0x71c52c4e0983fe 0x14242c58c1c9c17 0x3402706c8590f2a)))) (q (q (q (w 0x1b6a707c35119a2 0x383e4308e0f150e 0x36da708c32f19a9 0x384e2c5823d0516) (w 0x383c6db821b1511 0x2a846cd8db79afe 0x10405d4e0f90c2 0x290c10c823f031a)) (q (w 0x290e1ba808506aa 0x2d2a70ac0870179 0x13525a5c67b0976 0x385e26e850b080e) (w 0xad466e81911ac5 0x386e27087349c33 0x25e26a5c1491a95 0x36b419481c50212))) (q (q (w 0xd4c295837519aa 0x25e654982b518ce 0x15e270ec08502c5 0x225270fc9270436) (w 0x2256098812b0902 0x38860078cd719f1 0x7f25f2c37517c9 0x20c2711c1a90ac2)) (q (w 0x350a712c353148e 0x4468e4d438dba 0xddc6eb4d1d8016 0xb6c36d4dd786e6) (w 0xc1c01588949c4f 0x1e6a4dec10f137a 0x34143484e299316 0x2c0088cd5001e)))))) (q (q (q (q (q (w 0x10470a8c589c57 0x313c3114e158332 0x313e62c8a730096 0x313a716c28b1411) (w 0x39c197815d010e 0x313c27a86429c5f 0x38c619785f706f6 0x189270ec37d1c39)) (q (w 0x38ce53983b30abe 0x4ca71ac5610c49 0x57c024808714e6 0xeca71bc0e50022) (w 0x1b6c4cb4e3981d2 0xcb444e80cb0aca 0x38f6073812a9c77 0xfb44cb83010261))) (q (q (w 0x188c2fa83b30196 0xcb444e8a730c4a 0xdf427a8b6e8197 0x188c71d888e87db) (w 0x22745398d9b0c4a 0x7bc564488f865a 0x62a5b7c6250cf6 0x2dbc564800f0016)) (q (w 0x374271dc89d0cf6 0x7bc6834dd18db6 0x49418283070582 0x7140ca808302be) (w 0xcb444e8e3b1ba2 0x7b4095408389ea 0x3940848011060e 0xdec0b040838106)))) (q (q (q (w 0x11645644e3b81ce 0x66c1be83ed0196 0x32e196889d0342 0xc1c005802b1c79) (w 0xc1a71fc10f038a 0x22740414e4183da 0x17ac5644083865a 0x12ec31286230f06)) (q (w 0xcb444e81a114da 0x1e8448c87ae9c87 0x1ec05d4e458f62 0x235646a88109c8f) (w 0xa440c982010685 0xc2c18d831f060a 0x8f42c5864a9c93 0x379c1948ce68c97))) (q (q (w 0x286e2a58a1a9c97 0xad46d683771521 0x13b66b284ec9c9b 0x77254cc3291531) (w 0x36b26c4c6af1b12 0xdf45f44e4f856a 0x39c0974e518b26 0x200454c8cb3064a)) (q (w 0x395656c83549ca7 0x345272bc359071a 0x8cc4824e598466 0x170447984d2920b) (w 0x80413048f388aa 0x9f46b386e89cb7 0xb0a72ec7e904ee 0xcb44f085551c86))))) (q (q (q (q (w 0x26c47168e5893c3 0x2ec2721c5551542 0x163c1294e598a1e 0x368c2768d1484a7) (w 0x397e3f48dc71b36 0x150a730c3ed0765 0x20d2731c1f903d6 0x27243224e6590ba)) (q (w 0x376c6ca88d69ccf 0x235e3f48d9b1b8e 0xc3c18680ff0405 0xa4417a82fb0407) (w 0x146c0d98d6304be 0x1ed43ec87c50fba 0x5dc2394d958fbe 0x4d40a28be70e52))) (q (q (w 0x3652239c7e50f6a 0x19fc18581a9191a 0x42c14882f705f6 0x5b41a9835501e6) (w 0x2fc4302809708e6 0x5b2646c5b3011e 0x2db60a28a4716da 0x1a1e2aa8a710d0d)) (q (w 0x1f7c28b8db10fba 0x222a6cac7e10f8a 0x39a63948ddb82ee 0x1f946468d9516da) (w 0x323604787a10f16 0x25b26cac0490255 0x5140b6835301e6 0x3194735c72912db)))) (q (q (q (w 0x1f943f183130946 0x39b63e287a10f16 0x178407f877b0721 0x1dee189861305ee) (w 0x32360478c8d1cd9 0x7fc1aa81451cd1 0x32343d087e504c2 0x4041014c8d82e2)) (q (w 0xd4414882fb05ea 0x1cca101c25f03fe 0x148c1aa8203028a 0xef412f853d03fe) (w 0x19ac09f4e698366 0x258422b864f8c9e 0x201c3ab83f70eb2 0x2a82736c4df1bba))) (q (q (w 0x1ec007815d024a 0x42c15f8b331486 0x5141a9816d1c5e 0x2fc437887330ff2) (w 0x7fc34c8aa2824b 0x4d409f83550cd6 0x1d644b0845508ae 0x39a4736812507ee)) (q (w 0x4966ed84df1bba 0x106c335c14d0805 0x143c1aa86998afa 0xef412f853d03fe) (w 0x34ec7034a438366 0x2a8e5f88731028a 0x346c0c881a91749 0xd4c0b682910216)))))))) (q (q (q (q (q (q (q (w 0x34ee5f88145148e 0x10b463584a10a0d 0x137c269896108ae 0x89408586b498d7) (w 0x31ac09a835502da 0x2a8c69d871b0e5a 0x24c09285691486 0x2fc46ed8095012e)) (q (w 0x33c3274125811e 0x137c6ed875912c2 0x1ecc3e780cf87ee 0x42c4244e078e92) (w 0x51452385351cd3 0x39b46ed87269cdb 0x25c04986e51c0e 0x23c5f88125012a))) (q (q (w 0x143c43a8542824b 0x9740d98573101a 0x200c1fb82030352 0xc2c55e4e078f86) (w 0x2f9c39c8177072e 0x204c521880d1a76 0x23c09287d51c0e 0x1e1c39f80ce824b)) (q (w 0x30a40b64abd8f36 0x1c82703c145148e 0x2af43ca8e071bb6 0x4943cd8095012e) (w 0x107c05e4125811e 0x58c074812309ee 0x42c3a2807b02ba 0x31ac567813502da)))) (q (q (q (w 0x24c6ed86e10e46 0x1d0c3d287b1012e 0x32340b88125003a 0x33c4084123811e) (w 0x346c17b81830626 0xd4c0b6829101e6 0x1cca092c4df1bba 0x4d40a2896107ee)) (q (w 0x4966ed8125157b 0xe1433fc10b0cfd 0x27041a9835502da 0x1cdc63584a3026a) (w 0x2a8c69d871b0e5a 0x25c09285691486 0xe160478ddb012a 0x25c70380cf0f29))) (q (q (w 0x1cfc3c38721012a 0x1b92737cddb011e 0x24c39381251cda 0x39bc1c28095012e) (w 0x4960478bf11bb6 0x23840bb896d0e71 0x49440c879b0626 0xc543bd4125811e)) (q (w 0x250c2f08c6b054a 0x25c25183131382 0x1e143d887af012a 0x743a1879d0f4a) (w 0x32340b88123024a 0x496085884a8247 0x2fc40a28a4702da 0x10b44a984d0854b))))) (q (q (q (q (w 0x142428584a1087a 0xcbc198800a870b 0x126421d81311206 0x134602085090a16) (w 0xd540b682250249 0x2af41aa412597e2 0x1dee6ed826103fe 0x11541f88ae10e69)) (q (w 0xd5409a84d312c2 0x98469d81ff0e4e 0x2dfc26f8ddb1546 0x42c712496d8ad2) (w 0x1dea523c14502da 0x5a472a496d92da 0x1c824b6c96d1547 0x376c3bd8abd9c0e))) (q (q (w 0x32340b8896d1546 0x21d441f496d8246 0x2dfc0d4880d0872 0x1f0c40183f70406) (w 0x142c2688c6e907f 0x5dc4258813100a 0x2f9c39c8167029a 0x204c5f882a5024a)) (q (w 0x2a8c3ea879b107e 0x1ce40a28e56824b 0xc4c47081770722 0x25b43cd81251032) (w 0x4960918c8d02e2 0x1eb2152c20b019d 0x134c1f8845515c2 0x1eb2268c4df12c2)))) (q (q (q (w 0x128c57087af0aa2 0x3344a2849307e2 0x174327845701fe 0x6c415287ab09a2) (w 0x376c130826303fe 0x1e143d88b7f0f52 0x49400e87430f3a 0x48e0b88c8d0246)) (q (w 0x4965dc85991b75 0x2daa268c5e917d2 0x6cc3ee84d10a2e 0x1f643e282030352) (w 0x3072268c7df0f6a 0x126453985090b22 0x218452187dd1c1e 0x13445b6872902ee))) (q (q (w 0x20fe3e2808f17e2 0x136424a842f0a0d 0xe5c0bb8e6a92db 0x5c441f87e30626) (w 0x2b64590483f811e 0x36ec1a844d189a2 0x2fa45bd85930aea 0x300c6dc8d9a9487)) (q (w 0x2b661988bec9547 0x86c4368c1d9a02 0x2db415f835106a6 0x36540544b6d97e2) (w 0x340400480d50662 0xd5452882bf044a 0x2db40b4816b06a6 0x21842688a431546)))))) (q (q (q (q (q (w 0x1ca40a28e5489a3 0x1f8c189839702ee 0x5c43c5883f09a2 0x5dc0bf86d889a3) (w 0x17a45f88124907f 0x249c6dd412597d2 0x2fa4092816906a6 0x19146de8352824b)) (q (w 0x1d6426b84d9026a 0x290e403888707ee 0x1ccc0bb84e10709 0x386a1c2c7f70eb6) (w 0xfdc26b84d508aa 0x294609a8145070a 0xd4c6de8c03057d 0x2fc404a809714a2))) (q (q (w 0x12ec27c4b6d811e 0x300c6cd8a85084a 0x32361aa8a89028a 0x36563e6887b0a85) (w 0x6a40d9826116da 0x6325b6c51704be 0x8940a28aa3183a 0x2a8c15f4c1d8436)) (q (w 0x2fc44308c1d06a6 0x34040a28ad8983b 0x86c0858aa302da 0x29cc5118c4a95b3) (w 0x23ac60e4c4b897a 0x49464681ff16da 0x23825b6c17109a2 0xc4c3094c1d82ee)))) (q (q (q (w 0x1cdc2e98db98946 0x135426c84e10c86 0x1c9a1c2c38507ee 0x25c1c287d3183a) (w 0x30743994385812a 0x238439b4c1d9022 0x10d426a850309c2 0x51460e838507ee)) (q (w 0x2d1c5d24385826a 0xc4c408880b07ee 0x97c17b81a90366 0x23c0b680f30216) (w 0xa440ff826103fe 0xe161c2835306aa 0x13e4022847d0259 0x164c21288910016))) (q (q (w 0x6442e386410c86 0x59c0a2814d1632 0xd441aa8b21055e 0x29e40964b4790c2) (w 0x3404322804509f2 0x17bc07885750322 0xd3c5dc8d630be2 0x86c112886102ce)) (q (w 0x19fc0b64bb9968e 0x2fc45238bb906a6 0x13445b68385168e 0x2d1c0ff88eb02e2) (w 0x2db40b884d1070a 0x11f402383b28cff 0x4bc0958191084a 0x2eac58c86410c86))))) (q (q (q (q (w 0x59c0a682d912be 0xd441aa8b211512 0x138443b404790c2 0x291e3e98737102a) (w 0x128c47982f3155d 0x23840bb87270e6a 0x4d40a28a4704be 0x291e085819885e7)) (q (w 0xbcc1a9816d057e 0x11c11281ff17e2 0x2d5466f42f3870a 0x7fc47582f296ab) (w 0x2db433f8385008e 0xafa179c4d102e2 0x1d641a984d9150a 0x1e5c4a7879514a2))) (q (q (w 0x89456c8740870b 0x25404b8bf1070a 0x32340ff8261011e 0x1e242688861024a) (w 0x13521c2c17105e6 0x19fe09a814517a2 0x5b432280f312d9 0x9842b8808f0afe)) (q (w 0xfdc33f835503fe 0x5140a58bb892db 0x2944475816c94a3 0x2d1c0ff82251852) (w 0x5dc0478abc91d7 0x11c0ff8e0d04c2 0x21644b6879511d6 0x13441798789070a)))) (q (q (q (w 0x276c3ac404782e2 0x8442bf84d90ada 0xbce1fb85e917d2 0x17dc1288d4f13f5) (w 0x4d4321864502c6 0x1d6426b84d9179e 0xfdc17987ad08aa 0xe163d087a70f56)) (q (w 0x16445398d9b1b39 0x17a45f48b7b0b26 0x16f44e384ce89a3 0x190432285d309b2) (w 0x13443d684550b16 0x23ae3d087a7070a 0x15c422b820b0c9d 0x13642bf875909aa))) (q (q (w 0x174c51f86430c82 0x1d0c3d5861307ee 0x303a4b6c7a10f3a 0x14f24e3c6130ba6) (w 0x271c4b649db8a1e 0xc4c251839702ee 0x743c288eb0f5e 0x11e0b88123008e)) (q (w 0x21b435988771091 0x5140a68be7137a 0x97c0ff8355026a 0x43470283070352) (w 0x2c62091c32d1142 0x65a528c9bd0322 0x25f428d814b03a2 0x24b460d835310ce))))))) (q (q (q (q (q (q (w 0x31ac3bd4abd856a 0x1ca439c871b0e5a 0x26f4185839702ee 0x1dee0a28135002a) (w 0x1d540c781971b59 0x212c6ed86b495b3 0x5140a5814d0ef6 0xd545b1816c8ef7)) (q (w 0x1c9c6ed87d4968f 0x2d1c0a2877b16c7 0x14ac6d6477b821a 0x2db654882b51836) (w 0x2dee39488770e69 0x376c28484a31031 0x5145f38b7b02ee 0x4345a34b7b826a))) (q (q (w 0x5145bd8b629773 0x4343bd8b6d1772 0x378c32241238246 0x23cc269829109b2) (w 0x21243bdc45510c2 0x5344de886d0d66 0x22845a38135028a 0x434091832d024a)) (q (w 0x7440c84b6382e2 0x52c6b18b6d8a36 0xad4496835310ce 0x26f41858dce96f7) (w 0x1ca43a784a302ee 0xfdc6264bb98fc6 0x1dec407873517a3 0x2f443934bb99772)))) (q (q (q (w 0x5345dc87c50f9e 0x2d1c09a81450296 0x48c5b1810d16f6 0xd3c5284bb982e2) (w 0xc144508145029a 0x2a447274a51821a 0xca45288b4697a3 0x2d8c5e88b991bce)) (q (w 0x48c430810d1772 0x25c131412382e2 0x6a45a3c25f054a 0x1d0c0b8832d060e) (w 0x1eac3d0810d0f3a 0x2d8e02381230f62 0x33c5dcc05704c1 0x128c51f84d5054a))) (q (q (w 0x1ec426f8b630f5e 0x5c43ce8743003a 0x48c3d087ab07ee 0xc2c71f4b63808e) (w 0x50c4b685990e8a 0x2f3c27086450282 0x1e9c09a84d509b2 0x128c3d087ab07ee)) (q (w 0x82c4a9875892db 0x9841db843d0a06 0x23c6ff8439086a 0x128c51f896d02da) (w 0xfdc5b183850f5e 0x1e943a1801d0f56 0x11c09187a1021a 0x4d4635496d82e2))))) (q (q (q (q (w 0x98c047809702da 0xcb418381a916c7 0x1ec408687a50e86 0x240c4fd4c1d8f42) (w 0xc1c21d8329064a 0x5fc0d485070dc2 0x1ebc7228b630946 0x1d0c3d884df183a)) (q (w 0x30763d0810d0f4a 0x19142bd84bd1221 0x97c0ff858b1bde 0xcb418381a90f4e) (w 0xb6c4488974989b 0x1904322812f04c6 0xc1c2c5898d0352 0x4344e3830b060a))) (q (q (w 0x31343d784a30f5e 0x744b68c1d021a 0x11e0b880470246 0xa940678bb912c1) (w 0x33e1fb8b470362 0x13642808a550c85 0x14e40ff8a8e8247 0x97a152c1b304be)) (q (w 0x2c9a448c8331176 0x255428348bb887e 0x25b66e781230c2a 0x2a3e18989c78946) (w 0x188a593c3311c69 0x26e25a3c32f0bda 0x1b443774bb98b1a 0x9142d68a110876)))) (q (q (q (w 0x28ec1a983550db6 0x1d644b0844d026a 0x1b9c3788dd307ee 0x14ea60ecc3f1912) (w 0xef436d824512fe 0x1f741a983550366 0x142a626cc8908e6 0x16ac21d857f12c6)) (q (w 0x30b24b1c2770b5e 0x17ac5364c6b8366 0x38ac3ac844d0b96 0x258c2a58c6b100e) (w 0x146c58d8c4d09be 0x16cc61f8c890c0a 0x359c13b827d183a 0x9dc13e8c89183a))) (q (q (w 0x31ac4aa86d0983b 0x36746b3880c9b3b 0x30743f286f71026 0x307613b827d1912) (w 0x2e741228a8706a1 0x137c4064a878b56 0x201c3ee88870eb2 0x3414543854b18d6)) (q (w 0x9dc61f8c1d0a2e 0x1b6c1228972983b 0xd543688797055e 0x19fc653894f06a6) (w 0x137c1fb89630eb2 0x30743c587950f36 0x19fe13b8c3f1912 0x9941c7842f0a15)))))) (q (q (q (q (q (w 0x14ec14881ff05ea 0x4d40d9835306aa 0x258c26a854b10f6 0x1f3c3ea84df07ee) (w 0x19fe33f87c50f12 0x371c6d88d050fb9 0x145c3ef86e70fc2 0x21f46fb8cfc983b)) (q (w 0x21843788dc709da 0x15c46938a429b77 0x218460e83f71b3a 0x341407a87cc9487) (w 0x1b943e88dc707ee 0x35ac3ac4c1d8f8a 0x1e5c1fb894f0ae2 0x36ec60e8a430f16))) (q (q (w 0x494646851703fe 0x9f413b867f10c2 0x15543d4412582e2 0x137c4b18d9d0cff) (w 0x1e843d588eb0f62 0x9dc092801d0f0a 0x258a092c171008e 0x137c18984a31216)) (q (w 0x1f7c409881111d7 0x182c1db845c9487 0x2be44b186a7183b 0x18542f085df0a96) (w 0x1f8c18984a30c26 0x1f943ec874d0f6a 0x174c36e8d76991b 0x69c2e58d278d76)))) (q (q (q (w 0x15cc28781890a46 0x113409a835503fe 0x35ae2d9894512c2 0x152c2d589c31359) (w 0x128c35786151b7b 0x1bdc40c880d0626 0x32341fb8d9d1ad6 0x9ec13e82770b66)) (q (w 0xc4c25186149b9f 0xfdc22a89449bc7 0x378c3f18819102a 0x290c6e78a870a96) (w 0xe3c4854a8784ee 0x1e6426f898b12c6 0x373e3c5879b10b2 0x32ec41981b31ad5))) (q (q (w 0x152c1a986110522 0x137c4b08963026a 0x1f543e9885507ee 0x373c54387c50f9e) (w 0x1214096496184f6 0x32cc321804908fa 0x373415785ef01e6 0x209c2b84a8790c2)) (q (w 0x2d54479857f026a 0xa441d98a87102a 0x21f4405897d0d5e 0x1bd41fb8d9d09da) (w 0x218454787e31022 0x35147008af8904f 0x25b41c7831b0a12 0x1e2c42c8799150f))))) (q (q (q (q (w 0x9dc3c7873f0f0e 0x10e472c87cc96ab 0x95c12d81b30ae6 0x25f414888330352) (w 0x1f3c3e984ed07ee 0x2d5441387c50dca 0x2584430827d04ee 0x23ac3d8482782e2)) (q (w 0x1e143d087af151e 0x9dc0928827003a 0x349c5c24125808e 0x16cc2b4850f0a2a) (w 0x31341578352904f 0x18142d98d6708e6 0x121c4d944739912 0x258c30f8a751786))) (q (q (w 0x1f72475c2771912 0x152c2aa896198d6 0x11cc48f83b311d6 0x1b9c5dc8a73164e) (w 0x9dc644827d0fca 0x11242f583b288e7 0x16ac5c286f70842 0x143c0c488270b5e)) (q (w 0x31ac51e85250a96 0x9dc644827b04fa 0xd54335857a91d7 0x118a335c21b0b1e) (w 0x28ec1a980df08f2 0x19aa23cc32f055e 0x15843778e2b1772 0xb0a4becc890aaa)))) (q (q (q (w 0x16ac2c78e2b0662 0x9f4475847912fa 0x2a23cc2771912 0xb0c0c68b27065e) (w 0x16bc2108c8914e6 0x137c4b148eb8b56 0x15f411288ea9367 0x10cc04783f117e2)) (q (w 0x16ac21d858f16fa 0x31ac28e854b0b5e 0x23ae13b8533077a 0x19e41a985131305) (w 0xb142698af3026a 0x1fd43ab880909be 0x155443a897d110e 0x25f62b4827d04ee))) (q (q (w 0xb0c4d68b271c21 0x16bc2108c8914e6 0x1bdc40684490b56 0x16bc2d5858f1366) (w 0x11cc23c88eb12fa 0x1ac2239c27d04ee 0x1de421e843f0936 0xb143cb8b7d15f2)) (q (w 0x14ec366882704b6 0x15841de866b0a6e 0x2ee44d9854b194e 0x1e1c3c586df0f36) (w 0x9dc239878f0e7e 0x3662239c27b04fa 0x19ac1d9874b0bf2 0x26cc539855f0ac2))))))))) (q (q (q (q (q (q (q (q (w 0x1f1437287d51772 0x9f413b8c8908e6 0x128c4a18c8c88e7 0x1e2c3e287e30626) (w 0xabc36d44798fca 0x15644df89cd0b1e 0x202a335c9ab0a32 0x31d2413cc6b1bc6)) (q (w 0x206464584330946 0x152c2d789b30876 0xeca475c277104e 0x1bd45dc866b8cd6) (w 0x32242a585571bc6 0x26b435786f692fb 0x9dc28c897d1366 0x29d633c8af292fb))) (q (q (w 0x34042e182c50a26 0xd4c1aa82910436 0x137c22a84d3026a 0x20643ff8763102a) (w 0x15a42a585591bc6 0x2f0e29982771912 0x176426e83b71bb1 0x231430985071562)) (q (w 0x206440b83130946 0x10ec3b388030f86 0x25f45e185af1366 0x25f613e827711d6) (w 0x1a9c35883f30785 0x17842ea85df15f2 0x26cc45d854b0c22 0x1f543e9885509be)))) (q (q (q (w 0x25f43d987c90e92 0x19aa1e1c4791b9e 0x19ae5dc8c890d5e 0x5c402384730785) (w 0x27c0b643c3824a 0xf941ec44738216 0xf965e9823d0b16 0x9dc1e186a790c2)) (q (w 0x1eba1e1c125008e 0x152c6f18c6b0cfe 0xf943d8467f9366 0x1e9c3c287a10cfe) (w 0x9dc09283c3003a 0x2bba092c171008e 0x6321e1c38f0712 0x25bc0b682b3013e))) (q (q (w 0x134c09a835306aa 0xbc0a2816c92fb 0xc1c56d81d7137a 0x4341968c3f060a) (w 0x128c1e1894295df 0x1d343da87e10fc6 0x18525e1c7e50fb2 0x2054626c4a30786)) (q (w 0x204263ac75f0ff6 0x1d643fb875b189a 0x152c6ee8c7508aa 0x23f2626c9b309be) (w 0x58c549898f010a 0x13644538135101a 0x128c3ac84d70ef2 0x205c40c83f708aa))))) (q (q (q (q (w 0x2f0c62686f71026 0x313628b82771912 0x12c425685810d39 0x26d44e0862f0dba) (w 0x1f4c3e88cbb0bce 0x1d243e287cf0faa 0x2bbc62687b30f92 0x12b6086827716f6)) (q (w 0xbc01585c51c7d 0x278418381d7137a 0x12c6644832d187e 0x26cc25183c31215) (w 0x1ec4258890b8f5e 0x1e743d286e10f42 0x9dc256801d0e86 0x43413d827d04f2))) (q (q (w 0x12b60b88047024a 0x7fc258c08f04c9 0xc1c1aa816d0352 0x26f6086832d14a2) (w 0x1bd440a845512f9 0xe3c4c5497d821a 0x152c4be84a30c2a 0xd524bec4df1366)) (q (w 0x379c185821b14a2 0x4342a585590c2a 0x151c0e38de69383 0xed464589c11c5a) (w 0x206422a84a30922 0x2f0c4be86f7102e 0x9dc644810d17a2 0xf0c46189b292fb)))) (q (q (q (w 0x1f143ea87d31976 0x25f43d987c90e92 0x2f4413d827d04f2 0x26f413b8c89021a) (w 0x188c243812e9187 0x25f61968a731c66 0x1e843d88bb91216 0x1d0c3ce87a50dc2)) (q (w 0x322425688c3003a 0x9f413c8277021a 0x4940b8804704f6 0x13b443e888e895b) (w 0x1d62461cc890dce 0x242e37984551b56 0x242c4dec87d12f9 0x36ec18282911186))) (q (q (w 0x2262461cc89065a 0x25b46f3838f181a 0x1b9c3f184ed0946 0x1dea4b6c2771912) (w 0x1bcc378890b142a 0x27062518a869217 0x1d7c3df87fb102a 0x333c11449e184ee)) (q (w 0xd4c1aa896f054e 0x242c4f0877b026a 0x9f413b88c312da 0x53429a48c3821a) (w 0x71415983070316 0x13b46f38dad0652 0x230c644810d0dca 0x43413e827716f6)))))) (q (q (q (q (q (w 0xe144e087ae89db 0x1d0c3ce87a50f42 0x12b413b84ed003a 0xf940b88047024a) (w 0x11c13b84ad1912 0x4961898390808f 0xe1612f89231a35 0xe52256ccd51631)) (q (w 0x38dc0ca44ed82fe 0x30c04d809f1036 0x21c02483310176 0xa34711453594e6) (w 0x6cc71588c38092 0x5141ba8371070a 0x22743c587290dce 0x1b346358e2a9217))) (q (q (w 0x25b663587309247 0x270649183710e42 0x1c9c4f0c3710e95 0x10ec2d682471382) (w 0x152c2b084990a0e 0x15fc65486210c46 0x137c6bb86350ba6 0xe44185889d1216)) (q (w 0xd641ca8ddb02fe 0xe1446187689217 0xc2c0a2837506e2 0x5fc1c887390dee) (w 0x242c3cd839502ee 0x3c25648c386b2 0x5fc6b044ad9a02 0x1584161828d0dce)))) (q (q (q (w 0x242e3ed84ad0662 0x1c9a461c8c302e1 0x5dc4e0c72112da 0x16ac50881b90a96) (w 0xd641ba824f17ce 0x2e742a58922942b 0x32243e2890b187e 0x1584491874a950f)) (q (w 0xdc454389b30a96 0x9dc50a8c8906b2 0x152c2aa89c0942b 0x2f9c0dc896302ee) (w 0x297a4e0c359142a 0x1ce450ac5ad02ee 0x31361ba824f17ce 0xdc43b48535164d))) (q (q (w 0x29a229acc89028a 0x2f9c39c838702ee 0x270437b8c4d0a6a 0x230c13e827706b2) (w 0x116c39b453582e2 0x1e2c18987e288b7 0x1b341898cb49187 0x29a622d83909383)) (q (w 0x15646d94c759bb6 0xe141898d1f0dea 0x346e4b98506991b 0x323436f8859051a) (w 0x270426f86350afe 0xe540bf83911186 0x31d40a2837506e2 0x49440c4c8d86b2))))) (q (q (q (q (w 0xd646468d1f8f36 0x1cdc2518726991b 0x142c0bb85071a4f 0xdd412785ad0876) (w 0x23ac2ac8cb29ac3 0x152c13b8c891bc6 0xecc07481329ad7 0x1d2c223804903f2)) (q (w 0x9f41b88d6b0dca 0x126469382771912 0x10ec285850702ee 0x26cc2bf85ad1426) (w 0x137c6e786351ac2 0x349e13b835908f2 0x143c2ba84551655 0x26ac4d68145102e))) (q (q (w 0x152c39c8b9d0b56 0x1abc2088de302ee 0x9dc1ac8c4d11d6 0x1bdc40c879b0faa) (w 0x323469387e504fa 0x104602381710a6a 0x152c1528ca90f51 0xc4c2bf87af0c42)) (q (w 0x1eac1c886350616 0x35dc26f80cf0ba6 0x1e143d087b10cfe 0x104400e87430f3a) (w 0x33e023835902e2 0xde41ac8c550e51 0x6cc4388dae854b 0x3c00580110a66)))) (q (q (q (w 0x38ac2568cd50db6 0x36d427686d88823 0x158419886210c72 0xdcc1ac87210822) (w 0x1b3229ac37706f2 0x126459384118822 0x14d40bb84e10a12 0x2c9a29ac37706e6)) (q (w 0x1d2c0bb84e1144a 0xec415285350e4e 0xa961bc837706e6 0xde41ac8c5514d1) (w 0x340a152c171054a 0x1d2a29ac5610662 0x9dc64485350822 0x29a60bb83928cff))) (q (q (w 0xde41ac87291186 0x141c4aa8de29657 0x96421a4c4d8946 0x15fc646c3f70ae2) (w 0x174c474863f0e66 0x13642818d038c26 0x116c2518393189a 0x349e13b87370e42)) (q (w 0x30c06080630119 0x152c41340638b5a 0x18a046cbd3146e 0x32cc37a804914be) (w 0x23440840638946 0x18c284408d8626 0x2cac693817709c2 0x9dc13e8c8906ee))))))) (q (q (q (q (q (q (w 0x18e1ac837306f2 0x18c393885514d1 0xde41bb82a50cfe 0x18e1ac817106e6) (w 0x1c8a061c1250f5d 0x4961ac837d18aa 0xa963918bcf1431 0x10446cd837b0932)) (q (w 0x1e8409287a71b8e 0xd6427686e10186 0x2f3c50a40c38f0a 0x27ec1be824f0e46) (w 0x1e9c29a8a731b36 0x15fc64687aa8a6b 0x184c2e9863f11d2 0x313426c83930a06))) (q (q (w 0x14d43d783130946 0x9dc13e86e110fa 0x743c287a10186 0x11c1ac817100c6) (w 0x237c0ca4063819e 0x2bbc56d81d70a3a 0x23c017826304ee 0xad41a681a902da)) (q (w 0x22840868305060e 0x18c0238171065a 0x334c6bb87da8187 0xdc44bc8de70ed2) (w 0x4341ac814506ea 0x5b40478262819f 0xc14183834d0352 0xd341858390869b)))) (q (q (q (w 0x379a1a6c10d06b2 0x33c5f38c891ac2 0x2c62067c277021a 0x5b45ce853591be) (w 0xad41a581ef0a3a 0x36b41838ce7028a 0x66c0cf8329070e 0xd3413b80cf033a)) (q (w 0x11c0b880c3021a 0x7b444a40c380c6 0x23f46d68329060e 0xde41bb810d0762) (w 0x18c02380c306e6 0x1b6c13b8a6c8187 0x7bc16b86e116c6 0xc140bf84bb0352))) (q (q (w 0x6e43108623060e 0x1e943a187a7065a 0x35dc2e984df021a 0x34a2067c3590f42) (w 0x9845b18391046a 0x1ac442f82771bca 0x141c21d843d0b5a 0x1ebc25185df1176)) (q (w 0x35dc31a857f019e 0x1e743a1835909be 0x33e3d0810d0f4a 0x22404181690175) (w 0x1b6c44781e90092 0x13b4370812506fe 0x33c3d887a706b2 0xb5c1838171003a))))) (q (q (q (q (w 0x30c086832d060a 0x1b82041c04700c6 0x20c13b827d137a 0x33c3d8810d0f4e) (w 0x5c40238063003a 0xdec4fd40838186 0x25bc0ca408986fa 0xc1409580d502ae)) (q (w 0x22419481c50092 0xd6427686e1054a 0xa92092c7a1021a 0x38e2152c7a10112) (w 0x2a641bf812b1146 0x6740cd83290092 0x9f4370887d054a 0x1ebc251812504ee))) (q (q (w 0x43406787b10106 0x5c4061801d0f4e 0x25ba023c063008e 0x3a409740638286) (w 0x113c2f140838976 0x2562061c94508aa 0x122c3ac40cf8412 0xcc43b4412597b2)) (q (w 0x101453942a5865e 0x18d41a6c6231462 0xa2c12945e38ba6 0x1b9c3ef8253810a) (w 0x137c29485e2911f 0x82444788959aee 0x29ac0bf818503fe 0xc3418783611492)))) (q (q (q (w 0x223e116830b113a 0x1bdc6378093002d 0x57200bc8030ece 0x29b4074808302ce) (w 0x23f644e80850516 0x5e37b817f002d 0xc2c08b888f11fa 0x8042e9834c911f)) (q (w 0x178c6bb434d8412 0x227437386eb1ba6 0x50c0a08e148bc7 0x313c717844702d2) (w 0x1f7a50ac89d12f3 0x178c50a88951216 0x5fc0c282090402 0x5c41b08a4914d6))) (q (q (w 0x29122f1c89d008e 0x25e43b44895913a 0x178c00b890b912a 0xc3c186889d111e) (w 0x5c402381170616 0x201447e890a8bc7 0x4b40208196911f 0x5740b381430282)) (q (w 0x242e53684bb01d2 0xcc43b480850516 0x201400b888f065e 0x11c08b85e3106a) (w 0x285449c45e382e2 0x174c36f88fd0c42 0x20d431984ed0616 0x1e2c3cd84df06c2)))))) (q (q (q (q (q (w 0x25922f1c0470bc6 0x31ac37749798942 0x1b9c4d9854b0aaa 0x5a405f4a1584fa) (w 0x313c7178447010e 0x2254161854b1246 0x9dc44e8a1511fa 0x3224042890a810f)) (q (w 0x2a1c6ce8cfc9217 0x28544858e2b095a 0x21c19783311912 0x742f1827706c2) (w 0x21e0b880470672 0x5c447890b0549 0x9dc0238117010e 0x313a043c1710bc6))) (q (q (w 0x24e42bf832f1372 0x26cc1b0890b0c6a 0x1e2c3cd86df09be 0x9dc13e80870f22) (w 0x21e02381710bc6 0x18d4187830d0699 0x1cb438d8a6b0c66 0xc2c39c872f0e42)) (q (w 0x22241ca839102ee 0x28442a5896c854b 0x15fc0bb872112c6 0x6e613b86350372) (w 0x113c1c98979059d 0x2b340bb8e1702a6 0x1f0c3f287390272 0x9ec0dc87671006)))) (q (q (q (w 0x22245f382a504f2 0xce400e8171010e 0xfc40614087808e 0x19d440886cb0af6) (w 0x6140ff82090402 0x14a41878a6b0626 0x30e1b08d7705a2 0x1a746f28e5b0cad)) (q (w 0xc7c2ef843d10be 0x21643cc85071176 0x15fc061873f0f0e 0x35dc31a852905a2) (w 0xd8441a88c309be 0x19c40d98a028187 0x1d9c3cd831507de 0x10b413041539006))) (q (q (w 0x54c19e833b09aa 0x38e20a9c8bb0a0e 0xa2c55481650d5e 0x11542e141b9810a) (w 0x143c167c29b054b 0x26ac4d6881705a3 0x205a18ac6af173a 0x2e465e8761059e)) (q (w 0x1da428780e702ca 0x6e418a828d0072 0x137426d8765101a 0xd741ad815309b2) (w 0x128c6f183910a96 0x1f9400b88190626 0x1e6c3b388050f86 0x7404381170186))))) (q (q (q (q (w 0x2e60b880470672 0xfcc28c8c8f1289 0x49452186c5137e 0x111c53785070942) (w 0x1f0437a85ad0876 0x18d462685290afe 0x9dc1b084df1aee 0x13640dc831482a7)) (q (w 0x20646f18c4d0a96 0x11e44758153002e 0x9e413e8c891b9e 0x21c08b80b904ee) (w 0x5c40238339003a 0xe540bb87388173 0x54c40c41b998ea 0x373c23c88eb189a))) (q (q (w 0x6e413b827904fa 0x21c05c888917ce 0x11c19c801d02e2 0x2e62e98412810f) (w 0x142428589791321 0x6e6187838b0cae 0x10441a6c28b1215 0x5fc3738dc71c62)) (q (w 0xd6c1ae81b9072e 0x1f6c3da874d0fb2 0x16646a7841087df 0x136432186450bee) (w 0xbd21f7c7db07de 0x1e2216c25f0676 0xfcc20a84d500aa 0x126c092869d0b0a)))) (q (q (q (w 0x134a02ac5050942 0x1a74130844f067e 0xfb471940799bca 0x2c9c31184110bea) (w 0x227428484991b36 0x10ca20ac30b0716 0x1542c2c3990736 0xe7424840558a0a)) (q (w 0x10fc03c85e38732 0x1b0c02a8507087a 0x194433986570cba 0x1fdc2c9841080f3) (w 0x30546e38e3103ba 0x148c29386eb0fea 0x6cc0d580790a42 0xe5c216817f0306))) (q (q (w 0xd7462b8629082a 0x203a290c3ef06b6 0x15fc20981ad0b16 0x84432186450ba6) (w 0xfbc29086eb89b2 0x38c447e841087df 0x227437385219b8e 0x8040808b568e5f)) (q (w 0x15442e1813d0276 0xa6c22a88f30686 0x1d8429086f28ec3 0x148644e84590e5e) (w 0x5fc185830f061a 0xfbe1f783950722 0x10b40bf81ab00f1 0x315c31481b9072e)))))))) (q (q (q (q (q (w 0x1cd2397c35b06ba 0x23f610886430172 0xc345a587610e69 0x1cbc1c8830b061e) (w 0x1c6c39288fd09b2 0x315c1f787290e5a 0x371c1a686cc87df 0xe5c0bf86df1c62)) (q (w 0x1e521a6c791082a 0x10562bf81ad0b16 0xd341c8830b1c65 0x19142fa84d909ea) (w 0x1e2c39084150c82 0x11c62b83ef0f22 0x1ed4426434d82e2 0x10421f7c7d90e9a))) (q (q (w 0x366c59385ad0b32 0x142c24c843b0b0e 0x1c9613b838d0a12 0x104438f85f514d9) (w 0x371c43e8a731b36 0x2d4a397c7db0dce 0x1d841a18257061a 0x10423b0c27b0536)) (q (w 0x1042426c32f0662 0x148437982c51b8e 0x32246b2884d08b2 0x1fec24d8dde8823) (w 0x142c4bc875f0f7e 0xc2c1c78b4b0a12 0x1344179873288b3 0xc3422c44d18e6a)))) (q (q (q (w 0x104426881770726 0x9e439287611912 0x9dc13e872f04f6 0x9dc13e872f0dd6) (w 0x10543c88d968823 0x9dc13e872f0822 0x740238171069a 0xd3604380470672)) (q (w 0x6cc0d588bb1409 0x10b4091835d06b6 0x230c6f188e10722 0x48e3ec874d0fc6) (w 0x1f043ff87630371 0x14a443441b98626 0x5fc0c181ab00f2 0x315c0dc8397085a))) (q (q (w 0x369a03cc35b06ba 0x174c2bf81ad1b72 0x369a0dcc6430c8a 0x209c6f281dd105e) (w 0x1af402a85530a0e 0x19c432b865d0d86 0xe5462b86510ce6 0x1ffc3e0830d061e)) (q (w 0xf2c27686f50ec6 0xc4c1858b511446 0x6e426c80790722 0xbb41a140558c52) (w 0x116c02a820104be 0x6e426c80790722 0x15662b86290246 0x13643078a1b0a0d))))) (q (q (q (q (w 0x105432086450ba6 0x1543c588590f32 0x1e654787e280ab 0x1f043ff87631bb1) (w 0x128c091c49b087a 0xe34284850b12f2 0x25e409141dd86b6 0xc4c18685090a16)) (q (w 0x154c4134123871e 0x288c35e8d890796 0x1bd439b867109e6 0x2a3c40087ff0ec6) (w 0x9ec13e827904ee 0x10441498b5a8823 0x774091839302ee 0x9dc03c81b909b2))) (q (q (w 0x21c1a6805516aa 0x11c19c801d02e2 0x18c45398a0a80ab 0x1e644e857f0b1a) (w 0x15fc3118df90b59 0x227431986350ba6 0x48e44786f6810f 0xd141b088890126)) (q (w 0x98c047816d026a 0xc1414883070352 0x22220dcc32d021a 0xb0a091c3610246) (w 0x1e0c1d6862512ba 0x5b4018889d12fa 0xc141488345026a 0x48c196810d060e)))) (q (q (w 0xcb40dc827704fa 0x48e02a804702e2 0x141c31a843d1461 0x63c1298e3e8373) (w 0x5b456786f70286 0x98c0ff808f0126 0xc1c18281a904be 0x1bda129c805021a)) (q (w 0x1da40bf854b1c5a 0xca419283970c2a 0x206425182530616 0x4dc1b088891026) (w 0x253821a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,623965305704567197082556162072),(12,653661658964874032559232786446),(13,12483739734),(14,1523798),(15,12027736550504988753992),(23,101167351849095),(28,8560329705972183711912),(31,139103993299125),(35,95667780067386),(38,2434144198313054525625848377425954),(42,846776797181976673),(45,2150183033198864495656684560629826),(47,129757875871910),(48,247610677466957843638193053736),(49,86321730297995),(53,792729753094414482),(60,75264377086148682223427644),(65,9187437916593593720982),(67,616549756645764694253532577852),(68,9334903783892463099962),(70,42041865840085644950327252669669236783),(72,56630217678855),(87,14295900304),(89,941344690694856838),(90,265738769448411174),(92,9039422560108445917239),(97,614073270222463997401373212719),(101,626472922373686479585967055001),(103,481939042305794095),(107,846779546229465235),(120,1103480875222524053),(122,517972787932512298),(124,8117544790661948219532),(130,950361788171845811),(145,9298280512822600474721),(146,3948017612973314596944),(155,6752183929749633368111),(169,2810231493506838006467032352623905723314962448),(170,1139512972722692265),(184,1425454),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(211,194621209362531),(214,486447589735489583),(220,170158797759894530408332433665500175990818),(221,10847144907794660253702),(222,14027382918),(226,100616656593031),(228,1121530463540412625),(233,819750800968704134),(234,1035927981531660455),(235,1035923583082487942),(236,1035927981128999046),(237,79170608947215),(238,614047579331267027376655441967),(240,108807751447820059793752134),(249,900817241917956230),(257,31240650976490800638201225251018629158),(263,163425616307353245215308726278),(264,1139547611231649980),(270,56630755123222),(275,73146875104243433854066857),(276,1053937981860438154),(277,1053944578930204810),(279,5771632657),(281,134702322532448),(284,436899197002973213),(285,1139544311153205436),(286,139103993200816),(297,343045835737721441349025771649359600287791),(319,30789077303313),(332,1026942225639669936),(336,14757656497436332810258),(337,282280554095039643588122443794),(338,517967839324987442),(340,828762948898046099),(349,837769598330101906),(350,1089973376620331187),(351,1089971177462849682),(352,1089973376486105234),(353,76171514159230815588188332),(357,7545932871587363591546438876299346),(359,4243192539750297198647),(360,8375339773454902059063),(377,9335174031207528489051),(394,343043178153856159057920494191367720230967),(433,562982392705753130),(435,123616354679154344234074141),(449,138551150198940),(450,6899775868149778735142),(466,14794739153262386675778),(472,16980418716),(477,73450729886136926427553966),(480,391843957598208019),(481,20771641853318679109671942521006391330),(488,13282196221657587449894),(492,9335115476167445512380),(495,127008761258150),(498,1139539913643360432),(502,139101979648157),(503,27203930336646697224339496),(506,307042076661049923723839471650),(510,7674768884196946591880),(511,1139544311555596466),(517,66524480462880),(521,4280162589091381600311),(522,76473302667021397547991087),(525,129207784546474),(534,18438295717155611565482022),(553,1103484725190959258),(557,1116992773615460380),(558,102158438020457321854566470),(564,112434676557185976996626482),(567,616567590478671111846506766396),(569,84672664182919),(572,76171477040490662479667247),(598,1058471268838637736),(600,78618235846694),(603,1135011022027235484),(609,16644776088),(610,20605488388510002600252167781001789506),(628,123314123386407213708361757),(632,6715177846115918069792),(637,16913244316),(638,133605831188693),(649,194620672491619),(650,194621209395299),(651,16242262243),(653,15705358563),(654,16242229475),(655,136355885326525),(666,129207784259727),(679,544992186337779753),(680,75259875414005870571700246),(681,1621361843598065704),(691,623996741945458425264772317352),(706,655427),(707,16711983320),(708,1135043453593067613),(714,1058458625931321514),(719,1135037413930401964),(722,463919145969704985),(723,8597223194671170576526),(738,6494033123002691993736),(753,5906292803),(754,13724936101522781667380),(755,68725987057750),(766,1135043461982863540),(767,1117027414004367540),(768,9298262511619103187123),(769,1135043461982617780),(773,122408351372412926619615298),(797,122408203798455938494070850),(804,14351864145614343323654),(805,1139539913509044369),(806,14499438098204019736582),(807,163425615864559321056148537350),(808,14315123789751604543522),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,130303873360038),(813,3350793),(815,3186959),(816,3186967),(819,1094503917570801798),(820,3350807),(821,8966176092741417959569),(822,3350811),(823,3318049),(826,14794739135668052885538),(827,14499591248083033849922),(828,3187043),(829,1139547611231617208),(830,3186983),(831,42041886154685621362796258125123297327),(832,1121524412400894038),(833,1089970077414260850),(834,14352080331592878678034),(835,1121523315976290457),(836,76170960756886063776391339),(838,2515266397298923014271456770277404),(839,3350845),(840,1035908187906162790),(841,2028448957264014187361744988487686),(842,3187015),(843,14647165200672710262850),(844,1058470169796755611),(845,8707921660860506628166),(846,15052993570294320398402),(847,3285347),(848,139104597278925),(850,3187027),(851,139103993036976),(853,544965794635972625),(854,2515266406971510306941989988876316),(855,127007083331729),(856,14942313105852063088706),(857,1089951383434608754),(858,702641815480746012),(859,1116972981198831736),(866,269902968788159846498022473772),(867,846779546028187787),(868,1053922586415644778),(870,819754099772031030),(872,481941791085092944),(873,562999985160208413),(874,134156727894228),(877,1026919683100868776),(878,15089999657227509891106),(894,684627416971264024),(910,32439351377949),(911,139104597016749),(925,563013181447299101),(926,136905037242576),(928,819735405792378934),(930,837749804301860922),(933,98967590600790),(935,80273610948698),(937,80273610948704),(938,125903880405126),(940,58830046847058),(942,121509995192496),(946,2454431560583041301546289728946210),(948,1135006073687965820),(949,8670987639222433071242),(950,117269494126185788209430562),(955,98410049232934),(956,517970588104065111),(957,42040648922748339688981482188877520922),(958,1103507267192979656),(960,6241755206),(961,1121524411998199942),(1037,125359158403281),(1038,1094503917638443206),(1039,100617260703894),(1040,1026940026280878283),(1041,1058448728514674830),(1042,463901001410535466),(1043,74961886786808608624926767),(1044,828762948495417479),(1045,121502545084448),(1046,6752310054181652938822),(1047,481917598943272974),(1048,1094477525801844870),(1049,66524144877606),(1050,68723436617776),(1051,9298276039463032791218),(1052,109962371203209),(1053,127555094290541),(1054,1062978716085379211),(1055,85771571437601),(1056,837771247731761298),(1057,139104596893867),(1058,139103993397456),(1059,1139547611231568050),(1060,80273610948694),(1061,1134987379708313724),(1062,42041886251245851195207606833974534191),(1063,1040432131049119914),(1064,7822338331537795268742),(1065,16980418780),(1066,136351656362041),(1067,1040432131183337622),(1068,136351656386614),(1069,9187573042176412975271),(1070,136351656443961),(1071,14315123807345938333762),(1072,16980418748),(1073,133606032556210),(1074,16309330098),(1075,103366643826827),(1077,6899852479376994861102),(1078,102814740168794),(1079,1058448728581857446),(1080,1139547611231699122),(1081,1094504467595583658),(1082,1135044010932404326),(1083,517964540790104090),(1084,1139547611231748312),(1085,136904834859094),(1086,139101979672721),(1087,127006881996969),(1088,1044962120432017583),(1089,1040432130981970062),(1090,1035891143059628115),(1091,1089997560506671187),(1092,138548934582331),(1093,68722698223645),(1094,1089973374874959933),(1096,56826413149136933286699046),(1097,1053905541636317280),(1098,9298280510623443132561),(1099,102816149790859),(1100,7674669786313983705233),(1101,9150648036531136495784),(1102,16711983288),(1103,102816686727315),(1104,842274297670213779),(1105,14564270256),(1106,122407429021691294629068866),(1107,16912711773),(1108,129206173802669),(1109,4612167953619255418909),(1110,30789479956497),(1111,792727552393306248),(1112,1094503917570900114),(1113,11812053097),(1114,136351858475181),(1115,833263249520951440),(1116,1035927975893524519),(1117,66526963793993),(1118,102816753819802),(1119,16616688732438838669006218255830958086),(1120,2028404384168011861222355525255174),(1121,136351656394809),(1122,544998782736703544),(1123,129206173704365),(1124,91816133935174),(1125,55617229232785142051913864),(1126,977373487780929670),(1127,563016481592983602),(1128,8633913992245169733770),(1129,136351656902713),(1130,9150639005139001606187),(1131,626472923480513643104846356576),(1132,463924642386993199),(1133,129207784136843),(1134,129756063727760),(1135,129207784038539),(1136,66524144861216),(1137,139103993348266),(1138,9187505485984589807789),(1139,9335043359741414146080),(1140,139104597401820),(1141,5111781307896520201517933026222127),(1142,517967838720778295),(1143,1117027414004408500),(1144,139102986403957),(1145,76471494584361000857124890),(1146,139104060407989),(1147,103915594293390),(1148,96218677321870),(1149,517946946456313882),(1151,139102986403949),(1152,129757875929289),(1153,129206576324753),(1154,74962440810703991325704288),(1155,282280555275775397087943393307),(1156,128100017651782),(1158,936845487637200952),(1159,91812979466262),(1160,1026942225639629000),(1161,9150648036531136757960),(1162,134704738697353),(1163,851282596235452572),(1164,4612231007314721300512),(1165,136351858401432),(1166,9298001285247925452954),(1167,1135044011537137865),(1168,544999332425170969),(1169,41376846208859721506990382253450387503),(1170,76473708517959602951004314),(1171,130304678666394),(1172,9298280542513307254996),(1173,73446708122085549928800294),(1174,1094477526070509718),(1175,136905573728361),(1176,1094477526070542490),(1177,139104060383445),(1178,1139547611231781084),(1179,1035875196986581031),(1181,14564253830),(1182,136905573990569),(1183,110016824859400576166346795),(1184,1094498968359362743),(1185,563016481593032760),(1186,563003285842837578),(1187,247615514018863101733507317766),(1188,127007620407462),(1189,1099011915513651410),(1190,68723235094557),(1191,100063276326966),(1192,136904701509808),(1193,2028466291749516060052333485178886),(1194,11812020305),(1195,936815248852385817),(1196,58830449500202),(1197,69823878608786598065922194),(1199,134702725243050),(1200,8485970697751502446639),(1201,1044903839537004593),(1202,53332220125216),(1203,12683968544),(1204,14026358854),(1205,53332488683545),(1207,84672462856331),(1208,1121530462130856089),(1209,15839133777),(1210,10335993871),(1211,6510280721),(1212,53332153016352),(1213,436896997308817433),(1214,9187505481584865386646),(1215,15839133801),(1216,436896998114123801),(1217,98414009008210),(1218,8633918497494601515146),(1219,563003285641101341),(1220,436899197539844125),(1221,563003285842886688),(1222,139104865837273),(1223,127008761110697),(1225,1121523865061089449),(1226,5839020054),(1227,8486331036855090659496),(1228,414381198463688733),(1229,56630755123282),(1230,950360688727310483),(1231,824256049930616982),(1232,1121523865060974759),(1233,1121523315976634537),(1234,1121529911972389045),(1235,3288653839),(1236,1121529913046130869),(1237,1094503917638443208),(1238,127558852821192),(1239,127007015641187),(1240,136905574113496),(1241,1044903839536996401),(1242,563016481593065532),(1243,623996742166823858302160109778),(1245,914281307998478365),(1246,626472923923212982875738783889),(1247,129758144512204),(1248,9150404814659709632569),(1249,130307362480202),(1250,601692660903840130614291816495),(1251,76471494859097071472533560),(1252,1094504467595583709),(1253,121509726724252),(1254,133605831123122),(1255,1135035764528775372),(1256,103366643826845),(1257,8744598960837414461610),(1258,1121529913381945557),(1259,1121529912375042229),(1260,124806851911818),(1261,124801482539046),(1262,8929066404872709161106),(1263,12684034080),(1264,6973711527561804357718),(1265,123616539322239865447612450),(1266,73448811145482248806547516),(1267,102265051635847),(1268,85218258731082),(1269,133603012305043),(1270,75264635322574957228515506),(1271,11878760480),(1272,9187518933553767743520),(1273,8634112104443983560718),(1274,2312442300960211771139970346336296),(1275,30239321489425),(1276,68725718564893),(1277,837768498281513018),(1278,2028466291749552949036331521163270),(1279,134705409056850),(1280,297137347420983308888509530152),(1282,259998239548003133278107533346),(1283,136904701657288),(1284,129208186962093),(1286,9187451394952519974969),(1287,57181517660247),(1288,136905037242544),(1289,15839338672),(1290,616537665505748418973743325231),(1291,1062978719844114637),(1292,53332488683549),(1294,14564253847),(1295,11878727712),(1296,53330340937753),(1297,1139536064882999453),(1298,119303521927200),(1299,1121529913046376658),(1300,842270998464274586),(1301,10066550799),(1302,122105197364106410166902818),(1303,124802355322930),(1304,269902968788123804504984715298),(1305,117570471157442691406618630),(1306,13959536745),(1307,1139539913844588713),(1308,1139539913643598028),(1309,1121529911972421813),(1310,463924643527843887),(1311,48384350699527),(1312,139104597401693),(1315,815235655328219274),(1316,68723436552224),(1317,127557308981417),(1318,125358554357905),(1319,400868201162473546),(1320,8670811988941159489689),(1321,2028466291749552949036883760136210),(1322,134698295296056),(1323,14564352155),(1324,1094477526137757862),(1325,2515308503280075497716417898545186),(1326,12415631392),(1327,114905475416096),(1328,8929061901822569136274),(1329,1089998115900416135),(1330,136905573728345),(1331,136905572950073),(1333,4611951761045194137642),(1334,9187505485982442299537),(1335,563003285574426704),(1336,127558852821209),(1337,1121521666105114777),(1338,13097638680887109738530),(1339,1121523315305275561),(1340,16644776141),(1341,851282596369686674),(1342,68723436617760),(1343,1121530463204597941),(1344,1139547610493149365),(1345,1139539913106481325),(1346,1139547609687875765),(1348,8929070911221921120426),(1349,68915671624569631903293594),(1350,842273746773524627),(1352,8966176069101918019757),(1353,842273747780214938),(1354,9529679895),(1355,1139547610694746281),(1356,7969817691493336531089),(1357,1094477525197996179),(1358,544988887064903712),(1359,1094478076094898330),(1360,1121523315305160857),(1361,76473745627645271965343897),(1362,164713282907293156715300696747097586925597),(1363,1062977069368320145),(1365,579425760714622238660811366566),(1366,139104597278893),(1367,517963990832963606),(1368,517963990832963654),(1369,544992735422455841),(1370,8965964399367460831366),(1371,1139547609419415733),(1372,1139547609687883957),(1373,76473745668182069678473425),(1374,5111781311830583960045822288445590),(1375,1116992768917864480),(1376,1139544312226742453),(1377,9335174018565091754189),(1378,1135041812513890484),(1379,1121523863249158325),(1380,8929061902373466046630),(1381,122407687177019236001398790),(1382,414381199000559645),(1383,86321931640974),(1384,68613440138143526198296711),(1385,57128644878783260614418486),(1386,9135411188751258165245873797788206449078548275226),(1387,819741454247182390),(1388,56524034264448107772199046),(1390,1058448728716075162),(1391,770207355635908746),(1392,1094503917571096746),(1393,7674638252319962153095),(1394,58830046847002),(1395,53332488224785),(1396,1058448728715903115),(1397,8928908745346887942176),(1398,66526963531801),(1400,68725651185696),(1401,14315123789751940145186),(1402,9187577552374452387993),(1403,32439150051353),(1404,14905419600110645796898),(1405,851283146058317978),(1406,102816485294234),(1407,1049465169229701254),(1408,436899197137166362),(1409,133605831155925),(1410,792729752825897095),(1411,941364485729689775),(1412,96218677125262),(1413,1058449279075868826),(1414,1094503917571219669),(1415,96218878656654),(1416,14564352146),(1417,1139544860908757171),(1418,96218408689806),(1419,1044962122311000233),(1420,129207784259722),(1421,1121529913046163637),(1422,70729097265498520043225243),(1423,1040428282691272873),(1424,103366643761299),(1425,129756332269741),(1426,66498447057536491931697290),(1427,136903694557337),(1428,1103514961828012178),(1430,1117022465396433069),(1431,114912589840528),(1432,1135011021960126620),(1433,98416425255046),(1434,8966135548799832473746),(1435,8929066404873044705419),(1436,1040432681274695830),(1437,788210208669253766),(1438,127555161399467),(1439,8523413684433464967302),(1440,83569394008097),(1441,481917598943272998),(1442,32438814482449),(1443,1121529912375025817),(1444,1040450824424702118),(1446,1139544860371943580),(1447,842274297670402223),(1448,15369437304),(1449,517946396499173414),(1451,29922832695026112912244742),(1452,2213875028714240466983),(1454,127008760782983),(1455,100615448510550),(1456,100065759912075),(1458,101167352037514),(1459,1035927976296177703),(1460,1098993769745629280),(1461,136904701657254),(1462,8634098644228005576842),(1463,626472923480504640305651679401),(1464,9187577545770603921478),(1465,1053905541636317274),(1466,522480785875066930),(1467,136905037054153),(1468,1139547611231699156),(1469,8966171565502290649238),(1470,56630687957006),(1471,463901001410535438),(1472,85770296361021),(1473,1121530463204548777),(1474,9187577560622870315190),(1475,129207784284330),(1476,8523413685532976595083),(1477,69823804929912089393676462),(1478,129207784399021),(1479,68723436568618),(1480,103366643761291),(1481,8412526042313250930856),(1482,846779546095444138),(1483,846779546095444141),(1484,9335169527061300076717),(1485,824256600088977543),(1486,1135035764528513196),(1487,99517547561103),(1488,96218878623890),(1489,102816283992218),(1490,127008760971398),(1491,8670987630975558983850),(1492,1094503917638443174),(1493,102816753819818),(1494,1099011912359174291),(1495,101716571013289),(1496,127008760971335),(1497,76473487157030168680571050),(1498,14832787602),(1499,1099011914573693074),(1500,129206375022737),(1501,6862977020473640075402),(1502,788223954242453654),(1503,1139547060603052205),(1504,842269349196808334),(1505,5111781311523297655858220520276008),(1506,85221144526906),(1507,136904701354157),(1508,70729023428980979902275750),(1509,1116976276981891161),(1510,833266548525547670),(1511,837755298839748666),(1512,601709891897159250223108923542),(1513,139103993397424),(1514,8486335539904828006570),(1515,2535600817310809674953263623241762),(1516,58829979648070),(1517,58829979648014),(1518,96217066496016),(1519,68915745429565822809120915),(1520,53332219789329),(1521,73146948904731627220058258),(1522,842268248611438731),(1523,138548934877277),(1524,1139547611231781052),(1525,53199082445646305766228104),(1526,828755250638954631),(1527,247615514129579596624601300998),(1528,102814606057614),(1529,56825859908998741122744458),(1530,1058470169796796554),(1531,1058470170803527855),(1532,1058448729185837225),(1533,1040455770549117063),(1534,792729753027223687),(1535,1040432681274704047),(1536,139104060121269),(1537,1139547610761617589),(1538,129207784300717),(1539,1053944579802652841),(1540,134705611301043),(1541,7969898747490334834833),(1542,114905475383328),(1543,139104597401788),(1544,211690075019395083),(1545,1139544860908757149),(1547,1094503917571219657),(1548,1121523315976249510),(1549,76171477315281164491440278),(1550,4516360985234028171415039976932336057212108866),(1551,53330005327897),(1552,517972787932479526),(1553,828762946549137542),(1554,10201538649),(1555,136349643120727),(1556,84122774093878),(1557,481918149437308975),(1558,57181517570086),(1559,16644243545),(1560,1135035757280059467),(1561,1103483076057931942),(1562,1053925882802675799),(1563,1089954680358510679),(1564,96768768655499),(1565,76472675504789025985822864),(1566,128104850071694),(1567,1135044010999939241),(1568,103366643851411),(1569,127555698098265),(1570,70730536080009972552138919),(1571,16711983256),(1572,6936818041062713122950),(1573,626472924181670084433241415833),(1574,6493798902833162674231),(1576,7969822201690302128264),(1577,9335156008563756302517),(1579,53330273763357),(1580,9187397382547679944840),(1581,129204361732238),(1582,1058458625931436205),(1583,74961998034774438123348116),(1584,977396031527518352),(1585,14564303000),(1586,68725987016733),(1587,9298276039463032750258),(1588,73146875099735434166681735),(1589,468430991934283823),(1590,517972787999858726),(1591,1134986279256858705),(1592,702640713217220636),(1593,8744810635517526139046),(1595,579418809391159452893722058894),(1596,101167352160403),(1597,129204428841065),(1598,14027415690),(1599,8634121163876014088358),(1600,851281496925184150),(1601,15772459234),(1602,1925349),(1603,599232499111751435999570624679),(1604,1876144),(1605,1135033558256771143),(1608,1094498966211616915),(1609,133602945056915),(1610,1099011915446534322),(1611,792729752087707787),(1612,824252750187544710),(1613,8412544060559849750675),(1614,96768768524427),(1615,648571678896660496),(1616,134156727894237),(1617,76171476923422911161360416),(1618,8707921672960638042284),(1619,1121524412534538294),(1620,136905574113464),(1621,828762948495360138),(1622,1049431081818857606),(1623,9187523484988258820246),(1624,564555066033151200969620537478),(1626,1116991675178483832),(1627,63228361768982),(1628,133047350132758),(1629,1135040155125456982),(1631,10335928343),(1632,1058442681200779430),(1633,1049431082355728518),(1634,1058473471016042667),(1635,76171477315281164759933111),(1636,139102986281117),(1637,5111781311830583955540573393682601),(1638,522480785270988887),(1639,9335169527058145902765),(1640,1139541010403442861),(1642,124806650757288),(1643,8412557571359201657000),(1644,68915413320611904489603206),(1645,1094478076094898346),(1646,1094477526137757831),(1647,9335169527061367193780),(1648,1139547609755197624),(1649,136903225057464),(1650,1040432681274720431),(1651,69823878640316744065187990),(1652,1040455771018829958),(1653,73448811145479500027363354),(1654,56631426211878),(1655,76171514217785310546690228),(1656,9298280542513306992820),(1657,517946396499173398),(1658,8375664084311025746090),(1659,1121521114201645228),(1660,1139513522210095258),(1661,810742502202212376),(1662,1053941280395296874),(1663,824254950418882710),(1664,1026919682631098536),(1665,344402312258229317376916989085950337736732),(1666,9187519004478308466856),(1667,1139547611231748280),(1668,1035930176594837562),(1669,7181434955),(1670,569507430690109531080629567622),(1671,9335174025709970989229),(1672,1121531013228863664),(1673,702641815480746077),(1674,98967590600800),(1675,66498447197157976588845200),(1676,70729023428980979902038154),(1677,1062946275592994904),(1678,8412526040113757683728),(1679,9298276005921082015792),(1680,96218677297287),(1681,1139544311555645621),(1682,265742617134940179),(1685,828762948562706601),(1686,134702725259445),(1687,11745443985),(1688,616567590478671114595420389472),(1689,792729753027199111),(1690,76170148901971942800785553),(1691,842258350858829885),(1692,7181353035),(1693,39050758078322325148753999443574259759),(1694,96217603448967),(1695,1058449279075877039),(1696,810745251450986582),(1697,2535548817784198423396314847182882),(1698,66526963638304),(1699,6863017558368784269427),(1700,127558852821201),(1701,842259452384034902),(1702,698126668229468234),(1704,1058442681200525451),(1705,127008760971407),(1706,788210208736362582),(1707,98967925956694),(1708,1121523315976298665),(1709,9187573052624927580329),(1710,98967926202454),(1711,97315168149560),(1713,133605830836370),(1714,9335079425377979179165),(1715,75264598429087359028109457),(1716,6457126122406921297970),(1718,1121530462466408600),(1719,13490323593),(1720,53332421484576),(1721,57128423454842468250599568),(1722,1049465169229701263),(1723,563013731606028348),(1724,436899197137412125),(1725,136903157686417),(1726,788225053955334286),(1727,9335174031210683621558),(1728,32989040082969),(1729,10201251873),(1730,139103992938601),(1731,136905037242417),(1733,1121530463204991202),(1734,544988887131619353),(1735,79171347497041),(1736,824254950418858126),(1737,517972787932577842),(1738,1121520563170099286),(1739,1139540463399174320),(1741,1139547609419391129),(1742,53196684130196252768264239),(1743,9335079438573729448093),(1744,76473745596113477571117213),(1745,1139514622124294240),(1746,1026919683100909713),(1748,76473302495884611707854864),(1750,68915671624574030218207382),(1752,4243233078744013266991),(1754,136905036734609),(1755,42041886268590916089292012342417457320),(1758,8523296578743491698762),(1759,3154460689),(1760,517972787194454103),(1761,626472922410534920736828252247),(1762,139102986395821),(1763,9335174022959916589201),(1764,1116992772810154000),(1765,9150404794860983148576),(1767,9298276005919270027313),(1768,68915560944110687472648338),(1769,1134986277444886544),(1770,134702188167317),(1771,9335079425928473149594),(1776,623996742166823858299408408726),(1777,544992736026746935),(1778,963145159215549239614530404367),(1779,68915671624570731414888598),(1780,136904768684089),(1781,1022373746100854831),(1782,114905878028302),(1784,9335174031207529119901),(1785,98410317701146),(1786,626472922373564849406182137915),(1789,73148535320217816925634729),(1790,8121000024),(1791,6752183897313234911246),(1793,136904701575352),(1796,94011398602766),(1797,8966158054153451397289),(1801,76473229087275015120158865),(1804,8965959894120512241802),(1806,9335043388333347782801),(1807,1058470169796780186),(1808,626466575550026989830371754123),(1811,1103507265045233832),(1812,76169041687463665823301664),(1814,129208186937489),(1817,9187505485984321437849),(1821,9335043392731394293913),(1822,6789217056979600720008),(1823,68915560944106288419381383),(1824,828762948092739721),(1825,616565172479390371604883185760),(1827,6493961058811382947976),(1828,67129725839514305318606327052386033698),(1829,69823878640316193571020950),(1830,626471110792940645996469362838),(1832,9335174031210683146397),(1833,5030572427117288183897579773370488),(1835,6899775871448246394894),(1838,75264598429046121972506671),(1839,626472923480509139505218986080),(1840,9335079438573729325213),(1841,127008761127081),(1842,9150404784418038702128),(1843,9335147005764628701372),(1844,689133765914607702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076481 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa441318a2b0689 0xc2c18383050352 0x434129834d8722 0x137426d869c84a7) (w 0x1f9432b81dd12f2 0xd843b388030f86 0x9ec13c835b071a 0x258c3528c1c8823)) (q (w 0x177c2a586510326 0x16cc30986150bc2 0x1f8c5e183c30946 0xf0e3ec874d0f6a) (w 0x2141f98d4d02b9 0x1cdc72986c501d2 0x5dc24c84a1024a 0x29bc28585070766))) (q (q (w 0x16b4509843b088e 0x137c3e088010dea 0x128c68d41258afe 0x18d4294857f024a) (w 0x9dc1e184df1aee 0xe3c21d890c824b 0x116613b85090a0e 0xe3c72489790d61)) (q (w 0x7141928768871f 0x50c05b884b0256 0x5840b28e2d0282 0xecc0d680e91026) (w 0x16ac22384490afe 0xe3c30a854b0b5e 0x136445384dd09b6 0x206437b84a308b2)))) (q (q (q (w 0x201440187c30fca 0x9ec20881250ece 0x94c13b827904fa 0x740b88123021a) (w 0x2de02a80470672 0x1ca43ef8c4b1b41 0x48e196860516a2 0x1acc16081a11c7d)) (q (w 0x23cc6fa8df10286 0x4d406e83450246 0x4dc131808f02da 0x18145a8833918ae) (w 0xc1414883070352 0x1b9a091c10d065a 0xcb43028b51137a 0x2d444de86f0824b))) (q (q (w 0x20aa129c32d0c0a 0x162c11e86450876 0x4ec04b8b568823 0xd241328573027a) (w 0x1044129820907ee 0xc1c0d4835b071a 0x9dc19683050522 0x134613d827d04f2)) (q (w 0x2f4c0b680310f05 0x30ac1a28253026a 0x9f409284d104a7 0xa44183812304ee) (w 0x48e086832d060a 0x496309838b0a11 0x134632285d309b2 0x5b456781430d91))))) (q (q (q (q (w 0x38fc0d48263011e 0x13b63fc810d060e 0x13b4194832519f9 0x1c7c2cc84d089db) (w 0x204439984a309da 0x171c2df881489a3 0x13b628785d30522 0x12b40bf828b0de9)) (q (w 0xc2c1948325072e 0x26fc50984ed060a 0x43439b84f51446 0x492276c5310b16) (w 0x174c26c84ed0946 0x13442c586410c8a 0x43462b8137069a 0x1f8c0d68810824b))) (q (q (w 0x1364322857f138e 0xe341c481dd0822 0x136c1c741dd84ee 0x128c22c89c709ba) (w 0x1f7c3de87f70eb6 0x10460ee82771022 0xc240b681a90961 0x30ac1a38291026a)) (q (w 0xf9420844b18412 0x9dc64481dd0962 0x2dc091810d024a 0xce400e817100aa) (w 0x93c5ce4055808e 0x137c3ef40b78b56 0x29940dc41239026 0xc346bb82010ba6)))) (q (q (q (w 0x1d6c0918a6b061e 0x1e5440987df0fee 0x1a2a092c3910616 0x77c19187870ca6) (w 0x61c16380cd05da 0xd1c12f8095012e 0x6e6104882f1856 0x16a439e854b12c1)) (q (w 0x28c20eec6e7088e 0x61410086350a52 0xc3c53584df1aee 0x21d2191c391061a) (w 0x111c2d4854b18d6 0x5fc0ee83230dee 0x283a191c405072a 0x32942a58ca70a1e))) (q (q (w 0x2ee422382470b52 0xce42c683230dbe 0xd64092839502fe 0xe04126815e824b) (w 0x121c24181670647 0x38cc31180830bf2 0x22740dc812514e6 0xd6408b83910616)) (q (w 0x49630283390706 0x1554208cc6b100d 0x204c3ef89b30a96 0x186471944878f2a) (w 0x17344e685ab03ba 0x359c4e2851b0afe 0x32243f286e70fc2 0x149c53a81a683bb)))))) (q (q (q (q (q (w 0xfdc0d68d9d0ae6 0x9dc14d829303ba 0xa440c3820904fa 0x27944a7879683bb) (w 0x1e2c3cd83f7128a 0x121c615829103ba 0x26fc2f5851c83bb 0x1e471986231422)) (q (w 0x1f7203ccc8914e6 0x93c5e389bf1bd6 0x2ee403c832f0702 0x1e61ac87e50dce) (w 0x141c243ca4f1289 0x16b4454843b07e2 0x15842bf832f1246 0x26cc31a80870a96))) (q (q (w 0x32241ac8a1509be 0x104c40b408784ee 0x38cc31185d30bd6 0x37ac40644d194e6) (w 0xe041278bc7137e 0x1bdc5dc84d1065e 0x322413e8079010e 0x1a6a03cc33904ee)) (q (w 0x152c653857f077a 0x137c4d98bb90c6a 0x1e43c5879b0dbe 0x49413b827d03ba) (w 0x5c419c801d06b2 0xc450881d680f3 0x4d40cd824f02da 0xa4416b83450702)))) (q (q (q (w 0xd34183830504ee 0xd6403c810d065a 0x347a03cc1710672 0x93c18a40878186) (w 0x20646f1854b0b56 0x11e44758153002e 0x9dc13c827d1b9e 0x116200bc359010e)) (q (w 0x21e40881230946 0x121a061c3c30fc9 0x12843e086c507e6 0x10ec2838a6f0946) (w 0x18d4294857f0b5a 0x3202092c4df1aee 0x152c7168381064a 0x136c26e838f0c2a))) (q (q (w 0x206437b84a308b2 0x4943b388030f86 0x9f413d80870186 0xd34258827704f2) (w 0x45c03c8017021a 0x11c19c801d02e2 0x2a9200bc05506b2 0x164457a407982ee)) (q (w 0x33f2043c89d0c72 0x1ccc1be837b1b8e 0x22741ca817f0de2 0x30e1ac83910616) (w 0x49621984c70921 0x1b7c68382cf0de5 0x143c6da85610dce 0xdf41bd8ca5095a))))) (q (q (q (q (w 0x54e19c8087113a 0x2e1c28e8ce11269 0x91c1208bc714da 0x28f439841dd913a) (w 0x32942fb850f1952 0x1c8436c81dd06fe 0x6e4061808702a6 0xe540bf83910616)) (q (w 0xce40b8811718ae 0xd32043c60506b2 0x5c404380c3821a 0x213457a408786b2) (w 0x14bc12786390b2e 0x6e64b0878a82a7 0x1e4a0eec4110f29 0x6b43688527117e))) (q (q (w 0x5b4079899503ba 0xd1c1a18135030e 0x23c12c8095012e 0x152c21d81b913e6) (w 0x54c2d585ad1422 0x1cc20a9c27706b2 0xdf445484d91376 0x366c28e867f126a)) (q (w 0x1bbc5dc8a73137e 0x9dc5088c8904fa 0x269c29d41dd8b16 0x6e40ee83bd16fa) (w 0x8f4508854b0876 0x6e613b858b17a6 0x7762bc82411949 0x9ec13c81b902a5)))) (q (q (q (w 0x9f413b825282a7 0x4341828291060e 0x740438153065a 0x21e0b883590672) (w 0x6e64088de30f29 0x2d5c35d8297034d 0xe641df813d0caa 0xd1c0c380cd0ae6)) (q (w 0x30ac1fb86d117b2 0x152c21d81b90412 0x9e413b85ab0b5a 0x3cc17c425384f6) (w 0x7f409581a9062b 0xa6c5ac8b52871f 0x173407088408787 0xed409244118b96))) (q (q (w 0x203c208851b0a8e 0x3a41c781eb0786 0x112467e83b30092 0x140c68185af06f6) (w 0xc4c2a580790726 0x1d6c0dc84a3189a 0x6b440887bd0fee 0x18f420a85971b52)) (q (w 0x94c2bf824f0c72 0x9f413c83590672 0x3a613b8c8904f6 0x30ac238829314b5) (w 0x128c62686130786 0x1d343f188c30fbe 0x9e413b878b0fb2 0x18a41ac80e904f6))))))) (q (q (q (q (q (q (w 0xb3c28c881481d3 0x4962878de3104e 0x1e64129cab30a19 0x4943f1438f90b2) (w 0x152c21d838f1bc6 0x162c5e9823d03ba 0x1732092c2770672 0x3a2082c5cb020a)) (q (w 0x120425f40e9824a 0x226454c812b0892 0xdec67e83290092 0x128c03c873306fa) (w 0x1ef43fb875b0de2 0x260a03cc3591022 0x14fc40a830908aa 0x1bd454c889b0a32))) (q (q (w 0x94a092c50f1912 0x4943f142538946 0x7742a5843b04a6 0x162c5e9823d131a) (w 0x434258827700f2 0x9e41ac833901d2 0xce400e827b04fa 0x15400b808702e2)) (q (w 0x1b443c94079808e 0x156421d81b9104e 0x3a62d585ad0a96 0x15fc20a81ad0119) (w 0xa346e440e981d2 0xdf41bd89c101d2 0x1e4a074c8c308b6 0x23451b854b141e)))) (q (q (q (w 0x772046c56917a6 0xa342c5808d0a1e 0xdec4e0833901d2 0x30c6e4845b06fa) (w 0x315c1ca817f0722 0x5c043807906b2 0xce40b8801d00aa 0x288c27c4017808e)) (q (w 0x19043228a130906 0x29cc03f80ba808f 0x106c1d940558252 0x1fe072815c80f3) (w 0x1fa4539815311ad 0x9f4374887d0f8e 0x194a043c2770eea 0x6c407f808d827a))) (q (q (w 0x33cc1ac88f315f2 0xf0c2db85d916a6 0x1fb2074c413059e 0x4966ce8c6b1b0a) (w 0x15fc28784fd0c7d 0x342c10481ad0ae6 0x26fa0a9c5ef0fae 0x54c3f6858b0a32)) (q (w 0x4943f586af0766 0x1fc442e80e90fde 0x1d443f3878d010e 0x1f5c3e387e90f6e) (w 0x1dd413e86e910fa 0x1fb2043c277002e 0x3a62bf858b035a 0xa4428c82a50fdd))))) (q (q (q (q (w 0x774287853f0612 0x12c454c87ed1136 0x11c1d983591266 0x25f407485ab1426) (w 0x1ba443e8087021a 0x1f1c3f4827704fa 0x5c3eb83390eea 0x152c2088d06810f)) (q (w 0x17a451e8c6b0a1e 0x15dc20c8644824b 0x1fb42c581dd137e 0x1fac28e81b31686) (w 0x1a1a0a9c3390eea 0x1f1c3f7815305a2 0xce409241538fae 0x2aec39e41258f1a))) (q (q (w 0x15544d88a730b2e 0x54c2f481250fd6 0x1e343e387750fd2 0xcec1e08652824b) (w 0x6040498261040e 0x6c40d581930cde 0xd7c1ae835b085a 0x1fc442e88e10722)) (q (w 0x1f9c08b878d024a 0x1dd43e387b70ea2 0x3452092c087002e 0x32c6258d9b16de) (w 0x1902065c7e9065a 0x1dd40748153920a 0x143c604882c8363 0x13d43f589bf077a)))) (q (q (q (w 0x3a432086451392 0x1fb439580cb0362 0xd3409b835906be 0x1f5c19c87750f8e) (w 0x1a1c3f540cb821a 0x4de64d8dd081d3 0x5c04380cb0249 0x1fb429a816c810f)) (q (w 0x143c09a80f303fe 0x23ec2a88b8f1856 0x1f1c22a829b059e 0x3452065c7d706c2) (w 0x38b45398233164e 0x143c2a58bb9170a 0x367451e8c6b0fda 0x9f472e86e90fd6))) (q (q (w 0x1e343ba87e904ee 0x1fac28a8a3c824b 0x1fb4328846f0cf2 0x824100830d061e) (w 0x494535883503fe 0x1d443f380cb0fde 0x1dd43eb83610f8e 0xa4c53a40cb8f1a)) (q (w 0x28f46ce88330a2a 0x2be20d8c2770366 0x22ac1b181810cde 0x1daa0dcc27d0412) (w 0x14645dc8b8b1712 0x1fac35781b90fda 0xf0c37487ef0362 0x39941c9827704fa)))))) (q (q (q (q (q (w 0x1e3406587f110ba 0x1f1c3a887e7022e 0x1f5c3f983610672 0x32e00b8775010e) (w 0x138c2e082971461 0x17544da84550c62 0x96426584388363 0x15fc5c783450c6a)) (q (w 0xd8460d89bf0522 0x96c6f685ae8373 0x143c29b853d0a96 0x6e613b83bd0372) (w 0x26fc155858f1a29 0x1fac28c8c1b131e 0x1fc40d887ef0372 0x1fb43748bb912fa))) (q (q (w 0x9dc13c827d04f6 0x32c08680c30962 0x1f1c3f487510fce 0x1fcc1b087d70eea) (w 0x397a043c017010e 0x9f4374887d14e6 0x1a62061c7e904ee 0xe143f680cb83fe)) (q (w 0x14740d98db104be 0x6c63f787c70fd6 0xe1468a81a91831 0x136409a8a851b86) (w 0x145c685875909ae 0x1f5c3f784550fda 0xe120dcc1b10f8e 0x1542065c25f0196)))) (q (q (q (w 0x36da0eec2ed05e2 0x1882100c7e91b46 0x2a842ae8a7113fe 0x6e455182010662) (w 0x1fa43f784550362 0x6e63e3878d0fae 0x1574100cc6b0fd5 0x368c1988d070a96)) (q (w 0x37ac3f5425385e6 0x94c3f68d7f170a 0x1f1c06181b90bd2 0x3a2061c78d0fae) (w 0x1dd43f685171b62 0x34520dcc7ef0f8e 0x152c2c78625065e 0x1fac28e8c6b137e))) (q (q (w 0x2ee45398e43164e 0x9f409286e90372 0x1dd43eb87e904ee 0x1e32092c7c70f1a) (w 0x34ec39541b98372 0x354c1c8835906da 0x115406581a903ba 0x1cf20eec7c70fae)) (q (w 0x166c62e8e2d165e 0xcc425e8a731a2a 0x155465489b1065e 0x143c2de85d30fd2) (w 0x6c422a81b903ba 0x30c3f981250fde 0x1f1c3c687750fae 0x51445386348363))))) (q (q (q (q (w 0x97c1c283590ad6 0x6e60d98a3d0406 0x9744a989e90709 0x2f6421a83bf076e) (w 0x82c2aa85a90876 0x15b42b9857f0b02 0x6e43f586870a1e 0x1edc3a887e71a16)) (q (w 0x1f5c06187f3024a 0x30e3e3878d0eea 0x6cc51e850f0195 0xf7c10d80788373) (w 0x32c2f581a91a62 0x6e43f58519170a 0x4940d880c30fda 0x1f1c3c687750fd2))) (q (q (w 0x30e2b08d0680f3 0x5c04380790f45 0x18446d188f080f3 0x1d642a5855909b2) (w 0x1fbc28b8455135a 0x3452065c7ed0f8e 0x13f469185591b8a 0x25cc21a4125935a)) (q (w 0x15cc2b682590afe 0xecc06581250a1e 0x1abc3f687e910fa 0x160435841b184ee) (w 0x17845eb8af90ada 0x1854308849d094e 0x1fcc6de827b04f2 0x36743f586af0362)))) (q (q (q (w 0x1d443f387ed1a16 0x9dc3e387d70f6e 0x8020d8c27d0dd2 0x11c2a58da3146e) (w 0x1f1c3f4858b17a6 0x119c4a340479772 0x10ec22484330766 0x153406481010b5e)) (q (w 0x31ac41982f90a96 0x16f20eec3bd0366 0x175422a8611135e 0x1fac357866b0fde) (w 0x2ee402387f303ba 0x9dc13e86e90362 0x1f5c3f487510fce 0x4c2023c7f10f8e))) (q (q (w 0x156469184bf066a 0x32c092810b005a 0xf7c5d285490a86 0x32e42e87f10fae) (w 0x15fc1a885c70c81 0x145c2b9856d03fe 0x1fb468580cb0a1e 0x395c04981808197)) (q (w 0x1cac0c981450cde 0x1fcc1b6836906d6 0x6cc0d587eb0196 0xe441ac88910352) (w 0x1d443f3811711c2 0x1e3442e80470fe2 0x1f1c0dc87ea8197 0x399c0a94125808e)))))))) (q (q (q (q (q (q (q (w 0x11c1c883590b16 0x1e8c3ba878d024a 0x34ec0478e5682a7 0xd641b6872b028a) (w 0x54c3f988e10722 0x217402380cb024a 0x1dd43c680790fe2 0x11e00b80870f46)) (q (w 0x1fb428b8d9301d1 0xad43f784550522 0x1e8c086832d060a 0x392a03cc7c70fae) (w 0x1bc2bd851d124e 0xbc56c822511be 0xad403c8a5102da 0x1fa419688a1060a))) (q (q (w 0x1fba037c10d0f46 0x135c22684551282 0x10e4047816d026a 0x1e63f5851b077a) (w 0x2dec09a877b0fdd 0x4343e38377124a 0x28a2065c1a10fae 0x170445381350522)) (q (w 0x11542ea875909ae 0xdd45e2891c81d3 0xad44968abd03a2 0x32c3f980e90fde) (w 0x342c03c8e4b0342 0x1f5c3e387e90fda 0x1bc3f8810d0f46 0x1e600b8087008e)))) (q (q (q (w 0x12641948e410261 0x1fbc5cc87791bce 0x32e3f48e4d0fd2 0x17041488b8d1b59) (w 0x1fbc28e84550baa 0x4343eb87c70fd2 0x306c0d489da81d3 0x43407482b5125a)) (q (w 0x1f1c3f583bd0fe2 0x1f1c3f580cb0fe6 0x2f42065c10d0fae 0x15e2074cb9906ee) (w 0x143c5d34125849e 0x17542e085bd0522 0x1fcc6f087ef08aa 0x32c725821b01d2))) (q (q (w 0x43403787f100f2 0x1f5c04387a3008e 0x5e00b87e90f8e 0x1882023c13b0119) (w 0x6a45d8406f8bda 0x21e11f8d0080f3 0x6cc636408d83ea 0x1b6c0088d628197)) (q (w 0x54e01a812c81d3 0x60616b82e50b99 0xc1a074ccd501d1 0x335464141ab821a) (w 0x35b432141b1895a 0x3c005874e8373 0x1b5a0eec7db0022 0x142c22086f5096a))))) (q (q (q (q (w 0xc9c55b42018a12 0x110464f8c708407 0x94e3768d1c8417 0x97638c84b51031) (w 0x143428484df18dd 0x80426f825c8527 0x1c6425287d4854b 0xa4e152829285e7)) (q (w 0xd52152c4a50e21 0x514549433b828a 0x58c24280ee869b 0x1b6c438436382ba) (w 0x2c0c2b284c086d3 0x2f821c2cd070cf6 0x8041498dd31796 0x1ec410488128403))) (q (q (w 0xe3e0ce8dfa8527 0xf06007800b19b1 0x2e721e1cbcf0f41 0x42415444158ab2) (w 0x265c6438ac88553 0x1166072812a885b 0x11be63784ef18e1 0x1e7a23ccc350f9d)) (q (w 0x1c9a243c703094a 0x1c22258c6f9094a 0x7445b244cb894a 0xf9c02944d19846) (w 0x330a029c0bb017e 0xa405943e783f6 0x3c617380f08167 0x2220a4c14917c9)))) (q (q (q (w 0xc9c657408986f2 0x35e06c80d689db 0x249227ec19d1ae5 0x322444d45218342) (w 0x15460d08cce8a6b 0x22522b2c32b16dd 0x149c1fa456b8336 0x149e0d188e487eb)) (q (w 0x332a2e3c1a314d9 0x66c68645df833a 0x183e0d18d648bc3 0x1312161cc890585) (w 0x6742b244c59bfa 0xa6664482988acb 0x183a2e3c28b0b8d 0x44c64c460f86fa))) (q (q (w 0x18f61228d008c33 0x26d232ec1390e71 0x1fc43f787f3114e 0x2abc1de87dc8cdf) (w 0x24c37b4671892a 0x19fe4ca87b28ce7 0x1a1e39881390fb9 0x63a345c1bf10dd)) (q (w 0x128c3d146998566 0x14150469b8f3e 0xa862b38534800b 0x1f522b3cd6f00a1) (w 0x89a35dc7f30946 0x2f241374227833a 0x32d42518d148d8b 0x1a6c3d746d98e96)))))) (q (q (q (q (q (w 0x1bae27087e28d37 0x3402392c1a918d9 0x9bc3aa872f8426 0x1d5615982fd1872) (w 0x35423b0c1bf1871 0x5fc5ee477b813a 0x1e7e0be87028f07 0x1a723fbc4830b9d)) (q (w 0xddc71047f98dba 0x864710480186aa 0xacc0c648019002 0x209e1bc835506a6) (w 0x20ae09788cd0255 0x1ada416c35914b9 0x170a417c14b029a 0x2c22426c1870312))) (q (q (w 0x11546c9409d813a 0x9fe18f827e90d3 0x319a3b0c2870ec1 0x6340cc818f11c6) (w 0x1064201487d8322 0x22461908920911f 0x225614381bf04dd 0x267244cc8c9060d)) (q (w 0xb6c58940e181c2 0x228606e8c909137 0x22ae0bf817d0dad 0x256245fc1770d69) (w 0x11d41d948c38a22 0x9d40f8872e9193 0x43419b472f84e6 0x62c0c78c230612)))) (q (q (q (w 0x16a2466c199032a 0x230246bc52d0a5e 0x155453848c1836e 0x7260e4864691cb) (w 0x1f92475c58b137d 0x1f92478c81315ca 0x1064200465d8cba 0x23f60bf86e691e7)) (q (w 0x1c4a482c17f0de1 0x37cc675490b82fa 0xe9c1d484f6921b 0x241648287ec923b) (w 0x1ba2491c5ed1361 0x5e6455870b02f2 0x772455c1b304c9 0x1d72492c28d0516))) (q (q (w 0x2b943f6475d883e 0x1064463875c9267 0x24e62b089928833 0xd961b281391219) (w 0x2662485c90b0fd9 0x24363f6872b1a16 0x284a4aec2890d5d 0xe9c4e549618b16)) (q (w 0x25b60bb872892c7 0x25ce15782130db5 0x2ad220ac19b0829 0x11dc3fb49798d8e) (w 0xd544b983528fef 0x25f60e78b0492e7 0xd424c1c8311309 0x25e44188147031a))))) (q (q (q (q (w 0x87c0c641478d8e 0x9dc1ac8b9492f3 0xc4c49549858726 0x26460ff89589257) (w 0xda24c2c985072d 0x1c466d436999aa 0x16646774995953e 0x26665088ca90aaa)) (q (w 0x5a45a7875506ad 0x9bc0e581bf04e2 0x267601881d88eab 0x26be1378d7504e1) (w 0x26ce644863d0b55 0x1a724dcc07b02bd 0xcca4ddc4af0966 0x26c05d49bd85c2))) (q (q (w 0x188c2af877c9383 0x30cc654477d8c4a 0x166459149c5864e 0x1cf41258950938f) (w 0x272e2c78a109393 0x141a4edc8a30259 0x41c35949e58946 0x56c05e49e98216)) (q (w 0x27ce0528b0e82b7 0x15ea4ffc14d15d1 0x3464b4a038842 0x1ec0a1815e9417) (w 0x286e11088f8942b 0x1c52514c2090691 0x2052515c17d002e 0x126461b84a31b36)))) (q (q (q (w 0x28ac3f74a318fde 0x72c159818a9457 0x3a521c307060a 0x291610f8bc111f2) (w 0xc12490c5d51241 0x1e424b4a4f864a 0x11545b4407985f6 0x338c2604a51889a)) (q (w 0xa1c0f880170c4a 0x1faa52dc5610b56 0x29961da83bd0a8e 0x29a62b08b830b5d) (w 0x135a535ca73164d 0xb743214a6d88aa 0x29d62fb862314df 0x2a1e00e8a850e95))) (q (q (w 0x32c2547cdd5025d 0x316c549c00f0016 0xa0c59e8b0e9533 0xcc41978d009543) (w 0x2a965d58a889547 0x1922554c00d0805 0x2a5c28b4ab380ae 0x268e2b088791346)) (q (w 0x125a400c14d1001 0x1c743954a9788aa 0x162c1ec4ab58f46 0x2af6252850c9577) (w 0x2b262bb8417137d 0x191256cc283172d 0x166447184190482 0x2b6e5d586228833))))))) (q (q (q (q (q (q (w 0xd92574c32b1a55 0x85c6be436589ca 0xb9416b85ce89cb 0x49610b812495df) (w 0x189257ac3f10869 0x1d2a582c307143a 0x9bc58f853f1412 0x2b8a504c2211aba)) (q (w 0x2b7c0b64ae38142 0x28c44b8acf04e6 0x5dc39381451a5e 0x360c144801d0f8e) (w 0x2c4e00b870695bf 0x2b7e56f87c702fa 0x8be56f822f0dc9 0xcd256fc33b0e4d))) (q (q (w 0x2782591c61b05c2 0x126428649e186ea 0x212407281331657 0x34cc21d81eb043e) (w 0x8bc060827304e2 0x350400d80490f8e 0x16ba597c19d002e 0x28c5974b3d8ab2)) (q (w 0x39a40b64b2f802e 0x5c05186c7159e 0x9dc47046c7828a 0x2cbc4f086c69687) (w 0xb7456346c78036 0x2cbe3638706958f 0x21e453484991819 0x8bc6e285e9150e)))) (q (q (q (w 0x2d3e01983c89697 0x18925a8c0170981 0x2b624dec61f137a 0x8bc4704b55978e) (w 0x2d6e06f846296b3 0x6041a985d1139a 0x92c69f4b63855e 0x26741374b69849e)) (q (w 0x259c1a8499d84e2 0x6c110822f055e 0x2dbe539867a92cf 0xe5c3938311165d) (w 0x222e3c4822f1116 0x1b94597c09316fd 0x2e0e110898496f7 0x19025c4c0a302d9))) (q (q (w 0x1e225c5c37312be 0x8844714b5996b2 0x28160f28a049733 0x9cc2a283db169d) (w 0xf6e2ac81c3167a 0x1d2c5fd8c411091 0xd64109821f07b6 0x6c1178393130a)) (q (w 0x181442a8b5904ee 0x15bc2bf8d968a8b 0xe4c4c2835903fe 0x21542a287cd0a22) (w 0x8bc3028b5904ee 0x2e643e787d10f96 0x1a042d545458036 0x84c2b7857f1806))))) (q (q (q (q (w 0x29cc313468183fe 0x18e45acc707169f 0x2ebc2d583110b2e 0x2e544ce89af130a) (w 0x1f2c3c4822f0d02 0x168c5ac46398036 0x300c18583110b2e 0x9dc6ae83970bee)) (q (w 0x6c3e685110c72 0x1f3c3e58789045e 0xf7423e84c08c73 0x17dc31089b1065e) (w 0x2d542a08a870e96 0x1f4c31c8d590aaa 0x6c3e88b990a8a 0x1f4c2aa8d8a8a8b))) (q (q (w 0x186c48f8a068c73 0x29c470146818fa6 0x15542a286390d02 0x21541cb46398fa6) (w 0x8bc2d782770d03 0x261642a8610923f 0x247a543c6050a96 0x247e3028a871a92)) (q (w 0x274e2d589d31739 0x2d663c4822f1685 0x2532035c14b00d5 0x2e66302822f10aa) (w 0x2e724c2c6051309 0x32ec48f4a87950e 0x2a1a31cc5450c72 0x247e00d82210426)))) (q (q (q (w 0x26bc0cd8b831739 0x6c117891f133a 0x8bc5a1860510aa 0x2a1e31c85450f12) (w 0x1f1c5398c1f0e0d 0x2eac4af85a30c4e 0x9dc3e5841b0af2 0xbb41e846279aba)) (q (w 0x1b742df86c107a3 0x14441cb8395061e 0x8bc3a487c90f9e 0x8843134ba78f9a) (w 0x2e9e3e98277174e 0x23c2be843b15e9 0x26bc1388c3f0b5e 0x2b2c0c94af5933a))) (q (q (w 0x940d78583053a 0xb1429c856f0b7e 0x3d42a5874b0a6e 0x1f3c5ce8c3f0a22) (w 0x2bd40ff82210426 0x1ecc3a487c9174e 0x1f5400d87d10f12 0x1f4c31c87cd0a8a)) (q (w 0xee434e4025950e 0x6bc2c185810cae 0x152c29b85390ade 0x84c3e78b9d0a22) (w 0x6c57a81ff0442 0x1e243d987490f92 0x1f4c2ed85dd0f9a 0x15ba07ac7d50baa)))))) (q (q (q (q (q (w 0x1f3c28883950c5a 0x1f3411781ff0442 0x15b4030856e8b07 0xe5c1ca830f0c5a) (w 0x160c31387cf0a22 0x17743e980f504ee 0x18e43e680250baa 0x8bc3e485450faa)) (q (w 0x1f4400d83390f12 0x2d643e9402584aa 0x1c9c4fc863280c3 0x1845ca835913c2) (w 0x1f4c0ce87d51976 0x28245d5895f1952 0x9428b82210a3a 0x162c5c540618036))) (q (q (w 0x1474504822100c2 0x9600d80250a2e 0x2a2451b835913dd 0x8bc5c58bb30e96) (w 0x145c2c5801b0a3a 0x2934147896080c3 0x287c2d640f587b2 0x17dc42a80f50a8b)) (q (w 0x120c3e5822f0e96 0x3d62c586410c8a 0x191466f881b1345 0x1564422819d0b16) (w 0x1b922c1c5170a3a 0x3d22edc28d1b7e 0x3d600d874b06e6 0x1dc407a85db146d)))) (q (q (q (w 0x86c0ff851d004a 0x18628b801b00c2 0x15fc31a85e70f8d 0x380a2edc3590faa) (w 0x22dc2eecca9158a 0x1f4c5088bc71aae 0x8bc1ac85db0816 0x5c61245db8a3a)) (q (w 0x1e2418980250c26 0x6a2f3c0611976 0x22dc50846279512 0x145c313821b0aea) (w 0x6c3c480250bb6 0x1842f387d30bba 0x15d454446278a3a 0x14743138d571422))) (q (q (w 0x9403085db0a2e 0x179c3e9801b0f12 0x2b1c2ba8aa48bb7 0x14742aa8a110586) (w 0xa3c030801b0a2e 0x942ed81a1033a 0x189c35587d28c4f 0x1dc43c4822f0dca)) (q (w 0x179c3e94627804a 0x18444587d48bcf 0x2cac4d846278c4e 0xb0c21d82e10f8e) (w 0x155431382770b5e 0x1842ed81a10bce 0x2882030c22f0a3a 0x1c1c18889bb0dba))))) (q (q (q (q (w 0x13ac27787270d8e 0x1e243d987490f92 0x190c41686228bb7 0xd9c27445e78bea) (w 0x35141c986c70e4e 0x179c3e98855185e 0x9ec13c85db0faa 0x8bc3d987490f92)) (q (w 0x1f1c3e58a4d0ee2 0x1f4a274c49909b2 0x222c47087d50bce 0x1f2c526878909d2) (w 0x143424c850b09b2 0x9421d822f0f8e 0x27dc60f801889d3 0xf3c34e865b04fa))) (q (q (w 0x142c286846b0812 0x24c21a84370f8e 0x1ecc3e484e90dca 0x943b88789045e) (w 0x7d407a40198876 0x238c11e88450436 0xf3e01280610036 0x26120edc1db04c1)) (q (w 0x10401d44099976 0xbec18880f30e0e 0x31414e884905ea 0x9ec13c86e516ae) (w 0x23c04a80970126 0x754162825f0a72 0x1d2c0d988ab078e 0x158443d85550abe)))) (q (q (q (w 0x1e242a584090fa6 0x75601287710fa2 0x9dc0edc88b03b5 0x89410d81d50b5e) (w 0xf3c3ea801b03fe 0xa7600c80250ee2 0x76e01281db0ee1 0x75446f8069017d)) (q (w 0x9dc13e85af0dca 0x1dc41e787d503b6 0x15f45c38019004a 0xbd2034c061053a) (w 0x18bc31a85b70712 0x2be421a86b1081a 0x222c5bd41d584b2 0x119c1dc81d50713))) (q (q (w 0xecc162853b0a72 0x21ec2af874b0366 0x152c20487d30ac2 0x1e243d987490f92) (w 0x943b887d10f96 0x67454441d58faa 0xe5414783590773 0x7542d782771116)) (q (w 0xf3c3ea822f00d2 0x106c5c38019004a 0x15e42bf857d07e2 0x1a600d8061053a) (w 0x300c21285a3169d 0x36520eaca850bee 0x24c1318b7f0352 0x1c1c0ea8d570dca))))))))) (q (q (q (q (q (q (q (q (w 0xe5c3e9830b0622 0x1f2c117827711c2 0x1d642da856c83ab 0x190c3e284d907ee) (w 0xecc4c283730bf6 0x2cf42ab87d30e96 0x166406587cd10f6 0x16b42a5857f0b2e)) (q (w 0x1e2400d81d50b5e 0x6403087d10f96 0x943b880690f9e 0x32c43d87d280c3) (w 0x1f443c4854b0812 0xee2065c0250ee2 0x76c147835903fe 0x166c13b888b072a))) (q (q (w 0x32c4e785a90b5e 0x1a43e780610faa 0x64012822f0036 0x24c13e82628033) (w 0x2eb46aa40258dca 0xabc5db40618ba6 0xfdc2b84069975a 0x21240538d328197)) (q (w 0x1d2c6ae8b95043e 0x7563218bad00d2 0x7fc2bf80cb0f89 0x35745ca82210f9e) (w 0x17c46ae8d970be2 0x6c00c87cb03aa 0x24f440d8a6883ab 0x76c5a587c683b7)))) (q (q (q (w 0x6455f87cb0ac2 0x98e11783590036 0x1d2c13185e9157d 0x6c0ea835906e6) (w 0x1b920eac019045e 0x151452682638d56 0x16ba147c7cb045e 0xe5c3728277149a)) (q (w 0xecc2b1829d8d56 0x1f4c42a828f0b2e 0x1e2411785e90bde 0x7543b880190f96) (w 0x1f2c117829c8773 0x10943e583b30ac6 0xa763b886410c86 0x9dc17a8b3d126d))) (q (q (w 0xa4428588e10876 0xa7423b87c70b9e 0x1dc432184d9045e 0x1f2c0ed87d2853b) (w 0x76c189829c83b7 0x1e2400c89df0c86 0x30c42a41db845e 0x1d2c1dc81db0616)) (q (w 0x33e2061c1d50032 0xabc1b980f5163a 0x6c00c80c3033a 0x215414740c383aa) (w 0x2fa42f787710fa6 0xddc2cc871f15b2 0x6c00c87890186 0x3d623b8b5a8187))))) (q (q (q (q (w 0x7561178561157d 0x76e3ea822f1299 0x2c4a147c9e10e4e 0x754147829d8622) (w 0xd6400d80c30f12 0xd2c64a428f84aa 0x215413b8ca9133a 0x7541c983950616)) (q (w 0xd6400c822f0ad2 0x75600d828f02e2 0x9dc6ae89670031 0x7543e78221133a) (w 0xee600d828f02e2 0x14640928181070d 0x30c00c89e10772 0x1f3c00d828f02e2))) (q (q (w 0x7bc137412583aa 0x1f3c1108125050e 0x6c147817103aa 0x27845cc8726824b) (w 0x1f3443d85590fa6 0x75606187d50036 0x1d2c28d856118cd 0x26bc10982210696)) (q (w 0x6414781711aba 0x494172801b0186 0x76a092c1d50a66 0x1b1c13141d58186) (w 0x1e2411781d50e4e 0x152c617861483ab 0x1f4c0ea88550fa6 0x5a413941d590aa)))) (q (q (q (w 0x1d2c1508b630a7e 0x2b645ca89730442 0x643e581d502e2 0x756092801b0186) (w 0x87c61e8061123d 0x6c0618019172a 0x1860ea87d3024a 0x6cc2a5892b0031)) (q (w 0x1f4c03087710f12 0x1860ea85590f9a 0xa720eac50f0a71 0x1c9a0edc78904aa) (w 0xbd44a6829113a2 0x1e2411781b303b6 0x49400d80c30faa 0x2c6a0edc06110f6))) (q (q (w 0x2b6469f874b0a36 0x15842aa81db02e2 0x49400d801900c2 0xd44110851a80c3) (w 0x35741578b1b03b7 0x7560ea8b1a84c7 0x21c1ca836d15bd 0x98c3b881b303aa)) (q (w 0x1e24117855510f6 0x30c3ea80190f96 0x9dc092854b0036 0x9dc340806103ea) (w 0x182a030c22f00c2 0x1264284850d0886 0xdac31287c70326 0x1f4c185830f061a)))))) (q (q (q (q (q (w 0x23841cb83950dca 0x1ecc3a487c91116 0x9dc0308789045e 0x1f52092c0c30faa) (w 0x7563c480c30712 0x1c9a131c4df0a15 0x1c1c24c86c7130e 0xc2c18886250f8e)) (q (w 0x8bc41982f50fa6 0x6cc03080c30faa 0x75413e86e50f12 0xd644e841d58522) (w 0x1b1c38383110726 0x943c4801b045e 0x1892012c7890366 0x25341858855144a))) (q (q (w 0x8bc012872709de 0x1f1c03080c30faa 0x34e42b6402583aa 0x163c01c87cf0a1e) (w 0x16ac2bf82550336 0x49403080250f9a 0x2e7428c8d488073 0x943e685af0072)) (q (w 0x640618061024a 0xe634489d2804b 0x1ac56e88971061 0x88413782710062) (w 0x6406180610072 0x6c0128771024a 0x126c250869c8033 0x96277850a8037)))) (q (q (q (w 0xe613a88f903b1 0x1242030c3610c69 0x6d429e406b92a6 0x146458c40c38a2a) (w 0x6d618987ae824b 0x7560cd85990a69 0x2c7a147c29b0691 0x15b43de429d850e)) (q (w 0xff21b5c39b073e 0x7d44224389882e 0xde419d43b9847a 0xf3e5a087d68677) (w 0xde44e843fd802e 0x110e1128b908813 0x13a6194832503b9 0x1b6a14cc81b0531))) (q (q (w 0x225413785458506 0x224c3f54563854e 0x166e55787d68ae3 0x2a5a2dac4a50dad) (w 0x105c50145b7877a 0x176e0898698882f 0x13c2cb84470b61 0x7f41f58129122a)) (q (w 0x4a610f8562809f 0x7f63f08b750fbd 0x1da2b1cb750e65 0x2bc2d644018802) (w 0x2e4412782471382 0x864003810d07ce 0x33c42b086db0bb6 0xad417f82a7113a))))) (q (q (q (q (w 0x1dc455787728bcf 0x874372460b8efe 0x221c24946278dde 0x9341aa462d843a) (w 0x53408684c10bce 0x1b6c2ed82190abe 0xa9c44e8cf10ac2 0x16b22f3c2b505fe)) (q (w 0x1002124c24904a2 0x534057824902d6 0x1b6c2ed8219170e 0x147444e8cf10ac2) (w 0xeb415a82a70bba 0xbfc2f386230c02 0x26c03e80528493 0x1b6c003810d1b4a))) (q (q (w 0x33c42b08249054e 0xbfc44e82a7056a 0x8bc1ca407d8bb6 0xd6450e85470c5a) (w 0x92624c80f306aa 0x182c13080930c4d 0x7fc1a58583131e 0x13c13b828d0492)) (q (w 0x158449c86210932 0x4a40a6807d1002 0xbfc07982b5113a 0x13e2ed80070602) (w 0x1f62e0845503f9 0x4a618385dd03ad 0x7f6195856119e1 0x66c1c9830b0251)))) (q (q (q (w 0x26c029412986b2 0x5c094800702f2 0xd541268b310eaa 0xa9c0cd82190292) (w 0xad40a68007009e 0xad40fe86da8253 0xcb46234149854e 0x4a40a441fd913a)) (q (w 0x32ac00b412983fa 0xbc0b64149865a 0x4a40cd8a4303ae 0x4a4268804f060e) (w 0x3704515402f8566 0x75e1fe822f1216 0x2f1c28e85790726 0xbc18582fd04de))) (q (q (w 0xd6459888a70292 0xacc49383551516 0xad40d1819b0252 0x242c57283ce805f) (w 0x1c2425285088293 0x142210cc7d70f8a 0x86457287ed08f2 0x52612a80170292)) (q (w 0x2c640a48b0f02e1 0x4d409482b50a3a 0xbc0a288a702d2 0x28ac43b83ce8293) (w 0x1f1a124c017045e 0x1fbc130c7d710ee 0x1c5461b896a85fb 0xdb44f842ff90ee))))))) (q (q (q (q (q (q (w 0x862200c7d50e4e 0x92417e840105fe 0x229c0a48883002e 0xbc09a814502d2) (w 0x370461a402f856a 0x1f320a4c509186e 0x1f4420087cf1186 0x37043f641498292)) (q (w 0x8640a487ef0f8e 0x229c0eb8017114e 0x86c00b8363002e 0xd2c1a782130486) (w 0xa9c159802f03fe 0x8842bc402f856a 0x75e1558a4e8293 0x340210cc32b1c15))) (q (q (w 0x3352124c1eb117a 0x33dc0e3853f00de 0x1c5ae8bba80df 0xb0a153c1cd174a) (w 0x228c26042fd9a0e 0xbfe6548e0308fe 0x1b121a5c1c71519 0xb0a1b1cb93037e)) (q (w 0xa4452844018ac2 0x13e02783068bb7 0x9242eeccd510c5 0x7ac15a89310482) (w 0x35c0c6424985ba 0x92454f40d799b6 0x92615a83050612 0x2eca1edc28707b5)))) (q (q (q (w 0x73c1ef45e78342 0x180614485ae87bf 0x16ba027c04f0605 0x14bc31e460b8ac2) (w 0x17762ee8d008c4f 0x27ca154c3250551 0x265406b462d842a 0x18d60cf8a6a81af)) (q (w 0xa6231ccb690291 0x235c48942999912 0xf6643083d88c7b 0x28121dcc3b91c25) (w 0x534522465b8a4a 0x160e29585828d03 0xf3a344c90d0fad 0x20f458746ab822e))) (q (q (w 0x9c2363c2170b1e 0x6844cc47558442 0x1a0605286808f13 0x33523e5c55d0a35) (w 0x2fa2416c37706e6 0x20b41d98643084a 0x20ce2f4855d0ab6 0x14e241ec82d0c85)) (q (w 0x4e439545398a4a 0x215612285349093 0x10d2431c2911ac5 0x6a40274435928e) (w 0x224e10d8b189117 0x1e8c3eb83650e55 0x2af436b48978fe6 0x5e41ca827d0dd2))))) (q (q (q (q (w 0x17ac00b8a4d003a 0x16b421d83590346 0x10b40b8824f048e 0x22de5e3819b0342) (w 0x31f246bcb0316a1 0x2084240815f00e6 0x206c46b851b0af6 0x16b412682410346)) (q (w 0x10b41c1824f048e 0x188c5e3819b0342 0x265c017855f116e 0x1422017cbc70336) (w 0x16aa039c50d08de 0xbe017824f048e 0x10b433d82991269 0x66c0d0802f06ee))) (q (q (w 0xbe1278bc7048e 0x308a14ccb7d0d21 0x9bc31681cb13d6 0xe0e123802f0482) (w 0xbc120816b161d 0xc140948a4288df 0x11be017837708de 0x2df43d486870689)) (q (w 0x74225875d02be 0x9345e383591a5e 0x904587808f1426 0x91c01785ad0876) (w 0x35406e8291049e 0xc1423781a10582 0x44414c424d8706 0x93404780a516be)))) (q (q (q (w 0x2c3c2d681cb0876 0x2f1c123802f04de 0x221a017c24f0482 0x262a03ec5c100fa) (w 0x137c384424d894a 0x143428584a505e6 0xb063cf87a28533 0x1b6a1c1c8df1435)) (q (w 0xe0c5fa444b9136 0x30141ed81b08707 0x15ea348c51908df 0x1b1c14185ad18fa) (w 0x16a2363c58f042e 0x163456485ad011a 0xc8c0b0408d8836 0x51e1bc81468647))) (q (q (w 0x208658b81f5163d 0x215c1828017066d 0x6c410b899c910f 0x10a420e8576916f) (w 0x10a60f4899e883b 0x4da46bcc310fc9 0x93c36d4913866e 0x24564388211126a)) (q (w 0x23aa0dac1b50f09 0x93c49a408d811a 0xfdc2b6491f8422 0x24ae1428bfc924f) (w 0x6fc34581f114b1 0x16b40fa85a88d17 0x146c6228aaa926b 0xa413949378336)))))) (q (q (q (q (q (w 0xdb43d840298056 0x304a444c8890e46 0x255c38c494d8be2 0x1d963b2865a92c3) (w 0x15f22a2c2870a89 0x1c422bec5770c4e 0x266c249879301fa 0x1cac0b986e892cf)) (q (w 0x23c21c4173907e 0x164c4548be8907f 0x182e143860a9153 0x26162f689a91709) (w 0x266608580a70075 0x15f24cfc0410259 0x37442349c1930a 0x23242e749cf81be))) (q (q (w 0x2142464c5f11136 0x2c66a8011139a 0x2146464800f0db6 0x336a464c3d315a9) (w 0x34aa4e6c9950452 0x1042e249d1850e 0x47424b40a18142 0x4b208ec4551562)) (q (w 0x15ea4e9c13105be 0x17a449e49e1911e 0x27ce13e8b4493e3 0x1c224abc4ab12ad) (w 0x27c41b449f98622 0x1c543bc87109407 0x22443844a058e12 0x29ba448c7c50fc6)))) (q (q (q (w 0xd7c1a34a0985c2 0x5fc37a4a1d8272 0x5b40518a258fe2 0x1424105850c9457) (w 0x290e67f8de68417 0xc3c57980b50ca1 0x25445540b5861a 0x3fc6924651840e)) (q (w 0x101c207856c9157 0x28442108950880f 0x161c16e8368948b 0xda6108867b13e2) (w 0x8ea2c3c5191141 0x1044311423b89e6 0x1be40bb870a94d7 0x5f40b7872a94df))) (q (q (w 0x14443d4416f94de 0x267400b4a878f56 0x20961048824952f 0xda2555c83115b9) (w 0x285c4754369923e 0x2dbc6b64a178b16 0x7ec6564abd8bd2 0x2b16072812c957f)) (q (w 0x2b2e5868c170765 0x279255dcabb1089 0x1040a94ad589be 0x3bc171816282a7) (w 0x143256fc00d00f6 0x4b20bdc44102f6 0x33343e44af588ea 0x14a429187d90ff6))))) (q (q (q (q (w 0x2c3625184908a53 0x31a2589c50d1971 0x11ec57a4b178012 0x37c06d824888f7) (w 0x37e15a89411ac6 0x9ba1a5c34b0a39 0x25060e582130506 0x222257ac58f0af5)) (q (w 0x2c5a58ec35906aa 0x147c2e7410f821e 0x50435b4b2b94f6 0x87c57d4b318286) (w 0x2daa57dcc490d02 0x18925a5c3c119aa 0x1faa525c5611496 0x24bc29d42a5854a))) (q (q (w 0x28d621d8a34925f 0x29c08589e702d9 0x2d3e2878d5293cf 0x6140c489590eb5) (w 0x215642a89ae8eb7 0x2d5e07981351455 0x205461083bd0039 0x1adc1c9830b13d6)) (q (w 0x7340e580a51016 0x204413782710352 0x7fc13b87af067e 0x40400e4b5991aa) (w 0x1d8c18681930ca6 0x31c3cc87ff0f82 0x6a417a82fb03c6 0x2d6e3cc827704de)))) (q (q (q (w 0x23540ff8d2f0de9 0xe540bf87f096bb 0x28aa5b4c27716bf 0x2945ac86b70222) (w 0x9bc1388b5b0062 0x7fc5ae8b6916be 0x204410288d5041a 0x1ebc19f8341026a)) (q (w 0x28ae0e78d208063 0x1d925acc6190611 0x8dc23883d5087a 0x184c30a850d05a6) (w 0x1d7c1c98aeb072e 0x12d4190817d0f7e 0x95c06544b58e2a 0x9ec34682c905ea))) (q (q (w 0x203c60f839304f2 0xde4322857f0b16 0x13643fd875f0672 0x137c40b84e10e6a) (w 0x1d960be877f0622 0x195c35889bb12c9 0x9e413d835b15f2 0xc440be8c1f0726)) (q (w 0x136c26e87650f5a 0x1dfc3fd87bf0ebe 0x6cc16482f486b7 0x254434e88090cae) (w 0x10f413b827904f6 0x205425784b30876 0x14242858c1f0726 0x1fec3df875f096a)))))))) (q (q (q (q (q (q (w 0x1c540be877f0622 0xd6e3f0871506b6 0x5f44c586dd1375 0x166468785b08ecb) (w 0x136424c81c892cb 0x2934285850d0bea 0x1d9440b89650876 0x1a0c13b827b06b2)) (q (w 0xc9c19583971442 0x1fec3df875f0616 0x7260be877f0ffa 0x12bc61b84b3120d) (w 0x203c284875915ca 0x10b43228b8d09b2 0x1a0c3c485990a3a 0x12d440a81c90ff6))) (q (q (w 0xd6c3cb817d1ae2 0x30b2216c7150fc2 0x32c3e8855304ae 0x16c433b857f0d7a) (w 0x293426d843f1012 0x17d4284850d131e 0x188424c8517101e 0x1efc2b0893917a6)) (q (w 0x20546b887fd0ff6 0x95e3bf827b04ee 0x203c27081ad0d19 0xfd424c8c0f0a12) (w 0x10b416282030bee 0x1fec3af835904ae 0x35c425a88150392 0x1f841ad879702fa)))) (q (q (q (w 0x9e413b88170e2a 0x22920d6c77f04f6 0x26ec284850d09b6 0xe4c18c8af90cae) (w 0x1d7c13c827b035a 0x1dfc6b887fb0f7e 0x6b63f0871502fa 0x8c43d6888b04bd)) (q (w 0x1a72118c77f06ba 0x142428684db087e 0xe5212bcd711376 0x8c63bf82790462) (w 0xe5c51086dd0359 0x95c3af86570632 0x72411887bf0ff6 0x12d440a87e11ae2))) (q (q (w 0x1c540be835b0f2e 0x9ec18e8396835b 0x5f43bf81ad0393 0xc8445641ad8e2a) (w 0x2c21adc17d0463 0x5f40bd88ad0242 0x2c6049844104fa 0x1c540d686f30efe)) (q (w 0x128c24a41218fde 0x23241c941ad877a 0x962778987004a 0xfd640a8de30f2d) (w 0x79c1eb860d1401 0x48600b812083cf 0x8845d5895f0c41 0x12d619782e8885b))))) (q (q (q (q (w 0xd1a277c22112bd 0x18dc68b455386c2 0xc8438a80e705d2 0xa443cb8a81102a) (w 0x39c25a460d8616 0xc4440a87150bee 0x165c30644b58626 0x1a0c25a82890b46)) (q (w 0xa4409082870506 0xba42fb8c5e8c1b 0x18de0908ce501ce 0x17dc2af8a230c8d) (w 0x18dc38a8321102a 0x12d43cb830b0ffa 0x1f44518821c8c6f 0x205413f82a30192))) (q (q (w 0x202430686371502 0xc2c25a879719ca 0x1a0c1ae888d072e 0xa2414182870de6) (w 0x48419c87fb04ee 0x9fe164829106b2 0xa8e50983d90b59 0x162c40780cb0fc1)) (q (w 0xd6413f82a30afe 0x154c40b8349068e 0x66c0f786c484ff 0x12d6196830487b3) (w 0xc122a9c4c70865 0x1364473460d8896 0xa742ac8cc48c6f 0x15546a4429d87b6)))) (q (q (q (w 0x1b4440446479392 0x1b1c28b880f0c8e 0x19de3e887e10242 0x205235ec17f0fdd) (w 0x1f4435e8677153a 0x205a33bc7ef0882 0x2c9c3418a3104c6 0x126461b84a3102a)) (q (w 0x1fbc22087d10fc2 0xa1c14e46778cee 0x1a0e0868b38853b 0x1fbc22086770a19) (w 0x203a33bc7ef02fe 0x16b411e857f0196 0x14344c5843b102e 0xa243e88c370fc2))) (q (q (w 0x1bcc0908d2f03fe 0x1c543f7817d0cee 0x5b409a827e847b 0x1dec3aa89e90f5a) (w 0x7fc144823d0146 0x19dc37981211a5e 0x2024508881484ff 0x10ec28686d10946)) (q (w 0x203c065857f0b5a 0x1fbc3e887e104fe 0x48469781ff0512 0xfd213fc6770de6) (w 0x1b4440481cd1422 0x16b42d5843b0a96 0x1f8440780cb0afe 0x2c5414487ef0fa2)))))) (q (q (q (q (q (w 0x48469781ff0146 0x205a1fac6770de6 0x3164325881515aa 0xac256843b0a3a) (w 0x1acc5fe8ae3039e 0xfd410b877b1772 0x9fc0bb8735159e 0x1ff46978289162a)) (q (w 0x28c3f787d10fc2 0x19dc379823d0242 0x8e60bb82388243 0x2c2a11ec0a304e5) (w 0x254213fc371028a 0x91c67a43f58876 0x192e2d189ae895b 0x12ae19084ab11cd))) (q (q (w 0xd4233bc6090725 0x7341378ce5095a 0x1ace1ec85ae895b 0x1af61b08a0d14f9) (w 0x33ea36ec37911fd 0xa2c14684f3007e 0x1c3c4228bd3149a 0x16842d389be89e7)) (q (w 0x168466289ac8b43 0x8ac1b88c488b43 0x33ec0a0816d0b42 0x111c4be81c30dfa) (w 0x112441c88af0b8a 0x34bc14480a3162a 0x16863688712888f 0x1c642bf84df00c1)))) (q (q (q (w 0x14ec2a584f30b56 0xef42d082210582 0x29bc21d84470e22 0xa2469787071682) (w 0x1c2c0518b150352 0xac1f3444782f2 0x2c5422385af0182 0xf9e0bc80a30512)) (q (w 0x309a223c37b1239 0x632279c499137a 0x10ca2d0c1430282 0x125c250850517de) (w 0x1c5a379c3bd043a 0x151c2a58de30aaa 0x1c0437987110e2b 0x3cc0898035006e))) (q (q (w 0x1c1c5a0870d0df6 0x281201bc0150e16 0x2d427982f510c6 0x22ac324850f0a96) (w 0x6cc3288a3d0a76 0xbac38a8711077a 0x1c1c38687050df6 0x5400483e70dfe)) (q (w 0x29bc0b681450582 0x1c2c04f803b0086 0x1c62328c179006e 0xd1438983611ca2) (w 0xb5407483371452 0xc1c1848a610522 0xec02186510e02 0x241f386ff0e1e))))) (q (w 0x5b40a282c1026a 0x29bc0bc809f006e 0x1c4c0ff81248077 0x1c4a021ca290692) (w 0x143c28c8651819e 0x10e02182911ac6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(11,1425561),(12,1491030),(13,123314123386405015691821122),(14,1523798),(15,12027736550504988753992),(18,20771215915279992792381778674554478618),(20,96768768417927),(23,1121500223413608621),(24,9150639005135377096731),(27,684630165548179480),(28,8486322025257252274310),(29,7305658334299069620248),(31,139103993299125),(33,40379985984963166002203833153947385880),(35,122407096840672632358789126),(38,2434144198313054525625848377425954),(39,1121499123901980838),(41,53198934853679317580349574),(42,5050884557557899726109563908374667),(45,2150183033198864495656684560629826),(47,129757875871910),(48,68726725247035),(49,86321730297995),(52,9003105604188365086901),(53,16617195864489124568339110882378334214),(55,75264598429086809742213287),(57,9297861653862831292448),(60,69823804402924402805981206),(62,73148646198803254827737138),(63,6936682921528952774796),(65,9187437916593593720982),(67,1026919682966642856),(68,1139514620849135674),(70,1139539913643671732),(72,56630217678855),(78,96218677125259),(80,53199193202678539496857735),(87,14295900304),(88,53329468268561),(89,114910240563337),(90,960671695807917995167299452962),(91,1135035764528619696),(92,9039422560108445917239),(97,106994141370981677787373575),(101,59380809293866),(103,481939042305794095),(107,8965964399369407094918),(111,133605830910135),(112,116010826260627),(116,1094500065857601704),(120,134700644655253),(122,14832787611),(124,8117544790661948219532),(130,9003105606937009897652),(135,8929061901823173140615),(142,4243161012352741482521),(144,1982578),(145,1135035756072149085),(146,1094503917570834570),(148,9298280512273448853643),(155,8412544060560386654376),(163,9335146978822566682758),(164,1062978719843836079),(169,7969745625102869995655),(170,1139512972722692265),(173,66800826086393288456257672),(183,10470228001),(184,1425454),(185,10470162465),(188,10201727009),(189,53332219731985),(192,133605830926517),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,99515601338502),(211,194621209362531),(213,101167352037529),(214,544992186270933014),(216,129204697268392),(218,1116994974383554617),(220,9335174031757284933784),(221,10847144907794660253702),(222,14027382918),(226,100616656593031),(228,25841274978329),(233,819750800968704134),(234,1139547060603060397),(235,1094475326912929942),(236,1035927981128999046),(237,8486524694388450672815),(238,98967590600794),(240,108807751447820059793752134),(243,31737992514565309171515449),(249,900817241917956230),(254,16711983287),(256,9298275989429750079520),(257,1139547609419407541),(261,702640713217277984),(263,163425616307353245215308726278),(264,1139547611231649980),(268,9187573050422951600297),(270,56630755123222),(275,8929061902373466005673),(276,1053937981860438154),(277,1053944578930204810),(279,704545),(280,544961395582771217),(281,134702322532448),(284,53332421509149),(285,1139544310683238557),(286,96768768655505),(292,1094477526070411414),(294,4612122917624860639257),(297,810742502202146832),(299,123314123386406113793802265),(302,9298275989428407902297),(304,63228361801754),(305,563003285842821152),(319,1058448728917401757),(327,517946396431958042),(329,9298212957725321977899),(332,9297843613625127403552),(334,129208119845033),(336,76171477274750966398550184),(337,139104060145840),(338,1035911484024758359),(339,8523413677836462317741),(340,100617461899411),(349,837769598330101906),(350,1089973376620331187),(351,1089971177462849682),(352,102264782405665),(353,9298280537012527562924),(357,7545932871587363591546438876299346),(359,4243192539750297198647),(360,8375339773454902059063),(377,1134990677303369817),(382,9187573050972506030252),(383,1121523313157734552),(394,83016886444070),(401,76170444040882567483965588),(413,139100771664029),(421,73148387750768276181008531),(422,102816619602077),(429,544988884380098577),(433,579424854020289055635369484460),(434,1094443435035156509),(435,123616354679154344234074141),(436,1139547611231650008),(437,15704358979),(449,1058470169796796585),(450,76473745663672969271255192),(452,923349533773119624),(455,8929264565456276480169),(466,14794739153262386675778),(472,16980418716),(476,9335110972567750869137),(477,73450729886136926427553966),(480,1026919682631073959),(481,102265051127866),(487,10201284641),(488,891353099860532900090033365032),(492,8634125667475641458857),(493,127008761045161),(495,1040455772226838663),(498,1139539913643360432),(499,96217468248088),(502,139101979648157),(503,27203930336646697224339496),(506,136904701247569),(510,11677679649),(511,1139544311555596466),(512,9298280510623711592617),(515,58830449418317),(516,139100771729565),(517,66524480462880),(520,9003105606937009922230),(521,4280162589091381600311),(522,1135035764461404329),(523,129206643695786),(524,1139539913509281965),(525,129207784546474),(526,129207784546445),(532,100617193595030),(534,9187537022175688433839),(538,2028466290842710996841629042720774),(545,129205234262155),(547,995406031252529309),(549,9335079442970366541992),(553,1103484725190959258),(556,6789108968389319221384),(557,1116992773615460380),(558,102158438020457321854566470),(564,112434676557185976996626482),(567,1058472921193152687),(569,84672664182919),(572,128653061865561),(573,959382729375531144),(579,837753100084912186),(597,9335043359741346840601),(598,69823841746828046554751146),(600,702645111263797276),(602,1121496924475826326),(603,1135011022027235484),(609,16644776088),(610,2515318406800537372743199611224130),(613,684600475714789463),(616,1040432681274458250),(626,1058442131310518414),(628,833266547921461338),(630,1121523862846480534),(631,1103511113872875695),(632,6715177846115918069792),(633,8560108997702591389783),(637,16913244316),(638,6973684503214254375056),(649,194620672491619),(650,194621209395299),(651,16242262243),(653,15705358563),(654,16242229475),(655,136355885326525),(656,9335169496821240537242),(659,1121512869407883437),(660,1982565),(666,1117022465396441256),(668,56631627628582),(674,1026919683100909743),(679,544992186337779753),(680,1139547061408465069),(681,418884798695211078),(689,70727916354087589706612764),(690,9335174016363987919017),(691,792725903058739334),(693,1135044007644438673),(696,1053968764360220768),(702,1058470170803470504),(705,1139543761866948777),(706,655427),(707,1094503917570711699),(708,1135043453593067613),(714,1058458625931321514),(717,517966739612033046),(719,1135037413930401964),(720,94018781536390),(722,463919145969704985),(723,8597223194671170576526),(730,5608458770086332391440),(731,517970588104056854),(738,6494033123002691993736),(739,136903426154641),(749,9002443503568106971187),(750,8965928365623847772328),(751,623996742166819330510323900585),(752,69519950035413761118060678),(753,5906292803),(754,13724936101522781667380),(755,9335142475223409205418),(766,1135043461982863540),(767,1117027414004367540),(768,127557308899473),(769,1135043461982617780),(773,136903157735593),(774,626466576767516608342412034198),(775,139100033491101),(780,100616790794378),(787,130304208887976),(790,11745468555),(794,136902889250969),(795,9334597487985141678112),(796,1058470169796796589),(797,122408203798455938494070850),(798,1117022465396703432),(803,136904701657261),(804,14351864145614343323654),(805,8744806156107557232810),(806,14499438098204019736582),(807,163425615864559321056148537350),(808,70727768699057009645183000),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,130303873360038),(813,31738066224962816346259490),(814,1134992876326314011),(815,3186959),(816,3186967),(819,1094503917570801798),(820,3350807),(821,8966176092741417959569),(822,3350811),(823,9298276038908578627644),(824,1035891142120103958),(825,1134986279256449039),(826,14794739135668052885538),(827,544999883388977184),(828,3187043),(829,1139547611231617208),(830,3186983),(831,548886),(832,1026923531458699403),(833,1040432681274695833),(834,14352080331592878678034),(835,1035913683047768091),(836,1053928081154867259),(837,8966176068551893704873),(838,2515266397298923014271456770277404),(839,3350845),(840,1094503917570916527),(841,2028448957264014187361744988487686),(842,3187015),(843,14647165200672710262850),(844,842273747645841542),(845,136351924822074),(846,15052993570294320398402),(847,3285347),(848,139104597278925),(850,3187027),(851,139103993036976),(853,6040068121),(854,2515266406971510306941989988876316),(855,127007083331729),(856,14942313105852063088706),(857,8634013077484957196457),(858,702641815480746012),(859,1116972981198831736),(861,138546787590233),(862,9187451394952519966752),(866,8633913992795529773222),(867,15772016813),(868,1053922586415644778),(870,819754099772031030),(872,481941791085092944),(873,562999985160208413),(874,134156727894228),(876,1116991675178483801),(877,1026919683100868776),(878,1139531664554434669),(885,1116958684795871261),(889,2089335806503787954629580826001414),(894,684627416971264024),(906,571988146102920244094627667992),(910,32439351377949),(911,139104597016749),(914,752164366870970471),(919,68915671633582329186009230),(925,563013181447299101),(926,136905037242576),(928,819735405792378934),(930,837749804301860922),(933,98967590600790),(935,80273610948698),(937,80273610948704),(938,1058448728581857422),(940,58830046847058),(941,15704219683),(942,14832738480),(944,100617059377291),(948,1135006073687965820),(949,8670987639222433071242),(950,117269494126185788209430562),(955,98410049232934),(956,517970588104065111),(957,1058442681200550027),(958,9187505488183814619320),(960,6241755206),(961,788210208736026657),(975,837753100084658209),(997,1121524965713928361),(1019,133605495578802),(1020,2535548813854562320350263904632866),(1024,9335079424828693086347),(1037,125359158403281),(1038,1094503917638443206),(1039,100617260703894),(1040,1040455770481967273),(1041,1058448728514674830),(1042,3948067134974747607087),(1043,76471457997153916479946886),(1044,828762948495417479),(1045,55616786497414924738887814),(1046,1139535512979595432),(1047,1116995522328051832),(1048,1094477525801844870),(1049,5132066197314277501419498837278907),(1050,68723436617776),(1051,9298276039463032791218),(1052,109962371203209),(1053,127555094290541),(1054,9335151504415446753448),(1055,9597173830),(1056,837771247731761298),(1057,139104596893867),(1059,1139547611231568050),(1060,702614324535320603),(1061,1134987379708313724),(1062,7718191139),(1063,1040432131049119914),(1064,5132051337499854574891833459310760),(1065,16980418780),(1066,614088687900863194306736136360),(1067,1040432131183337622),(1068,136351656386614),(1069,9187573042176412975271),(1070,136351656443961),(1071,14315123807345938333762),(1072,16980418748),(1074,16309330098),(1075,103366643826827),(1076,4243233078744281964594),(1077,6899852479376994861102),(1078,102814740168794),(1079,1058448728581857446),(1080,1139547611231699122),(1081,1094504467595583658),(1082,1135044010932404326),(1083,517964540790104090),(1084,1139547611231748312),(1085,136904834859094),(1086,9150679564471803920518),(1087,127006881996969),(1088,1044962120432017583),(1089,1040432130981970062),(1090,1035891143059628115),(1091,74961924036126762446684310),(1092,138550948626493),(1095,14832722058),(1096,136349643341914),(1097,1058470169796780170),(1098,100617059385513),(1099,1135040709243666528),(1100,6789226060327208894534),(1101,139102986346675),(1102,16711983288),(1103,102816686727315),(1104,133605830647955),(1105,14564270256),(1107,16912711773),(1108,9335174031210683383981),(1110,30789479956497),(1111,792727552393306248),(1112,1094503917570900114),(1113,11812053097),(1114,136351858475181),(1115,71032878224387470448255144),(1116,1035927975893524519),(1117,66526963793993),(1118,102816753819802),(1119,5756041752418271895585),(1120,140212951860149181358312424294993061101578),(1121,517972787932651562),(1122,544998782736703544),(1123,129206173704365),(1125,55617229232785142051913864),(1126,1116993322700849286),(1127,563016481592983602),(1128,8633913992245169733770),(1129,136351656902713),(1130,9150639005139001606187),(1131,138554169589835),(1132,463924642386993199),(1133,129207784136843),(1134,129756063727760),(1135,129207784038539),(1136,66524144861216),(1137,139103993348266),(1138,136904701657305),(1139,9335043359741414146080),(1140,139104597401820),(1141,139103993348300),(1142,517967838720778295),(1143,1117027414004408500),(1144,1135035757280067610),(1145,15705284811),(1146,139104060407989),(1147,103915594293390),(1148,96218677321870),(1149,517946946456313882),(1150,79171347496993),(1152,129757875929289),(1153,129206576324753),(1154,128652524994593),(1156,128100017651782),(1157,128653061865505),(1158,8633778840820672847931),(1159,91812979466262),(1160,1026942225639629000),(1161,74961813355662319786721432),(1162,626472924476817994562544238760),(1163,851282596235452572),(1164,4612231007314721300512),(1165,136351858401432),(1166,16913244361),(1167,1139547611231649965),(1168,4612231017210057261081),(1169,1121529913381945525),(1170,98967925956698),(1171,59380809351259),(1172,9298280542513307254996),(1173,96218610016391),(1174,1094477526070509718),(1175,9187577528178417647654),(1176,1094477526070542490),(1177,1053895095537590298),(1178,15839396009),(1179,70730536107033769406750889),(1180,136903694672041),(1181,14564253830),(1182,136905573990569),(1183,110016824859400576166346795),(1184,842273747377692807),(1185,563016481593032760),(1186,563003285842837578),(1187,247615514018863101733507317766),(1188,127007620407462),(1189,1099011915513651410),(1190,1139544311152943261),(1191,100063276326966),(1192,136904701509808),(1193,2028466291749516060052333485178886),(1194,11812020305),(1195,936815248785276953),(1196,58830449500202),(1197,69823878608786598065922194),(1198,127007083323537),(1200,76170001165871622382092320),(1201,14832705692),(1203,8486322012607365177426),(1204,14026358854),(1205,53332488683545),(1206,85768417263649),(1207,84672462856331),(1208,1121530462130856089),(1209,73450656103665879947215002),(1210,10335993871),(1211,6510280721),(1212,842269349062525062),(1213,436896997308817433),(1214,1040428282691068039),(1215,15839133801),(1216,436896998114123801),(1217,73450877460084016599351430),(1218,1121529913650462901),(1220,436899197539844125),(1221,563003285842886688),(1222,139104865837273),(1223,127008761110697),(1224,94015425626203),(1225,1121523865061089449),(1226,1094478076094898315),(1227,8486331036855090659496),(1228,7305698874393506152583),(1229,56630755123282),(1230,8486322025807343861928),(1231,7969682573058819367047),(1232,1121523865060974759),(1233,1139547610426310825),(1234,1121529911972389045),(1235,3288653839),(1236,1121529913046130869),(1237,1094503917638443208),(1238,127558852821192),(1240,136905574113496),(1241,1044934081409015976),(1242,563016481593065532),(1243,623996742166823858302160109778),(1244,8117274542246028517515),(1246,9187523502580377649304),(1247,129758144512204),(1248,9187573052624592257192),(1249,130307362480202),(1250,1121523313090666662),(1251,139102181105837),(1252,136904701509805),(1253,1121525515335106733),(1254,73450877464594764998754476),(1255,1139547611231117459),(1256,101167352111273),(1257,972877035583225992),(1258,1121529913381945557),(1259,1121529912375042229),(1260,124806851911818),(1261,7416383835288364023944),(1262,8929066404872709161106),(1263,12684034080),(1264,1062978719508152458),(1265,123616539322239865447612450),(1266,544988887400505424),(1267,837765748428578951),(1269,133603012305043),(1270,75264635322574957228515506),(1271,11878760480),(1272,1139547611231617193),(1273,32438747373585),(1274,2312442300960211771139970346336296),(1275,30239321489425),(1276,83568923975735),(1277,837768498281513018),(1278,2028466291749552949036331521163270),(1279,129205167079563),(1281,76473745663674070930456748),(1282,8929260043158508199960),(1283,136904701657288),(1284,139102986379445),(1285,96768768565387),(1287,57181517660247),(1288,136905037242544),(1289,15839338672),(1290,990878239617589387),(1291,139103993348317),(1292,53332488683549),(1293,1058448728514699406),(1294,50031738830877),(1295,11878727712),(1297,1139536064882999453),(1298,136349106503713),(1299,1121529913046376658),(1300,481917599077490714),(1301,127005338452103),(1302,122105197364106410166902818),(1303,124802355322930),(1305,117570471157442691406618630),(1306,7315726417),(1307,1139539913844588713),(1308,1139539913643598028),(1309,1121529911972421813),(1311,48384350699527),(1312,139104597401693),(1313,68915671624572380950765718),(1314,136904701485232),(1315,815235655328219274),(1316,68723436552224),(1317,136903694876841),(1318,125358554357905),(1319,824258249557745814),(1320,9002812801486598889555),(1321,2028466291749552949036883760136210),(1322,134698295296056),(1323,14564352155),(1324,1094477526137757862),(1325,1121526063816122537),(1326,12415631392),(1327,114905475416096),(1329,1089998115900416135),(1330,1044926379458224199),(1331,136905572950073),(1332,136905573925033),(1333,75264635376617605148655798),(1334,517963990765748250),(1335,85772107784216),(1336,127558852821209),(1337,1121521666105114777),(1338,1139547609688113333),(1339,1121523315305275561),(1340,16644776141),(1341,851282596369686674),(1342,68723436617760),(1343,1121530463204597941),(1344,1139547610493149365),(1345,1139539913106481325),(1346,1139547609687875765),(1347,8634112156672665083962),(1348,8929070911221921120426),(1349,68915671624569631903293594),(1350,842273746773524627),(1351,74054676273596627674144918),(1352,8966176069101918019757),(1353,8412526041763293757582),(1354,9529679895),(1355,8486322025807008301209),(1356,8670996634326321660046),(1357,1094477525197996179),(1358,544988887064903712),(1359,1094478076094898330),(1360,127555094290574),(1361,9187505471138766872729),(1362,8929070911222122463402),(1363,1062977069368320145),(1364,13691871379),(1365,73450914353572713774268550),(1366,139104597278893),(1367,517963990832963606),(1368,517963990832963654),(1369,117570471080877648846643206),(1370,837755299040788512),(1371,1139547609419415733),(1372,1139547609687883957),(1373,9335110974768116465852),(1374,76473745663674071266197688),(1375,128102769434758),(1376,1139544312226742453),(1377,9335174018565091754189),(1378,7969700589106730524808),(1379,136904768463029),(1380,129758144512209),(1381,8966176092744169758924),(1382,414381199000559645),(1383,86321931640974),(1384,68613440138143526198296711),(1385,57128644878783260614418486),(1386,4612231007314721300560),(1387,819741454247182390),(1388,103366643802285),(1389,9187577545776241746090),(1390,1058448728716075162),(1391,544757696146978173362172469387),(1392,1094503917571096746),(1393,7674638264415126954119),(1394,58830046847002),(1395,53332488224785),(1396,1121496924341788841),(1398,66526963531801),(1399,133604757184693),(1400,68725651185696),(1401,14315123789751940145186),(1402,129206173671594),(1403,32439150051353),(1404,14905419600110645796898),(1405,68915671588532037650309254),(1406,102816485294234),(1407,1049465169229701254),(1408,436899197137166362),(1409,133605831155925),(1410,9187523493234663153830),(1411,941364485729689775),(1412,96218677125262),(1414,544988887064920134),(1415,96218878656654),(1416,14564352146),(1417,1089919493704253462),(1418,96218408689806),(1419,8929061901823173116039),(1420,129207784259722),(1421,1121529913046163637),(1422,1135000575055970365),(1423,1040428282691272873),(1424,103366643761299),(1425,1103501218134016168),(1426,66498447057536491931697290),(1427,136903694557337),(1428,1103514961828012178),(1429,614091709883496945490031198354),(1430,1117022465396433069),(1431,463901001410535441),(1432,1116979029653635192),(1433,98416425255046),(1434,8966135548799832473746),(1435,8929066404873044705419),(1436,1040432681274695830),(1437,788210208669253766),(1438,127007553093801),(1439,8523413684433464967302),(1440,83569394008097),(1441,97314899681312),(1442,32438814482449),(1443,1121529912375025817),(1444,1040450824424702118),(1445,9187519005577685860520),(1446,1139544860371943580),(1447,127004734251107),(1448,119311240331438),(1449,517946396499173414),(1450,1121523313359052973),(1451,9150373256467639918615),(1452,824256599820648586),(1456,100065759912075),(1457,133605830910133),(1458,101167352037514),(1459,1035927976296177703),(1462,8634098644228005576842),(1464,9187577545770603921478),(1465,1053905541636317274),(1467,136905037054153),(1468,1139547611231699156),(1470,56630687957006),(1472,85770296361021),(1473,1058448728513773600),(1474,9187577560622870315190),(1476,96217603424401),(1479,68723436568618),(1481,8412526042313250930856),(1483,846779546095444141),(1485,824256600088977543),(1486,1135035764528513196),(1487,99517547561103),(1488,96218878623890),(1489,102816283992218),(1490,127008760971398),(1492,1094503917638443174),(1493,102816753819818),(1494,1099011912359174291),(1498,14832787602),(1501,6862977020473640075402),(1502,788223954242453654),(1503,1139547060603052205),(1504,842269349196808334),(1506,85221144526906),(1507,136904701354157),(1510,833266548525547670),(1513,139103993397424),(1514,8486335539904828006570),(1516,58829979648070),(1517,58829979648014),(1519,68915745429565822809120915),(1520,53332219789329),(1521,73146948904731627220058258),(1523,138548934877277),(1524,1139547611231781052),(1525,53199082445646305766228104),(1526,828755250638954631),(1527,247615514129579596624601300998),(1528,102814606057614),(1529,56825859908998741122744458),(1530,1058470169796796554),(1531,1058470170803527855),(1532,1058448729185837225),(1533,1040455770549117063),(1535,1040432681274704047),(1536,139104060121269),(1538,129207784300717),(1539,1053944579802652841),(1541,7969898747490334834833),(1542,114905475383328),(1543,139104597401788),(1544,211690075019395083),(1551,53330005327897),(1552,517972787932479526),(1553,828762946549137542),(1555,136349643120727),(1556,84122774093878),(1558,57181517570086),(1559,16644243545),(1562,1053925882802675799),(1564,96768768655499),(1565,76472675504789025985822864),(1566,128104850071694),(1567,1135044010999939241),(1569,127555698098265),(1570,70730536080009972552138919),(1576,7969822201690302128264),(1577,9335156008563756302517),(1579,53330273763357),(1584,977396031527518352),(1585,14564303000),(1586,68725987016733),(1587,9298276039463032750258),(1589,468430991934283823),(1590,517972787999858726),(1591,1134986279256858705),(1592,702640713217220636),(1593,8744810635517526139046),(1595,579418809391159452893722058894),(1596,101167352160403),(1597,129204428841065),(1598,14027415690),(1599,8634121163876014088358),(1602,1925349),(1604,1876144),(1605,1135033558256771143),(1609,133602945056915),(1613,8412544060559849750675),(1614,96768768524427),(1616,134156727894237),(1617,76171476923422911161360416),(1620,136905574113464),(1621,828762948495360138),(1626,1116991675178483832),(1627,63228361768982),(1628,133047350132758),(1631,10335928343),(1632,1058442681200779430),(1635,76171477315281164759933111),(1636,139102986281117),(1640,1139541010403442861),(1642,124806650757288),(1643,8412557571359201657000),(1645,1094478076094898346),(1646,1094477526137757831),(1647,9335169527061367193780),(1649,136903225057464),(1651,69823878640316744065187990),(1652,1040455771018829958),(1653,73448811145479500027363354),(1654,56631426211878),(1657,517946396499173398),(1659,1121521114201645228),(1660,1139513522210095258),(1661,810742502202212376),(1662,1053941280395296874),(1663,824254950418882710),(1664,1026919682631098536),(1666,9187519004478308466856),(1667,1139547611231748280),(1668,1035930176594837562),(1669,7181434955),(1672,1121531013228863664),(1673,702641815480746077),(1674,98967590600800),(1676,70729023428980979902038154),(1686,134702725259445),(1687,11745443985),(1690,76170148901971942800785553),(1691,842258350858829885),(1694,96217603448967),(1697,2535548817784198423396314847182882),(1699,6863017558368784269427),(1700,127558852821201),(1701,842259452384034902),(1705,127008760971407),(1707,98967925956694),(1709,9187573052624927580329),(1711,97315168149560),(1713,133605830836370),(1716,6457126122406921297970),(1718,1121530462466408600),(1720,53332421484576),(1723,563013731606028348),(1724,436899197137412125),(1725,136903157686417),(1728,32989040082969),(1731,136905037242417),(1734,544988887131619353),(1735,79171347497041),(1736,824254950418858126),(1741,1139547609419391129),(1743,9335079438573729448093),(1745,1139514622124294240),(1760,517972787194454103),(1762,139102986395821),(1765,9150404794860983148576),(1769,1134986277444886544),(1771,9335079425928473149594),(1778,963145159215549239614530404367),(1780,136904768684089),(1790,8121000024),(1791,6752183897313234911246),(1793,136904701575352),(1796,94011398602766),(1804,8965959894120512241802),(1806,9335043388333347782801),(1807,1058470169796780186),(1811,1103507265045233832),(1812,76169041687463665823301664),(1814,129208186937489),(1821,9335043392731394293913),(1822,6789217056979600720008),(1827,6493961058811382947976),(1832,9335174031210683146397),(1840,9335079438573729325213),(1841,127008761127081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076481 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac439ac50110ed 0x2d0438880430242 0x1d7e0b681350e0e 0x1cd609087351409) (w 0x1d96280848d09a5 0x2fbc219850309a9 0xf1c1e587651336 0xed43af85330de6)) (q (w 0x2d0438686fb0076 0x1c1f386ff0e0e 0xb0409a80150012 0x27c01b816d028a) (w 0xee3858a6f02f2 0x28a4332869f0a29 0x358c17582910206 0x143c2268457166a))) (q (q (w 0x16cc3b2853d1336 0x14cc1de86f30e6a 0xf2e383870d0df6 0x4845a9838b11f5) (w 0x1c440e887010086 0xb0401d81a90796 0xdc0b68135028a 0x1c0048015013e)) (q (w 0x1c2c5a0817914de 0x48200ac3e70dfe 0x1c4c1f88a6d1162 0x97c0ff820900ee) (w 0x71c180805304ee 0x26c03d816d022a 0x6a438386fd0286 0x8240928712806f)))) (q (q (q (w 0xe3412f403b83fe 0x40c5574043868e 0x21dc2878501059e 0x19340908b190cc6) (w 0x824103803b0e26 0x34062804303fe 0x2d0438286fb006e 0xcea01bc1a90e0e)) (q (w 0x2ac438c84311c12 0x29b443b850109be 0x20c45b0896e8077 0x260a021c3571262) (w 0x1abc3358839115e 0x10c0ff825f04ee 0x1e7c0a2803b0242 0x1c1c5a081a9006e))) (q (q (w 0x264438940378dfe 0x1c6201dc6670086 0x170c26f82910812 0xec090845510ee) (w 0x2ac208ac707028a 0x140426d829f13fa 0x115453688770b86 0x4843338650824b)) (q (w 0x143c08a82c1024a 0x1c3437d8037174a 0x5437f87071682 0x1c2c0bc8a6f07ce) (w 0x847048ae0806f 0x1c4c43b84950242 0xfc41fb85030a0a 0x25c1df8439086e))))) (q (q (q (q (w 0x1c2c3838b41006e 0x3a201bc3e70dfe 0xd3415a82191746 0x2e94287803a822b) (w 0x7a40f582fc8077 0xec0e9819b03de 0x124a08ac70f022a 0x5b432780f308ae)) (q (w 0x9940478097012a 0x454613803b0352 0x1c1437d804303fe 0xce409a86ff0e0e) (w 0x193c0478c108077 0xefc07980c702da 0x10e09a8ab1155e 0x4fc28980cd0b85))) (q (q (w 0x6c42f866d0cf2 0x1d6426783f307f2 0x5dc250849b0a02 0x2a3437e411588aa) (w 0x5b438a809b0e02 0x10c1da80f30352 0x48408a8ab1155e 0x1c1437d83390076)) (q (w 0x5e453781770e1a 0xf9c37f87071682 0xdc09a870b002a 0x96c21a403b8e22) (w 0x1284282849b077e 0xc2c55784970722 0x1c04184830301e6 0x170c1678291067a)))) (q (q (q (w 0x1bec0d48ba50a1e 0x48422a813b0e1a 0xefc21b40438e0e 0x14042678947012e) (w 0x45625085050936 0x198c08180b516a5 0x2abc1df86490c9a 0x115402181151562)) (q (w 0x1c3438286fb0242 0x10e09e813b0e0e 0x2d626d84dd10bd 0x10ac4e089e50e2d) (w 0x2cfc67484cf07e2 0x1c1c06787130a32 0x141a092c3b50dfe 0x4944a9813f887a))) (q (q (w 0x192435c81a7016a 0x1bec1db83bf008e 0x1c44383870d0e0a 0x4962d9813d0276) (w 0x10f44a980970871 0x13342648507087e 0x1c1c5a0870d0df6 0x5b41808b608413)) (q (w 0x1dac006809b1ac6 0xfdc38986670a32 0x824248421987e2 0x10c09e8707024a) (w 0x4965a087110dfe 0x1404219848b099d 0x10c10c81250a0a 0xdc09a803b0582)))))) (q (q (q (q (q (w 0x1c1c5a081790e22 0x1c2c00a83e70dfe 0x125c0638764802b 0xde1de899b022a) (w 0x12345be80970de5 0x141a01dc0370a0a 0x30c5f740438aa6 0x19e46f2843907ee)) (q (w 0x10fc21e850310be 0x1154227803b0086 0x1bfc00a83bd006e 0x1bec5a0870707ce) (w 0x56385870d0e0a 0x50c50a848115bd 0xee26e813e806f 0x10e38580fd1971))) (q (q (w 0x482061c5311c4d 0x17440904115906e 0x4fe2d98cde824b 0x113428785bb0249) (w 0x86622684928413 0x48212dcc6b0031 0x414090425f908e 0x8341fd8572820b)) (q (w 0x9966338120841b 0x48217ec5cd0241 0x3f417b433b94d6 0x20445ed87e2871b) (w 0x1d6431585bc8797 0x4821f3c3f70ada 0x248c5a543fb9536 0x168c4df44319392)))) (q (q (q (w 0x2cd45d48463075a 0x14640048bfb039e 0x26fc2d18270886b 0x6641d6822311be) (w 0x1a4416d82b10daa 0x157453842b18a32 0x32844298369122a 0x5c19944c98bd2)) (q (w 0x92c2ce8b97157a 0x3354416883d0c82 0x3f400a45058a56 0x14c60be80148a27) (w 0xa240b94553802e 0x5b41a7814504e2 0x87c04e459d8216 0x1a04009409d9062))) (q (q (w 0x1e0c2ce809d0dda 0x154c15c853102fe 0x9a461f409d855e 0x2a6c5f88ba30bba) (w 0x5145f6459d8296 0x9d4397816d010e 0x6440e7810b04e6 0x16746b187830a36)) (q (w 0x27604e88650d02 0x2eb4051837102e5 0x28ec5a38b1117e2 0x154c298809d0bda) (w 0x1d145c7884a813b 0xa041388a0b03fe 0x33fc0b68a930522 0x27ac05181d7096a))))) (q (q (q (q (w 0x2741968829021a 0x7f60fe85310aa6 0x5b40a1817f0025 0x5cc08689eb0f06) (w 0x154c196882903fa 0xcbc2a241fd8a62 0x173c28d8ca91422 0x11342e9857f0b96)) (q (w 0x1d641b08d7700c2 0x1b8437b8dd30dda 0x154c0bf890511fa 0x18922cec09d0a62) (w 0x62c28d853f00aa 0x5b408380351ac6 0xa4444e8347026a 0xbe417d830b0716))) (q (q (w 0x8243ac40358352 0xbec26f89590522 0xd43d887ab0f42 0x9cc13881a903fe) (w 0x1674051809d0a62 0xa242ce40358aa6 0x143c6b140558aa6 0x1c841488acf12b2)) (q (w 0x1e6c3c2878b171e 0x7fc01a81770f2a 0x167402a80a304e2 0x7f404e85530a62) (w 0x229c3b28506806b 0xa421d85a112da 0x8ac12180bb017e 0x3cc0b681351416)))) (q (q (q (w 0x28c02a8271006a 0x8bc04e85530b3a 0xa141408a92806b 0x7406f801880ab) (w 0x7f61b88cd4813b 0x8264db85f31295 0xbda121c2831981 0xa3c14d8135197e)) (q (w 0xe2e43981208503 0x482283c5191309 0xabc09042ab8556 0x16762f68120855f) (w 0x4822d0c5f10241 0x173c09045bb8b96 0x146628c81208b97 0x145a2e6c5b30bfd))) (q (q (w 0x16cc15f45178b66 0x173e2f48120857f 0x4822e8c5ef0241 0x16cc230445f88be) (w 0x11962d9846488c3 0x4822e4c5c90241 0x16cc2fe42b5856a 0xaf62d982bc8bbb)) (q (w 0x4822f4c5eb0241 0xadc09042b98572 0x17ae42d8120856f 0x23ba28ec5b30a39) (w 0x16cc49445ed8b66 0x17c649681208bdf 0x4822f9c9a50241 0x207409045fd93aa))))))) (q (q (q (q (q (q (w 0x18ae4f581208bff 0x482326c5b314c5 0x275c090464f8daa 0x198e58181208ca3) (w 0x482332cb850241 0x16cc59b466b9636 0x1a7e2d98be28cdb 0x48236ac8710241)) (q (w 0x26ac09046fd998e 0xeee1dd81208dff 0x4822a8c5b30aa1 0x336c090471399ba) (w 0x1cbe52c81208e2b 0x4822efc5df0241 0xffc090473597d2 0x1d7e683812087ff))) (q (q (w 0x4823b2ca3b0241 0x33ac090477f966a 0x1e5e54881208f13 0x482108c2110241) (w 0x26a4090467b8cf6 0x1eb66b181208f3f 0x4823dfcd5b0241 0x16cc54447d19c32)) (q (w 0x104620881208fc3 0x4820c0c1810241 0x16cc33740e981d2 0x1fbe4a581208cdf) (w 0xe3a1c2c3850241 0x16cc113438f8b66 0x1fee43e8120844f 0x4823fec8a10241)))) (q (q (q (w 0x25cc0904809932a 0x20567288120901f 0x48240bc9230241 0x24c4090436586ca) (w 0x20c62d98aa4903b 0x48241bcb790241 0x16cc594483990f2 0x211e5b18120908b)) (q (w 0x482429cba90241 0x2a7c090406980d2 0x218e577812090b7 0x4822c1c5b30b05) (w 0x3284090406f80de 0x20ce419812090cb 0x482124c2490241 0x16cc4ee40d781ae))) (q (q (w 0x21ce44b812090e3 0x4822f3c5b30bcd 0x247c0904879944e 0x222e4e7812090fb) (w 0x4820a3c1470241 0x280c090488d9152 0x22864a68120912f 0x482452c9850241)) (q (w 0x273409046918d22 0x22ae4f881209153 0x482428c8510241 0x8ec090468b8d16) (w 0x22c655e81208477 0x4822c3c5870241 0x2cac09048c99596 0x1f62d9807c91df))))) (q (q (q (q (w 0x2c5a294c5b30a51 0x16cc08748ff8b66 0xd2e2d9834a821f 0x4821b4c3690241) (w 0x37c09049079556 0x24562d98b1281bf 0x48248fcc930241 0x1fdc09046678cce)) (q (w 0x10e2d980428fef 0x4822d9cac10241 0x2d1c09044318862 0x75e0eb81209247) (w 0x48221ac4350241 0x132409042b18562 0x141628281208993 0x48201ac0350241))) (q (q (w 0x824090409d813a 0x48628381208413 0x1b6c66a852d0a85 0x1b6e0e682428a0f) (w 0x247459288890725 0x24a61e48179074e 0x1fb2496c2170185 0xef4610853b18f6)) (q (w 0x6a41358c9b003a 0x18ac18382270fd6 0x4443f48b39113e 0x227e05380a50ea6) (w 0xcac1938bbb0021 0x4440068307151a 0x24c661687c68223 0x6a40e6894b8fd6)))) (q (q (q (w 0x26ca4a6c7e90222 0xc9c0088b0f0506 0x152c3f48111037e 0x12643bc495f929a) (w 0x18ac3e386250fae 0x1fac4a6854b12be 0x4463f48111039a 0x1e8c5e282b31745)) (q (w 0x183c3f9494d8012 0xe4c13b8361156a 0x253419c830b072e 0xcac19381790022) (w 0x444051889f065a 0x1cec43941118fd2 0x1fcc3eb87a302a2 0x1bac3f8460f8e56))) (q (q (w 0x1cee18882f68dd7 0xf9a439c90f0a91 0xf9e2b487d70ae2 0xe244fc98b0e31) (w 0x243e00380a50446 0x2e924a6c29b05f5 0x7344afc2230a2e 0x259605280071106)) (q (w 0x25ce15d8c450f59 0x1914321859718a5 0x14442b74597834a 0x260e2d185428adf) (w 0x26166178201196d 0x1ebc3f88d790e6d 0x265626c8508930f 0x34524d2c16f1569)))))) (q (q (q (q (q (w 0x29542e549a98a62 0x26be09c88769357 0x1e2a2f3c2130bcd 0x126450c872109c2) (w 0xe5a4d9c78d0e42 0x182434e835d13c6 0x18262eb85d90cee 0x8f60e182850479)) (q (w 0x19de380817d0f19 0x1e324dbc1770f19 0x1ec61449bb82fe 0x2f60ad80bd02da) (w 0x1544f28d9b0f31 0x5b4614807b0176 0x302a0adc0a30f22 0x206c0ad815902ce))) (q (q (w 0x5c05180bd0876 0x12c3c684d90032 0x26ec36f87911446 0x12e33b89b70e42) (w 0x2b5c70e8e3b0d99 0x30a205ec0410092 0x38ec0b680551c8e 0x171436641598146)) (q (w 0x38f20adc79100aa 0x59c495815b1412 0x5c051815915ae 0x12e3c8804b017a) (w 0x12c05ec9b70e41 0x26ec36f404b8cee 0x107c05f404b8096 0x17a436683b3048e)))) (q (q (q (w 0x1e442e588ef05ca 0x21dc2e5415994f6 0x1e54144877a82b7 0x5740ac894f0eb2) (w 0x1ec57d891d176a 0x2b5c3a0896f142a 0x1e6c3c584df0f22 0x1b7c0518acf0096)) (q (w 0x39c00b878d02fe 0x4d40ad4159817a 0x5b459182d51622 0x104085812b025a) (w 0x137c00c80e702b2 0x2b3c025879b0f16 0x1e340bf86df0146 0x17820acc0bd002e))) (q (q (w 0x284139827112b6 0x564050ca9300aa 0x1b7c0518acf0f22 0x2f400b878d02fe) (w 0xa14457874082b3 0x564024892b11f2 0x5fc36f80a3159e 0x2f605e878d002e)) (q (w 0x19da0acc2910b95 0xc2c1cb40bd817a 0xe544fb836682b7 0x1d8c39b86f50036) (w 0x142425187c10ffe 0x142c3f8401b82e6 0x16c46f48a1e86cf 0x5c22d8c55f0b32))))) (q (q (q (q (w 0x171613b8283165e 0x1542224c449154d 0xddc09f45e186fa 0x5c0b746778342) (w 0xdf412081731a5e 0x166414582a28d9b 0xa0c00b81788e83 0x1d040b983ed11ba)) (q (w 0xa8a1f6c5990d9a 0x5dc3d146cd8b32 0xa0c68247238e46 0x288a3a0c19b1422) (w 0x33241f681a30b62 0x1fac36880188b63 0x285c28587d70fda 0xdf42cc87350a3a))) (q (q (w 0x1c63e48dd89b2 0x145c02f88c703a6 0x28443a08a230506 0xbac2d8843b11ba) (w 0x1cd41f681a30336 0x17e664837d0b32 0x29cc00c85090085 0x136427a805f0932)) (q (w 0x68c17587351992 0x17e1be83ed0b32 0x17820e9c4550b81 0x287c36644f580be) (w 0x16c61be83ed0626 0xbac224854b04b5 0xc34412868c84b7 0x1bd4456827d13ee)))) (q (q (q (w 0x202c6cf825b1b96 0x16c43ff87631022 0xbac3148bbf02e2 0x5441f6822d0346) (w 0x166427a823b00be 0x10ec1b3425b86fa 0x8ec0d18d9f1202 0xdf42cc864509b2)) (q (w 0x367c5a18a1284fb 0xfb40d1825b04fa 0xdf427a823b00be 0x2b9c37a423b8b32) (w 0x9dc14588e10fe2 0xfb40d1823b07ca 0xdf432284d900be 0x1bac39b405f8b32))) (q (q (w 0x1eaa11dc50b153a 0x23ea12dc7330e3a 0xf44234427d86be 0x19d432b86cb0d82) (w 0xa8a1b3c30d061e 0xd9c50f839306b2 0x8b431487a50e86 0x1321e8c3ed0b32)) (q (w 0x2672026c1b304f6 0x13213dc19b0426 0x9ec0b881b30a72 0x8b41758397143e) (w 0xd9c1768538809b 0x16fc0c38295009a 0xf441bb86410ba6 0xfb42cc822d0c52)))))))) (q (q (q (q (q (q (q (w 0x61e20c88ea809b 0xa8c2e385c50de1 0xddc32085f50b32 0x16640268511150e) (w 0x13628e81870c0a 0x154433b81b513bd 0x221400c41b38b32 0x191426c87dd0eb2)) (q (w 0x1343d4880706ee 0x166417581b3030e 0x1cc2026c51d07da 0xd9a0d9c68704fa) (w 0x7fc3ec88e316e6 0xd0c1898139030a 0x18a41af871d11f6 0xa6c28e83ed045a))) (q (q (w 0x61602f804d0366 0x158a13ec5110e65 0x166432085d3030e 0xc4c13e8366830f) (w 0xd64120839311c6 0x61438d872d030e 0x1474026829b0366 0x17c1f6822d0c52)) (q (w 0xe546c3845a809b 0x28bc3a041858726 0x166432085510ba6 0x6ce42e8ab4830f) (w 0x174c31f84d90a16 0x9f621d850f0b7e 0x9f4471840b0061 0x9044e388fb0686)))) (q (q (q (w 0xa6c0c38359178e 0xfb42cc82eb0672 0x1912018c04d00be 0x2f1c28b8abb12c6) (w 0x16640d187410aaa 0x9060da8392830f 0x1f8a13ec8490fad 0xc412041398272)) (q (w 0x61c33b855106b2 0x16641f6804d00be 0xc4c308403185d6 0x4e609c8736809b) (w 0x21f426c8a5f0b59 0x1bac0c241878b32 0xfb4175850b009a 0x10ec2d5854b00be))) (q (q (w 0x6162cc81d50b5a 0x152c0c2804d0fe1 0x1cd20c2c5990b56 0xaea151c599138e) (w 0x146c3fb888d1552 0x206c20f833b09f2 0x284443e85cf0546 0x68c0d082eb030a)) (q (w 0xce4018805f0b32 0x1320c2c3ed13de 0x19143d7824712fe 0x25fa176c5991b8a) (w 0x1ebc0da804d143e 0x27bc3ae404d85d6 0xddc320848309f2 0x17c1f68599009a))))) (q (q (q (q (w 0x62026c18505da 0x61c3d1401b8036 0x13439a8377048e 0xc41f68599030a) (w 0x9041238186809b 0x8ea0c2c3770f46 0x16b400c843b07da 0x166438f824700be)) (q (w 0x1a24175804d0ba6 0x91c42181d50716 0x18fc26c805f030a 0x1342e9871f0b32) (w 0x61617583ed0062 0x206c55a830b0cf5 0x166431f81a30546 0x6140c3871f06ee))) (q (q (w 0x1342e9871f048e 0x136018805f07da 0x101426c822d0035 0xa2c175885d04ee) (w 0x120c27c841f0b5a 0x1cd402f86450c82 0xc42cc804d06b2 0x107c2d68277072e)) (q (w 0x1914320848309f2 0xfb402f804d06b2 0xdec55c401b8b32 0x17e1ee8b48809b) (w 0x33cc4fc811f155d 0x6160be8cb6823f 0x47e1178513023d 0x134c267813b14a5)))) (q (q (q (w 0x11543f38751092e 0x1294254849f0fae 0x61426c822f002a 0x2be41c84187802a) (w 0x11c2e18297067a 0x5c43b582610a1e 0x223c0a0816d0146 0x1f5c3a884d90ea6)) (q (w 0x193403187b70fce 0x1de43ac87eb1216 0x5f43eb845502f2 0x3cc08c80fb0236) (w 0xb0408f80bd030e 0x18e26c822f002a 0x209c02585130e75 0xa440a2809f0136))) (q (q (w 0x1fb2025c1790812 0x26e59984430eb2 0x21146b68c2f0309 0x36404d81130d3e) (w 0x14c4025816d01e6 0x11541bc81450812 0x136400a80630d56 0x52025c16f045e)) (q (w 0x3c40974063802e 0x3662e981588137 0x1bfa02dc78100b5 0x143c5b840f18752) (w 0x13c2089c8790bd2 0x4663c68499017a 0x259c3bc84510d59 0x23943c3878f0f26)))))) (q (q (q (q (q (w 0x126421f8a390a2e 0x10343c689b302a2 0x1e6c3c8801914e6 0x2f428685090232) (w 0x17b208cc78d0932 0x2b4c20486431136 0x47e26c878d1366 0x81414f813b0691)) (q (w 0x1ac433081930206 0x8c1e68795016a 0x645578ab11472 0x1e3c190831f0636) (w 0x14343c887870e7e 0x1e143cc84dd09b6 0x4644c5879b023e 0x2f424c878d0a12))) (q (q (w 0xf5430440238f16 0x1e3c01186150c26 0x137428687870e7e 0x1e6c08f87850f32) (w 0x1e3428481191316 0x8e3c580bd0932 0x136421d8ac30f35 0x1e2c284850d1316)) (q (w 0x2f43c6802314f2 0x1ec0c540238932 0xa2458a8ae3017e 0x47e0bf8dd28233) (w 0x29405387830ea5 0x4bc0b38d3482a3 0x39c55b85f905ca 0x30f456780a10c46)))) (q (q (q (w 0x28600b86250146 0x5660868a8f0969 0x2bfa04dc09b02d9 0x42c58a86251c06) (w 0x28c31181590136 0x14b44d6409b802e 0x10c3c641598756 0x33f2021c0190416)) (q (w 0x2b9a0c2c1dd1b82 0x1f5c39486e702ea 0x1f8c18b894282eb 0x61e07e8aaf0fca) (w 0x17544a182ef0b81 0x1c6438b8455155e 0x1e320dac7010e12 0x2f43c581d59c52))) (q (q (w 0x6461781b5030e 0x1e34126879a830f 0x26ba0dac0bd0f16 0x1c24381820589c2) (w 0x27ea120c6f90e16 0x1eaa126c7850062 0xb8426c8759181e 0x145a130c2dd1412)) (q (w 0x27ec0e682a70486 0x11540aa8261049a 0x90e00b801d0f42 0x9363d7869b1285) (w 0x93414e832f13f5 0x137c3ac87ab0d8e 0x115400b82430f62 0xc2c3d087a30e06))))) (q (q (q (q (w 0x250c5ab4243803a 0x936557850910ee 0x25f43bd8acf1675 0x20d451282770146) (w 0x4044a3426194fa 0x984408429781fe 0x216414d86d30e6e 0x1d6400b824d0946)) (q (w 0xa6c467426188aa 0xcbc130878d0fe2 0xa7e22a830b064a 0xa8e3f883611369) (w 0x2e9428386db0a2d 0xca408681cd10ae 0xa8a153c0170c9a 0x1b1c0d8426184c2))) (q (q (w 0x145c3238cfc8547 0x7422a87590546 0xa7c15382610662 0x98600e80170616) (w 0x175c55889fd099d 0xbdc2e0813b0202 0xa7e14d845510ee 0x1da419788190946)) (q (w 0x1d9c18586c7053a 0x11543ac88131006 0xa9e19282a68547 0x1e343cd84df04c1) (w 0x6a45a74261854e 0x3cc17a82cf02da 0xa6c1a282f7026a 0x98400e830b06c2)))) (q (q (q (w 0x9d40ff82808583 0x5040b48199039e 0xb7c0b2816100ca 0x2f9c26c830b05ba) (w 0x1963f980170546 0x9cc731808704e9 0xb3c0d4850f1aa6 0xb04402806505ea)) (q (w 0x7418582610536 0x2e2447e4065802e 0xd141c980f3026a 0x1f9414d836105ee) (w 0xc2c032878b0fae 0x1c62032c2a7002e 0xc2c032801514fa 0x145c6a440658486))) (q (q (w 0x5962aa83e512a2 0xe4c1cb835904ee 0x98618580150e1e 0x9bc6a982170a2d) (w 0x2f1c5a5428184e6 0x5620b2cc8902ca 0x5941418b4b19aa 0x98400b832f0662)) (q (w 0x5fc1cb426180ca 0x2162129cd1504a6 0x274c079849516a6 0x29c40d483b507c2) (w 0x145c2a18541135a 0xb846008c0f0b46 0xa24129832505ba 0x9dc00b830b0506))))))) (q (q (q (q (q (q (w 0xa045c942a383e2 0xb0619482a7839a 0x2c7c6038575027d 0x218416083351cc6) (w 0x63449d8ac48583 0x30e42a380a702d6 0x7e40fb8b1f04e6 0x22d419a837f03d6)) (q (w 0xa0428342e5802e 0xca408681cd10ae 0xb0600b82c105ca 0x9c2172c47708c1) (w 0x41c071822b02d2 0x3462176c017001a 0x5a18dc1691416 0x2e7c138431f977a))) (q (q (w 0x5c0d0831b063e 0x11543ac825a863f 0x19c0ae817502e6 0x49c138822b115e) (w 0xbb418d831f02d6 0x136417283e518e6 0x282416a8c0105be 0xb040d081a505ba)) (q (w 0x7418580170546 0x96e4ca88e6824f 0x543858c2f0e2e 0x90c1858261024e) (w 0x88428b406580ca 0x49e0f88e63163e 0x90e26c8a09114d 0x26b44bc85a317f5)))) (q (q (q (w 0x52c5048c0112c6 0x2eac1108517117a 0x21b4251824c84c3 0x954435882f1096) (w 0x21dc0ba424d8296 0x98412681cf162a 0x4d40a281690486 0x22f45d5801910ce)) (q (w 0xc9419782dd05aa 0x220a0bac0170616 0x612126c857069e 0x20c20c2c2130442) (w 0x229c0c28271096e 0xec42f38a92830b 0x5a41268019030a 0x5c093814502ce))) (q (q (w 0xec46eb418582ea 0x9345aa8386849b 0x5d4093833506aa 0x42126c185002e) (w 0x9341ba8cd502b2 0x5d400b8127057e 0x460c2835506ae 0x73442782470a0d)) (q (w 0x49c1ab83550022 0x460c28175002e 0x84c66a81591a01 0x5c09381750022) (w 0x51412184d28023 0xa620bac8bd026a 0x28dc59e81858876 0x90e0f88e630a2e))))) (q (q (q (q (w 0x110c10d8c7d15e9 0x27243238bc70a2e 0x90c67d8337049b 0x1c24383845502ea) (w 0x19400880150e16 0x1965f385088023 0x227a0bac37706ea 0x93461781750aa2)) (q (w 0x5d6384870b002a 0x262c24c8e03185d 0x90e384870b0e32 0x98655b855d19f5) (w 0x1892151c4991886 0x160c538426184c2 0x6e42fb861719f6 0x2c84268426184c2))) (q (q (w 0x145c2ba84430fc2 0x4fc2e683a9135a 0x4d458086f8857f 0xafa160c3530812) (w 0x190c225855905b6 0x30bc160850909b2 0x1154387870b04c2 0x90c0ba87070e12)) (q (w 0x1422130c011002a 0x1c2c2708015185e 0xafc1518508857f 0x9841bc86f909c2) (w 0x1c2c38481750486 0x18020bac011002a 0x90e21d8c6f10ea 0x10b4130c29d0361)))) (q (q (q (w 0x380c2aa88e50a2e 0x28404d424d849a 0x93400b409b913a 0xa7428b83da8143) (w 0x4bc1f584be849b 0x17ec67c81670256 0xa760d080c305ce 0x102417484851699)) (q (w 0x212a15fc3730c86 0x1d3c35b87531232 0xb7e0a6866c8583 0x4ac09880eb097d) (w 0x73c1ef8549005a 0xb600b85170216 0x52c0838bbd15f9 0x640168ba50582))) (q (q (w 0x5c34180a105be 0x260c5fd402d8a2e 0xafc1568199039e 0xb41b9829d0c82) (w 0x934050868305be 0x2e82016c517002e 0x2e004800b039e 0x2e8c43880d50255)) (q (w 0x2c3c2b3816902d6 0xf0410982831a5e 0x564016800b174a 0x5c12686830a2e) (w 0x2cec0e78822805b 0x6c457e81690296 0x93401686c70442 0xb600b868305be)))))) (q (q (q (q (q (w 0x6c4697827f02e5 0xd52050c6c70442 0x5144388afd17be 0x5b2075cd2f02e6) (w 0xba41568151148e 0x51422980e706e2 0x22fc4354199802e 0x28c1448bf117f6)) (q (w 0x84c680819902e6 0x28428b815901d6 0x1a0c16f802d049a 0x440ba801704aa) (w 0x28624c8e02805b 0x23f454e850d0fc6 0xa3a075c6e70882 0x6a40ff82fb152a))) (q (q (w 0x28c14d8b151a5e 0x1e2c01687a10333 0x45c00880170d06 0x7400887d701d6) (w 0x1caa075c117005a 0xa763d1827f943a 0x28610580a10475 0x1caa156c01d18e2)) (q (w 0x174c65442bf968a 0x21741c842e58b82 0x1e3414d845505ca 0x303c3f642e584ee) (w 0xba6320857f0196 0xba617485d30b81 0x7407582d10f19 0x5c341802d0f46)))) (q (q (q (w 0x30ea168c1170022 0x345449980e709b2 0xba419f828311c6 0xa6c22a82d11042) (w 0xd6413b86e9057e 0x1e3417283610fe6 0x3ac3d180110d06 0x5c08b802d003a)) (q (w 0x5b407982fa857f 0x73c0c5814305a3 0x5c13a8acf0352 0xaf416d8ca885cb) (w 0x38c0418460857b 0x2e92071c10701ca 0x29c052826b0322 0xaf40718d6905d3))) (q (q (w 0x4401680170d06 0x5a417240e3822e 0x81415640e381c6 0x45c0168011003a) (w 0x8160b982bf01d6 0x4bc095805f03e5 0x5ac13582e901ca 0x25da0f9c017014e)) (q (w 0x50c59880130946 0x2b3c0d481cf05a2 0x81407181f304ea 0x7400880170536) (w 0x4e15f8117005a 0x380c071c859155d 0x73c56b816d01e6 0xb400e81f304ea))))) (q (q (q (q (w 0x5c341802301d6 0x1c82102c1170022 0x1a0c009820518ae 0x9dc08b8011002e) (w 0x11040504013857e 0x2b9a050c6e102fe 0xf02102c6e102fe 0x22471d86450496)) (q (w 0x81426c84df0f62 0x2b3c0e7818b0286 0x2840f9827511f2 0x7415f80130f4e) (w 0x45c0168011002e 0x257c59d401381d6 0x55c022812a8113 0x162c47a8645010e))) (q (q (w 0x1e9c26c84df0f62 0x134c11f80070456 0x224085816d026a 0x443d180a1159e) (w 0xb400e80eb08aa 0x4c1348267022e 0x11404340a1802e 0x116097813101ce)) (q (w 0x2220abc28f0045 0x4bc069814f008a 0x1c41158c8502ae 0x44341816d026a) (w 0x99c0ff8117005a 0x53e11f801704d2 0x53c083810b0111 0x4c13382690142)))) (q (q (q (w 0x111c0284013802e 0x39c628815d02be 0x3e0338215001e 0x30a40c8829b00f1) (w 0x3ac22a8011001e 0x3cc08b802d003a 0x70c0858167020e 0x5c009816b04e6)) (q (w 0x14624c8aae801f 0x1c8203cc52b02b1 0x115414e8d79129a 0x253407140a183fe) (w 0x144050800f0136 0x3cc075801d00f2 0x45c0088683005a 0x5ac08580890352))) (q (q (w 0x1ec2007c017020e 0x126434d89451b36 0x88c3d58aaf07ee 0x3c3d1874512b6) (w 0x41c0b5810b0112 0x115400b807901e6 0x45c016801d01d6 0x4c40148abe801f)) (q (w 0x1a0c04d86250026 0xa608b8011002e 0x39414e84a3130d 0x4c0978c9d031a) (w 0x3ac22a8011002e 0x7fc08b802d003a 0x4c2014c00f0052 0x73c13980130082))))))))) (q (q (q (q (q (q (q (q (w 0x45c0088017014e 0x5cc105829c80a3 0x32740c680e50113 0x5c0098029025e) (w 0x3ac08b802d0022 0xa6007805103fe 0x4bc03880d30319 0x14401480a302da)) (q (w 0x3c08b8011002e 0x14614787448053 0x50414783c309a5 0x115409a807100a2) (w 0x2afc2a3405183fe 0x394051826d0256 0x222050c017159e 0x8c0288b8903fe))) (q (q (w 0x7407580290932 0x45c01680110d06 0x642044c017001e 0x354c0448c9d0142) (w 0x2e24009816d04da 0xb400e893b00a2 0xa4011800f01d6 0x45c00880170d06)) (q (w 0x10471e89e68053 0x73c139801300aa 0x1e40078029014e 0x45c0168011002e) (w 0x9c41448012801f 0x2fca014c017001e 0x1460d084fd01ce 0x22625f8a450765)))) (q (q (q (w 0x28603c84811146 0x20ac05085670261 0x28c0b58013163e 0x440078a2b0052) (w 0x17ba007c117002e 0x254427980af1346 0x4e00c8c2f0aaa 0x3c00981790085)) (q (w 0x2bc0b285ee8053 0x380c2aa8951064e 0x16d4374404394ee 0x38e0218c2e81a7) (w 0x2d62075c079054d 0x2ffc4278c3905aa 0x4fc494414f839a 0x49c06a888106fe))) (q (q (w 0x233428b857503f2 0x354c0a78b93103e 0xc2c30c80a702d2 0x213c61c82730502) (w 0x3c03c81cd17fe 0xf244a48b3c824f 0xe3c32681f90a8e 0x105c59e413f838e)) (q (w 0xf141d9816d069e 0x11940c784890066 0x276440f834b01da 0xe1c27d85dd0886) (w 0x66c0ce800f00f2 0x145c2a38bd30a2e 0x4fc0e38e6303f2 0x82c65b40338052))))) (q (q (q (q (w 0x4fc0198ce701e6 0x38c0bc80790336 0x2612019c029001e 0x2d94183880101e6) (w 0x3b6007817900f2 0x3cc0b38cf91309 0x1e41e08cd719ce 0x2e8a09fc00f02f2)) (q (w 0x55e0d0888702ce 0x5344368d1310ed 0x2c743374159826a 0x5b4054806d0416) (w 0xacc18081590a42 0x3b40e8813f02ae 0x1b6093800f02f2 0x52c18481d102b1))) (q (q (w 0xcdc66b88bd02ce 0x3c03c806d1236 0x1cac4f987a280db 0xcc036820b0dd2) (w 0x38c0bc812702e2 0xa4021800f0052 0x1f4c1ad87708067 0x1c1c3728043024e)) (q (w 0x3c01480330f8e 0x1ba411887f08053 0x2cf466489128067 0x142421d84d90402) (w 0x1c2a036c1790a1a 0x5e403680338066 0xdec2ab859680db 0x10ec26c82010b5e)))) (q (q (q (w 0x1b4019850d0a12 0x38c0bc80790086 0x9340a780ea8067 0xa4007803302e2) (w 0xce2aa89bc8053 0x2aba021cbe10dad 0x5ec37386df01fa 0x5e400980190086)) (q (w 0x166a021c029001e 0x1c2c00c878d01fa 0x3c021801300db 0xc4445640138052) (w 0x5e4385878d0dd2 0x254405780888053 0x4c26180791146 0x3cc6ff4013801e))) (q (q (w 0x1ba40368093155e 0x37fa021c1790fae 0x2abc0798ab1085e 0x2c437340898a1a) (w 0x10c0bc80890e12 0x1e2c60f87088113 0x1b5c4c086de8127 0x224049845517c2)) (q (w 0x1b92021c1790086 0x3c3e387070162 0x380c18588ac8113 0x10c24c8c2f01a6) (w 0x9dc00781790112 0xb845a540438026 0xa1c1418e031362 0x1e424c8c2f0113)))))) (q (q (q (q (q (w 0x10c0b88013001e 0x17dc188889e8153 0x32a401189f91696 0xe5c18588d31c06) (w 0x1b60bc807900da 0x56c0e6896516c9 0x9dc007817900da 0x5c414182870152)) (q (w 0x2452009c0130086 0x24c252827707ea 0x10e00c87d71682 0x310c24b81eb14c9) (w 0x115455784a509e6 0x6407e80430032 0x2e465440438aaa 0x4401687090e06))) (q (q (w 0x10e00c800f0086 0x8c0da89a31379 0x3c2aa80430e02 0x265425540238032) (w 0x10e05e878d0f32 0x1f5c44885b91301 0x3f46178aaf05ee 0x18dc14f40438086)) (q (w 0x1c3438087030e2e 0xb400a87090df6 0x61c4698c2f0032 0x61c021800f0046) (w 0x640118c2f11a6 0x263c65a4023801e 0x1abc1f285970a2e 0x12ac1ac82770aa2)))) (q (q (q (w 0x1502021c393072e 0x174c2a588e90a2e 0x5f43f886130c2a 0x23144fe406d8086) (w 0x142426787510fe2 0xed403684d90096 0x2abc55880fb01ee 0x1364021404b88aa)) (q (w 0x12c3eb8b4112d6 0x12e57c8dfe8087 0x3cc1db842f0d62 0x25ac286803b09b6) (w 0x1f045578ab102fa 0xc643f187f10ec6 0x1e429480430642 0x16243f84043985e))) (q (q (w 0x5f4606896080db 0x24e19089210fe6 0x24c3f8806d12d5 0x1f4a021cc2f0086) (w 0x10c3e3822f1b1a 0x355c2d74043985e 0x21ec21d87d5150a 0x1424286898b09b2)) (q (w 0x2d2a036c01d045e 0x27247018093864e 0xb2a054c4990876 0x98c00f84c707ee) (w 0x19e434a80a90a16 0x29dc1d2885f0d96 0x1b424c84b3095e 0x181403c85331ae2))))) (q (q (q (q (w 0x8bc3e387c90f66 0x164c4f08a82803f 0x80c400874b0436 0x7c3e2406d803a) (w 0x3c00980230086 0x143421d89c8803f 0x38e14582fe8173 0x10c4e585170c8d)) (q (w 0xa2c011800f0026 0x8cc53f40eb8026 0x34d403240ed9a2a 0x32a40b3847f05ce) (w 0x2a042768ac71c06 0x2d2c252817d064e 0x1e42aa828d01da 0x4c011804304aa))) (q (q (w 0x7e075801f001e 0xbfc3578cf7140d 0x1e4195809281db 0x3ac00f80ec8127) (w 0x8c009800f0086 0x7340518b14803f 0x1832009c0230026 0x136438c80f31992)) (q (w 0x10e284898b155e 0x156c2fa8e610545 0x2a462186230532 0x9040218499185e) (w 0x1c2c3848707071e 0x7c008802d002a 0x8c007807902e2 0xfdc36440118026)))) (q (q (q (w 0x4d40a5886d14da 0x98c0bf86ec8027 0x16a4644843b0512 0x1da43f4852f0a5a) (w 0x1f6c0d281a3033e 0x10ec2a98262803f 0x1fa4297852d0b52 0x6940d1819f0ed2)) (q (w 0x322200fc01f0fb6 0x1c3a011c5a9160e 0x1fa41ca817d002e 0xeac0118c8904ee) (w 0x8e297852d075e 0x7c011835910c1 0x8e35d8818803f 0x2d416383410d09))) (q (q (w 0x133c17c82fb019a 0xeca016c57309ae 0x7c4ad4043803e 0x3ae00f8a3880f3) (w 0x288a076c01f14e5 0x7c4884127803e 0x53e00f8b92827f 0x2a2a0abc01f19ad)) (q (w 0x7c64d4159803e 0x57e00f8dd682b7 0x4da0b2c01f0771 0x7c0744137803e) (w 0x61e00f880e81d3 0x2a8a0cfc01f1531 0x7c52641a3803e 0x6d600f8a92834b))))))) (q (q (q (q (q (q (w 0x20020e8c01f0d01 0x7c3be41f3803e 0x21e00f80868403 0x20ca102c01f06c5) (w 0x7c521421b803e 0x8ce00f88968463 0x2142120c01f0a89 0x7c046424b803e)) (q (w 0x93600f88b0811b 0x2bea133c01f1191 0x7c02a426b803e 0x82600f820880ab) (w 0x2a140c01f0861 0x7c022400b803e 0x22600f8088808b 0x1b2054c01f0151))) (q (q (w 0x86c28d401f803e 0xcc40b7839280db 0xde42ae875f0616 0x97a10dc3591b46) (w 0xbdc1488493089a 0x1c2c185828f81fa 0x1cd421280ed049a 0x1e3400c821b0422)) (q (w 0x166467b421b8932 0x20dc385828f0f1a 0x126423e80ed0f8e 0x173c3af861f0616) (w 0xa761088735084a 0xa742ad81271219 0x84426c87a30fae 0xa7628d84108423)))) (q (q (q (w 0x2fbc21581010929 0x140c21f84d309aa 0x7fc41f8270853f 0xe7c1cd83990ae6) (w 0x238439e87c08547 0xdac21d80ab0afe 0xe6c1cc84390866 0x9dc14486e30ad2)) (q (w 0x307c38242a38546 0x10e412c80170f6e 0xe7c1cd83990ae6 0x23b212cc2a302e2) (w 0x1f02151c39d073e 0xe741cc88a5161a 0x2344a287c2854f 0x1ecc3db87b5054e))) (q (q (w 0x1ef41ce839b0a32 0x67a12cc01104b2 0x128c3e089230c16 0xe6c41f84990f6e) (w 0x25a41cc839d0922 0x1ecc33f80fd0e0a 0xa8c0cfc39b0732 0xe5c0bf87b68547)) (q (w 0x16bc13b82890dc6 0x1e7411081490c96 0x67c28e82eb0546 0x10ec2c2414984b2) (w 0x23643b741498292 0x1eec1cf83990292 0xbc433f414984b2 0x1eec1cf83990a7a))))) (q (q (q (q (w 0x15b20a4c14904b2 0xe6429b8433146a 0x9643dd839f0736 0x2c320a4c1490f7a) (w 0x9ca0cfc39d0732 0x25c43824259850e 0x5243c38499094a 0xa9e331864e8547)) (q (w 0xe741cd89450f6d 0x1f042e782a2855b 0x1f0c3db806b033e 0xe8c1cc87b3055a) (w 0xc00087470f72 0x170a000c7b50742 0xa44000839d073e 0x1f04382810d096a))) (q (q (w 0x1e1c2f184a3094a 0x63db87b30292 0x1eb2001c0c30969 0x572035c5190562) (w 0x299a038c07100ce 0x170417b8aaf0ba6 0x67e0e182588293 0x16b20e1c1fd030d)) (q (w 0x176432d41fd834a 0x25aa12cc6150c26 0x30bc2848015185e 0x117c02142a389b2) (w 0x218c311855f1622 0xab62ce82dd158e 0xbe2159c55d10a5 0x1e2c45c89f901fa)))) (q (q (q (w 0x29243d042bd8e12 0x1f9416182770776 0x66c15e832b0ebe 0x5c3b985610f8a) (w 0x17c2f48b50857b 0x16bc5258a6903d2 0x132c28642bf8ac2 0x10ec3eb8017058f)) (q (w 0xaf63e282bd057e 0x10843eb8635058d 0xa1c30585ab0876 0xaf63e28561057a) (w 0x23f459384bb0349 0x30215fc7d71682 0x23f414280490146 0xaf41e782bf0fae))) (q (q (w 0x2d4215ec2bd07fa 0x5f43ba42bf9146 0x2d945b38930858f 0x18742ae81ef0fd6) (w 0xe3405e42cb8a96 0xb2c310830b0656 0x172c148817d045e 0x11f423a847f006e)) (q (w 0xb1c0bc816f057e 0xacc20a42bf802a 0x7ac05e82f916ce 0x14c431289930616) (w 0x8ce0cd819d0466 0x264c11985130179 0xb1c15f822f0ac2 0x14c45324233802a)))))) (q (q (q (q (q (w 0x2d9405e80fd092a 0x318c2f484f7006e 0x189462186210ebe 0x8cc0f481f103ea) (w 0x8bc0b78179002a 0x338c2f484c0806f 0x7b40f580c10c42 0xa140518c3d04e6)) (q (w 0x9ca0f4c03702f2 0xa140518c3d1342 0xde01b81e902f2 0x34400b815104e5) (w 0x7ec0fa81330262 0xcc40cd85eb0c4a 0x108c07640d1806e 0x12405180c10176))) (q (q (w 0x30601b80d1002e 0x5c0a8816b08b1 0x2cec111897281a3 0x23e456781c112f2) (w 0x4ce0cd819d04e6 0xe04191842702b9 0xb0a0f4c19b033a 0x29c0688abf0ebe)) (q (w 0x3040b98ae90266 0xdc00b83310336 0xde01b8017050e 0x5a060c169120d) (w 0xfec0c540d1850e 0x21bc11080a702d2 0x4cc5f5418b8eaa 0x8ce0cd80490146)))) (q (q (q (w 0x344198819b0801 0x6ae0df81aa81a3 0x4ac32080e506fd 0x26640b58591032a) (w 0x30f41e380ed0316 0x12f40fd81f503de 0x34445585cf0ebe 0x66c0ce87bf121e)) (q (w 0x34619880170356 0x193c0fa806d07b1 0x22ac2e7875f0976 0x5c0688c3f0662) (w 0x151a036c017050e 0x157419581c7160a 0xe143e5875e81a3 0x2104286821a8317))) (q (q (w 0x29a421d893b0012 0x17c260847504be 0x22ac24c80370a8e 0x7ac0fc832b0b9e) (w 0x20da0c5c06d0316 0x62c28d41ab8cc6 0x318c07588ab0356 0x1c2a075c06d1156)) (q (w 0xe3438c418b871a 0xa440ea818b1316 0x17c26084750b96 0xc2c00c806d0a36) (w 0x126430d82a703d6 0x17e15e803701d6 0x1fcc286843b14d1 0x1c2c2d287ea8317))))) (q (q (q (q (w 0xaf40c5898b0357 0x3ac00c806d006e 0x186c02f826703aa 0x12640758037057a) (w 0x75202fc06d18c6 0x12644c5418b8932 0x1faa0dfc2bd006e 0xf8c5bb41c7843a)) (q (w 0x18842cf85e90982 0x6ac0eac55d04ce 0x318c24c819b037e 0x1b4075805f0316) (w 0x6ae00c82bd006e 0x17c631819b03a9 0x203202fc06d01d6 0x1c6407e805f043a))) (q (q (w 0xaf400c818b0356 0x1264075806d006e 0x1bdc058817080bf 0x17c195856b13a2) (w 0x3ac03687190fe6 0x1f444ff851a8163 0x62e31580df056a 0x58445388890c65)) (q (w 0x3bc161842902ce 0x18842e985e909ee 0x62c1c0862b0162 0xcac0368c6301a2) (w 0x66c0ce80eb00be 0x2c649c805f8ac2 0x346525842114b5 0x3be1318a7d0f45)))) (q (q (q (w 0x3bc3f982f30a19 0x292c312843b0616 0x61452540ef8ac2 0x3ac02f80b10032) (w 0x5c20b0c03700da 0x6942cf8bf90052 0x292c068862514b6 0x3bc0b0819b0ac2)) (q (w 0x17c49e85e90162 0xaf401b806d01d6 0x9e416486568053 0x95c17b83930392) (w 0x40be8311183e 0x17e05380c0806f 0x211c31c838301d1 0x25c04a864880db))) (q (q (w 0x72432b40978002 0x74a058c00104ae 0x1652060c2c905a6 0x93428d83e9027e) (w 0x21943af867b1086 0x2822068c5cf10fa 0xaac18285cb01ea 0x285c01f40eb8b42)) (q (w 0x52451980b481df 0x1d5c40584d717b6 0xefc24787930fea 0xfdc27f8bd90da2) (w 0x115425084a30eb2 0x174c0e9413f8002 0x1ea40d1829b0c46 0x243c58c8bf5042e)))))))) (q (q (q (q (q (q (w 0x147438888071016 0x10ca0a4c0190022 0x251a0b0c4cf09fe 0x4042948161109a) (w 0x5241de849701fe 0x129425084a30932 0x4409f84550936 0x32408141498032)) (q (w 0x19a40e984410122 0x26c34e85d30dbe 0x85c0d18d710c46 0xef44878b19092e) (w 0x216438087930f2a 0x4fc0a4878f017a 0x126422a80110a3a 0x6424d84a50942))) (q (q (w 0x14540f040918002 0xef435886b90d7e 0x40e00083f307ee 0x40c29285230a6d) (w 0x126c25084a302c2 0x40e0488019077a 0xb8466a8283116d 0x14dc2a5861f0c4a)) (q (w 0x641de85330a1e 0x4944968b188293 0x14cc48781490cca 0x10ec29341498052) (w 0x23440478b7d030b 0x21c3bf800903b2 0xb6c43c8213042a 0x146c2dd81250186)))) (q (q (q (w 0x9044ce40878a66 0x4942dd82db010e 0x14cc01481490a36 0x21540a740878032) (w 0x23c12085af187a 0x16ec21c843b05b6 0x146c1fb86d1024a 0x641de85331022)) (q (w 0x4f40ef88c08293 0xbdc17d82cd06ba 0xa440ff83430692 0x1b40928b190d36) (w 0x269c1cb41258002 0x10e46b881e70347 0x14f40db89470de6 0x243c092850f0a6e))) (q (q (w 0x1e643ff87630292 0x113422b848d010e 0x126429983bd0206 0x6424d84a10946) (w 0x1fba043c0010122 0x4ba081c2090b42 0x172417387ad01b6 0xac407840db85c2)) (q (w 0x40c06d82fd0c9e 0x146403684350d22 0x129425187170932 0x27dc0dd40db8032) (w 0x15c0d38099005a 0xf2c33c865f0cfa 0x13fc05a83bf091e 0x1d640b084d70a02))))) (q (q (q (q (w 0x20441fb87ff0942 0x2642016c0010946 0x1bd435c8d2f034e 0x2f6421e84410d62) (w 0x36c408802d0916 0x9543cc880b0ffe 0x6424d84a10946 0xb600080870122)) (q (w 0x49a04cc43b0501 0x36e41c83690ab6 0x142c11c80350e66 0x3c61fb84c70132) (w 0x126407880990865 0x3c600c848b0052 0x2f04324813b0f61 0x23c02b80b501d2))) (q (q (w 0xa645ed88031246 0x13fc1df813506d2 0x58426b84d90a02 0x12641fb8759128a) (w 0x49600080290942 0x52626c83690245 0x52428580db0069 0x49404c82390e66)) (q (w 0x6424c80f10eb6 0x266048802d0052 0x2f6421d82830a4d 0x494226848b10f2) (w 0x201c28d892301d2 0x126404c87110eae 0xa40438019094a 0x11ba04cc091005a)))) (q (q (q (w 0x3a206dc5190242 0x1c4449180f18d8e 0xb4014809901b6 0x12642528091010e) (w 0x143c484402d8032 0x248c45289bd010f 0x1fac1de80f10052 0x246014801901b6)) (q (w 0xa0c58786270b59 0x10ec01480e90133 0x1674423833a81b7 0x1b4421c808f01b6) (w 0xfdc28d87eb077a 0x284206dc0190fda 0x143c2b6857f0112 0x3a432387ed07ee))) (q (q (w 0xa404880db102e 0xa442e982fc8113 0x6a42a582f50c22 0x28c4ae8b15135a) (w 0x2ac05683968123 0x36e1fb8bd90872 0x36c1da848f10e5 0x1fb43f880910dd2)) (q (w 0x1741a0820e8123 0x122c17b84d7019a 0x33600083bf091e 0x33406d8d2f0dd1) (w 0x15b44ac81ff046a 0x3363f683f704aa 0x1112078c1ff1a5d 0x32c20786970d46)))))) (q (q (q (w 0x1b4406d86e901e2 0x143c04887eb077a 0x129c3f387ed019a 0x24600087f1093a) (w 0x26fc35c84050c75 0x42b4850f0a2a 0xffc567860e819b 0x12406180550ea6)) (q (w 0xe2432780bf0082 0x26fc03a83ad083a 0x1b42bb85791592 0x2c52024c0a309ca) (w 0x1fac1de853d0352 0x1f9c06680490a32 0x28c61787f10032 0x1d62ba8d2e8093))) (w 0x2ed45c786430045 0x1dfc1488a7b0b92 0x28743958acf0f5a 0x66c69b185e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,75264671999860084890083478),(2,1338782651207984607975840436797446),(5,1040430481714512007),(7,15503401075),(8,1892467),(9,70729060227873191630889047),(10,10200817688),(11,1425561),(12,1491030),(13,16979959863),(14,1523798),(15,76473745627638674627035222),(17,138555109113945),(18,20771215915279992792381778674554478618),(20,16711491698),(22,819751345959166041),(23,1121500223413608621),(24,139099831689271),(25,9187518998980750278808),(26,9298280538107340922913),(27,247617327665756854972760399894),(28,8486322025257252274310),(29,53332421574733),(31,139103993299125),(33,14228750536),(34,534845714089904155649851441287),(35,122407096840672632358789126),(36,5030621960435264270040622030389337),(37,8194546611268061119031659989303310),(38,1139547609687826589),(39,1121499123901980838),(40,448184772667247847891648249994),(41,53198934853679317580349574),(42,810745251450986638),(45,2150183034105780239313138489016386),(47,8670811983990672670834),(48,68726725247035),(49,11677212696),(50,1134992874514612256),(52,9003006506854553919602),(53,71032989125525543654047858),(54,1058470169796796530),(55,75264155689190452209442930),(56,846770748727132299),(57,9297861653862831292448),(58,1067482319538217105),(60,8523206506205483950226),(62,8634112118189758013490),(63,6936682921528952774796),(65,9187437916593593720982),(67,128108339191878),(68,75263602084201855751815259),(70,139103993348276),(72,41210814386493118228824074324095205431),(73,1121523313224900780),(75,1751926095852224527),(76,7674656278814978801806),(77,9187451427394153554065),(78,15167537238),(80,127008157073557),(84,9187518980837868249169),(87,14295900304),(88,2028481148237769475477909100822553),(89,114910240563337),(90,117269494288334069109948482),(91,1135035764528619696),(92,9187518975335545372704),(94,12214255649),(96,517963990765641781),(97,134702188298408),(101,59380809293866),(102,41210652154471523315876538911103328298),(103,481939042305794095),(104,9335174024060435013746),(105,684626314170916880),(107,6936818045460558168178),(108,115456573587507),(109,481935192605786129),(111,124257364795506),(112,116010826260627),(113,9187518981387960123537),(116,98967590600818),(117,9334876759545047335026),(118,136903761952921),(119,139103993348277),(122,14832787611),(124,8117544790661948219532),(129,9150643533480057020530),(130,9003029023752843591794),(135,6863013050369298194547),(136,1121496924274450528),(137,75263602223832685653844038),(138,9298276030114432434290),(140,62870599687535779363561614),(142,4243161012352741482521),(143,1134986277444886561),(144,1121525515335147634),(145,1135035756072149085),(147,139103053611165),(148,9298280512273448853643),(153,450663373493063084204268568690),(155,828762948831117480),(156,1116978477548396571),(159,569507428439300467526793371735),(163,9334894770645156020338),(167,810744701695393960),(168,96217066496033),(169,7969745625102869995655),(170,1139512972722692265),(171,842273747646120104),(172,6899906535768945041562),(173,828762948294213779),(175,1139514622124294298),(176,3579078226799514697798),(178,1139539912301117585),(183,10470228001),(184,1425454),(185,10470162465),(186,1040434328461271064),(188,10201727009),(189,53332219731985),(192,124257498996850),(194,1121512867260375121),(195,6936818041063652671602),(197,1035930730981941362),(198,94018043199622),(199,98416089710726),(200,124804368777350),(201,14905419600110310195234),(202,92918531571846),(203,95117554827398),(204,788209657100853303),(207,127005338443918),(209,30788943085583),(210,14228791441),(214,544992186270933014),(216,129204697268392),(217,9150422830156656410656),(218,810744151738220686),(220,9335174031757284933784),(222,14027382918),(225,562081301574764766021884788850),(226,100616656593031),(227,1035880696759640086),(232,102816418226315),(233,522480784801194034),(235,824258247879999602),(236,1035927981128999046),(237,8486524694388450672815),(238,98967590600794),(240,108807751447820059793752134),(244,76169890638554308883464340),(249,1139513522344231051),(254,129756600598673),(256,1121515068632694968),(257,1139547609419407541),(258,70729023460508926341406892),(261,702640713217277984),(262,58830449238027),(264,626472924144790091141651251296),(268,116004383023126),(270,56630755123222),(275,6863017558368448749683),(276,1053937981860438154),(277,1053944578930204810),(279,704545),(280,6899906538517992513686),(281,450663373493063082004708409458),(285,9150287675433960472608),(286,127005338443921),(289,76171513902468456719851601),(292,842273745968218226),(293,626464158805286995980201558130),(297,6641602578039987175472),(299,123314123386406113793802265),(300,2454456319081743110180823825219618),(301,9334597490184164933664),(302,9298275989428407902297),(303,1139547609016713330),(304,1058472918106103980),(305,563003285842821152),(306,9298276030114096889970),(309,6899870498174692057222),(317,8486344547104082747565),(318,85768349900827),(319,702614324535320618),(327,626472919716927443170583044121),(329,9298212957725321977899),(331,2028466291749552949036882686394391),(334,73753109108649057020461170),(335,16617317566374689351397733644493922330),(336,76171477274750966398550184),(337,136354274148449),(338,1035911484024758359),(339,134155586969714),(340,100617461899411),(341,100617462112370),(342,1121508470086344818),(343,102816485367922),(344,71032989125527744623460466),(346,102816619585650),(347,100617327632498),(348,102816350888050),(349,837769598330101906),(350,136900539990106),(352,76171476878383618835800096),(359,4243192539750297198647),(367,842273197621600371),(377,1134990677303369817),(394,83016886444070),(397,8633913992795529773211),(401,76170444040882567483965588),(422,102816619602077),(434,563012631691485213),(436,1139547609688113266),(487,10201284641),(493,127008761045161),(499,8486065287088915087442),(503,27203930336646697224339496),(509,842266599142613106),(515,58830449418317),(516,139100771729565),(521,4280162589091381600311),(525,129207784546474),(538,71032915135891115821031538),(558,102158438020457321854566470),(569,84672664182919),(572,128653061865561),(573,959382729375531144),(579,837753100084912186),(597,9335043359741346840601),(598,69823841746828046554751146),(600,702645111263797276),(602,1121496924475826326),(610,2515318406800537372743199611224130),(612,9335174024613009457266),(628,833266547921461338),(630,1121523862846480534),(631,1103511113872875695),(638,6973684503214254375056),(642,5132066197616287397210596090118258),(649,684594975807381527),(652,129208120270962),(653,15705358563),(654,15436898419),(655,136355885326525),(660,942181),(664,10201341985),(666,1117022465396441256),(679,544992186337779753),(690,9335174016363987919017),(691,792725903058739334),(695,517973337956999210),(696,1053968764360220768),(702,1058470170803470504),(707,1058472916428152946),(715,1139531665427103925),(718,136905640812658),(720,139104664068210),(722,463919145969704985),(723,8597223194671170576526),(729,1139540460714762354),(731,517970588104056854),(733,134155586912370),(739,136903426154641),(741,134154512908402),(743,139104933027954),(744,139104664330354),(749,9002443503568106971187),(751,623996741834566266351730892914),(754,13724936101522781667380),(756,136905641074802),(760,842273746773524594),(761,1121511768218574962),(766,1121523315305521266),(767,1058473471284658290),(769,1135043461982617780),(780,100616790794378),(787,130304208887976),(789,101167351881842),(790,11745468555),(795,9334597487985141678112),(796,1058470169796796589),(798,1117022465396703432),(803,136904701657261),(804,14351864145614343323654),(807,134155586928754),(808,1121515066753458290),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,130303873360038),(814,1134992876326314011),(817,124259378307186),(819,1058472917166243954),(821,1121520564580032626),(822,6899902034917157068915),(824,1035891142120103958),(825,1134986279256449039),(829,1139547609419415666),(836,1053928081154867259),(837,8670811988390866919538),(839,3350845),(841,2028448957264014187361744988487686),(843,14647165200672710262850),(844,842273747645841542),(845,136351924822074),(846,15052993570294320398402),(848,139104597278925),(850,3187027),(851,139103993036976),(856,14942313105852063088706),(857,8634013077484957196457),(858,702641815480746012),(861,138546787590233),(862,9187451394952519966752),(866,8633913992795529773222),(867,15772016813),(868,1053922586415644778),(874,1139547610090455154),(876,1116991675178483801),(878,1139531664554434669),(885,136347495669789),(894,76171477238698530483658866),(895,1058473471284674674),(905,842274297670066290),(906,846779546565165170),(913,102265050841121),(914,752164366870970471),(919,842274297670320242),(922,1139547610761625714),(930,837749804301860922),(933,98967590600790),(935,80273610948698),(937,80273610948704),(940,58830046847058),(941,15704219683),(943,1139547610493157490),(944,100617059377291),(946,1121511768487010418),(948,1135006073687965820),(950,117269494126185788209430562),(955,98410049232934),(956,517970588104065111),(959,8338874179505261527154),(960,6241755206),(964,53801811172330366824841242),(971,8670816494190054449266),(975,1121520564311597170),(982,124256760512626),(1020,2535548813854562320350263904632866),(1021,9150643486745980616818),(1022,124255217016946),(1028,846779546564911218),(1034,9335174026808475754610),(1038,842273747041992818),(1039,100617260703894),(1041,1058448728514674830),(1044,828762948495417479),(1045,55616786497414924738887814),(1046,1139535512979595432),(1050,68723436617776),(1053,127555094290541),(1054,9335151504415446753448),(1057,139104596893867),(1059,124257364779122),(1061,1134987379708313724),(1067,1040432131183337622),(1069,846779546565034098),(1070,136351656443961),(1071,14315123807345938333762),(1073,115461405974642),(1074,134155587002482),(1076,4243233078744281964594),(1083,517964540790104090),(1084,1121520566325100658),(1086,1139547609687761010),(1087,127006881996969),(1088,1044962120432017583),(1092,138550948626493),(1093,1139547605325471858),(1096,136349643341914),(1097,1058470169796780170),(1098,100617059385513),(1100,6789226060327208894534),(1104,1139531664151781490),(1107,16912711773),(1108,70729097265501268822294642),(1113,11812053097),(1117,66526963793993),(1118,102816753819802),(1121,517972787932651562),(1125,55617229232785142051913864),(1128,8633913992245169733770),(1129,136351656902713),(1130,9150639005139001606187),(1131,138554169589835),(1133,129207784136843),(1135,129207784038539),(1136,66524144861216),(1141,139103993348300),(1144,1135035757280067610),(1145,15705284811),(1146,139104060407989),(1147,103915594293390),(1148,96218677321870),(1149,517946946456313882),(1150,79171347496993),(1151,6863013050369096867955),(1153,129206576324753),(1154,128652524994593),(1157,128653061865505),(1159,1058472368484507787),(1163,851282596235452572),(1165,136351858401432),(1167,100616455217266),(1169,1121515066619011186),(1170,98967925956698),(1171,59380809351259),(1175,9187577528178417647654),(1178,15839396009),(1179,70730536107033769406750889),(1182,136905573990569),(1183,110016824859400576166346795),(1184,842273747377692807),(1186,563003285842837578),(1187,247615514018863101733507317766),(1189,126450817302566),(1192,136904701509808),(1193,2028466291749516060052333485178886),(1194,11812020305),(1195,936815248785276953),(1196,58830449500202),(1198,127007083323537),(1206,85768417263649),(1207,84672462856331),(1208,1121530462130856089),(1210,10335993871),(1212,842269349062525062),(1213,436896997308817433),(1214,1040428282691068039),(1215,15839133801),(1216,436896998114123801),(1220,436899197539844125),(1221,563003285842886688),(1222,139104865837273),(1225,1121523865061089449),(1226,121502545149984),(1227,8486331036855090659496),(1229,56630755123282),(1230,8486322025807343861928),(1231,7969682573058819367047),(1234,837755302799212600),(1235,3288653839),(1236,810742502202212385),(1237,7748434218219788238904),(1240,136905574113496),(1244,8117274542246028517515),(1246,9187523502580377649304),(1249,130307362480202),(1250,1121523313090666662),(1252,136904701509805),(1256,101167352111273),(1260,124806851911818),(1261,7416383835288364023944),(1263,12684034080),(1267,837765748428578951),(1270,75264635322574957228515506),(1274,2312442300960211771139970346336296),(1279,129205167079563),(1284,139102986379445),(1287,57181517660247),(1288,136905037242544),(1290,990878239617589387),(1293,1058448728514699406),(1294,50031738830877),(1298,136349106503713),(1301,127005338452103),(1302,122105197364106410166902818),(1311,48384350699527),(1312,139104597401693),(1314,136904701485232),(1316,68723436552224),(1317,136903694876841),(1319,824258249557745814),(1320,9002812801486598889555),(1323,14564352155),(1326,12415631392),(1334,517963990765748250),(1338,1139547609688113333),(1342,68723436617760),(1355,8486322025807008301209),(1358,544988887064903712),(1360,127555094290574),(1366,139104597278893),(1368,517963990832963654),(1369,117570471080877648846643206),(1370,837755299040788512),(1372,1139547609687883957),(1380,129758144512209),(1382,414381199000559645),(1383,86321931640974),(1384,68613440138143526198296711),(1386,4612231007314721300560),(1388,103366643802285),(1389,9187577545776241746090),(1390,1058448728716075162),(1393,7674638264415126954119),(1394,58830046847002),(1398,66526963531801),(1400,68725651185696),(1401,14315123789751940145186),(1403,32439150051353),(1404,14905419600110645796898),(1412,96218677125262),(1415,96218878656654),(1416,14564352146),(1418,96218408689806),(1420,129207784259722),(1430,1117022465396433069),(1438,127007553093801),(1450,1121523313359052973),(1459,1035927976296177703),(1462,8634098644228005576842),(1470,56630687957006),(1472,85770296361021),(1473,1058448728513773600),(1476,96217603424401),(1479,68723436568618),(1483,846779546095444141),(1485,824256600088977543),(1486,1135035764528513196),(1488,96218878623890),(1489,102816283992218),(1498,14832787602),(1501,6862977020473640075402),(1503,1139547060603052205),(1506,85221144526906),(1507,136904701354157),(1510,833266548525547670),(1513,139103993397424),(1514,8486335539904828006570),(1516,58829979648070),(1517,58829979648014),(1527,247615514129579596624601300998),(1528,102814606057614),(1530,1058470169796796554),(1531,1058470170803527855),(1536,139104060121269),(1538,129207784300717),(1543,139104597401788),(1551,53330005327897),(1552,517972787932479526),(1553,828762946549137542),(1558,57181517570086),(1559,16644243545),(1562,1053925882802675799),(1584,977396031527518352),(1585,14564303000),(1586,68725987016733),(1589,468430991934283823),(1590,517972787999858726),(1591,1134986279256858705),(1595,579418809391159452893722058894),(1596,101167352160403),(1598,14027415690),(1599,8634121163876014088358),(1605,1135033558256771143),(1614,96768768524427),(1617,76171476923422911161360416),(1620,136905574113464),(1621,828762948495360138),(1626,1116991675178483832),(1636,139102986281117),(1640,1139541010403442861),(1649,136903225057464),(1654,56631426211878),(1659,1121521114201645228),(1661,810742502202212376),(1662,1053941280395296874),(1663,824254950418882710),(1668,1035930176594837562),(1669,7181434955),(1672,1121531013228863664),(1674,98967590600800),(1686,134702725259445),(1687,11745443985),(1691,842258350858829885),(1694,96217603448967),(1697,2535548817784198423396314847182882),(1699,6863017558368784269427),(1701,842259452384034902),(1711,97315168149560),(1718,1121530462466408600),(1720,53332421484576),(1723,563013731606028348),(1725,136903157686417),(1728,32989040082969),(1734,544988887131619353),(1735,79171347497041),(1736,824254950418858126),(1741,1139547609419391129),(1745,1139514622124294240),(1762,139102986395821),(1769,1134986277444886544),(1790,8121000024),(1793,136904701575352),(1807,1058470169796780186),(1814,129208186937489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076481 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x340d487770f59 0x3340ff8b1904ea 0x28c024807500da 0x3600c878d0122) (w 0x9dc47588350d75 0x3340ff841b04e2 0x244036869b0fe2 0x9a024c0190f1a)) (q (w 0x4b40db8101007a 0x1cac21c80e5128e 0x199c3f58a1d077a 0x1d4c0ff826d018a) (w 0x29c052816b1632 0x1243f38751011e 0x30bc24c806d0d36 0x2443f8849d094e))) (q (q (w 0x8a013c0190f1a 0x11412988351802 0x16ac0858277050e 0x14dc567854b0ff6) (w 0x85c34d8a1d0e56 0x30bc24c81ff0442 0x100c1d3863c807b 0x25fc29b404598fa)) (q (w 0x1142bd803d04d2 0x1fe201ec7eb077a 0x181c31786310f02 0x11600085370a9e) (w 0x15fc022858b0045 0x243c3f583bd007a 0x34013850f0a32 0x2174253849d0122)))) (q (q (q (w 0x1d4424c80890fe2 0x64016878d0fce 0x15c3c08692801b 0x251c21c84cf09ae) (w 0x422a84a7093a 0x135c55986a88047 0x44a384b90872 0x1e8c060876c804f)) (q (w 0x23c41183910c92 0xbc40d789a707f2 0x10cc21b85710352 0xf5c1e985370a76) (w 0x40407f87e70ea2 0x11543f583bd092e 0x2b743d1403d8002 0x104c09a87ed0522))) (q (q (w 0x11b443b875903a6 0x8c01e802708d6 0x125c07e80ff0202 0x115400887eb077a) (w 0x1e343a887e7001a 0xbe2006c019005a 0x1c2c07e831116ce 0xca011c0190f1a)) (q (w 0x126401180110052 0x3400b8c2f02e2 0x155463582a48047 0x12943808c2f0a96) (w 0x35c4358402d8032 0x74c14a839715f2 0x26f42e9830b0052 0x1bec016861f0c4a))))) (q (q (q (q (w 0x126c03187010e1a 0x30bc01184a1094a 0x12640068171002e 0x142a006c0010032) (w 0x14dc220851100b6 0x26c2a588fd0dce 0xef43eb87d90c4a 0x400887dd0032)) (q (w 0x366c01881dc8047 0x350c318402d8662 0x187c41d85d30c5e 0x308429b81af0a96) (w 0x43ec874d0a22 0xc436387de8063 0xb419781dd0fca 0x1f741de80230662))) (q (q (w 0x1f5c3c580190022 0xd645cb4023802e 0x29f41c982770f42 0x13ac317402d872e) (w 0x188c1f785d30b02 0xb4185830f061a 0x1f7c11687e5006a 0x1f5c3c586c70036)) (q (w 0x8c49182bd03ba 0x126c3f18709002e 0x1f5c25184a1094a 0x3624c8019001a) (w 0x60c0c48ced0ead 0x1dc47981628047 0x204052814311ee 0x2a2016c017042a)))) (q (q (q (w 0x142c2848c2f0052 0x121a018c4df0a62 0x126428d80df0d7a 0x4d43c44033985e) (w 0xad43cb8ba306b2 0x137c35e8487007b 0x1264328802901d2 0xa943e64045985e)) (q (w 0x137c02280328093 0xe4413b8a968067 0x23ec0ff82ef0052 0x19b2022c347068a) (w 0x32a02bcbf511b6 0x4f402e8d090dba 0x2d440687310c92 0x1fd43ab894509c2))) (q (q (w 0x29b422a875909b2 0x2ac41db83f7147e 0x43e688070fba 0x16c247816080b7) (w 0xfdc5368455018e 0x201c3ee87cd0fd6 0x4344ba8bda80b7 0x19c409f804909fe)) (q (w 0x29b409a87eb00b6 0xfdc3e684550eb2 0x13a02dc8070fba 0x13e195899303de) (w 0x1ea202ec0ef0119 0x15dc02b857f00c2 0x251438883f1002e 0x137c3e684551302)))))) (q (q (q (q (q (w 0x147402e880d0fba 0x27d2030c7eb0f26 0x18e1ca839303c6 0x2c203ac1cd123d) (w 0x24fc4ac407795ee 0x4329408187ee 0x2460008654811b 0x1ac204dc0010d2d)) (q (w 0x442f40a98002 0x316000869c816b 0x1312063c0010c91 0x402340cd8002) (w 0x3be0008256808f 0x92002c0010009 0x53413540018002 0x3c60a2881c804b))) (q (q (w 0x36630980d905ed 0x24da07fcd4b0039 0x1c0124125833a 0x4b62a58724804b) (w 0x1da2063c0c70169 0x72c01485f31742 0x19cc21c413f8012 0x191c43c8c8b0b8e)) (q (w 0x1c5414941498faa 0x146c2b98bc703fe 0x235c3b481490a1e 0x5c440980290be6) (w 0x46c0d1413f827e 0x266c21c84970a76 0x322c18587190a96 0x8044b8861f101a)))) (q (q (q (w 0x2c441d685e90bfa 0x4fc46b844d08c6 0x2c4209fc7d50012 0x19442f9832701c2) (w 0x1b1c014876901c3 0x5860e689c48293 0x126413885a30c49 0x88c3bc88df0af2)) (q (w 0x58428e880d0fca 0x5244e886c7026e 0x1b1c3ea815b1956 0xcac3b4414993a2) (w 0x5263638149064e 0xc2c0adc9df0f2d 0xc9412e850882c3 0x51445381610ed2))) (q (q (w 0x1ec412485f103d6 0xc2c4ef88a882c3 0x87c30c885682c7 0x52c5b64183895a) (w 0x4342f88249029a 0xad40c181631236 0x58e3d886fd0a36 0x27fc4ec81610fe5)) (q (w 0x1ec415a86fd02c6 0x1c4c06b830482c3 0x2bb440c40d7856a 0xd645d1871900de) (w 0x35c0c58167021a 0x37c15a872f060a 0x2db42f8406f8fe6 0x56c0a6814b02ce))))) (q (q (q (q (w 0xc2c0b08cf71746 0xad419c80df00de 0x1c640be87f280df 0x56e0378249021a) (w 0x51439c81770fe5 0x1432037c06f02b6 0xaac0da415b801a 0x2eec6c888ff0612)) (q (w 0x4520b1c0070396 0x3c2c341158a32 0x10a007c1071712 0x10e08380e513b6) (w 0x2b3c11181c10319 0x60e14388f904e6 0x61b680010729 0xd520c4c3bd0871))) (q (q (w 0x165a0d1c23f048e 0xc1a0d3c37b024e 0x13c2b241ab979a 0x53e59e814e835f) (w 0x1fca0dac5d31aed 0x1faa0dbc6f702fe 0x5a0bfc6ef02fe 0x960a2896f004a)) (q (w 0x1b245f880a3002d 0x960a28473004a 0x218a0ddcb89002d 0x39c4dc815d176a) (w 0x8f4008802d19fa 0x5c006821d100e 0x41c08686c900f6 0x1b22016c1bb01e6)))) (q (q (q (w 0xb601681430282 0x1de43bf847b08c5 0x1f7c0e7851b100e 0x5c0b1800d11a2) (w 0x24085809f0082 0x1ccc012802d000e 0x8bc485890502ee 0x260548a2c800f)) (q (w 0x96145828d01d1 0x741938d2d0c45 0x142c385402d8032 0x34c220801509b2) (w 0x30bc38385f50b8e 0x344401740418e16 0x19146648dc5122e 0x6c2cc87010082))) (q (q (w 0x1c2c1798c2f0bee 0x30bc0d7800c8037 0x17dc00d8cfb0932 0x6e38582f3185e) (w 0xef429d80210b6d 0x4ec0088049128e 0x128424d86fb0e1a 0xbe38388770e16)) (q (w 0x22f4320862706a9 0x133c017848702be 0x1c2c1798877026a 0x187c2a5893d0c46) (w 0x115424c8c2f0036 0x33ea017c7070e12 0x10649e8a75155a 0x6c02084d9005d))))))) (q (q (q (q (q (q (w 0x1264617870b05e6 0x30bc00d89b0805f 0x283c024407b8932 0x187c2a5870700f6) (w 0x10401788650a1e 0x126438582f30036 0x189c38a401b985e 0x3d43b2402f864e)) (q (w 0x19040178505117a 0x265a020c865105a 0x15f45fb8157064e 0x1d6452584791c3e) (w 0x10ec24381750a3a 0x126400a82630d7a 0x11544a283f1185e 0x1c2c26f8877026a))) (q (q (w 0x1ee383801b0e12 0x4402482970b6d 0x128424d86fb0e1a 0x1ec38087070e16) (w 0x115400d870b128a 0x1a6203dc7090e0e 0xc4019409f8252 0x1ec00d870b0e12)) (q (w 0x12c200dc015001a 0x1b0c04040018002 0x12423c809b0a22 0xbcc008801f1ae2) (w 0x12bc2598c2f0932 0x12943e287c90032 0x3fc000401f8036 0x7404f8ba3026a)))) (q (q (q (w 0x18a400c87c90e92 0x2c44a081708003 0x7c26f8af10002 0x1d2400e874b045a) (w 0x30bc01680190f92 0x6c25287c50932 0x129400c801d009e 0x600d8c2f0932)) (q (w 0x133c09e8781018d 0x3dc07d894714da 0x4402483bd0b6e 0x127c25487e70ea2) (w 0x1f1c3eb84550036 0xb24002401f8002 0x21a41c9818900b2 0x3dc07d83f71186))) (q (q (w 0xef42db8c35023a 0x7cc024851d1126 0xbac3a8801b0022 0x7c3d187c70fae) (w 0x30bc24c82031a2a 0x25c57940058002 0x251c0b880c10312 0x3ec5c183970726)) (q (w 0x16dc23c811d01ee 0x4402483e7077a 0x127c25487e70ea2 0x1f1c3eb84550036) (w 0x1fcc000801f0f46 0x122002c001000a 0x125c3e383bd0022 0xce3eb8455005b))))) (q (q (q (q (w 0x6c002878d01fa 0xb2002c0010f8e 0x1e8c027878d01fa 0x6c3eb801f08aa) (w 0x30bc00280010f8e 0x46c01940018932 0x4117801b094a 0x19ec2e780408003)) (q (w 0x19443a5887d000b 0x7e00c801d009e 0x5342f8803d16d9 0x37c26f814b02ce) (w 0x19443a58ba30f8a 0x7400c82b5009e 0x6c252801f05e6 0x7e0008499185e))) (q (q (w 0x2ad440a82110a35 0xc2c432839306b2 0x345443e867b0b9e 0x401484990ca2) (w 0x312016c01f185e 0xc6435e865709c6 0x1fcc1b08393063a 0x194468a822d005a)) (q (w 0x12a43f387510932 0x1f5c00d87c7093e 0x1e8c61780010052 0x1cd2016c00d003e) (w 0x2972019cda319a2 0x2f140a287131702 0x34545d180330fe6 0x7c24c8651056a)))) (q (q (q (w 0xce461780010052 0x141b4402d805a 0xb6016800c800b 0x30bc24c85fd0b8d) (w 0xce01681790002 0x125c22681130b8d 0x26a40198049077a 0x1f1c24c865102f2)) (q (w 0xa400d802d0236 0x3400f8c2f0002 0x8842778ada8003 0xe4c11b82588037) (w 0xedc4058321072e 0x1faa00fcab10ef2 0x440be802d8ef2 0x1f52019c001079e))) (q (q (w 0x262c28483210c6e 0x1263e987c70f8a 0x1240088023003d 0x12ac3f2401f8002) (w 0x1f5c3f185d50546 0x4024801f1122 0x1e2c3bc8792803f 0xce019822e8093)) (q (w 0x10ec4ab401f803e 0x1660758336809f 0x20442bf88d50195 0x940b28935040a) (w 0x1cdc4508cc9196a 0x1364270843b0dea 0x1424286817b1032 0x46c687e31316)))))) (q (q (q (q (q (w 0x207c02c407b803e 0x14644ec818b0492 0x262439b405993fe 0x1f8c4c5806f0812) (w 0x162040c2b50002 0x96a02cc0df056a 0x216a04bc0810002 0x3194394814513be)) (q (w 0xc8404b806f1316 0x7c000807b0102 0x13e0278a9c80f7 0x9dc1b08bd30fe5) (w 0x18541cb83930a96 0xe4a040c7f10f46 0x5844ec82491a6e 0x14640c5805913fe))) (q (q (w 0x20419c82b501be 0x1fc4190801f0002 0x3ec023405980f6 0x113c238849309a6) (w 0x11e16983610bca 0x2f140b48ad10451 0x202442d87151236 0x11c3d180df01ae)) (q (w 0xb4c32b81930d9e 0x79413b823706b2 0x185430983970726 0x7c00087d700b2) (w 0xc843e387e70ea2 0x193a023c07b0fe2 0x16628c86ff0752 0x10ec03dc0250b5d)))) (q (q (q (w 0x2fbc52884330556 0x8742a6899b01f6 0x1f9c3a887eb077a 0x33a04bc54b0fe2) (w 0x22042a081710a1e 0x83420389528137 0x11341ea85bb0a1e 0x26c1da849117b2)) (q (w 0x1643f68d0b147e 0x184c2a585d3012e 0x1fc43f387510c2a 0x5e411780010f46) (w 0x5f43f88321079e 0x2ea02cc01f008e 0x19c2ef81f703e2 0x5ac30c89a9044a))) (q (q (w 0x10241a682491746 0x16415a80f1028a 0x7c023817902de 0x2bdc1e68008808f) (w 0x136c07e897b05f2 0x1ffc3b187990f5e 0xe4c02782370fc6 0x143420688d3072e)) (q (w 0x11c00c80010a12 0x16628c805c8013 0xb24375868f06dd 0xbdc28480ef046e) (w 0x262c07e8d81183e 0x13c3f187ff0f32 0x2419c80190002 0x362004c04711a6))))) (q (q (q (q (w 0xc5c07e804f8432 0x400487f10f1a 0x260238019003e 0x61a04bc001009d) (w 0x27e0e1809b86ea 0x25a058c17d0011 0xc5c00c80fd003e 0x2405e80b10fe2)) (q (w 0x443884009808e 0x1c2438380010ef2 0x1ea023c009003f 0x1be406688a10a96) (w 0x136427084db0dae 0x10ec21e8441087e 0x4384850d0a12 0x1c2c31480470e2e))) (q (q (w 0x1c22023c009002a 0x11c38c80011316 0x54004870b0012 0x11e07080098012) (w 0x1412f888b1621 0x1e7c15589ec800b 0x1ee04981370b3a 0x38c7018ce318c1)) (q (w 0x6a049c0091392 0x19ac28d8add14ae 0x1c9a00dc2af0eca 0x1f1c1a6850909c2) (w 0x12a04bc01d0f8a 0x32ac0488171012a 0x10fc50a80a9018a 0x14346e988a7087a)))) (q (q (q (w 0x119c4a5817b0a12 0x35b40dc855f0982 0x30c16b82d90c46 0x13b418281a90a96) (w 0x3cc07b80fb0356 0x6840ce86710046 0xc9c63c8529058a 0x4400080970012)) (q (w 0x12407e86708097 0x44000804b0032 0x35ec6e2874a8097 0x1f5437284d90876) (w 0x262c0bd85090a1a 0x400e87c50f8e 0x59464540918012 0x14344c586ef0876))) (q (q (w 0x1de43f5805b02f6 0x144409140959562 0x1afc2cc890303c2 0x35ec05485ad03ba) (w 0x10ec21f8451124a 0xef44cd86e70f02 0x1f740bd85090a1a 0x181400080950fae)) (q (w 0x4404885290012 0x143ea404b8096 0x1ec15a8ba30062 0x6400e87c50f8e) (w 0x2822002c0090052 0x318c1254031932a 0x1d7c33d8d6d0ab6 0x16740d080010062)))))))) (q (q (q (q (q (q (q (w 0xc4414740318012 0x12c00080310f1a 0x3f401b40318012 0x200c121879b02e2) (w 0x24000850d1316 0x124c2ed82f6806f 0x2463c680fd0622 0x14cc3ad8031006d)) (q (w 0x11c09080290122 0x12c00280090b3a 0x9dc4a840058002 0x1e2c2868c1f0876) (w 0x402380050fae 0x21f2002c04b0012 0xc60048001132a 0x1e8c108837d0d11))) (q (q (w 0x13646b680410a32 0xa42e7887d0992 0x8fc50840378012 0x1e8c15a802f06a2) (w 0x24c5e3830b14fa 0x2e4004402f8012 0xbc3f940478002 0xa40748047006e)) (q (w 0xccc049402f8012 0x14074802f006f 0x16004804b0052 0x1d9c40180770f61) (w 0x1b1c0b8898b00de 0x384074822d0002 0x14a017c0090052 0x6240428025011e)))) (q (q (q (w 0x4fc46b88a718de 0x262c284850d101a 0x4017851b013a 0x2401480e101d2) (w 0x117435280b4804b 0x14343c084e7087e 0x1f94017c3bd0a12 0x943e287d90fba)) (q (w 0x3a400280310002 0x12c004802901c2 0x146c40a89a4804b 0x34443280410616) (w 0x2401485cf10fa 0x2be4103808c8083 0xd845248af700c6 0x1e5c1ba88a6808f))) (q (q (w 0x5c402387a3007a 0x1d4411682eb0d8e 0xf63eb87f30fce 0x62452480ad0dd1) (w 0x342c5ec87a30b8e 0x146c3f680df10f2 0xa407080e9007a 0x1fac3eb87f3077a)) (q (w 0x3ec4cd844d0f8e 0x1fac020821d01ee 0x38407480250f8e 0x12c00480010052) (w 0x1a841564025800a 0x142426c8ab90b3a 0x1e6a01ec0090002 0x10600c880d0b4a))))) (q (q (q (q (w 0x262c3ec802f0fb9 0x401e802f8082 0x12c00280250032 0x10404887d68083) (w 0x12c00c80010b3a 0xba020c0250012 0x9400c80010062 0xa402080e9000a)) (q (w 0x1e32017c04b0012 0x401787eb0b4a 0x160128019000a 0x2f1c2fe847d01f1) (w 0xa403d80850b8e 0x140b781790012 0xa3c1858d6c804b 0x48404880351142))) (q (q (w 0xf3c00480010b3a 0x4401280bd02de 0x26a2017c005045e 0xa4012802f006e) (w 0x9600280090022 0x2b22017c0330009 0x240c2c78e2d010e 0x146c43c85c68067)) (q (w 0xef44cd844d0066 0x3844d4817d0fd6 0x5e4012822f0002 0x24002802f0052) (w 0x144c0be81c6805f 0x8bc000802f017a 0x7c002c025000a 0xc401e8cfa803f)))) (q (q (q (w 0x1c24014898b0e32 0x5438580090002 0x23d2000c01f000a 0x49c02640058b22) (w 0x1a6c4c587b08013 0x236c0b640158f42 0xb040008017014a 0x43467f81b10552)) (q (w 0x4428e8c0500ba 0x400b810f003a 0x2e3c3bc87e4803f 0x54012c29b00c2) (w 0x74006804900ba 0x5c4878b1903fe 0x4428e801f0002 0xb601687d6802b))) (q (q (w 0x74008800d002a 0x30b43ee4015803e 0x152c24c802d1316 0xb6c0d484ed12e2) (w 0x89c18283070362 0x3014196810d0292 0x17400e8001002e 0x943d0401f8a3a)) (q (w 0x17400e80610ef2 0x7fc00e80490a3a 0x7c006890f1632 0x400b80110a3a) (w 0x4341184015802a 0x400b8057003f 0x5c6028015004b 0x56008851d0002)))))) (q (q (q (q (q (w 0xb60008329044d 0x2044527829110d1 0xb400e84a30db2 0x25c2017c001002e) (w 0x1de424c802f0006 0x43400b802d003a 0x144444c40038002 0xc3ef84e9077a)) (q (w 0xe000810d003a 0x34bc0b4807f1945 0x94412782c1161e 0x18b45df8b2d048a) (w 0x24ba017c001002e 0x6a403e83bd0ba6 0xcb425a8d470522 0x43400181a1005e))) (q (q (w 0x5c087801d00b6 0xe00880150002 0xef45be89550a75 0x345408681aa805f) (w 0x19642d540318002 0x152c0d480310506 0x15c41de85371842 0x4400187ed0fd6)) (q (w 0x5c016801d002a 0x7c00b40038002 0x4b405b401f8002 0x2b64109826f06ee) (w 0x1f343e7801f0506 0x16a016c001002e 0x6a4138808f005e 0x7c109828304de)))) (q (q (q (w 0xc0008017005a 0x363a001c0150022 0x8aa00fc50d0ef2 0xa2463b402d80ce) (w 0x10ec00f80a31a5e 0x5c02d800d0a1a 0x6400a80110002 0xa1c359402f8006)) (q (w 0x16b421d815a8063 0x66c1418a97048a 0x440008017005e 0xb3c3eb402f8006) (w 0xbc3d1878d0ae2 0xc00c80150022 0xce141827a805f 0xa245718bf10319))) (q (q (w 0x7c21d80a31a5e 0x3416f805b0a1a 0x400b8019002a 0x56008802f0006) (w 0x6400687790fad 0x543f580030033 0x236c61140038022 0xc94154815102da)) (q (w 0x14740878c050362 0x43467f80030022 0x9200ac001002e 0x400b80150c72) (w 0x31fa00ac0110a3a 0x21a447e401f8512 0x152c184801f0522 0x5c61085370352))))) (q (q (q (q (w 0x1444000810d045e 0xc003801100b6 0x16c001822f077a 0x5ca00fc0150022) (w 0x2504697801302b2 0x8c40d081d10426 0x5c0868cff003e 0x54001822f0002)) (q (w 0x181c1eb80268027 0x16f401080c908d6 0x1d644348c210a6e 0xef422a85b70ef2) (w 0x8bc00081170fae 0x1fac3f387510006 0x4400a85710fda 0x1de447e40138026))) (q (q (w 0x6643bc87a0802b 0x2f41178061002a 0x147402b800d0006 0x4c00080170022) (w 0x15bc4598c6c803f 0xa2458a81ff0352 0x16c00a80a31a5e 0x440008017001a)) (q (w 0x7c0038013045e 0x4c00c40038006 0xe00880030fd6 0x73419282ab0605) (w 0x32a2008c0030002 0xc000832f0b3a 0x2254084818c8027 0x467f81c50ec2)))) (q (q (q (w 0x173c40a829c802b 0x3a200cc00301a2 0x4400a80751742 0xb200fc003039a) (w 0x2c2414480bf007e 0x82c21d84d90146 0x400b823b0a12 0x162010c1a1003a)) (q (w 0x3401040258006 0x1940008017003e 0x400b801f001a 0x400b801f0366) (w 0x143c0c085b2804f 0xfdc06585730afe 0xb60018025000e 0x4e40dd83130629))) (q (q (w 0x22240008347026a 0x1f5a016c96d005a 0x7fc0d4802d04fe 0x1c8c0518b09162a) (w 0x7c01380bd02e6 0x53a013c001002e 0x8f405180550132 0x5c11d820b0876)) (q (w 0x982016c01d0002 0x34016402f8d8e 0x400b8027003e 0x400b801f0366) (w 0x41c3fe8b88805b 0x26455080790b4e 0x28c58480e9162a 0x9c0168173047a))))))) (q (q (q (q (q (q (w 0x9e0018001002e 0x374c0518acf0231 0x136421d88a10882 0x400185090a1a) (w 0x7c01bc00d005b 0xf60008027002e 0xc6c64e81bb00a1 0x13c13b80f30d8a)) (q (w 0x5c001808111c2 0x1fc40d08001003a 0x3401e878d10ba 0x9c0008017003e) (w 0x454007882a807b 0x3cc2ff82b100d6 0x11342488493076a 0x40818435004a))) (q (q (w 0x67400e801f0006 0x143c49388fc801f 0x16cc432895d0afe 0x168445081a706f6) (w 0x9600080170006 0x11044a9813d0dc1 0x37f445d8a3f007f 0x1d64572803b15aa)) (q (w 0x289408f875b07ee 0x10600388fd036e 0x1c429f851f10c9 0x2c541158b9d142a) (w 0x1040518b090512 0xc0078007004a 0x5c00f800d003a 0x9c00080e70342)))) (q (q (q (w 0x270c4324007807a 0xc450837b0b66 0x1fcc6af8b9c804b 0x3c3f68d0b004a) (w 0x1854309854b0ba6 0x407381a1002e 0x1c42e87f10f46 0x400b801f001a)) (q (w 0x4941ed4007804e 0x28c415400f850e 0x65c0838acf01ca 0x3a419a800b0c5a) (w 0x9c003802f001e 0x400b8003003e 0x16844328642800f 0x75a007c0030302))) (q (q (w 0x960018001021a 0x34010c02100c9 0x76458a4027804a 0x5c0b989e70146) (w 0xbe012819d0002 0x303a013c007004e 0xda01ec5a106f6 0xfc14f4037804a)) (q (w 0x22ec4cd80230202 0x47c0d6803b15aa 0x37f40bf88fd036e 0x267c33181a48047) (w 0x1fec08c85750216 0x2c241448acf0a6a 0xee00080030146 0xdc05e80231449))))) (q (q (q (q (w 0x1c00e8001002e 0xec011c025001a 0x67401380e7007a 0x5c003890f0006) (w 0x10ca013c0250002 0x2fbc37481890156 0x404073899b0076 0x13c1de802f0a9a)) (q (w 0x1fac3f880810c2a 0x1f9c3c6885d0fae 0x5c48780270ea2 0x674003801d0002) (w 0x9e012800d0006 0x3401780210365 0x1fca010c007004a 0x8c42e87a3106a))) (q (q (w 0xa8413b82890042 0x94013851b001e 0x400b819d0342 0x5cc0394021800e) (w 0x3448786a70466 0x6c41bf8015050e 0x400b80030d8e 0x63a011c021000e)) (q (w 0x99432c82b70396 0x3a43168bbf165a 0x8ea012c003002a 0xc421d81a502e6) (w 0x745df85d101d2 0x400b8025020a 0xc00380230a36 0x197447840278042)))) (q (q (q (w 0x222428486330e46 0x4142e98027114e 0x8c28d8025001a 0x1c00080170006) (w 0x540d940238042 0x34bc5df817301d2 0x28741b281ff0fe6 0x8c3eb87a30e56)) (q (w 0x1c00080170006 0x263436240238042 0x394095812f03da 0x29c052816b032a) (w 0x5414381550266 0x5c0018bbf01d2 0x7a404540158002 0x28c0ca80e502ba))) (q (q (w 0xe0405380a502d2 0x436381b10306 0x3542418322804f 0x99430182bb01ba) (w 0x9c28d8025020a 0xc0108023002a 0x1e0038001002e 0x405180550465)) (q (w 0x11343ac40158006 0x8e00980068043 0x229c28480890fad 0x3b4057804302e6) (w 0x2cc52280a30b32 0x2a842d5800d032e 0x18b400589c90506 0x400b8555003e)))))) (q (q (q (q (q (w 0x1c014802301d2 0xbc28440238006 0x2400284d9004b 0x3425e80ed0a36) (w 0x40708923001e 0x1600180070046 0x344196828317a9 0x173c00280e91086)) (q (w 0x1c0148001002e 0x92002c0230006 0x3840068005114e 0x260118003000e) (w 0x7f2007ca0f02fd 0x3c01640258512 0x152c287800d003a 0x146c2c680250012))) (q (q (w 0xcbc31080ed054e 0x248c25d80230b3a 0x5c001800701c2 0xd9442540098002) (w 0x18ac35a87450e9e 0xc000832d1052 0x3c0068508801f 0x1b1c01a862d114e)) (q (w 0x5c014800901d2 0x1c00280030002 0x193c1b081b4801f 0x20c3a2874f1096) (w 0xcb408688290c56 0x612012c0010006 0x34082850d0bd2 0x146c01a800f004a)))) (q (q (q (w 0x5c31686c70506 0x3a400280230002 0xc00380290012 0x146c5208acc800b) (w 0xa442e786d514a2 0xd7c1b283450fe6 0x1f5c001872b04fa 0x8c002801d0f46)) (q (w 0x3440744009800e 0xa4000832d01c2 0x12f40d3400f8006 0x3c00c808901d2) (w 0x3e00180290002 0x20a4074862d0ea5 0x5c19680e10222 0xc00380290002))) (q (q (w 0x5b404781888033 0x3cc0228135099a 0x343c6821d1336 0x3c3f983610032) (w 0x1f5c00080170012 0x1400e87eb0f46 0x20f2002c0070046 0x211c1b985a100d2)) (q (w 0x2fc44bc40078006 0x28c697828912fa 0x14000801702e6 0x67400380648013) (w 0x5c00f800d000a 0x4aa004c0090002 0x159c0b581310142 0x84c1418d2f161e))))) (q (q (q (q (w 0xc19a80e90016 0x400b801f000a 0x2cf405381bc8017 0x2c0cf828710fe) (w 0x400b80090017 0x65c0a583fa8013 0xc07482131456 0x27c423400f83a2)) (q (w 0x5a00cc003033a 0x64005c0010016 0x400b8009028a 0x2d540744009800a) (w 0x2400180290026 0x260008005002e 0xc06f868b0a35 0xb8c5888152803b))) (q (q (w 0xd442e5819109fa 0x52c0b4816704ea 0x27fc56e822109de 0x442382af0a36) (w 0x52c0c8401f8006 0x37c15a8b9b103a 0x232a011c0030002 0x59c01c82750056)) (q (w 0x26740d1814b02d2 0x3a41098023066a 0x7c0e880030002 0x146c02f8a1a804b) (w 0x5cc10540278006 0x74400e800d002a 0x14004801f004a 0xca012c001002e)))) (q (q (q (w 0x84c0e880238046 0x94014801b01d2 0x1400080170006 0xdc40ed401b8012) (w 0x960018847055e 0xae15c814704c9 0xb6001809b01d1 0x652017cd3d0001)) (q (w 0xa4013802f0056 0x940a281d1005a 0x5c00180090036 0x26aa004c0050002) (w 0x217445387ed0042 0x440038519001a 0x5c0018847055e 0x1fc43eb80050002))) (q (q (w 0x400b800f0012 0x2d5468a4007800a 0x400b80070026 0x2a003c009000a) (w 0x1c0ce800b8052 0x2c01640078006 0xc00381450032 0x1e0028001002e)) (q (w 0x2468a82130045 0x14003801f03a2 0x1fb2005c001002e 0x2174374806d01b6) (w 0xa400e8015004e 0x1fac1de87d70006 0x7c0e880090f8e 0x400b8005000e))))))))) (w 0x16 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h39 h55 h56 h59 h61 h64 h79 h80 h95 h96 h97 h119 h120 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3343 u209 209)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076481 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4150,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1025,(R (R (R Z1899 u97 97) u103 103) u109 109),Z3016⟩,⟨Z281,Z1211,(R u98 Z2158 98),Z3517⟩,⟨Z532,Z1381,Z2448,Z3923⟩,⟨(R Z799 u15 15),(R Z1548 u96 96),Z2761,Z4032⟩⟩,⟨⟨(R u1 Z102 1),Z1064,(R u98 Z1943 98),(R (R Z3119 u123 123) u128 128)⟩,⟨Z332,Z1256,Z2228,Z3661⟩,⟨Z585,(R u32 Z1413 32),Z2541,Z3944⟩,⟨(R u82 Z910 82),(R u34 Z1714 34),(R u120 Z2897 120),(R Z4055 u109 109)⟩⟩,⟨⟨Z172,(R u82 Z1107 82),(R u39 Z2020 39),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z404 u80 80),Z1286,(R (R Z2271 u107 107) u112 112),Z3800⟩,⟨(R u79 Z645 79),Z1464,(R (R Z2641 u119 119) u123 123),Z3984⟩,⟨Z949,(R u39 Z1765 39),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4099⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z2111 u97 97) u107 107) u109 109),Z3422⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),Z2333,Z3902⟩,⟨(R Z720 u80 80),(R u32 Z1504 32),(R u120 Z2691 120),Z4012⟩,⟨(R u18 Z974 18),(R u98 Z1829 98),Z2978,(R Z4130 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u34 Z1910 34),Z3086⟩,⟨Z289,(R u120 Z1218 120),Z2166,Z3560⟩,⟨Z541,(R (R Z1393 u95 95) u123 123),(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z3930 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u32 Z1617 32),(R Z2779 u56 56),(R Z4039 u107 107)⟩⟩,⟨⟨(R u65 Z115 65),Z1072,(R u98 Z1950 98),Z3177⟩,⟨(R Z349 u103 103),Z1264,Z2232,Z3725⟩,⟨Z600,Z1428,(R u34 (R u18 Z2561 18) 34),(R Z3951 u109 109)⟩,⟨Z917,(R u98 Z1736 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z4059⟩⟩,⟨⟨Z184,(R u82 Z1114 82),(R u120 Z2056 120),Z3317⟩,⟨(R u1 Z420 1),(R u18 Z1293 18),Z2283,Z3823⟩,⟨Z652,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R Z2646 u119 119) u123 123),(R Z3995 u107 107)⟩,⟨Z953,(R (R (R Z1794 u97 97) u103 103) u107 107),Z2948,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z227 65),Z1158,(R u34 Z2125 34),Z3430⟩,⟨Z498,Z1337,Z2342,(R Z3909 u112 112)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u32 Z1513 32),Z2700,Z4016⟩,⟨(R u82 Z997 82),(R u98 Z1839 98),Z2992,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1046,(R u34 Z1918 34),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u39 Z307 39),Z1235,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3613⟩,⟨(R u79 Z550 79),(R u32 Z1400 32),Z2499,Z3934⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2787,Z4043⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1081 18),(R u39 Z1971 39),(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R Z378 u136 136),Z1271,Z2240,Z3756⟩,⟨(R Z616 u80 80),Z1440,(R u98 (R u82 Z2587 82) 98),Z3955⟩,⟨Z934,(R u98 Z1742 98),(R (R u120 Z2911 120) u128 128),Z4064⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1121 82),Z2067,Z3323⟩,⟨(R u65 Z434 65),(R u18 Z1303 18),(R (R Z2298 u47 47) u173 173),Z3854⟩,⟨Z671,(R (R Z1495 u95 95) u125 125),(R Z2670 u56 56),(R Z3999 u112 112)⟩,⟨Z963,(R u34 Z1802 34),(R (R Z2964 u123 123) u125 125),(R Z4121 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1179 u95 95) u119 119),(R u34 Z2134 34),Z3488⟩,⟨(R Z510 u66 66),Z1349,Z2354,Z3913⟩,⟨Z790,Z1532,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4023 u107 107)⟩,⟨(R u82 Z1007 82),Z1852,Z2998,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4167,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1057,(R u98 Z1936 98),Z3112⟩,⟨(R Z321 u15 15),Z1247,Z2223,Z3637⟩,⟨Z571,(R u32 Z1406 32),Z2525,Z3939⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1663 1) 34),(R u120 Z2794 120),Z4048⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1088 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3221⟩,⟨Z395,Z1280,Z2249,Z3773⟩,⟨Z628,Z1447,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3960⟩,⟨Z938,(R u39 Z1752 39),Z2922,Z4087⟩⟩,⟨⟨(R u1 Z206 1),Z1132,Z2086,Z3357⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2329,Z3896⟩,⟨Z704,Z1500,(R u120 Z2680 120),Z4006⟩,⟨Z967,(R u34 Z1814 34),Z2969,(R Z4125 u109 109)⟩⟩,⟨⟨(R Z268 u2 2),(R u32 Z1184 32),(R u98 Z2151 98),Z3495⟩,⟨Z520,(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2377 u109 109) u112 112),Z3918⟩,⟨(R u32 Z794 32),Z1536,(R (R Z2748 u119 119) u125 125),Z4027⟩,⟨(R u82 Z1011 82),(R u39 Z1867 39),Z3007,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4151,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1027,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3017⟩,⟨Z282,(R u120 Z1212 120),(R u98 Z2160 98),Z3524⟩,⟨(R Z533 u15 15),(R (R Z1389 u95 95) u123 123),Z2450,Z3924⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1549 u96 96),Z2762,Z4033⟩⟩,⟨⟨(R u1 Z103 1),Z1065,(R u98 Z1944 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u79 Z334 79),Z1259,Z2229,Z3691⟩,⟨Z593,Z1418,(R u34 (R u18 Z2551 18) 34),Z3945⟩,⟨(R u82 Z912 82),(R u34 Z1715 34),(R u120 Z2898 120),(R Z4056 u112 112)⟩⟩,⟨⟨Z173,(R u82 Z1108 82),Z2029,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z405 u80 80),Z1287,(R (R Z2272 u107 107) u112 112),Z3813⟩,⟨(R u79 Z646 79),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R Z2642 u119 119) u123 123),Z3985⟩,⟨Z950,Z1770,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4101⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3424⟩,⟨Z455,(R u82 Z1331 82),Z2337,Z3904⟩,⟨(R Z721 u80 80),Z1507,(R u120 Z2692 120),Z4013⟩,⟨(R u18 Z981 18),(R u98 Z1836 98),Z2989,(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,(R u34 Z1911 34),Z3087⟩,⟨(R Z296 u66 66),(R u120 Z1224 120),Z2172,Z3586⟩,⟨(R u79 Z543 79),Z1394,(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z3931 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u32 Z1618 32),(R u120 Z2781 120),(R Z4040 u109 109)⟩⟩,⟨⟨(R u65 Z117 65),Z1074,(R u39 Z1959 39),Z3194⟩,⟨Z362,Z1265,Z2233,Z3730⟩,⟨(R Z612 u80 80),Z1429,(R u98 (R u82 Z2577 82) 98),(R Z3952 u112 112)⟩,⟨Z922,(R u98 Z1737 98),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z4060⟩⟩,⟨⟨Z185,(R u82 Z1115 82),(R (R Z2059 u103 103) u112 112),Z3318⟩,⟨(R u1 Z421 1),(R u18 Z1297 18),Z2285,Z3847⟩,⟨(R u79 Z656 79),Z1478,Z2647,(R Z3996 u107 107)⟩,⟨Z960,Z1799,(R (R Z2959 u123 123) u125 125),(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z231 65),Z1161,(R u34 Z2128 34),Z3445⟩,⟨Z501,Z1341,Z2343,Z3910⟩,⟨(R u111 (R u79 Z768 79) 111),(R u32 Z1515 32),Z2707,Z4017⟩,⟨(R u82 Z998 82),(R u98 Z1840 98),Z2994,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4161,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1051,(R u34 Z1922 34),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u39 Z310 39),Z1236,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3632⟩,⟨(R u79 Z555 79),(R u32 Z1401 32),Z2511,Z3935⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2788,Z4044⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1082 18),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z386,Z1273,Z2241,Z3765⟩,⟨(R Z617 u80 80),(R Z1441 u96 96),Z2594,Z3956⟩,⟨Z935,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2912,(R Z4081 u107 107)⟩⟩,⟨⟨(R Z191 u66 66),Z1126,Z2070,Z3325⟩,⟨(R u65 Z437 65),(R u18 Z1306 18),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3866⟩,⟨(R Z694 u142 142),(R (R Z1496 u95 95) u125 125),(R Z2673 u56 56),(R Z4000 u112 112)⟩,⟨Z964,(R u34 Z1810 34),Z2965,(R Z4122 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1180 u95 95) u119 119),(R u34 Z2137 34),Z3489⟩,⟨Z512,Z1355,Z2374,Z3915⟩,⟨(R u32 Z791 32),Z1533,(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4024 u109 109)⟩,⟨(R u82 Z1008 82),(R u39 Z1854 39),Z3001,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1058,(R u98 Z1937 98),Z3113⟩,⟨(R u79 Z328 79),Z1248,Z2224,Z3639⟩,⟨Z572,(R u32 Z1407 32),(R Z2537 u97 97),Z3941⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1666 1) 34),(R u120 Z2795 120),Z4049⟩⟩,⟨⟨Z139,(R u18 Z1089 18),Z2011,Z3222⟩,⟨(R Z400 u80 80),Z1282,Z2265,Z3774⟩,⟨Z637,Z1452,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3981⟩,⟨Z940,Z1754,Z2932,Z4091⟩⟩,⟨⟨(R u1 Z207 1),Z1135,Z2088,Z3359⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2330,Z3899⟩,⟨Z706,(R u32 Z1501 32),Z2681,Z4007⟩,⟨Z970,(R u98 Z1826 98),Z2971,(R Z4126 u109 109)⟩⟩,⟨⟨Z275,(R u32 Z1187 32),(R u98 Z2152 98),Z3496⟩,⟨Z521,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2378 u109 109) u112 112),Z3920⟩,⟨Z795,Z1545,(R (R Z2750 u119 119) u125 125),Z4028⟩,⟨(R u82 Z1012 82),(R u39 Z1868 39),Z3010,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4152,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1032,Z1905,Z3071⟩,⟨Z287,Z1214,(R u98 Z2161 98),Z3553⟩,⟨(R Z534 u15 15),(R (R Z1390 u95 95) u123 123),Z2453,Z3926⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1550 u96 96),(R Z2775 u56 56),Z4034⟩⟩,⟨⟨(R u1 Z104 1),Z1069,(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u79 Z340 79),Z1260,Z2230,Z3697⟩,⟨Z595,Z1423,(R u34 (R u18 Z2557 18) 34),Z3947⟩,⟨(R u82 Z914 82),(R u34 (R Z1729 u2 2) 34),(R u120 Z2901 120),Z4057⟩⟩,⟨⟨Z175,(R u82 Z1109 82),(R Z2037 u56 56),(R (R Z3227 u125 125) u128 128)⟩,⟨Z406,Z1288,(R (R Z2274 u107 107) u112 112),Z3816⟩,⟨(R u79 Z647 79),(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2643 u119 119),Z3986⟩,⟨Z951,Z1782,Z2946,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z2116 u97 97) u107 107) u109 109),Z3427⟩,⟨Z486,(R u82 Z1332 82),Z2339,(R Z3907 u107 107)⟩,⟨(R Z723 u80 80),Z1510,Z2693,Z4014⟩,⟨(R u18 Z983 18),(R u98 Z1837 98),Z2990,(R Z4132 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4157,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,(R u34 Z1916 34),Z3091⟩,⟨(R Z298 u66 66),(R u120 Z1227 120),Z2174,Z3602⟩,⟨(R u79 Z544 79),(R u32 Z1395 32),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3932⟩,⟨(R u82 (R u65 Z862 65) 82),(R u32 Z1620 32),(R u120 Z2782 120),(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),Z1076,(R u39 Z1962 39),Z3195⟩,⟨Z363,Z1267,Z2235,Z3745⟩,⟨(R Z613 u80 80),Z1430,(R u98 (R u82 Z2583 82) 98),Z3953⟩,⟨Z924,(R u98 Z1739 98),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z4062⟩⟩,⟨⟨Z187,(R u82 Z1119 82),Z2064,Z3319⟩,⟨(R u1 Z423 1),(R u18 Z1299 18),Z2294,Z3848⟩,⟨(R u79 Z658 79),Z1479,Z2655,(R Z3997 u109 109)⟩,⟨Z961,(R u34 Z1800 34),(R (R Z2960 u123 123) u125 125),(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z232 65),Z1167,(R u34 Z2131 34),Z3449⟩,⟨(R Z506 u66 66),Z1343,Z2344,Z3911⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u32 Z1516 32),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4018⟩,⟨(R u82 Z999 82),(R u98 Z1841 98),Z2995,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4165,Z88,Z88⟩,Z1052,(R Z1929 u166 166),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u39 Z316 39),Z1239,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3633⟩,⟨(R Z562 u107 107),Z1403,Z2512,Z3937⟩,⟨(R u82 Z901 82),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2789,Z4045⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1083 18),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z391,Z1274,Z2242,Z3769⟩,⟨Z618,(R Z1442 u96 96),Z2598,Z3958⟩,⟨Z936,Z1746,Z2920,(R Z4083 u109 109)⟩⟩,⟨⟨(R u1 Z199 1),Z1129,Z2076,Z3327⟩,⟨(R u65 Z440 65),(R u82 Z1316 82),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3868⟩,⟨(R Z695 u142 142),(R (R Z1497 u95 95) u125 125),(R u120 Z2678 120),Z4004⟩,⟨Z965,(R u34 Z1811 34),Z2966,(R Z4123 u107 107)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1181 u95 95) u119 119),(R u98 Z2145 98),Z3491⟩,⟨Z515,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2375,Z3916⟩,⟨Z792,Z1534,Z2733,(R Z4025 u112 112)⟩,⟨(R u82 Z1009 82),(R u39 Z1855 39),Z3003,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1059,(R u98 Z1938 98),Z3117⟩,⟨Z329,Z1251,Z2226,Z3641⟩,⟨Z575,(R u32 Z1411 32),(R Z2538 u97 97),Z3942⟩,⟨(R u82 Z907 82),(R u34 (R u1 Z1668 1) 34),Z2799,Z4051⟩⟩,⟨⟨Z141,(R u18 Z1094 18),(R u39 Z2013 39),Z3223⟩,⟨(R Z401 u80 80),Z1283,Z2269,Z3794⟩,⟨Z638,Z1453,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3982⟩,⟨Z941,(R u39 Z1763 39),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4093⟩⟩,⟨⟨(R u1 Z211 1),Z1141,Z2089,Z3375⟩,⟨(R u65 Z449 65),(R u82 Z1325 82),Z2331,Z3900⟩,⟨(R Z718 u80 80),(R u32 Z1502 32),Z2682,Z4008⟩,⟨(R u18 Z971 18),(R u98 Z1827 98),Z2972,(R Z4127 u109 109)⟩⟩,⟨⟨Z276,(R u32 Z1190 32),(R u98 Z2154 98),Z3498⟩,⟨Z522,Z1369,(R (R Z2379 u109 109) u112 112),Z3921⟩,⟨(R u32 Z796 32),Z1546,(R (R Z2752 u119 119) u125 125),Z4029⟩,⟨Z1021,Z1877,Z3013,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4153,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,(R u34 Z1906 34),Z3085⟩,⟨Z288,(R u120 Z1215 120),(R u98 Z2163 98),Z3559⟩,⟨(R u79 Z539 79),(R (R Z1392 u95 95) u123 123),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3929 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1552 u96 96),(R Z2776 u56 56),Z4036⟩⟩,⟨⟨(R Z113 u131 131),Z1070,(R u98 Z1949 98),(R Z3123 u128 128)⟩,⟨(R u79 Z343 79),Z1262,Z2231,Z3704⟩,⟨Z599,Z1424,(R u34 (R u18 Z2560 18) 34),(R Z3950 u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1735 98),(R u120 Z2904 120),Z4058⟩⟩,⟨⟨Z176,(R u82 Z1113 82),(R u120 Z2053 120),(R Z3229 u128 128)⟩,⟨(R u1 Z417 1),(R u18 Z1290 18),Z2281,Z3817⟩,⟨Z650,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R Z2645 u119 119) u123 123),Z3989⟩,⟨Z952,(R (R (R Z1793 u97 97) u103 103) u107 107),Z2947,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z1156,Z2117,Z3428⟩,⟨Z497,(R u82 Z1334 82),Z2341,(R Z3908 u109 109)⟩,⟨(R u111 (R u79 Z763 79) 111),(R u32 Z1512 32),Z2697,Z4015⟩,⟨(R u18 Z985 18),(R u98 Z1838 98),Z2991,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4159,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,(R u34 Z1917 34),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z300,(R Z1229 u96 96),Z2179,Z3604⟩,⟨Z546,(R u32 Z1399 32),Z2488,Z3933⟩,⟨(R u82 (R u65 Z864 65) 82),(R u32 Z1623 32),(R u120 Z2783 120),Z4042⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1077 18),(R u39 Z1965 39),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R Z377 u136 136),Z1268,Z2236,Z3747⟩,⟨(R Z614 u80 80),Z1436,(R u98 (R u82 Z2586 82) 98),Z3954⟩,⟨Z926,(R u98 Z1740 98),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z4063⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1120 82),Z2065,Z3321⟩,⟨(R u1 Z424 1),(R u18 Z1302 18),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3849⟩,⟨(R Z669 u109 109),Z1490,Z2656,(R Z3998 u109 109)⟩,⟨Z962,(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1177 u95 95) u119 119),(R u34 Z2132 34),Z3473⟩,⟨(R Z509 u66 66),Z1344,Z2345,Z3912⟩,⟨(R u32 Z789 32),Z1525,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4020⟩,⟨(R u82 Z1000 82),Z1850,Z2997,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4166,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1053,(R u98 Z1932 98),Z3111⟩,⟨(R u39 Z319 39),Z1242,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3635⟩,⟨Z565,Z1404,Z2513,Z3938⟩,⟨(R u82 Z902 82),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R u120 Z2793 120),Z4047⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1087 18),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3220⟩,⟨Z392,Z1277,Z2247,Z3771⟩,⟨Z624,(R Z1446 u96 96),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3959⟩,⟨Z937,(R u39 Z1751 39),Z2921,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),Z1130,Z2077,Z3328⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3895⟩,⟨Z703,(R (R Z1499 u95 95) u125 125),(R u120 Z2679 120),Z4005⟩,⟨Z966,(R u34 Z1813 34),Z2968,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨Z244,Z1182,(R u98 Z2148 98),Z3493⟩,⟨Z516,(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2376 u109 109) u112 112),Z3917⟩,⟨(R u32 Z793 32),Z1535,(R (R Z2747 u119 119) u125 125),Z4026⟩,⟨(R u82 Z1010 82),(R u39 Z1866 39),Z3004,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1063,(R u98 Z1942 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u79 Z331 79),Z1254,Z2227,Z3642⟩,⟨Z584,(R u32 Z1412 32),(R Z2539 u97 97),Z3943⟩,⟨(R u82 Z909 82),(R u34 (R u1 Z1669 1) 34),Z2804,(R Z4054 u107 107)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1103 82),(R u39 Z2016 39),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z403 u80 80),Z1285,(R (R Z2270 u107 107) u112 112),Z3799⟩,⟨(R Z639 u15 15),Z1455,Z2624,Z3983⟩,⟨Z948,(R u39 Z1764 39),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4097⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2100,Z3382⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),Z2332,Z3901⟩,⟨(R Z719 u80 80),(R u32 Z1503 32),(R u120 Z2690 120),Z4011⟩,⟨(R u18 Z972 18),(R u98 Z1828 98),Z2977,(R Z4128 u109 109)⟩⟩,⟨⟨Z277,(R u32 Z1199 32),(R u98 Z2157 98),Z3506⟩,⟨Z528,Z1370,Z2446,Z3922⟩,⟨(R u32 Z797 32),(R Z1547 u96 96),Z2753,Z4031⟩,⟨Z1023,Z1888,Z3015,Z4149⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
