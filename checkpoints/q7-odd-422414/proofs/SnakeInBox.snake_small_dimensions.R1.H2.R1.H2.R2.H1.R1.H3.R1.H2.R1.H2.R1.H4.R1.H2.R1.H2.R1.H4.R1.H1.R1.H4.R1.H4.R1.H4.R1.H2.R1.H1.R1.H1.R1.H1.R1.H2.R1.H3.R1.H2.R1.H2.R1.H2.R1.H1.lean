import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241279040) (lf 90119) (lf 90119)) (lf 88859811120682653817520134) (lf 729161) (lf 1990771)) (node (lf 918828892453707914) (lf 96218677297294) (lf 63227757764691) (lf 3162383)) (node (lf 1677910023) (lf 31339772796967) (lf 5973385241) (lf 3187075)) (node (lf 86322065875085) (lf 4094124085) (lf 57181517430822) (lf 1597603))) (node (node (node (lf 2617368583) (lf 16643981379) (lf 2617368583) (lf 2617368583)) (lf 3288670217) (lf 6107521035) (lf 8121131123)) (node (lf 113809185431691) (lf 62126769446957) (lf 133605092909203) (lf 3162411)) (node (lf 118209782145171) (lf 101167352037526) (lf 1794139) (lf 126453501706256)) (node (lf 1318945) (lf 35738154893344) (lf 108807456308923179341512744) (lf 100067235512366))) (node (node (node (lf 92919001391241) (lf 136353804124246) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 14832738507) (lf 66528305946681)) (node (lf 87970662154376) (lf 92487031319405306755432466) (lf 14832836821) (lf 3195205)) (node (lf 101715094446217) (lf 94300641405253634983526424) (lf 6241869901) (lf 10201374744)) (node (lf 10805772432) (lf 1745091) (lf 7315677259) (lf 12214362166))) (node (node (node (lf 13624270987) (lf 133056342933606) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 113813011087502) (lf 16242131130)) (node (lf 12013756563) (lf 4094107701) (lf 119311441649815) (lf 3277139)) (node (lf 3959644179) (lf 32989308665898) (lf 7718363235) (lf 10469810204)) (node (lf 1417385) (lf 118211393167559) (lf 132507057627309) (lf 119859250413626)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 15638012103) (lf 63228563054643)) (node (lf 3154255887) (lf 11745411214) (lf 63227757748243) (lf 3293467)) (node (lf 3691175955) (lf 30790016974886) (lf 66526426767385) (lf 9663963152)) (node (lf 8117414157133615939732) (lf 35738221912093) (lf 127558852821190) (lf 14362632278))) (node (node (node (lf 4765048839) (lf 13825253454) (lf 4765048839) (lf 4765048839)) (lf 11342766217) (lf 120410282221707) (lf 7852679221)) (node (lf 113811198697611) (lf 91882494582086001678942224) (lf 8929206032956583854226) (lf 3178801)) (node (lf 963870386017198226) (lf 66524279136309) (lf 50583642456090) (lf 85772107743256)) (node (lf 2214797329) (lf 581699) (lf 132506789404873) (lf 13087653934))) (node (node (node (lf 900812294652502150) (lf 131956025983066) (lf 900812294652502150) (lf 900812294652502150)) (lf 837765199746654370) (lf 14832738445) (lf 66528238829624)) (node (lf 3422740499) (lf 102816485367955) (lf 16443416725) (lf 3342661)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 761885) (lf 133051108442136)) (node (lf 417827) (lf 1745101) (lf 7248560202) (lf 119858981978166))) (node (node (node (lf 7453250302387237781643) (lf 136355683172466) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218125) (lf 647245) (lf 7785513020)) (node (lf 86321931657363) (lf 12416622771) (lf 972895731106496662) (lf 3318163)) (node (lf 6107389979) (lf 12685107379) (lf 1876069) (lf 133051376877596)) (node (lf 1876141) (lf 118210990497927) (lf 1974385) (lf 131953878499386)))) (node (node (node (node (lf 1335435) (lf 1597541) (lf 1335435) (lf 1335435)) (lf 127005875298439) (lf 15638012041) (lf 63228495937586)) (node (lf 5301723147) (lf 62125695688749) (lf 102158438020455122562727954) (lf 3227941)) (node (lf 5838921751) (lf 101717107957927) (lf 136903762043081) (lf 102264245534736)) (node (lf 2214813719) (lf 103916399599773) (lf 1908841) (lf 15435874339))) (node (node (node (lf 11208351879) (lf 133054732320846) (lf 11208351879) (lf 11208351879)) (lf 1044936279962468488) (lf 981897982089117834) (lf 136905641320661)) (node (lf 1187857) (lf 63225610018867) (lf 6241820755) (lf 3277107)) (node (lf 3246879176145877778452) (lf 66524279136297) (lf 14698569931) (lf 100065759117336)) (node (lf 270353) (lf 1630403) (lf 136905372803273) (lf 11677769774))) (node (node (node (lf 5033287691) (lf 15436914790) (lf 5033287691) (lf 5033287691)) (lf 1417261) (lf 5302214727) (lf 136904835801273)) (node (lf 5570453523) (lf 6863008549520194945170) (lf 48934106488855) (lf 3342663)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 121510666338460) (lf 100066027552796)) (node (lf 1466531) (lf 56630151028807) (lf 1941613) (lf 131953610063926))) (node (node (lf 95118293049483) (lf 26941189349391) (lf 925773) (lf 3187075)) (node (lf 117108525670547) (lf 12685090997) (lf 5973401685) (lf 3211625)) (node (lf 120407060603027) (lf 12550824091) (lf 958565) (lf 12214255651)) (node (lf 30239724216359) (lf 127008023044231) (lf 7584161841) (lf 1597504)))) (node (node (node (node (lf 873787397950750854) (lf 16107044931) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288670247) (lf 6107537483) (lf 16309182643)) (node (lf 43433863536647) (lf 35737416622097) (lf 120410819158163) (lf 3162407)) (node (lf 118207768879251) (lf 828762948696850582) (lf 136903761928345) (lf 117657408552976)) (node (lf 2147696662) (lf 35738222010401) (lf 66527500755017) (lf 16241279011))) (node (node (node (lf 13356032135) (lf 15369683030) (lf 13356032135) (lf 13356032135)) (lf 3959808043) (lf 7315497035) (lf 1117027413064843444)) (node (lf 720655664502898824) (lf 63225610002451) (lf 14564368595) (lf 3277113)) (node (lf 119307817394327) (lf 35737953443865) (lf 6241869901) (lf 13087473688)) (node (lf 4362346525) (lf 827477) (lf 9150666052579048063176) (lf 133052584837166))) (node (node (node (lf 11476770955) (lf 16242221170) (lf 11476770955) (lf 11476770955)) (lf 4094042157) (lf 43435675926542) (lf 136904768684216)) (node (lf 14161191059) (lf 1482805) (lf 48384350666774) (lf 3342667)) (node (lf 1946378251) (lf 33539064487979) (lf 761889) (lf 13087506460)) (node (lf 10773348927599370633250) (lf 56630151012359) (lf 892973) (lf 12482797626))) (node (node (lf 112710479126669) (lf 26391433527310) (lf 925713) (lf 3285391)) (node (lf 954862087250813074) (lf 16443220149) (lf 5973401625) (lf 3277173)) (node (lf 120409073868947) (lf 35738222026805) (lf 2007269) (lf 524323)) (node (lf 56628540203047) (lf 1646665) (lf 16175169768) (lf 827456))))) (node (node (node (node (node (lf 155655) (lf 16643981376) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 860233) (lf 64329148555347)) (node (lf 1171471) (lf 11745444006) (lf 63228026200147) (lf 3244303)) (node (lf 3691192343) (lf 31339772796951) (lf 8120901705) (lf 3219847)) (node (lf 121508719730837) (lf 4094124077) (lf 56631426072614) (lf 13825064995))) (node (node (node (lf 4764852231) (lf 16644595832) (lf 4764852231) (lf 4764852231)) (lf 7046832169) (lf 99739700883462732043010058) (lf 66528306159701)) (node (lf 96216999387271) (lf 35737416572945) (lf 133605361344659) (lf 3244331)) (node (lf 118209782145159) (lf 100617260679318) (lf 51133398278171) (lf 131951059927056)) (node (lf 2214830097) (lf 35738154827808) (lf 108807751456828358694338600) (lf 102266258800686))) (node (node (node (lf 110511187435657) (lf 14630559834) (lf 110511187435657) (lf 110511187435657)) (lf 96218878664843) (lf 15906480331) (lf 66527500640313)) (node (lf 1204243) (lf 102816619602099) (lf 16443449557) (lf 3227973)) (node (lf 119307280490633) (lf 94300641436780481642561560) (lf 6241869853) (lf 15369175064)) (node (lf 1335331) (lf 1679561) (lf 7315677227) (lf 13087719478))) (node (node (node (lf 11476885643) (lf 136354877866086) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 13893189774) (lf 7852630109)) (node (lf 14161240211) (lf 7852204085) (lf 118211661586583) (lf 3293523)) (node (lf 6107127827) (lf 32989308665882) (lf 106994141352965631956762658) (lf 15369207836)) (node (lf 1482921) (lf 127007486189767) (lf 131957302001868) (lf 12483076154)))) (node (node (node (node (lf 1335431) (lf 14630469699) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 13490512009) (lf 63779392733266)) (node (lf 5301739535) (lf 96218677297294) (lf 63228026183699) (lf 3326235)) (node (lf 5838659603) (lf 30790016974870) (lf 103972048106303450790821912) (lf 10939924496)) (node (lf 8117414157133615939724) (lf 4362575917) (lf 127558852821158) (lf 14630469667))) (node (node (node (lf 11208302727) (lf 15369617486) (lf 11208302727) (lf 11208302727)) (lf 15637749927) (lf 120410416439435) (lf 8121131093)) (node (lf 113811198697607) (lf 91882494649641645356941328) (lf 8929206034056095482002) (lf 3211569)) (node (lf 963870386017198214) (lf 35737953558569) (lf 50583642390554) (lf 10200834072)) (node (lf 4362346521) (lf 614467) (lf 132506789404841) (lf 113261375242286))) (node (node (node (lf 1138699) (lf 133055537627226) (lf 1138699) (lf 1138699)) (lf 783720904639398026) (lf 15906480269) (lf 66527433523256)) (node (lf 5570224147) (lf 102816619585683) (lf 1761367) (lf 3162439)) (node (lf 7969714099905612644488) (lf 136901614297257) (lf 121510733455517) (lf 136349643374616)) (node (lf 811043) (lf 1026937276964864194) (lf 7248560170) (lf 12214640694))) (node (node (lf 86321394720907) (lf 1062952877763674252) (lf 647241) (lf 7785381948)) (node (lf 99516071190675) (lf 12685058227) (lf 118761685827734) (lf 3162467)) (node (lf 50031738707987) (lf 12685107371) (lf 827491) (lf 136349911810076)) (node (lf 1876149) (lf 127008023109831) (lf 7584194665) (lf 133053390143546)))) (node (node (node (node (lf 1597579) (lf 1876163) (lf 1597579) (lf 1597579)) (lf 6715398561535624495238) (lf 1044953874296258696) (lf 16443662547)) (node (lf 43433863536651) (lf 35737416622121) (lf 120410953392339) (lf 3260709)) (node (lf 47832446984199) (lf 101717107957911) (lf 119311441666201) (lf 9664200720)) (node (lf 2214813711) (lf 103916332548268) (lf 66528037642343) (lf 15436374118))) (node (node (node (lf 13355835527) (lf 136353267253326) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 1679437) (lf 136905641320629)) (node (lf 79724190736521) (lf 63225878454323) (lf 7852433491) (lf 3309875)) (node (lf 3246879176145877778440) (lf 66524279136281) (lf 990912328639266970) (lf 102264782405656)) (node (lf 532513) (lf 1663171) (lf 136905372803241) (lf 15369355310))) (node (node (node (lf 2885902347) (lf 16107044965) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 5302214671) (lf 136905574121688)) (node (lf 10134659219) (lf 8929061901273753084066) (lf 47834326425623) (lf 3162443)) (node (lf 7969822190145161560200) (lf 833265998702641304) (lf 121510666272924) (lf 102265050841116)) (node (lf 1859747) (lf 56630687899719) (lf 925805) (lf 133053121708086))) (node (node (lf 112710479093899) (lf 26941189316623) (lf 630801) (lf 3195139)) (node (lf 117110136283283) (lf 12416622741) (lf 66526426882133) (lf 3309929)) (node (lf 102814874558603) (lf 12550758555) (lf 1876195) (lf 12215148598)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 62129655578672) (lf 13825065024)))) (node (node (node (node (lf 1105927) (lf 16107724912) (lf 1105927) (lf 1105927)) (lf 3825541159) (lf 6107553867) (lf 133605898215603)) (node (lf 5301985295) (lf 62126769446959) (lf 133604958691475) (lf 3211559)) (node (lf 100615582834823) (lf 101167352135846) (lf 1117012018962530504) (lf 119856431841296)) (node (lf 2147696654) (lf 35738221944865) (lf 66527500754985) (lf 16241680498))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3154468875) (lf 761933) (lf 2039929)) (node (lf 79724123619464) (lf 63225878437907) (lf 14832804051) (lf 3309881)) (node (lf 101715094462601) (lf 66524816023593) (lf 761947) (lf 113259898847256)) (node (lf 4362346521) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 136351119769646))) (node (node (node (lf 13624254603) (lf 16643981413) (lf 13624254603) (lf 13624254603)) (lf 7315267629) (lf 113813078204559) (lf 1990875)) (node (lf 10403111059) (lf 3825639475) (lf 47834259308566) (lf 3244369)) (node (lf 3959660571) (lf 33539064487963) (lf 729121) (lf 113260167282716)) (node (lf 1384611) (lf 56630687883271) (lf 7584194637) (lf 13087752250))) (node (node (lf 112711552868493) (lf 26391433494542) (lf 12396716463577138528272) (lf 3293443)) (node (lf 1237015) (lf 16443154581) (lf 66526426882121) (lf 3309941)) (node (lf 120409073868939) (lf 35738222026797) (lf 1892455) (lf 1335360)) (node (lf 56628003266567) (lf 598087) (lf 1974508) (lf 1876032))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 13826023502) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338443943) (lf 7047159881) (lf 64329148555315)) (node (lf 1140973579) (lf 96218677297294) (lf 63228026216531) (lf 3211543)) (node (lf 5838675991) (lf 31339772698647) (lf 5973286937) (lf 83572547584016)) (node (lf 6936696433977169445004) (lf 4094124061) (lf 128108608643239) (lf 13825761358))) (node (node (node (lf 2617434119) (lf 117661569302606) (lf 2617434119) (lf 2617434119)) (lf 7046897705) (lf 120410416455883) (lf 66528306159669)) (node (lf 113809185431687) (lf 62126769446953) (lf 8929206034056162730178) (lf 3309867)) (node (lf 819738705199775878) (lf 1515577) (lf 50033349713947) (lf 133050571571216)) (node (lf 4362346525) (lf 35737886392352) (lf 108807751488355205353373736) (lf 11677466670))) (node (node (node (lf 110512261177481) (lf 15369715802) (lf 110512261177481) (lf 110512261177481)) (lf 102815948431499) (lf 13758980237) (lf 66528238960728)) (node (lf 1812111379) (lf 100617462112403) (lf 14564368533) (lf 3260741)) (node (lf 119309428007061) (lf 101717107974297) (lf 761941) (lf 126454038577176)) (node (lf 319523) (lf 1745097) (lf 7315480619) (lf 113261912113206))) (node (node (node (lf 13624369291) (lf 133057014022256) (lf 13624369291) (lf 13624369291)) (lf 12684992653) (lf 13893157006) (lf 7852630077)) (node (lf 14161436819) (lf 4094074901) (lf 118761685926086) (lf 3342675)) (node (lf 3959644171) (lf 32989308600346) (lf 1035953273856082082) (lf 126454307012636)) (node (lf 1876137) (lf 113812943986823) (lf 131957302001836) (lf 15369453626)))) (node (node (node (node (lf 1597575) (lf 14631329882) (lf 1597575) (lf 1597575)) (lf 127005875364007) (lf 15638143177) (lf 63779392733234)) (node (lf 43433863553039) (lf 35737416622125) (lf 102157552558725185994768402) (lf 3178789)) (node (lf 3691175943) (lf 30790016876566) (lf 136903762043093) (lf 95667175669776)) (node (lf 8117414155484147122316) (lf 4362575901) (lf 127558852591782) (lf 14631067738))) (node (node (node (lf 13355786375) (lf 126457662455886) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 927853687049044106) (lf 8121131061)) (node (lf 927820697673220230) (lf 1466419) (lf 1744981) (lf 3244337)) (node (lf 963870385950048390) (lf 35737953558553) (lf 50033282596890) (lf 10939990040)) (node (lf 270361) (lf 680003) (lf 136904835915977) (lf 117659421818926))) (node (node (node (lf 1812062219) (lf 136354072559706) (lf 1812062219) (lf 1812062219)) (lf 837764100167843978) (lf 1062970472097464460) (lf 136905641238745)) (node (lf 3422773267) (lf 133603213631667) (lf 48934106587207) (lf 3211591)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 121510733389981) (lf 10469269532)) (node (lf 1368227) (lf 1630279) (lf 7248363562) (lf 15369420854))) (node (node (lf 95117487743115) (lf 1433647) (lf 925775) (lf 7248511036)) (node (lf 117108257235091) (lf 12148170901) (lf 118211594469526) (lf 3309923)) (node (lf 85232590957988797898440714) (lf 102816351084699) (lf 860261) (lf 11677319203)) (node (lf 1026919682631073954) (lf 118211393151111) (lf 62129722695729) (lf 136351925076026)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 1663051) (lf 134706483585203)) (node (lf 3154239495) (lf 26941189333009) (lf 133605092925651) (lf 3309861)) (node (lf 84023517546404981246148614) (lf 101717107859607) (lf 136903762043033) (lf 13087408144)) (node (lf 2214780943) (lf 103915929829532) (lf 62129454243913) (lf 16107044899))) (node (node (node (lf 11208417415) (lf 119861129461846) (lf 11208417415) (lf 11208417415)) (lf 3154485291) (lf 630859) (lf 136905641074869)) (node (lf 88520417992841) (lf 32439284424723) (lf 7852466261) (lf 3326259)) (node (lf 84122774184073) (lf 35737953542169) (lf 1810525) (lf 10201071640)) (node (lf 2214830105) (lf 1728707) (lf 132506789159081) (lf 126455514972206))) (node (node (node (lf 5033385995) (lf 16108003440) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 5302181903) (lf 136905574121656)) (node (lf 10403094675) (lf 8929043885775664726162) (lf 48384350765126) (lf 3195211)) (node (lf 1269787) (lf 1116994424494424216) (lf 761945) (lf 10469507100)) (node (lf 368681) (lf 56630687948871) (lf 7584194605) (lf 136351656640566))) (node (node (lf 112711552835723) (lf 25841409253391) (lf 925769) (lf 3227907)) (node (lf 99516339658901) (lf 16443187381) (lf 5973401673) (lf 3342697)) (node (lf 120407060603019) (lf 846779546229620890) (lf 1908965) (lf 12482723875)) (node (lf 56628540153895) (lf 8486430125394151096454) (lf 16175169768) (lf 14362001472)))) (node (node (node (node (lf 1006706695) (lf 16241279043) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 50033081278475) (lf 1099011914909499570)) (node (lf 81605370723237347941498886) (lf 62125695688721) (lf 133605361377491) (lf 3309863)) (node (lf 118207768879239) (lf 101167352135830) (lf 977398781112287384) (lf 9664503824)) (node (lf 2147663886) (lf 35737953509409) (lf 66528037642313) (lf 16643981347))) (node (node (node (lf 84122371432583) (lf 131955757547606) (lf 84122371432583) (lf 84122371432583)) (lf 3959775243) (lf 893005) (lf 66528306077785)) (node (lf 87970662170764) (lf 92484965266054652776169490) (lf 16443416787) (lf 3350935)) (node (lf 119307280507017) (lf 66524816023577) (lf 6241869853) (lf 117657945423896)) (node (lf 88521223381137) (lf 1646787) (lf 9150634525732254580904) (lf 102266795671606))) (node (node (node (lf 10403045515) (lf 16644874360) (lf 10403045515) (lf 10403045515)) (lf 7315365933) (lf 13893189830) (lf 1990843)) (node (lf 12013723795) (lf 4094074931) (lf 119311441748167) (lf 3260753)) (node (lf 6107144219) (lf 33539064422427) (lf 6174736416) (lf 117658213859356)) (node (lf 1417379) (lf 98530627489893313900199942) (lf 7584194605) (lf 113262180548666))) (node (node (lf 112711552966797) (lf 25841342136334) (lf 1728595) (lf 3326211)) (node (lf 1677910035) (lf 9002857885867424759956) (lf 66526426882073) (lf 3342709)) (node (lf 981886983751221386) (lf 35738222026781) (lf 57181517660230) (lf 1597475)) (node (lf 56628540137479) (lf 5973286983) (lf 1974504) (lf 15435874368))))) (node (node (node (node (node (lf 1138823) (lf 14362001475) (lf 1138823) (lf 1138823)) (lf 100616656707719) (lf 14564270279) (lf 64329148424243)) (node (lf 1140973575) (lf 11745443982) (lf 50033618214931) (lf 3244315)) (node (lf 47832447000599) (lf 30239992635415) (lf 8120901657) (lf 85771570872336)) (node (lf 8117288054694580748428) (lf 4362575925) (lf 128108608413863) (lf 14362001443))) (node (node (node (lf 4764917767) (lf 119860592590926) (lf 4764917767) (lf 4764917767)) (lf 12416524455) (lf 113813212455051) (lf 7852679253)) (node (lf 113811198713999) (lf 62126769446929) (lf 8043744303020015894674) (lf 3326251)) (node (lf 963853893275631750) (lf 35737953558581) (lf 50583642456138) (lf 136349106503696)) (node (lf 270365) (lf 1597507) (lf 136905372803303) (lf 11677491246))) (node (node (node (lf 900812294115631238) (lf 126458467762266) (lf 900812294115631238) (lf 900812294115631238)) (lf 102816082649227) (lf 15906611405) (lf 66528238960696)) (node (lf 1812127763) (lf 133602945179827) (lf 16443482325) (lf 3293509)) (node (lf 119307817394313) (lf 136901614297269) (lf 761933) (lf 131951596797976)) (node (lf 352291) (lf 1876169) (lf 6644391979) (lf 117659958689846))) (node (node (node (lf 13624500363) (lf 136355548954736) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 113813011087502) (lf 7785513052)) (node (lf 7748434236364146507923) (lf 7852236853) (lf 118761685926038) (lf 3211609)) (node (lf 6107127819) (lf 32438948806682) (lf 1089996469384528034) (lf 131951865233436)) (node (lf 1482925) (lf 127008023060679) (lf 130307430383788) (lf 126456320278586)))) (node (node (node (node (lf 1204363) (lf 1876035) (lf 1204363) (lf 1204363)) (lf 127005338427527) (lf 14564270217) (lf 63779392602162)) (node (lf 3154239499) (lf 26941189365777) (lf 102158438002440724053245970) (lf 3195173)) (node (lf 5838659591) (lf 30239925518358) (lf 119311441764505) (lf 100065222246416)) (node (lf 8117414157133615890572) (lf 103916399665309) (lf 127008761233574) (lf 1876003))) (node (node (node (lf 10134610055) (lf 131955220676686) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 981896882577490058) (lf 112434528969722038816768052)) (node (lf 927837190347636870) (lf 32439284441139) (lf 5973385299) (lf 3162419)) (node (lf 1253401) (lf 66524816023607) (lf 14832853203) (lf 95667712540696)) (node (lf 4362346513) (lf 811075) (lf 136904835915945) (lf 119858445107246))) (node (node (node (lf 2885804043) (lf 15435874405) (lf 2885804043) (lf 2885804043)) (lf 837765199679471754) (lf 1695823) (lf 136905641107641)) (node (lf 5570256915) (lf 133602945163411) (lf 48934106587159) (lf 3293511)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 121510666338508) (lf 10940022812)) (node (lf 1400995) (lf 47834058006599) (lf 6577274922) (lf 126456051843126))) (node (node (lf 112709673787531) (lf 26941189349415) (lf 647185) (lf 3162371)) (node (lf 99516339626131) (lf 16443154611) (lf 1777753) (lf 3178857)) (node (lf 102814874558611) (lf 12550824107) (lf 893029) (lf 11678277678)) (node (lf 1368103) (lf 127007486173319) (lf 7584194609) (lf 548928)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 8486322021408760414342) (lf 50033081294923) (lf 16309313715)) (node (lf 5301723143) (lf 62125695688745) (lf 118211795902611) (lf 3326245)) (node (lf 100615582834835) (lf 100617327796375) (lf 136903762026649) (lf 113259361976336)) (node (lf 1812127759) (lf 35738222010417) (lf 62129454243881) (lf 16107462768))) (node (node (node (lf 13355901063) (lf 14362124374) (lf 13355901063) (lf 13355901063)) (lf 3959791659) (lf 6241755211) (lf 1103514964915290292)) (node (lf 720655664502898824) (lf 63225878470707) (lf 7852499029) (lf 3211577)) (node (lf 119307280507029) (lf 66524816023605) (lf 6241869909) (lf 10201096216)) (node (lf 35736342732817) (lf 1859779) (lf 136904835670185) (lf 131953073193006))) (node (node (node (lf 5033517067) (lf 16241279077) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 43435743043599) (lf 136905573990584)) (node (lf 12013707411) (lf 8929061900174174208146) (lf 48384350765078) (lf 3244363)) (node (lf 1946378259) (lf 1531963) (lf 6241853473) (lf 10469531676)) (node (lf 827445) (lf 47834057990151) (lf 893005) (lf 12482773050))) (node (node (lf 95118293082253) (lf 26391433527334) (lf 598033) (lf 3260675)) (node (lf 117108525703317) (lf 12685058197) (lf 8120901719) (lf 3285391)) (node (lf 120409073885339) (lf 1548349) (lf 1941733) (lf 12483584058)) (node (lf 30239724199943) (lf 8486466154191170060422) (lf 16175169768) (lf 14630469696)))) (node (node (node (node (lf 1543626759) (lf 16241942642) (lf 1543626759) (lf 1543626759)) (lf 3825606697) (lf 5302214667) (lf 2007157)) (node (lf 96216999387275) (lf 35737416605713) (lf 120410953375891) (lf 3326247)) (node (lf 118209782161559) (lf 828762948696850582) (lf 1117012018828214424) (lf 15369109520)) (node (lf 1745010702) (lf 35738154893360) (lf 66528037642281) (lf 16644333688))) (node (node (node (lf 92919001325703) (lf 133055269191766) (lf 92919001325703) (lf 92919001325703)) (lf 90067113590792198824411146) (lf 7315628109) (lf 66528306077753)) (node (lf 87970662170760) (lf 92487031301390908245950482) (lf 14295916693) (lf 3178821)) (node (lf 119307817394325) (lf 94298575369917379513745432) (lf 6241869909) (lf 119856968712216)) (node (lf 10805805208) (lf 1679555) (lf 9150666052578913616040) (lf 12214337590))) (node (node (node (lf 11476787339) (lf 131956831289446) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 113813011087502) (lf 1794235)) (node (lf 14161207443) (lf 7852171315) (lf 119311441748119) (lf 3162451)) (node (lf 50031738724379) (lf 32439015923739) (lf 1859683) (lf 119857237147676)) (node (lf 1482915) (lf 98531217785703672605851654) (lf 7315497005) (lf 117660227125306))) (node (node (lf 918828891648401546) (lf 96218744414351) (lf 50033618231379) (lf 3350935)) (node (lf 47830433718291) (lf 1499191) (lf 8120901717) (lf 3252619)) (node (lf 1286173) (lf 4362575931) (lf 57181517660198) (lf 1335363)) (node (lf 88859811084653856798556166) (lf 7047028807) (lf 16175169768) (lf 16107044928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21ae14e82a70f49 0x21ac386829b0e25 0x21ae23688328e1b 0xebc2be486d90ce) (w 0x72c2bf486f8752 0x22413c4871838a 0x21d6283874490e7 0x21de43385070e8d)) (q (w 0x6cc43cc1690331 0x118a43dc84d0fda 0x21d4431487d814e 0x21fe017846490eb) (w 0x1912440c5130795 0x5a43f348838b26 0x11e43904885908e 0x1ba434a488790be))) (q (q (w 0x22261dd81d90d8e 0x1172445c4e308b9 0xc9418e488d879a 0x22461f5845c911f) (w 0x1192449c22b0b7d 0xb3c18e489580c2 0x109c1e54897822e 0x226e02e84629133)) (q (w 0x9da44ec0a508c9 0x11e4393489f83f2 0xc423248a190ce 0x229614d83a49147) (w 0x1d9a453c3cd08cd 0xf3423248a986fa 0xc72456c0831157 0x11e438948af81f6)))) (q (q (q (w 0x22ce08e84ea9163 0x6cc45ac1690335 0x22e611c8278916f 0x22ee41a83eb108d) (w 0x1a34357c7010d5d 0xc2245ec1d9057e 0x161c2de48bf865e 0xdfc1cf48c18812)) (q (w 0x231617a86389187 0x231e31683810cd1 0x167e14b859f0be5 0x192a464c02b0091) (w 0x40c0ce48cb8b26 0x8342c548cd835a 0x234628a8658919f 0x234e40487890031))) (q (q (w 0x6246ac3490291 0x1ddc3f0817102ea 0x1e3400c48d78fb6 0x5bc0b9878d901a) (w 0x6246bc8d702ee 0x623bdc7f10ef6 0x22023bbc7db0eee 0x1dcc00c48818a1e)) (q (w 0xcbc42047738f86 0xc8a46cc7f50f8e 0x13dc3ea48db841a 0x145432b48dd8f8e) (w 0x1adc381868e91bf 0x19e435848e183b2 0x7b233cc6930582 0xeea3c4c8390f12))))) (q (q (q (q (w 0x19fc34b48e38d7e 0x127c273467f83b2 0x7340e883228d2f 0xec41da84ec91cb) (w 0x23a61f5846491cf 0x23ae41e85a71075 0x1632476c3b107ed 0x83414548ef841a)) (q (w 0x119423183f700ce 0xe341d148f18152 0x1fdc242880091e7 0x163a47ac65f0cba) (w 0x160247bc3b1076e 0x23841a048f98b26 0x1ea400c434190b6 0x239400c48fb8ede))) (q (q (w 0x1e1400c48e591ce 0x15340c34785900a 0x23fe123828691fb 0x125c27349018152) (w 0x852482c50f1207 0x80c1444215839a 0x1f9c0ad8764920f 0x15d42bc86549213)) (q (w 0x45c165831c9217 0x243e20685fc921b 0x24463d684f70f75 0x17f2489c3ef08c9) (w 0x245e32589158b22 0xe1448cc23906c9 0x247614c83a49237 0x17da48fc5d10bf5)))) (q (q (q (w 0xfb423249218ba2 0x249605584649247 0x1172493c4790e35 0x211a494c3b10766) (w 0x104a495c7c903f2 0x15dc2f3492d845a 0x24c601b8464925f 0x1a34499c7010cdd)) (q (w 0x8ec49ac1d9000a 0x8e413e4937846a 0x24ee20a85c89273 0x1249ec2ad0631) (w 0x118a337c6710cde 0xe423246718856 0x2506310860e927f 0x250e196832f0e95))) (q (q (w 0x25163f682390f75 0x160a4a3c6210cd5 0x11e4417494983f2 0x25361f0845c9297) (w 0xd8a4a7c25f050d 0x15842e74951856e 0x1b7e38086de92a7 0x1c0436949558d7e)) (q (w 0xeec21186bf0da7 0x1edc14c872292af 0x256e136829b12b3 0x19b24acc70d12b1) (w 0xccc401495d8ba6 0x257e1f584668667 0x13b24b0c3850ea9 0xf2a4b1c0350072)))))) (q (q (q (q (q (w 0xfb427649658982 0x25a6156832292cf 0x1f5a4b5c1e106a9 0x12ec1e5496d8472) (w 0x196417a863692df 0x15843fe49718ca6 0x25d6212845e92e7 0x16ea4bbc5910cb1)) (q (w 0x25e63298657045a 0xc744bdc2270429 0x624bfc32312fb 0x1afa396c7390e5a) (w 0x1afe1dd80051266 0x24ce15782b51269 0x25c20edc1db0031 0x15924c0c6530af2))) (q (q (w 0x1141e545658ae6 0x101c1f9404583ca 0x15441e485529307 0x154e03284668aa3) (w 0x22ca4c2c2cd0645 0x19e40ec48b39102 0x261e08281988cf3 0x19224c4c2c50639)) (q (w 0x14ec293498b8c42 0x105c20e86be931b 0x263e1c683a0883b 0x18422f3c4470bcd) (w 0x17224c8c5cf06be 0x102c02449938ba6 0x169c2fe4995805a 0x26660b4852a932f)))) (q (q (q (w 0x266e243847f0d7d 0x14aa4cec33d122d 0x6624cfc41b02ba 0xfac27649a182b6) (w 0x269629d852a9347 0x67244dc0651135 0x20c23049a78116 0x26a623687b688c3)) (q (w 0x26ae10485ab0b15 0x26b6364846b0775 0x15724d7c1ad0e5d 0x14ec2ae49b18a92) (w 0x1b2636483ba9367 0x15f24dac11109b1 0x26e63db89b78b26 0x139a4ddc0a108c5))) (q (q (w 0x15724dec4e5006e 0xcc22e49bf8376 0xd3432b49c188c6 0x271627786589387) (w 0x271e4de83f509c9 0xfde22e89c107ed 0xc6c18e80350429 0x272e0b483669393)) (q (w 0xc724e6c1110331 0x89c32c49cf81be 0x162a4e8c5af0b16 0x27562d789d38412) (w 0xfca361c6c30775 0x275e2c4858b0072 0x163a4ecc3ef0b1d 0x194a449c5891126))))) (q (q (q (q (w 0x4644d749db8b4e 0x1dbe3d4876f0032 0x19aa4eec22b0b75 0x47c28f49df8c3e) (w 0xeea4f0c4e509da 0x8742d246c78d8e 0x1cba4f1c57d0b06 0x13bc28384e70232)) (q (w 0x25564aa83ba93cb 0xc2a4f3c5170cad 0x220c3db49e98222 0x26e64dc87b493d7) (w 0x19124f5c9eb0f69 0xfac27249ed8b22 0x27c62d385f493df 0x23224f9c08b0335))) (q (q (w 0x74c2b248c98452 0xb5e0e882d68acb 0x129a109c1cd0425 0x15e431b44a7876a) (w 0x159e0e985668c6f 0xb521f9c3b107e5 0xed425442d583a2 0x9260e782488953)) (q (w 0x92a126c1cf0499 0xed4252424b839e 0x12ae1da84aa894b 0x230210bc1cd042d) (w 0xec41fa48c18aea 0xb4e0e882d287eb 0x2312168c1d105a1 0x15e431c48c58af2)))) (q (q (q (w 0x93e0e7824e8c73 0x10b2217c3b3085d 0xecc218442d8766 0x16e62ba85b88863) (w 0x16fa2ddc5750b75 0x15dc2f145bf8aea 0x17962bb85e48bc7 0x260a2dec5750b79)) (q (w 0x15b42d049838762 0x108e1d584228b43 0x16922d1c56d0b45 0x15c431745a58ada) (w 0xb060e482c08c5f 0xaf215fc1c9057d 0xeb424842bd8392 0x12361d6848c8923))) (q (q (w 0x8fa247c3ad091d 0x714100423f838e 0x7fe0e281fe8403 0xf721efc3a907bd) (w 0x72c2b143dd8752 0x241608c89048ac7 0xd0245ec1c91179 0x4c47843418f3a)) (q (w 0x24de0e3893691e3 0x266a20ec3ab0839 0x19ec002499b875a 0x19f633e80048cf7) (w 0x12339c6730009 0x19dc00246758cea 0x19de34681d8800b 0x762346c68f03b1))))))) (q (q (q (q (q (q (w 0x1a4c0ec468f8d22 0x76634a81d88d23 0xeea349c6c10775 0x1c0437543bb8d8a) (w 0x1b0638086ca8d2b 0x1a62340c7010d01 0x1c0435046998e02 0x1b1638186d48d43)) (q (w 0x1a32339c7030ce5 0x1c0c349468d8e06 0x19d637f86748d27 0x1b0a347c6ff0d1d) (w 0x1bdc36e46c38dfe 0x1637b80048d97 0xeea348c6f70d21 0x1ba434443bb8dee))) (q (q (w 0x1b3e37486ce8d13 0x19ea36ac6e90dc5 0x1ba4363467b8dd2 0x1a2e35e868a8d8f) (w 0x1a9a34fc6bd0d3d 0x1af435a46a78d7a 0x19f635e867c8d6b 0x620e6c1cd0031)) (q (w 0x74c00c41df83be 0x70e0e1801883a7 0x620e7c1cf0031 0x77400c41d183a2) (w 0x1af63bf801883bb 0x6236ec7930031 0x1e5c00c46e38f36 0x1bae3a780188dd3)))) (q (q (q (w 0x6237bc79f0031 0x2c0f640198e16 0x4600881ec8017 0x7b200ac01503d9) (w 0xebc2b141ed8f02 0xedc2b245638ad6 0x159e2b985668acb 0x74a37fc22b1181)) (q (w 0x1df40e141d3876e 0xe9e1d386bc8387 0x1b720f6c81303d9 0x207c37146bd902e) (w 0x1b8e40d86e88dbb 0x1bda374c7590dd5 0x1c5400c46eb9046 0x1bde00388f08033))) (q (q (w 0x1c0627d84f30d8d 0x14b426d819708b1 0x7842de85fc8e07 0xe5c323470b925e) (w 0x8523a7c5f30cd2 0x2c0e8402b8056 0x106c29347598022 0x1e0622385fa8eff)) (q (w 0x22223c9c4011111 0xc8a3cbc5990b36 0x37c4bf479b92f6 0xd742e6479f8012) (w 0x205e33d86b29027 0x10ba460c42507ed 0x119422e88f180c2 0x27de4c987b693eb))))) (q (q (q (q (w 0x27e6087810b0cf9 0xe2c33f49fb833a 0x27fe20a846293fb 0x276a500c15f0a55) (w 0xf3c35f4a038c62 0x25743db4a0587ae 0x267e2a1899e940f 0x19fa504c0df094d)) (q (w 0x22443d54a0b8446 0x1b92506c4150836 0x8dc4444a0f8cfa 0x223e156888e9423) (w 0x108a509c65b0f5d 0x122c20e4a1580ae 0x28662e88666942f 0x199a50dc91f0cd9))) (q (q (w 0x17043334a1d8ba6 0x14a250fc5270c16 0x23b42324a2182be 0x289603080071447) (w 0x181c3354a27885e 0x28ae1c6866a9453 0x22ba516c0310399 0x1bc42d048af855a)) (q (w 0x18447d4a2f8d1a 0x28ce31088829463 0x176e2ee85db1111 0x6722eec2ad0c19) (w 0x1b441ef4a35820a 0x11f42734a378cfa 0xc9430f86569473 0x5742a185289477)))) (q (q (q (w 0x1e7e072879e947b 0x123a51fc03309d9 0x1144293495592aa 0x8942d04a4189aa) (w 0x1722521c6490c8a 0x106c4cc4a458ac2 0x29260dd83a0948f 0x13ac27280df0951)) (q (w 0x29360d987a49497 0x293e1f385a90b11 0x1164528c0970cf9 0x1e9c27283cd02ce) (w 0x11f420d852b0eda 0x11a4364877f0916 0x13bc488850309fe 0x294e3dd87a70f62))) (q (q (w 0x199c52ac5911241 0x1eec52986210c8a 0x84a529c46d0f6e 0x14ec5294a57823e) (w 0x29661f3858894a7 0xeec0b186e1091d 0x106c3bf84690a56 0x13dc27f87a70f62)) (q (w 0x296e3dd8a530a06 0x158c24786d50dd9 0x1744259866694bb 0x33c235846912aa) (w 0x1ec420d877f0a56 0x1edc2fd84cb0f4e 0x116252fca5308da 0x29861eb84d9003e)))))) (q (q (q (q (q (w 0x11642e783d50ac5 0x2984337804d00a6 0x11a436388e30dda 0x11fc20d852b08d6) (w 0x29063d68a41090e 0x1db43d387b114be 0x294e29d8a5b14a6 0x124252dc11f09d5)) (q (w 0x297e26a84d90196 0x290a530c4430859 0xaf2531c6930de2 0x3442464a658606) (w 0xe8a533c60d0c16 0x7641c5866904b6 0x1ec42ac87a5066e 0x166c2cc86c70eda))) (q (q (w 0x1ec44c586210c8a 0x29a62a285470f4e 0x298a535c4450171 0x1ec4235846d14d2) (w 0x18842a285470f4e 0x1ebc3dd865b0f72 0x4744d74a6994a6 0x127c47d476f8ede)) (q (w 0x29b607d8198935f 0x1722537c3cd09d5 0x29a2538c43f086e 0x19fc37a4a698aaa) (w 0x188448f866694e7 0x1ebc534865b0f72 0x283a529c7bb14a6 0x182c3068a6701a2)))) (q (q (q (w 0x160c025863d03fa 0xf3447d87a10afa 0x139c27289bd023e 0x13bc3b687a713ca) (w 0x141c39784ff09ee 0x2796025866e937b 0x26a2534c6211439 0x1041184a5394a6)) (q (w 0x163c204858a94eb 0x29e61f884ea94ef 0x29ee08e811911f5 0x136a53ec0e901cd) (w 0xdfc1d14a7f821e 0x204e409852a9503 0x1352541c10f0839 0x19043354a8587aa))) (q (q (w 0x2a2650c85f4950f 0x176c19d82a5073d 0x19b4335862d0c56 0xf141f38a4a873f) (w 0x2a362d485fc9517 0x183a547c0fb1471 0xf2a548c2ad08fa 0x183a549c54d0a96)) (q (w 0x198c2e44a958576 0x2a6626e8532952f 0x162c2c480390425 0xc8417482d69537) (w 0x265c3db4a9d8646 0x195a54fca5308da 0xe842ae832509de 0x2a8e19283a49543))))) (q (q (q (q (w 0x2a96244810b09b5 0xf2a553c5b10795 0x1622554c5110a1a 0x16b452c4aab8b5a) (w 0x2ab60918a7894b3 0x2abe2c4840713ad 0x145e28c85170795 0x25c2558c4ef0ab9)) (q (w 0x169c4ed8ab3898e 0xf142d88970956b 0x26be4d784e4956f 0xc8255cc37f0741) (w 0x19a255dc4eb0b0e 0x18342e885cb06b2 0x1ee4329861f0bea 0x66422b8990957b))) (q (q (w 0x238a4c8c561033a 0x10cc4c8876f13ca 0x18441e586270576 0x11f424980fb0c16) (w 0xf443d684e509d6 0x15f41e683d507b2 0x2adc3d18abd0b22 0x1ec43d987a90cbe)) (q (w 0x1584529876d0f4e 0x26463dc8a9f0f6a 0xf542288a9714cd 0x1bcc36f89e593c6) (w 0x11a42a286c711c6 0x29342b0855d08d6 0x26a42f4899109de 0x1e9c3d88a9f0f6a)))) (q (q (q (w 0x1ebc3dc8a530c76 0x24f6192893c9323 0x8fa54bc5ef0cd9 0x182a350c6770d42) (w 0xb2c1914abd8ac2 0x2b061a38656957f 0x662561c2f90c6d 0x1040a84ac582aa)) (q (w 0x16ec0f18636958f 0x2b2e20a852c9593 0xf4402985d70d7d 0x15f42e785c907b2) (w 0x26a42d387b50ac2 0x1dfc241848b134a 0x294c3b687a70f62 0x264429d841b0f72))) (q (q (w 0x169c4d44acd8b22 0x120c50b4acf94a6 0x2b462428a84942f 0x2b344d4c5ff1351) (w 0x1ee42b085c90ba2 0x264420d8a9f0f6a 0x2a7e3198ac09323 0x26ca4e8c9d11535)) (q (w 0x294c28a872f035a 0x1ec429d8a4109de 0x2644300876d0f4e 0x29064c88a1309de) (w 0x187c544c53b1511 0x11b43db85a713b6 0x271a560ca4114a6 0x113c3d4877f08fa)))))))) (q (q (q (q (q (q (q (w 0x14ec56087ad1482 0x294c23687b70b62 0x199c2e889a89583 0x294c56086530c3e) (w 0x1afa4d4c53b1482 0x11ac234804d0042 0x269422c847f090e 0xf5429d841b0efe)) (q (w 0x2b3c3da83d50b02 0x1db43d387b10b22 0x29043298a5288ff 0x174c54487b69483) (w 0x14ec520861f0cce 0x264450989a908fe 0x264603b80b688ff 0x1172446c4151119))) (q (q (w 0x64429449a9882a 0x12144d984d71427 0x294e526855c9483 0xfac2c44a8989de) (w 0x15e02b89569583 0x255e22e840707ed 0x15f2566c4251121 0xf343da8acf8ac2)) (q (w 0x2b5622e889115a7 0x11f44f78ad309c9 0x2b5420a898d15a7 0x2b6604188b495af) (w 0x2b6e23f87ab08c6 0x164423f8ad70f55 0x18d432b4ad78f72 0xaa434686aa95bb)))) (q (q (q (w 0xfb443f84ea8d57 0x17d42e987b690ff 0x194c30f86670ba2 0x149a56bcad715bf) (w 0x2b4e56a841515a6 0x136a56bca8915ad 0x2b8622e83cd0322 0x2b8e2d985a70429)) (q (w 0x118c570808313f5 0x11fc3d5876d0f4e 0x1e9c3d884190d92 0x105452084f109ea) (w 0x1214293852900aa 0x1dc0c24a418f72 0x2b5c52087ac95c3 0x2b5e215845c9483))) (q (q (w 0xf2c2c8842515a9 0x124c2b38a591582 0x1ecc3d487ad13de 0x296623f87ab0f72) (w 0x274632c834d13a1 0x18a433f82a50f49 0x17cc33386c904b2 0x1edc50385d308e2)) (q (w 0x1cbc4e885910b4e 0x1ec427a84f109f2 0x1e92572c76d0f4e 0x281c2e985f30736) (w 0x27442c885a70f6e 0x2b942ae81ad0e5e 0x1ee43d48a590ace 0x274652087af1512))))) (q (q (q (q (w 0x15f421583cd135d 0x26be43f856115aa 0x10544fb891f0b91 0x16442be83cd08ba) (w 0x158423f87ab15be 0x2a244e887b50f72 0x21fc518846493a3 0xf7a518c3eb1122)) (q (w 0x290626b84d5004e 0xfac51880df09d5 0x1dbc2754a3193de 0xf141f08a4a94b3) (w 0x2b7e1f1845c9513 0x141c2758a7b0e5d 0x11f42934a7b89de 0x84c1e489e115cb))) (q (q (w 0x10340308031085e 0x28c44488465141a 0xfac2c7822b13a2 0x1eac3d485671582) (w 0x295a506c7af08fe 0x29ec275872f000e 0x268a52bc4ef0a0e 0x23ec10984930242)) (q (w 0x109421580310796 0x28c44488465081a 0x8ac1f587b30f52 0x2b042c78a0d1463) (w 0x1eac3d4856707d6 0x18844f64a0d88fe 0x3b40734a7b8bfa 0x28344888a5295cf)))) (q (q (q (w 0x1b341ee4a0d93a2 0x188c2bf86930052 0x27ac2c9847508e2 0x1e9c3d887b71372) (w 0x13b24dcc7b508fe 0x149c3b78a5388fa 0x1174232841500c2 0xf3448a857c8edf)) (q (w 0x1dbe3da876f15d3 0x11fc3d5855d1372 0x132c3dd87b50ac2 0x1edc2c98ad295d7) (w 0x1ee43da847f0f56 0x139a576c4ef0f5e 0x11f42928aef94da 0x18f42e8860b0b92))) (q (q (w 0x2bb43b78ad30bf6 0x1eac3d78aeb09de 0x1eec3da856108fe 0x220452c476f8f72) (w 0x1ea422e84250856 0x2ba40d6872f0f66 0x11fc3d5855d1372 0x132c3dd87b50ac2)) (q (w 0x182c31e89ae8e5f 0x1cbc27789bd08fa 0x11fc3d5876f0a42 0x1ee43dd87b50ac2) (w 0x17cc12985ca8e5f 0x1b1c10d81d90baa 0x188c312864b0afe 0x27ac2c9847508e2)))))) (q (q (q (q (q (w 0x1db43d387b10f6e 0x244453d87b50ac2 0x1cbe3dc87bb0e5e 0x1cba3b7c6930d99) (w 0x19fa397c9d1141a 0x15fa488c2a1054a 0x6722cdc59b03ea 0xb6c45e49af8222)) (q (w 0x26f601882129373 0x1bee36386fb0c5d 0xf7a4e8c08308c9 0x11044b249eb8046) (w 0x281c1bf87a4941b 0x281e397865d0f46 0x296617384b50df5 0x139a569c40908b9))) (q (q (w 0x199a575c4a10242 0x17f252cc66d14b2 0x1192576c3cb0b62 0x23c61f5889111e2) (w 0x2bc61e183c90a35 0x146a579c11110f1 0x105456d4af5881a 0x17ec2e8866d1026)) (q (w 0x196c3d187af149a 0x110c38548138cba 0x1054233470b8bf6 0x281c409872e949b) (w 0x204e220896e8e5f 0x163a4b7c6b10579 0x281e1f58ac11462 0x27dc2e5847500ad)))) (q (q (q (w 0x11fc3d387b10ac2 0x1eaa02bc7b70ba6 0x6724fbc47f140e 0x66a4f5c4d913d6) (w 0x8f40b285cd00a2 0x1b044fc89ea940f 0x155423a86c911c6 0x1eb450385470a8a)) (q (w 0x174c02b87b513ee 0x1db43d387b10f6e 0x1e8c2a3854508fe 0x1cbc29d87af0cbe) (w 0x27ae2d38ac080af 0x14ca4fbcae908c9 0x28c627689f988b6 0x1844331835f0b95))) (q (q (w 0x554518847d0c16 0x20c0ce819b01f6 0x27ac3da856113ee 0x15c32f87a30a6a) (w 0x1cbc29d87af0ace 0x11fc3d587b90f52 0x281c21185c895b7 0x298c2e886d30ac2)) (q (w 0x164420185f511c6 0x1eec31085e90c8a 0x1e9c3d88adb140f 0x197c3d185470a8a) (w 0x14ec3d7856700ae 0x11fc3dc87a90e5e 0x67404189f695b7 0x25c42c88ad495d3))))) (q (q (q (q (w 0x3ec27384930a62 0x27ac3da856115d2 0x1ee43d485670f66 0x295a3d9c47f0f56) (w 0xfac560858f0b56 0x1ed42b08a6693d7 0x140c47186df13d6 0x13bc3d987bb0c42)) (q (w 0x1e9c3d887ad15b6 0x11fc3d585470a8a 0x14ec3d7856700ae 0x1ece3dc87a90e5e) (w 0xfec4f5c4030af9 0x42c0b2867d0d92 0x20c0ce819b021e 0x265c3da856113ee))) (q (q (w 0x1eac3b687a70f62 0x1ec450387b908fe 0x11fc2a385450f4e 0x159c02b865f0f46) (w 0x1ea4397853b0f5e 0x1cbc2aa87b90f66 0x11fe11e85ce80af 0x14ec3d7865b00ad)) (q (w 0x8444ec40578e5e 0x8441f7858c8edb 0x1e9e25c84a88f47 0xfac27580df13dd) (w 0x38c06d89a28f53 0x162420688928f57 0x1ece1f18aaa8f63 0x1ed632585f10749)))) (q (q (q (w 0x15e397855900ad 0x1352397c48509ad 0x3ec0ce4a07890a 0xaf435a86c894af) (w 0xf2c22385f49557 0x2b6e2d3858895ab 0x1952574c4c30c6d 0x18ac2ed4af785f2)) (q (w 0x11c43644af98c5a 0x2bf61b4831a95f7 0x2bfe01a80df0399 0x13aa580c46f0f89) (w 0x11e43874b0387da 0x2c1e23687c4960b 0x762584c33d0fa9 0x2c2e12e833b05c2))) (q (q (w 0x19b2580cb010e1d 0x8cc1434b0d870a 0x2c1e58387d0961f 0x118a582cb050fa1) (w 0xcf41d04b118152 0x5840b2867c9627 0xcdc1c383a0962b 0x2c66171866a962f)) (q (w 0x19da58dc3870742 0x19ea58ec28d0526 0xe8258fc16302ce 0x762590c379066a) (w 0x1dca591c28d0526 0x2c963e680150022 0x1182593c6210c15 0x2c5924b29882a))))))) (q (q (q (q (q (q (w 0x2cae0518288964b 0x2822596c0a908cd 0x1f345924a098972 0x3bc0b78188964b) (w 0x2cc61158216965f 0x1fa599c2050505 0x2cd60c3818904ca 0xf2a59bc15d0335)) (q (w 0x29422f4b3987c6 0xfb444e4b3b87da 0x2cfe0f7827a967b 0x25e2559cab30ca5) (w 0x1b5a4b8c9711592 0x2bfc27546d78d1e 0xbc0e84ac989ca 0x1e9c2754b4181ba))) (q (q (w 0x2d1606e81d09687 0xfd25a3c5d90cd1 0x2d2627684e7080e 0x95449a4b4b893e) (w 0x2d3e1068320969b 0x2d460e781cd0515 0x84a5a9c32d0749 0x2d562c4858f0456)) (q (w 0x6de1be81b70745 0xfb44b384b909d5 0x2d661f5858e96af 0xc725adc3eb16a9) (w 0x8540f1822705ae 0x2d0c2764b5d953a 0x7ec0f9893496bf 0x2d8e14e871096c3)))) (q (q (q (w 0x1dbe1d4876f07b9 0x21425b2c2b70611 0x2d9e2b985751582 0x24d25b4c4dd08c9) (w 0x173a5b5c3af0ad6 0x10242754b6d882a 0x28ec3354b6f881a 0x2dc61fd85809477)) (q (w 0x2dce5ae80311539 0x163a5bac4ef14dd 0x191a5bbc0310066 0xa645404b798c42) (w 0x2df6119806896f7 0x2dfe2fe840908c9 0x9da5c0c5a70b15 0x24543224b8383de))) (q (q (w 0xabc1c08360970b 0x2e262b085ca970f 0x23b24b4c1ef12d1 0x174c3344b8b8812) (w 0x2e3e2b0860c971b 0x1fca5c8c5b10be9 0x11bc3914b9388da 0x26c0448716972b)) (q (w 0x2e6604d819c972f 0x1ffa5cdc1f904f5 0x26cc3fb4b9d88da 0x2e8608884d6973f) (w 0x1ffa5d1c0790181 0x6c43894ba59726 0x2ea6236885e974f 0x2eae3ee815b0eb5))))) (q (q (q (q (w 0x2eb63f4815b0ecd 0x1fca5d3c1b3174d 0xdfc1b04baf8536 0x2ece04d87f29763) (w 0x1a9611f867b0d49 0x2164008800b0db9 0x440058776976b 0x7341414bb78fca)) (q (w 0x7b4008800b039e 0xa0c02e8a2c9773 0x545db4a2d850e 0xdd432e82d4976f) (w 0x2ee600a8bb89777 0x2c5dec0150ef5 0x2efe3fd8241048e 0x1fec00580111779))) (q (q (w 0x2f0620d87f6977b 0x2f0e389846f0fe5 0x1fd25e2ca7707e5 0xa0a5e3c7fd07aa) (w 0xf342c74bc9844e 0x2f3625d84a69797 0x252a5e7c4eb094d 0x11b4424494b88de)) (q (w 0x1cfa5e9c82717a3 0x16f25eac84d0a0e 0x12845a44b6f96de 0x2f66236872297af) (w 0x1c6a5edc20b0645 0x2f7e4138bdd88de 0x2f86419846f0e4d 0x2f8e29d85490ebd)))) (q (q (q (w 0x20c25f2c46f104d 0x18843924be78c42 0x2d7e32e8b5e97d3 0x2fae1ba80dd1775) (w 0x1c125f6c5610f9d 0x112403f4bef88f2 0x252c5ec871680ff 0x2ddc10782888e2f)) (q (w 0x19742b3858a97b3 0xbc01a828897e3 0x195c20689dc97e7 0x277432c4bf58caa) (w 0x2fd431b84c3078a 0xb8421d879297ef 0x19a43338259043e 0x17c12647938be6))) (q (q (w 0x89c0f08bc90512 0x89e2c985f283c3 0x10c0a54bc98536 0xb6c0648a6497f3) (w 0x2fee2d985fc94cb 0x2d125fec41b0a55 0xc6c19080a90156 0x241fa4bff8512)) (q (w 0x16fa600c4a91496 0x300e328822d081a 0x162a602c2390b95 0x242534c078b5e) (w 0x6ec5a94c0987e6 0x302e2b0858296a7 0x1d2a606c0391591 0x1cf2607c4f709f2)))))) (q (q (q (q (q (w 0x39416b4c118a0e 0x210230ac2ef0c2a 0xc6a607cc0f1822 0x23944694c1185de) (w 0x139420489c69827 0x305e27c8748982b 0xb5a60cc05f0505 0x306e190831b01ba)) (q (w 0x306a60ccc190511 0x8ac1444afd95fa 0x307e5c58464983b 0x30861e1842f08c5) (w 0x1f12040c05b0101 0x23c33e4c238136 0xf2428e4c258d92 0xedc2b34c278786))) (q (q (w 0x2bfe1da8afe8acf 0x179a504c4df1411 0x15d44ee45e78aee 0x28361d98a0c93bb) (w 0x2cba409c3b51025 0x543ac4b2f871e 0x2f6e0918bda8eb3 0x2ada614c5111515)) (q (w 0x72c5b543c7878e 0x22ce00688b2956f 0x1bea4aac3ad12a9 0x71c35246fb8ae2) (w 0x2dae4858bf48d4b 0x176a460c3c31181 0x15bc57c45db8ade 0x2d860e28b6095f3)))) (q (q (q (w 0x4aa3cbc56d0f2d 0x1d62094c1290012 0x1444544412b83da 0x2a2632f8b5e8eb3) (w 0xe8a589c1bb1625 0x1a0c04e4b5f86fa 0x1f945db4bf58cea 0x28fe0178a3e976f)) (q (w 0x15fa615c20b1539 0x161c5984c2d8ac2 0x11bc3ad4b318072 0x98c1264c2f8e0e) (w 0x30c2619c0671863 0x24ba618c2831832 0x5c3bd4c358786 0x7bc1444c378026))) (q (q (w 0x15d42bb85f69873 0x30ee1fa84ea8bef 0xc8261ecc310bf5 0x30d42de4c3f805e) (w 0x31061068b6a986b 0xb3c5de824303b9 0x23b261bcc37058e 0x19c2314c439842)) (q (w 0x311e6208320988b 0x16fa624c0631459 0xc6a2dfc58b14ee 0x11bc4194b419682) (w 0x31364d4852c9897 0x313e34686b7067d 0x168a628c0a708c9 0xf4c4cd4a7394e6))))) (q (q (q (q (w 0xc7262ac3db18a7 0x21a262bc65505de 0x2d4262cc8610b26 0x543754c5b802a) (w 0x317642e800b0022 0x14b25e2cbc50b1d 0x188441f4c5f8836 0x318e20d85ce98c3)) (q (w 0x122632c9210b95 0x92c1ba4c678822 0xc72634c00f01b6 0x12143054c6b823e) (w 0x2174310885898db 0x1bac3108bb498df 0x31bc0058011002a 0x4400a81d298df))) (q (q (w 0x16fa2b9c5730016 0xb0c0954c71841a 0x31d600a81cc98e7 0x219263bc4bd0c6d) (w 0x9543504c798c42 0x31f631087d498f7 0x25c263fc1050e5d 0x2b4c2dd4c81898e)) (q (w 0x255c1d8845c95a7 0x5640ab867c92af 0x320e080867c82af 0x32161c782c306e9) (w 0x1b22643c0370641 0xc461f4c899222 0xb341618636987f 0x3236105828a9917)))) (q (q (q (w 0xc72642c1731909 0x323e165837501b6 0xc7261acc350bf9 0x83418d4c918242) (w 0x311602f8c449927 0xc74190820918e5 0x325e2d585fc992b 0x326632a8ae90cb1)) (q (w 0x73a64dc2b70615 0x1e1264ec0150016 0x20ac00a80110016 0x20b40fc87c49057) (w 0x3286162831a993f 0x22d4651c15b0ebd 0x169c54d4ca58336 0x32a62b08846994f))) (q (q (w 0x1cf2651c1691945 0x1ef2655c1110206 0x3ec2734cad8472 0x32c6283855c995f) (w 0x32c43a44cb38e66 0x1c0068c0c9963 0x32d60ae8752981b 0x32de39981050fbd)) (q (w 0x32ac39881050f8d 0x5400586bc9957 0x2ed265cc8510022 0x10542e64bb5802a) (w 0x32f615689c89977 0x32fe3ea81f910c5 0x3306009801702f9 0xf54661c09b08b1))))))))) (q (q (q (q (q (q (q (q (w 0x331e088830c998b 0x9ec13b804f1699 0x130e26188c49993 0x762462c29b0745) (w 0x332e2b8821b05c6 0x333608c811d039d 0x6240c280790a9d 0x15e42ba8652999f)) (q (w 0x256c38687fe8af3 0x33462e98c048e1b 0x25aa669c32f0749 0x9a405e496b83ce) (w 0x335e29a818a99ab 0x1b1a66cc0890335 0x155c3354cdb8a8a 0x27f61c389fc99bb))) (q (q (w 0x1bf266fcc3f11a5 0x17bc3344ce19222 0x33962ac895c99c7 0x1b22673c37f1502) (w 0x18ba674c5470a8a 0x19a2670c2e319c2 0x151c66d4ceb93fa 0x33b608d832099b7)) (q (w 0x158a677c6011835 0x83c4ec4cf18dda 0x33ce23a8ce893b3 0x140c67ac4030c89) (w 0x9e4010820099ef 0x940ff4cf984ee 0x162c60e85be99f7 0xcc4194867e99fb)))) (q (q (q (w 0x34060b788d299ff 0x33e2681c06b0309 0x26ea67cc6770d32 0x2944894d058856) (w 0x342604189fe9a0f 0x2bea685c23316d9 0x27c47f4afb9222 0x343e05482869a1b)) (q (w 0xa22688cb771789 0x34560558d138416 0x33a4543ca870ab9 0x2c5c1d0846b0cfe) (w 0x2a1e54383a09a2f 0x2fa57fc42b15fd 0x12bc2474d19837a 0x34760b2866e9a37))) (q (q (w 0x2ae268fc5a70ca9 0x8146034d218366 0x348e2e985ca980f 0xe82692c91f0b95) (w 0x29543344d278366 0x34ae37e862e9a53 0x1a4431386e10919 0x5840b4860d0c22)) (q (w 0xdfc5d88363046e 0x34be69087f49a5b 0x43418780210339 0x8f411b8161156e) (w 0x2ec41b18d2d0366 0xadc1bf8787106e 0xd8c18181989a63 0x5a469081b31a67))))) (q (q (q (q (w 0xdfc3e3865b106a 0xc9c6984d358fea 0x34d441f8d2f0656 0x34be3ef87f50f8e) (w 0x66c1b28083161d 0x34d604182889a63 0x196c41a81691a61 0x34e60f782809a6f)) (q (w 0x4343374d3b8106 0x34fe11982849a7b 0x5840b280970cdd 0x350e0ad83629a83) (w 0x19da510c53d1441 0x20c1434d458d32 0x3526262818e9a8f 0x23ae41e88eb0bf9))) (q (q (w 0x16926a5c29b1501 0x35362bf858307fe 0x17ec48784470795 0x353e32d8834921f) (w 0x354613e8197061d 0x17ca68ec1611a39 0x347433b4d538ba6 0xe0c0fb81f11aab)) (q (w 0xd9c1b08b871aa2 0x42469e41f78472 0x354629d866a9a7b 0x19ea6abc23906c1) (w 0x168a6acc095011e 0x96412e85f30806 0x168e260890e84bb 0x251a487cd210fbd)))) (q (q (q (w 0x14ec6a74d5b8a76 0xdfc42081b3150e 0x336c5914d5d8fbe 0x19fc67b8ce89abf) (w 0x251c540866904b6 0x20dc40381b306fe 0x20fc42087df0f0e 0xcec19b8d5d18c2)) (q (w 0x34da487c841121e 0x33de0d987df06fe 0x142e34986e70a15 0x353c1bf853b1435) (w 0x352c41e46e78fbe 0x1eb40d987df0dce 0x178455346e799ee 0x26e250dc5fb0bfa))) (q (q (w 0x26e61b28361019a 0x1bca550c9df1541 0x15fc6a683ff19b6 0x337a553c5611816) (w 0xa2460d8c191942 0x23ac5508aa703de 0xe845408325043e 0x1f7c1bf8837100e)) (q (w 0x1b9c41f890f0c76 0x2a862f48d2f0f5a 0xdfc553c3250741 0x2f267bc7df19bf) (w 0xc946934d3780ee 0x35763ef8d4f86fe 0x2a8441e8ce70fbd 0x30645f98b4499cf)))))) (q (q (q (q (q (w 0x35861068b4f0636 0xd7c33486291a59 0x20ec2b08d231a62 0x1e1c41b8d5d1ac2) (w 0x20fc3ef837f1012 0x174c3738d2f0f5a 0x2a8441e8ce7054a 0x2a862b08d228dcf)) (q (w 0x355a673c0890e31 0x2fec475857b197a 0x243c1bf883d19ee 0x1b9c3ef826d1a5e) (w 0x1fd437387df1a96 0x2dac1778bf68dcf 0x1fd40d986e691d7 0x22be45783628dcf))) (q (q (w 0xa0a487c5610c21 0x234a5b5cc19049a 0x8b44e94cbd822e 0x33de4dc83a093a7) (w 0x1962696c1bd0315 0x14661a685ad0a32 0x66c0ce80251a39 0x3532698c09b04fa)) (q (w 0x358e33f8d5d8dea 0x306a6b2cd591645 0x34242e64d678406 0x35a60d987f49a13) (w 0x1d426b5c6210ed1 0x205c1604d6d865e 0x35c629d884c9adf 0x2c926b9c9b31099)))) (q (q (q (w 0x5b26bac38f0722 0xa22343c6750d0e 0x16cc3e84d778156 0xeb426d4d79964a) (w 0xa2402b4d7b8752 0x20c0f782731afb 0x7240668d6e9aff 0x360615183a49adf)) (q (w 0x1640c64d838656 0x361e23688649b0b 0x27c26c4c3270ced 0x2ecc0ce4d8b84ce) (w 0x1afa6c7c0571b1b 0x3646235846909e2 0x1f426c9c0ab0515 0x11a6cac7cf0b4e))) (q (q (w 0x11bc39240478822 0x16bc2c644119062 0x36662638c8a9b2f 0x2f926cdc4f90e69) (w 0xa1a5f2c55d0a76 0x1e41e54d9d8482 0x250c58487309b3f 0x250c19987349613)) (q (w 0x250e0828b988667 0x32760f680111939 0x3092267c4cf0a51 0x122c2578435012a) (w 0x1004294852b166e 0x30960ae853d0aba 0x216c3ce876b10d2 0xf345034da19042))))) (q (q (q (q (w 0x157426781989b47 0x66429184d6899f 0x21645da4da58aba 0x29860338a60976b) (w 0x21226d3c1cd0635 0x14ec38d4da98a76 0x36b622989a49b57 0x21226d7c38d0ecd)) (q (w 0xc826d8c76702ba 0xe344a34b3f967e 0x36d60b484ce9b67 0x2eae5cc8bab0331) (w 0x2cfe0ce80fb167d 0x297a6dbc2091835 0x9c445a4db987f6 0x5a41bf8a8106ca))) (q (q (w 0x36f61ae82789b77 0x15b43224dbf8336 0xc941904dc18ae2 0x370e13d83a503de) (w 0x1f226e2c5a70cb1 0x1afa6e3c8350222 0xec42c44dc982c6 0xff41ef43b7876e)) (q (w 0x373621a852a9b97 0x30943ae4dcf8a72 0x201c41b8787106a 0x5cc6804dd1907e) (w 0x1ac05080b89a03 0x37564fe8ce89ba7 0x5f20a0c1410181 0x1ef26ebc0070012)))) (q (q (q (w 0x1e40c34dd982d2 0x152c07b81869bb7 0x377607a81488a97 0x36d26d3c1d11b4d) (w 0x37864268ddf8a76 0x2b1a6dfc1b31b7d 0x1a1408a4ac78692 0x1a1607a814c822b)) (q (w 0x2c740cd835d1a61 0xde404d81b31b7e 0x36fe2358ce89a63 0x334a6f1c4030df5) (w 0x1a641004de58536 0xb8c3344de7963a 0x37ae64586569bd3 0x1fa26f6c1b911e5))) (q (q (w 0x285c2944def88da 0x24542c04a178a56 0xd3c31986569be3 0x37d61ea85829be7) (w 0x20ba6fbc04f0cf5 0xe3c3c44df98ba6 0x35b66b6876a9bf7 0x37f63e2832f1065)) (q (w 0x4400580150dd1 0x38066f787dc9bff 0x1b8a0dcc1b916bd 0x2d7e008800b002a) (w 0x210c3c5880b1111 0x214c40c88889c07 0x20c05e48898f2a 0x14e429b86c89c0b))))))) (q (q (q (q (q (q (w 0xae114802a9c0f 0x9961c98265030d 0x4f428b806f016d 0x382e3198d1e9c13) (w 0x1afa470c8e10685 0x8e44e54e0d8902 0xab416687d71397 0x135c62984d89c1f)) (q (w 0x314c0ca89b298a7 0x314e27b8095011e 0x14e42ae81931b99 0x1d52629c4f718a6) (w 0x284c3974dcd834e 0x10842964a13890a 0x5cc3bd4e1182ce 0x38560fc8c2c9c27))) (q (q (w 0x66a292c5250c21 0x6c43834e1782b6 0x56c48d4e19834e 0x30ba70dc7ed0ed6) (w 0x8e43f44e1d9362 0x388604d87dc9c3f 0x2cda5b1cb630fd1 0x6b439a41a38346)) (q (w 0x4146d24e238366 0x2c3c64da589f2 0x2d7a712c0150022 0x141c4194b5f90aa) (w 0x21dc2368e278e76 0x38964228e249c53 0x1c12715c5070fd9 0x389c23787270a0e)))) (q (q (q (w 0x2f8c2ae4e2d8aba 0x38ae71587329c5f 0x1d6a718cb970339 0x11e46d44e338a92) (w 0x14ec7164da99b56 0x38a6714855c9c6b 0x38de0d881ad0e09 0x38e639d81b50eb5)) (q (w 0x11b43a381b50ecd 0x37e433641b59c72 0x2104630866a9c73 0x1f7443c88269c77) (w 0x2ea65d4882c9c7b 0x2f9271ecb991c79 0x38b471a8dab17aa 0x38b6220806897cb))) (q (q (w 0x17ea6d4cda90ab9 0x23c44488e358886 0x38fe4e8819c91e3 0x1192720c0891b55) (w 0x1ec42754e438142 0x391e5b785fc9c8b 0x1c42724c0830339 0x664044871b02d2)) (q (w 0x1ac05e4e4b833a 0x48409181d29c9b 0x39465cc87849c9f 0x394e715887917a9) (w 0x9da72ac1750a65 0x262c4324e578472 0xfac5b38e449cb3 0x35ac44187649c8b))))) (q (q (q (q (w 0x2a2c57f88909ad7 0x2d9c3d8889313de 0x1ec62df857b07d6 0x11c423a85010d91) (w 0x2d9e2bd8e4495ff 0x1e7c54e803916b9 0x36de0f18db69c8b 0x396e5cc8be70c91)) (q (w 0x220a72cce5910cd 0x1c9c443872317d2 0x2fa62b38b58910f 0x302a72ec3eb09d5) (w 0x31d272fc3cd03de 0x31d600881ed0016 0x139c27684070a3d 0xdc2708982880f))) (q (q (w 0x147e23c871e89c3 0x262238fcb830635 0x18642734983822e 0x306a4c4c11f18d6) (w 0x8525c1c90b17ee 0x11d41dd4c1b8072 0x18ac316833f0d72 0x164c23888830c96)) (q (w 0x219463c8b8e9cc3 0x39963108b8c9cc7 0x399e4d088790ebd 0x2cfa734c65f1099) (w 0x1d8c6ff4b3f8112 0x1d1c27c883c8ec7 0x1ccc27c87de9bff 0x6d60da855c9cd7)))) (q (q (q (w 0x1c32633c22f18cd 0x714665470d84da 0x23061df88c09997 0x31a262bc34718ad) (w 0x15b45394c6981ba 0x1a860e386a094e7 0x97263dc1c718f5 0x72449941d583aa)) (q (w 0x24ce0f48a1a84bb 0x23aa50dc90b17ed 0x4c70448eb9216 0x168e2fb85a297ef) (w 0x309209cc13917ed 0x11e400c4bf7834e 0x20b45f38882984b 0x398c42f4e09905e))) (q (q (w 0x221a736c8671cc7 0x281c403488788f2 0x2d0a737c3a9103a 0x327251fca3f0066) (w 0x197c41a4b4384c6 0x39ce6bd88069ce3 0x39d64208de10fd9 0x1f7a73bc2cb03a1)) (q (w 0x144b747df89ee 0x192c4c58c5892df 0x39ee3c986469cf3 0x39f610688f71ac1) (w 0x2daa61acc350bf5 0x17f273fcbb90406 0x220a740c45d1716 0x39e472c4e8389ee)))))) (q (q (q (q (q (w 0x3a164d887529cf3 0x3a1e4d9865b1091 0x17f461a822b16d5 0x3a2673e805696d7) (w 0x3a2e2bf80290edd 0x27861d883c113c1 0x359a746c5931859 0x176c3c94d6783c6)) (q (w 0x2d9c11587b09d1f 0x28e23d8cac116b2 0x30341914a3989de 0x1c440448b36981b) (w 0x802748c7e10ea6 0x1a3445e869b0006 0x15bc60240038392 0xb7410c80030ad6))) (q (q (w 0x272c1b2827d04b2 0x1132001c2391172 0x13dc62e407580ea 0x13dc41e4e938f12) (w 0x1f7c3f64e9590ce 0x3a5e31287968fbf 0xf3430889690b05 0x25a627384eb08fa)) (q (w 0x278274cc2cb1921 0x25a21dec3bd076a 0x19c14349e18ac2 0x28cc3f54e9b88c6) (w 0x306274ec7e90fce 0xb3c6484e9f8406 0x1d242c98b789d43 0x39e4283887510ee)))) (q (q (q (w 0x3a9603b80c09d47 0x2292753c1210d2d 0x1ac0df4ea9867a 0x8520dfc0bf0176) (w 0x28cc40042298452 0x1d22755c7fd0ffe 0xcf43a387451466 0x196c3f04ead9d56)) (q (w 0x3ac61bf8b129d5f 0x1d1a621cc4308c9 0x3ace3ff87e91d62 0x25fa756cead1d45) (w 0x3ade1658eb58242 0x21c43a085d30f25 0x13fc43a887710de 0x3ab432186410a0e))) (q (q (w 0x3a8e32e87939d46 0x1fdc39f833d1195 0x3acc32d853b108e 0x3a8c3c98e230aba) (w 0x2a0458b89108f27 0x11c41cf86c90aae 0x1cac39b873506fe 0x140c71588770e82)) (q (w 0x3a8c3c9850709fe 0x1b7451986bc873f 0x24344bd8abe8f27 0x25ee0358d2c90ef) (w 0x26c44d98d6b11ae 0x221c1bb855d0a6a 0x221e02b8357118a 0x221a43bc11710ed))))) (q (q (q (q (w 0x21dc75587930366 0x197c4244887873e 0x34b60d989b31467 0xe8a443ceab110e) (w 0x336c4fe8d6b9646 0x3822751c55d19d2 0x39e2704c46d1202 0x38243c9890d064a)) (q (w 0x3aac696839f110e 0x139c548897e8f27 0x20043fa8621023e 0x2a4608f8c12910f) (w 0x221e27b84ef110d 0x164c31085d31cf5 0x1fe43bc87fd1002 0x32241134d2d8fde))) (q (q (w 0x11c43cc881d10c2 0x13fc2b886210ba6 0x174c3a74e098a06 0x39ee41d85930e9f) (w 0x29a23a7cc590e9d 0xc941d2891119d2 0xebc2b582ad18d6 0x1d3c305860f0396)) (q (w 0x39ec08f84e708fa 0x13dc2778b171c12 0x47c4f0474f8a06 0x13fc3a78d2c93c3) (w 0x11f455e4c598ab6 0x219474a811f09ce 0x13bc62c885f18f2 0x1e4e32e839f0f26)))) (q (q (q (w 0x183c32381ef1279 0x20042c988f90c42 0x1dd42ed493d8ffa 0xcdc2f9837f0fb2) (w 0x229446286430676 0x316614d850309fe 0xdfc540862119c5 0xdec1d14ce390c2)) (q (w 0x1b1c36481d91222 0x21bc4388883096e 0x11d46e08ce30b26 0x157419d833708e2) (w 0x3aac74e81b31cf2 0x6cc1d14ce38f26 0x1914334879704b6 0x251c19b85470a8a))) (q (q (w 0x217c40c87951cf2 0x3aac1bf886518f2 0x338e3c98e9d19c6 0x18841d0837f0fd5) (w 0x39454e4d2d8c82 0x188466e4e098646 0x1f9c430874f06fe 0xf3423e893d11f2)) (q (w 0x139c70481ef09d6 0x13dc373811f09de 0x1d3e3c98ce3073e 0x1d3c42f8c0b10c9) (w 0x13ac1e68e0903de 0x13dc373811f09ce 0x1e4c1cf8ce309de 0x174c10f82268e9f)))))))) (q (q (q (q (q (q (q (w 0x1fe43fe8e611196 0x26cc75742278fde 0x2c5c32d8e02927b 0x151423a82a50542) (w 0x15744d98a810a8e 0xbfc11381b3127a 0xe7c3c9874f025e 0x24f60d98e86844f)) (q (w 0x6f466ec09f1c99 0x89c49e87fe99c7 0x5ac33742278e9e 0x23e429488e303f6) (w 0x1fdc025853b08e2 0x1de43fe87d70ef6 0x31620b5c7ef0ff2 0x13fc02b816b0ab6))) (q (q (w 0xf3423e8aeb0a06 0x47c273849d09d6 0x89c27784f70dce 0x5ae1cf87930e9e) (w 0x1dfc20a8b110fe5 0x24f63fb853b131a 0x1b2419089111545 0x23e4238856b03de)) (q (w 0x164c43788710afa 0x14ec4ae486f962e 0x21c63f3884706fe 0x13fc438855b10dd) (w 0x13bc27583cd0a06 0x24f427b86e7023e 0x11f4575816b11ca 0x1b9c08f84e7093a)))) (q (q (q (w 0x1d3c11384ef09ee 0x15f20b5c39f0f26 0x354431e866d0b82 0x21241bf853b131a) (w 0x5ac3ff885f0fd2 0x13ac23e849d079a 0x13dc373811f09ce 0x1e4c3a7822709de)) (q (w 0x25f455f416b873e 0x5bc70942278596 0x1d221cfc1a70eaa 0x1cdc394873f17ee) (w 0x21822e0c7410e56 0x213c3b2884717ee 0x32f231ec791102a 0x47c34b474f823e))) (q (q (w 0x13dc28386e70e6a 0x6f40a4469789de 0x139c373479381d2 0x2ea437c4ef09ee) (w 0x1d3c39648718452 0x1a04471493d81b6 0x3ec08f8e528d03 0x11d4340809c92fb)) (q (w 0x2a8e0908abe8d03 0x612548ca910e59 0x2b2c2314bf7837a 0x77c097835498b3) (w 0xef45488da703b6 0x6cc6e64cbd8996 0xbb40d08d031b9b 0x1fca681c2d705d6))))) (q (q (q (q (w 0x6cc3fe4e138366 0x39860d9877a9ca7 0x2721cfc1b3073d 0x1b24341846b08ee) (w 0x7c085867d0cea 0x39ee064866e9cf3 0x11ea743c0430171 0x7c6fb4e95810a)) (q (w 0x10545be4df783b2 0x20cc4c985cb0142 0x1ac2e9846d0ac2 0x21a46f6876b1142) (w 0x219c14d88630cba 0x8cc38f48a18f76 0xddc4528375064a 0x228437582cb118a))) (q (q (w 0x1c7e43387bb0536 0x1fb44018d4b0f75 0x5ac40188670e3e 0x11b448088328e3f) (w 0x228638f816b10ce 0x176a5bec09f050d 0x37b41c6866d054a 0x105416c8527095e)) (q (w 0x3674483846318ba 0x11d44198727014e 0x14f42ae846d08f2 0x176e40188210f3a) (w 0x11f4420812101cd 0x21a40778527090a 0x118c32e8c5d082a 0x20cc0538d9d120e)))) (q (q (q (w 0x14ec23c846d0e4e 0xb2c43385db0ed6 0x5ac4508e690dd6 0xb6c64445db8e3e) (w 0x373c1b18475095e 0x57c51083a10aba 0x57e1be853d0372 0x2a041bf853b152d)) (q (w 0x2286065852c8373 0x1a0c0348675082a 0x11e4393809d00d6 0xc7415683670466) (w 0x5a445a80fb003e 0x9b422780a910f6 0x57c3b5804b0e3e 0x1e74410885b109a))) (q (q (w 0x1fb443383a5064a 0x21ac0b588030bb6 0x317233ac16b10ce 0x1a0c121868f05b2) (w 0x113c04e8907050e 0x12c136885b0f3a 0x7c4358727013e 0xa84152887b116a)) (q (w 0x200c4268675054e 0x219c2ed87ed0e3e 0x2a4338409d82d6 0x27604e871f0ceb) (w 0x21aa341cde90741 0x2760b58867013a 0x2662483c0cb12a9 0x21343f6899993fe)))))) (q (q (q (q (q (w 0x1a0623c86809443 0x21a254bc37b0cfd 0x11f424280e7059e 0x3a423184150a5a) (w 0x22d407d874b0106 0x1bac43d8da502d2 0x57c3b58841013a 0x200c2ed87ed109a)) (q (w 0x1e74410885b10ce 0x5ac433886b02d6 0x302c32d886882bf 0x119414483cd03de) (w 0x1c7c23c8727014e 0x57c0b5886710c6 0x57e0b5886710d6 0x28e62ae8a390a51))) (q (q (w 0x182433f85970af9 0xd9c247837b06f2 0x13c36f852d06ca 0x1b24471876f00a2) (w 0x28e429b84750d02 0x21e46e788b5003e 0x200c42d88210f3a 0x5a409084cb0186)) (q (w 0xbcc0a283548d03 0x2bac19180e70406 0x48416784a11d42 0x10542f78a44828b) (w 0x157429a85331502 0x213424f84e709de 0x9b4401844f0d02 0x219c0a288690242)))) (q (q (q (w 0x274375815f10d6 0x218c38f85db0fda 0x28e204ec16b10ce 0x21aa0afc19901f6) (w 0x5ac04e88671136 0xd8c07d888e86ab 0xdf42edc1991a4e 0x1c7e40187ed0ed6)) (q (w 0x57c267c4cf1081 0x5e43b5884d0a7a 0xd54375815502de 0xafa435c09d02d6) (w 0xd941b3848506f2 0x19f4028804f0a5a 0x14dc36386c90d66 0x21ec26788b5021e))) (q (q (w 0x1e744208dcf08ea 0x30c0aa885b1042 0x25fa267c84d0fda 0x1bac06d887b81c2) (w 0x223e04e816b06aa 0x1a02261c4c30c39 0x2d24227888f04da 0x219c17f884d099e)) (q (w 0x38c06d880310c6 0x1fb404e83550dd6 0x1c7a267c16b10d6 0x1bac43584cf02e2) (w 0x2740aa816b06aa 0x2760b588030366 0x30ea0b5c4c90319 0xd5625483c50972))))) (q (q (q (q (w 0x157433e83d31c0d 0x1cbc087810b140e 0x1ff440087f509ee 0x133e3f787f90ef2) (w 0x1a060e481cb0c21 0x42c1e986c90cfa 0x12143978a07021e 0x122c21e8aaa8e3f)) (q (w 0xe1c50f86670c1a 0x20dc4038e3b18c2 0x158429d886b907e 0x140c447c83b107e) (w 0x29164d984f709fe 0x12c1ab82ff099e 0x34455544cf8cba 0x1914306860b0b32))) (q (q (w 0x29c458b85450c42 0xd5c17f85610aba 0x13dc42388431016 0x133c3fb884b106a) (w 0x27843b444cf8cba 0x141c0ae85c113c3 0x2f8c2ae815f09de 0x1d922e0c0570c7a)) (q (w 0x141c0ae872913c2 0x2f8c2ae815f09de 0xf84385463d899e 0x2cfa4f0c46508c6) (w 0x247614c891d064a 0x221e28388870e69 0x2e6404189e11c4d 0x25a407d811f033a)))) (q (q (q (w 0x63259fc4ef0ac2 0x12a425f83910976 0x25fc2738ac718e6 0x30ee035811f037a) (w 0x3c42c87250e92 0x21d461d87209913 0x24746448b3f10a2 0x26cc2778507110e)) (q (w 0x133c007809d00ae 0x351c0ce463d8c7a 0xfd259fc0fb10a3 0x13ac25483c51202) (w 0x26cc2778b3f09ce 0x18f412384cf001e 0x1e9c5a4463d8cba 0x209c5cc80fb12d2))) (q (q (w 0x278259fc8471096 0x158459f89e18142 0x1c6c425800f013a 0x18f442387f7123a) (w 0x2f8c6d94b3f899e 0x15142464c3b8ebe 0xddc35989470daa 0xab40688375057a)) (q (w 0x18841ab860d0c16 0x91c17f8b170ac2 0x132c4258b3f0f5e 0x18f442387f7099e) (w 0x158443544cf8cba 0x13dc27f85031076 0x32f231ecbe30aba 0x221c4d947af9d6e))))))) (q (q (q (q (q (q (w 0x243a435c2ff148a 0xd5c435490f890a 0x1fd2435c4cf0f5e 0x13dc27f8503111e) (w 0xbfc1ab888f9366 0x1ff46058800948b 0x2afc1018e46967f 0x21ac5228cbd0242)) (q (w 0x21ae32e84cf013a 0x191419d85991d45 0x2916310898b162e 0x191430685991555) (w 0x29c43108b170a8a 0x202c1ab82ff0aba 0x211c2b080c31086 0x20d43a7896894e3))) (q (q (w 0x29c427784f717aa 0x1e34423884b0ac2 0x197443587f7099e 0x21ae27b89b2899f) (w 0x2aae2678a718dce 0x1cca5eac8790fad 0x2f544ce8a6d02d2 0x2d744cec0fb023e)) (q (w 0x2d725eac00f013a 0x3c5558bd512fa 0x1e6462a4bd5899e 0x218439784d909ae) (w 0xd545a44c558e5e 0x322673c88b486ab 0x14dc38f87eb0f32 0x9b4025855d0a72)))) (q (q (q (w 0x1e4464487e68e3f 0x39bc6e08c550e3e 0x12c2ae85370a72 0x1c7e37384f704da) (w 0x31561aa80a91d35 0x267638f800f133a 0x3152644c33b1b01 0x1c7c007899d12fa)) (q (w 0x1c7e5ea809d099e 0x71c0e483670ee9 0x2f560b48a38933b 0x25f4437861912fd) (w 0x26cc267871f14e2 0x105458887dc8e3f 0x139c23e898d0efe 0x32cc27787df023e))) (q (q (w 0x2f5262ac53b1366 0x1b9c4d9853b12fa 0x133c38f8c5510d6 0x13ac722886e8e3f) (w 0x13bc27b86e712fa 0x2baa435c4cf1366 0x3a84167879f0986 0x26cc27b86e7197a)) (q (w 0x21ac26785650e3e 0x27d471a845c90d7 0x1f9c60587ea97ab 0x2ae459f4c55879a) (w 0x48427784eb079a 0x32440f78c55064a 0x21bc27580e51c12 0x32f409089b309de))))) (q (q (q (q (w 0x2aae38f84cf1556 0x29c40a2c1451979 0x133c38f886b1556 0x19a412d87968e3f) (w 0xdfc5408b170c8a 0x157421d85450c42 0x251c2818d5e90d7 0xdfc5228a81162e)) (q (w 0x151c19d8e0294e3 0x19a412d84ff0a06 0x21ac58b89470742 0x202c310837f1502) (w 0x212c42387f70f16 0x2aae267871f0fc2 0x2c8c75186d51b71 0x2a042a28b170526))) (q (q (w 0x210c40584f70aba 0x315630087e10f16 0x202c3cb8b711c05 0x338c38d4b718f16) (w 0x30640f78b71053e 0x360444b878c9b03 0x2c4c192833b0e7e 0x151c2a28b170742)) (q (w 0xdfc2ae8a8117c6 0x13dc62a8057112f 0x1f8442387f70dce 0x26e41378b7098ab) (w 0x15141d0828d0526 0x210c1bf8a81162e 0x1fdc17f855d0876 0x19aa5b8c8470c02)))) (q (q (q (w 0xe84591864119b6 0x140c1bf8a81162e 0x1fdc02b8b711b03 0x1f843c588431016) (w 0x19a45b7892096e3 0x225c693864112fa 0x2dc40a28e9f06fe 0x211c3f08aab18aa)) (q (w 0x274267871f0fee 0x1c7e55e87fc899f 0x20ec3c38a45107d 0x345a44bc4d71ce6) (w 0x18845f3881d0f32 0x20743cc8ea29243 0x2dbe69486449557 0x319268bc65f099d))) (q (q (w 0x19142b082390b22 0x1f5c4008621110e 0x396a443c0570ffa 0x1cac5384c65867a) (w 0x1d14538c7490e6e 0x3ec08f8c650e66 0x2c5c6af4c659b82 0x34a63c887e71502)) (q (w 0xdfc3f38abd0fd5 0x36026afcd2d0cd6 0x1fac42b881d0f32 0xebc2b58d289b03) (w 0x357c6c0860b157a 0x319255ec5031a5a 0x3ec44b84e308ba 0x14cc23e879f16ba)))))) (q (q (q (q (q (w 0x157429a8dc100ae 0x18841fc8aaa912f 0x192c322870b0676 0x225c58b85fd0b22) (w 0x133c04e88871b82 0x29c244bcd1700ae 0x47c71588750e82 0x141c3738ea716ba)) (q (w 0x221c44b84ef09ee 0x345c267809d00ae 0x21bc23e871e90eb 0x141c3738735023e) (w 0x20043108a7b09ee 0x33a42e88cea910f 0x164420183af0bea 0x1914305833b0392))) (q (q (w 0x3704310898b1282 0x1bfc22e8920912f 0x17f45b782511862 0xe8419d8b6b0bf6) (w 0x11f444b87eb06fe 0x37042ae85350a66 0x173411b867e912f 0x1fac40e879919d2)) (q (w 0xcec331862107f2 0x164432586450e16 0x370444b84150bfa 0x273a44bc55d162e) (w 0x225c443492181ca 0x2742678d1710ea 0x21bc08f8e2a90eb 0x357c335847d06fe)))) (q (q (q (w 0x155469684f70dce 0x27468b888710ea 0x1e7e3cf8b5c90eb 0x21d2443cbc70fe5) (w 0x104a267c4cf0cb6 0x3742022c5b5008a 0x157427784f715de 0x5540b98be300ae)) (q (w 0x21d64d9878c8b6b 0x21d444bc16f1c5d 0x20d431e883e90eb 0x21d427b8d010fea) (w 0xd5c26782ff0f5e 0x1ebe61d884a8c7b 0x16d425585c10fee 0x133c31e800f02e6))) (q (q (w 0x21bc4be86e68b6b 0x291442545c189ee 0x37043fb880b108e 0x25f43cf463d9366) (w 0x18f427b85c10dce 0x5542da8057133a 0x5cc71745b5899e 0x235c61d45c1899e)) (q (w 0xd5c44787f71096 0x18f444b8cbc8c7b 0x170626782ff0b82 0x1e7e009800f1891) (w 0x139a2dac5b5099e 0xbfc2da863d127a 0x141c27b84ef099e 0x57c3fb45b58b82))))) (q (q (q (q (w 0x2f8c0af87ae8c7b 0x2a440b98be30c7a 0x141c2da80e30956 0x133c0aa85c109ee) (w 0x15244a345b58cc2 0x1b743bd838d0b83 0x5dc0bc817b0dd2 0x1ebe2a487548c7b)) (q (w 0x1ebc43ac37f1231 0x3872447ce850aba 0x223c02b8b7d1136 0x223e0aa806302ea) (w 0xe9c35e81c310d5 0xe9e3bb86dd0ef6 0x94c45e862116dd 0xd941d082db043e))) (q (q (w 0x37041bf83630746 0x5c4742855d0f5e 0xbfc44783a70186 0x1d521d3c63d02aa) (w 0x1ebe55e87d71236 0x1ebc435ca2d00ad 0x554536886f08fa 0x18c27b86e7077a)) (q (w 0x13dc3738ea702ea 0x353c18f47af89de 0x7440e687770ef6 0xef475387af127a) (w 0x13bc27b85070dce 0x2742da863d074e 0x226c1aa43a7899e 0x16d632e83a6877b)))) (q (q (q (w 0x1b9c27b89b318a9 0x2dc231ec5b5074e 0x1ebe1d385b51366 0x25f4447c53b1471) (w 0x2dc431e84cf02aa 0x16d63d785b5074e 0x18f4267879f1979 0x130c64845b58b6a)) (q (w 0x3840718aeb0987 0xe9c267863d0b6a 0xe9e1d3865b0aca 0x20043fb853b1425) (w 0x35a4267c4f70366 0x6cc5de45b5874e 0xd14681831e8c7b 0x21c4020863d190a))) (q (q (w 0x31140508d370172 0x684730835500d6 0x388c08f8dcd174e 0x1e7e6ad87f68c7b) (w 0x333c0d983771002 0x1ebe6e68ba70342 0x16d431e80e9120a 0x16d61d38e231b9a)) (q (w 0x133e1cf84cf0dcd 0x388c08f83bd1cc1 0x388c267811f10f6 0xcfa1dec3a70b6a) (w 0x19142c082e303e6 0x134c4cd85990c96 0x14ec4d28529086a 0x19ec35d84f71b82)))))))))) (q (q (q (q (q (w 0x5a40cf810b021e 0x1de43eb87f718a6 0x370402582ff0fde 0x4bc0d986e709ee) (w 0x2d220f9ce531c46 0x14a420a847d1376 0x5a4267c53b134a 0x47c0d987d70fee)) (q (w 0x2e9c7118e6103e6 0x5a462645b5874e 0xf343eb87f7110e 0x1b9c27b84d50366) (w 0x3a4073847d0942 0x19742da82cf022e 0xe9c02b8e231b9a 0x133c3fb43bd877a))) (q (q (w 0x39840f981b3023e 0xe7c5d38e2302aa 0x8a40a441f3874e 0x36c06a879b063e) (w 0x388c02b81f301c2 0x3561d381a1077a 0x7ce1e68ad7110d 0xcfc6748381128d)) (q (w 0x262c32282250b32 0x19cc33e86b70c42 0x7cc26c8aa5021e 0x1fbc02586e709ee) (w 0x1f5c40087790ff2 0x7cc08f897e83e7 0x388c729812f05fe 0x2e9c730865f1a06)))) (q (q (q (w 0xe9c0d983a701aa 0x6241bb8b6e83e7 0xc943c980431526 0x200434b86211316) (w 0x5c5d381a10ff6 0x373471180e9022e 0xe9c06a81f30cbe 0x196c1d381b3013a)) (q (w 0x5c473041f381aa 0x37340f9822982ea 0x318a06ac3a701aa 0x68466e41f38ac2) (w 0x2c9a19fcba71b9a 0x11f40d988010ac2 0x45c72982cb01ce 0x37347118e6101d2))) (q (q (w 0x21bc3cb8644877b 0xe041c1847d0872 0x251c4d285290cce 0x1ebc256853b0c42) (w 0x5a440087790fde 0x3a408b87f70fae 0xef46e68e231cc2 0xe9c06a8e53067e)) (q (w 0x17e2267c3a70366 0x61c2a783c30b7a 0x333c1c9807704ce 0xc7424d8203068a) (w 0x197416780e70646 0x398408b80e9099e 0x388c5d38dcd067e 0x27406a83a70342))))) (w 0x67f 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,282281159923040039204076863502),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(21,126455515504777),(34,4888595568657619472939853511205009),(35,1049431081818857606),(43,1425454),(58,8707854107422429126795),(63,995390085313699978),(64,918845935957803149),(78,1117024664419754118),(106,9150620989091224797305),(138,118477903405421912725274630),(148,117659959230615),(149,1026919683100868776),(156,616563056342413472518515048587),(160,6826015967335553310860),(162,614091709662014411716848337030),(171,15089733908563463725062),(175,968324503526703130),(181,74054823978158554413744268),(209,50029725360142),(218,8855364982675931365464),(219,292766414593564689),(220,508956790034489376),(223,684626867483926664),(225,80273610948643),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(234,13282196227155414196269),(236,14905419600110310195234),(237,873791246241448070),(238,873793445264703622),(239,873797843311214726),(240,102266997956777),(246,107214464712872),(249,517970588103991338),(251,30225580726326076968919074),(255,10847144907794660253702),(256,10847144912192706764806),(265,819750800968704134),(266,1035923583082487942),(267,1035927981128999046),(275,69520134534379144305860742),(276,986374640459890721),(287,10994520702001000833034),(292,102266259734699),(293,95669055742090),(294,102266125508746),(295,102266259726474),(302,2028404386284037923462673126735878),(306,544750745893543643508466991252),(350,11289668611578937106450),(351,11289920813158069854226),(352,11289920815357093109778),(360,837769598330101906),(361,1089973376620331187),(362,1089971177462849682),(363,1089973376486105234),(409,136349642858551),(415,74961887300266249642098809),(416,614054529363309102598229131288),(426,599232500292500697545736077446),(463,102814740168737),(467,9150620989088540336160),(475,15571148995),(477,14794739153262386675778),(478,4908912633025809786466797932716065),(483,1121529364297220297),(494,12027664488512367419398),(495,12027736546106405347334),(505,963883583378350214),(506,1035941177416278150),(507,8486466158039662133442),(515,9150553451042148909206),(520,133054732566642),(526,2028466290842674116885172300431366),(529,12175256455500821782538),(534,113263389532298),(535,119860459298954),(536,119860593516682),(560,113813011087375),(575,53881036300299),(582,12470404365078758055954),(583,12470512451469814947858),(584,12470512453668838203410),(594,1089990970954121427),(595,981902380739747986),(596,1089990970819895442),(597,1089990970954113170),(609,5030639288877022623496438497558675),(624,119310837670039),(645,2434136767347830231678982132613144),(651,9187505488733100589209),(652,1121523314298642585),(655,15369109617),(658,4243192539749491818523),(677,66196547657538609962229900),(680,14832844956),(681,932353984919879819),(689,194621209362531),(690,1884387),(691,1982691),(697,124806650757288),(700,16711983320),(717,544992186337779753),(719,544997684566941737),(720,13282160193960348811304),(721,132505983983810),(722,13282196226605859799080),(732,1117024664621465800),(733,1080992019110232232),(734,1117020816129196200),(735,9150666051479267508390),(736,66528171491357),(749,6751801097942783492122),(750,98414076256354),(753,16108069068),(754,16108069036),(755,15906611372),(763,1974501),(778,134704335896755),(791,13724918087124272185396),(795,134706416484532),(796,136355885252788),(823,14351864145614343323654),(824,120410415939723),(825,14499438098204019736582),(826,120410416210059),(827,14315123789751604543522),(828,2312442300355490579888528234397714),(829,14942159955973048975366),(830,15089733908562725388294),(831,15089887040847405711394),(832,7718191139),(833,486424497910882336),(834,65288783476248604570755222),(835,1825580289944514897476308764278790),(836,3318043),(837,3350811),(838,14499591230488700059682),(839,14647165183078376472610),(840,14794739135668052885538),(841,14499591248083033849922),(842,3187043),(843,66195551636935921302708288),(844,3186983),(847,3350823),(848,247605539200129040543652315146),(850,163425616307353245215308726278),(851,3350827),(853,2271877479334687806636249575604240),(855,3186995),(858,3350835),(862,1035908187906162790),(863,2028448957264014187361744988487686),(864,3187015),(865,14647165200672710262850),(866,3219787),(867,14942313105852063088706),(868,15052993570294320398402),(869,3285329),(871,3318087),(873,3187019),(874,3318099),(875,12212194965348715659298),(878,1089951383434608754),(879,3187027),(881,1080944184179867760),(883,14362820694),(884,702641815480746012),(885,1116972981198831736),(891,7896138818633998917771),(893,297140974714950986839901093940),(895,136355079839911),(896,122408203798455938494070850),(897,3357699279667998572614),(901,1117025214175731912),(902,131951059410991),(907,16107815056),(911,1035891693687816256),(918,684627416971264024),(919,517963990832963606),(935,6752197464743073595478),(940,9187568539678377894089),(945,810742502202245148),(950,1040455772629557383),(951,247614002861602096447494873094),(953,819735405792378934),(955,837749804301860922),(957,80273610948672),(959,50583642456143),(960,16175046861),(962,927821796849270862),(964,963869287847886934),(966,981864992377716826),(969,55616380669045303061651592),(971,2454431560583041301546289728946210),(975,981851246938292284),(977,1044962121035997319),(979,1089990971155439762),(980,1040450275608486035),(981,1040449725315375251),(984,74962330121229603585056975),(985,1121523315976560841),(986,4464621020978478514208),(1007,1117010367815032890),(1033,1026942225236975816),(1035,11326598117525976858630),(1045,927840490828922958),(1064,96218676199446),(1077,873791796601307182),(1078,136355549659256),(1079,945858186396508249),(1081,26391433527313),(1082,35738087710746),(1083,69520134534379144507187334),(1084,50031738748950),(1086,113813010899089),(1087,118761685901447),(1088,8412692696941886718105),(1089,544999334170386520),(1090,1035947773545725979),(1091,1035945575864393792),(1092,594245071879327059109264850984),(1093,968389932254576791),(1094,13892149319),(1095,968356389363908634),(1096,127008023109834),(1097,74962256293719262832951494),(1098,113813078196363),(1100,68916594069877852527411339),(1101,13892804747),(1102,113812742217863),(1103,463901001410535466),(1104,409868249765961747),(1105,113812742398087),(1106,508942495779250208),(1107,113813010628679),(1108,8855139778499468304443),(1109,13892698183),(1110,13892116495),(1111,6789226010846232264727),(1112,9664602176),(1113,8412683683694915035271),(1114,50031738748942),(1115,50032141623310),(1116,32438814629902),(1117,8043712770668483002454),(1118,282280554095039643588122443794),(1119,544971292731129894),(1120,1035948325181448397),(1121,35738087784496),(1122,508942496047685664),(1123,66527701721141),(1124,109962371203209),(1125,544997684231733304),(1126,3691192334),(1127,1044962122311065775),(1128,1121523864993988761),(1129,963850593868234838),(1130,55314591967526261657600136),(1131,707150362641645626),(1132,1117010367546572857),(1133,1040432131183337622),(1134,1117010367546597430),(1135,1121530462063755417),(1136,2434136759790973803798492227059736),(1137,14315123807345938333762),(1138,7932924192900087103622),(1139,14430003350),(1140,127008023109774),(1141,75264561576132708304052391),(1142,1035945575462789254),(1143,1044962120432017583),(1144,1085494518420791503),(1145,35737349390365),(1146,102810176348224),(1147,15503745190),(1148,544997684231585830),(1149,783706608773414958),(1150,66196252509633430609363084),(1151,102816082411659),(1152,113812004266123),(1153,972895731307430035),(1154,118211795427475),(1155,282280555275775397087943393303),(1156,1035930179346415643),(1157,16711983288),(1158,842274297670213779),(1159,517970588104056882),(1160,123616834470152191827386402),(1161,127007485706375),(1162,1974377),(1163,132499272040504),(1164,32989308641306),(1166,824194469091082257),(1167,1974381),(1168,116010826260627),(1169,118211392684167),(1170,113812742463623),(1171,119856432029786),(1172,1695939),(1173,8486484158686758821927),(1174,7969898772231695442056),(1175,15906472108),(1176,113809588076679),(1177,1121528812595069101),(1178,2028404384168011861222355525255174),(1179,247607957051772772851671777286),(1180,32438747447310),(1181,13623984226),(1183,113810661818503),(1184,66528171671602),(1185,391856601444909081),(1186,1116994973847191595),(1187,66528171753532),(1188,463924642386993199),(1189,16107814929),(1190,118211393175753),(1191,103915594293390),(1192,517946946456313882),(1193,63228831416362),(1194,282280555275775397087943393298),(1195,1035947225669820618),(1196,1080959577744744497),(1197,1080943079768596527),(1198,7584055356),(1199,1040449725315760270),(1200,85766202433595),(1201,118211594215559),(1202,8412710712439907877058),(1203,968389382498336903),(1204,65289927183382873440575586),(1205,136351858401432),(1206,102258876735531),(1207,1338782651207984607975840436797446),(1208,616567288431679170618536394952),(1209,126451555524672),(1210,986402131606552718),(1211,136903694680169),(1212,75264635363109006095352008),(1213,66497856761726133561598091),(1215,8486326530506415587462),(1216,1121529363693240532),(1217,828762948898070675),(1218,1094477526070509718),(1219,47830903504921),(1220,8966090515552203628697),(1221,66528171720760),(1222,6107578442),(1223,35737886261277),(1224,6383294111765278867592),(1225,7584104522),(1226,109412682498185),(1227,16712081639),(1228,932323194366025787),(1229,2028466291749516060052333485178886),(1231,6107553821),(1232,32437740740630),(1233,1040449725517127830),(1234,6107512858),(1235,43432856961041),(1236,13893156939),(1237,1085494518957400233),(1238,15052993570294521757762),(1239,47832447057934),(1240,5905842205),(1241,6107627552),(1242,48384350666807),(1243,544997684231815238),(1244,2312442300960211771139970346336296),(1246,819750800968704143),(1247,50583440990233),(1248,13893189767),(1249,1121530462130856089),(1250,136904768421977),(1251,69521204589670402503540930),(1252,8486331036855090659496),(1253,50031738896431),(1254,47832447057946),(1256,13893156879),(1257,1040455771153162409),(1258,1121523315976364201),(1259,70126220951341723301773506),(1260,1040455772629491847),(1261,1121530463808970968),(1262,1080992019110232231),(1263,16442425404),(1264,74962293182696662523584651),(1265,891353100192596835057327996998),(1266,32887555829238513381268620384438596216240074252360),(1267,1121530461929537689),(1268,47832514355250),(1269,56631426097222),(1270,128101225758808),(1271,1040450275608510671),(1272,136905372827879),(1273,43432856993809),(1274,119860660633798),(1275,1085481319180066914),(1276,66499000698578623949652111),(1277,123615875086320927827410954),(1278,15089887047995372142626),(1279,13892698187),(1280,414381198463688733),(1281,9187573055923462799573),(1282,16617114724944771795730637837180223498),(1283,517963990832963654),(1284,119861331779735),(1285,123616539322239865447612450),(1286,1026942225639629000),(1287,12507189738243388162054),(1288,16617053857906804222980023630287929378),(1290,12175256455500821782571),(1291,2332724720236450689190755142156294),(1292,15905751132),(1293,75264561576132708304060583),(1294,7785554012),(1295,522480784868335698),(1296,74961444528870533173805148),(1297,8486466158039527440518),(1298,8486466158039729242251),(1299,69521278372141448312742088),(1300,517964540253012019),(1301,63777848959005),(1303,2271889873848535090615370251567138),(1304,544759813907237043329574289551),(1305,131953945608282),(1306,47830903496718),(1307,2068998919981883390543564107759622),(1309,1121515060645560377),(1310,6107578397),(1311,73148055835457595490033799),(1312,98531217830747915955060808),(1313,108807788399861599707005000),(1315,50583642431547),(1316,35738154893337),(1317,8929206035155875692742),(1318,113812742193227),(1319,1085494518957662409),(1320,123615579938415747535069194),(1321,118210788769875),(1322,16174129257),(1323,10133700622),(1324,2434171435411844410366175868420162),(1325,972895730301067417),(1326,34458149440711615975153682),(1327,102158438020457321854566470),(1328,130305953980587),(1329,20106926473090276269509791982956380226),(1330,1378133375638200343),(1331,102158511920029105136517204),(1332,66528171925596),(1333,7564079388915934544008),(1335,118761685434439),(1337,297137347494716228791800496162),(1338,8560118005452541993105),(1339,127008761258150),(1340,1040450275608019079),(1341,132499272261720),(1342,63475173277808086433841299),(1343,47834259308551),(1344,35738087718944),(1345,16617195862012337906097615701350211602),(1346,463919145969926223),(1347,544986136809275424),(1348,968382784086392978),(1349,8929264583050610270409),(1350,16175128777),(1351,118761684885527),(1353,8412710713539151020189),(1354,522480784196984851),(1355,1012665177679282912195445588002),(1356,66499000730108219589451930),(1357,8560329705972183711912),(1358,8929061901822569136274),(1359,1121529912375042229),(1360,63229502742570),(1361,968376736504135827),(1362,63227757641747),(1363,101709188136992),(1364,9187505488733838868674),(1366,1040450275608289415),(1367,70126220951343373106135234),(1368,14563377184),(1369,9187568547375831818456),(1370,75264561580636860640370904),(1371,29922832695026112912244742),(1372,35738087784480),(1373,70428452361209932601024662),(1375,842273746773524627),(1376,1044962122311327951),(1377,134706416484541),(1378,10402136086),(1379,65288746528717261354746001),(1380,7969961822627082592394),(1381,111606537797658),(1382,1040451924875927757),(1383,63228898762822),(1384,4243215057748501389391),(1385,8855486620551492485288),(1386,72846340947973834312057026),(1388,78621188775968),(1389,1121528813870399686),(1390,1121515068766748853),(1391,127007486197961),(1392,56825896815999337094086801),(1393,9187564044322335940742),(1394,116004651491402),(1395,64383048328715367900954771),(1396,134706416525492),(1397,1094493471136735379),(1398,9187564041576107311298),(1400,136354006221005),(1401,409875398806396960),(1402,1117020815256895700),(1403,1121523863249158325),(1404,299616854756740847033538379810),(1405,2292159898610594674288159088844834),(1406,8929075413172348158118),(1407,15053052125886441603097),(1408,113261912653878),(1409,972895730904776839),(1410,131953610326070),(1411,131955221250102),(1412,1116992773347090489),(1413,1000292125770471208420668547106),(1414,59379802398749),(1415,11745214507),(1416,113813010899083),(1417,66524816048153),(1418,15089733922307694616582),(1419,66524815990816),(1420,50581561876533),(1421,50581897388064),(1422,117269494144196338226946082),(1423,14942272563556993163270),(1424,292766414929133593),(1425,122105197422654854925770786),(1426,819754099772031030),(1427,66528171802706),(1428,113812741644303),(1429,96218408689799),(1430,932356186829086859),(1431,8117409665079062012051),(1432,128106460790951),(1433,127005338452137),(1434,544755278406032920444406988938),(1435,50029926785038),(1436,69823878752919380542677186),(1437,968387732895309959),(1438,118211392708743),(1439,1089997558358999078),(1440,58639691477378641496760458),(1441,1067478468093370536),(1442,873796744135131270),(1443,7785119789),(1444,8486470663288824971398),(1445,69521315270132641979064454),(1446,16616688737389691836617105506075492358),(1447,1040432681274695830),(1448,7158124910807975280774),(1449,35737819283481),(1450,8523413684433464967302),(1451,968391031765778567),(1452,1040455773166624934),(1453,69823804979453883109982342),(1454,599232499111764944048062873734),(1455,1080962878159519856),(1456,2089335797133173826439968242941962),(1457,8855274904080005603375),(1458,517946396499173414),(1459,74962256293718162583183510),(1460,977399330801049742),(1461,9150670554526454767788),(1462,13623902250),(1465,599232499111764944048062873743),(1466,118207567044679),(1467,127008760782983),(1468,66528171851832),(1469,292766414526480401),(1470,96218677125259),(1471,132505044328590),(1472,1121528813870399654),(1473,616567288431679147526644490420),(1474,132499272269912),(1475,32439284441130),(1476,63229167198250),(1477,1049465171377447046),(1478,7785553980),(1479,63779392774194),(1480,136905372827849),(1481,13825351744),(1482,131951059927119),(1483,113259361722383),(1484,43433863675926),(1485,463901001410535438),(1486,16106774592),(1487,119852673531936),(1488,48384350765111),(1489,923325895078453384),(1490,16107814976),(1491,1179681),(1492,131956832059494),(1493,7600896313664087523350),(1494,1080966175620202523),(1495,927803650880184367),(1496,35738087735338),(1497,113253993013263),(1498,1089970077414260850),(1499,837768498281513018),(1500,1026919682832433320),(1501,56826413423925238221193362),(1502,98967590600768),(1503,6899893027719043416128),(1504,119852069642304),(1505,13825605696),(1506,8523413693231168536710),(1508,4464621031976145002543),(1509,127008760971335),(1510,995415378779332754),(1511,65894427117316265315844242),(1512,131956025802831),(1513,131956026753114),(1514,132505782575302),(1515,73450730012249808406995078),(1516,127008761045127),(1517,968374537145409671),(1518,119856431841359),(1519,119860593033306),(1520,136353267449976),(1521,14631010397),(1522,9150566958538603757600),(1523,1089984367642452046),(1524,1089998117846769830),(1525,56826413423925238221193367),(1526,1035927977571672118),(1527,83572548313112),(1528,1044962120163614886),(1529,11745288327),(1530,1582191371073917348503010435743750),(1531,56825306493165181198278796),(1532,65289410570967669760229521),(1533,16712081577),(1534,50583642431514),(1535,7637825846010816356518),(1536,4908912642396202648349303235002568),(1537,131957033476281),(1538,59380205051951),(1539,1121523315976298665),(1540,65894353330339971014918343),(1541,63228831383590),(1542,7969961814379671502983),(1543,136353804386393),(1544,1103483076057931942),(1545,6752183951195412414550),(1546,70428415467721786926940354),(1547,1089954680358510679),(1548,11745411211),(1549,1035937327380496551),(1550,128104850071694),(1551,8597218683924583137414),(1552,981898531710288010),(1553,927841582420713487),(1554,657604719695413361),(1555,119311374590104),(1556,9187568546825404866761),(1557,73146875099735434166681735),(1558,63228898762790),(1559,113260167823388),(1560,130304611573926),(1561,130305752514731),(1562,1117025214175477928),(1563,601694174053664785228046057536),(1564,11745214503),(1566,132503634829478),(1567,101167351849095),(1568,75264635363083714307678375),(1569,69521278372141444151459974),(1570,13892935819),(1571,75264635363083714307678358),(1572,873794545380376715),(1573,136353267253265),(1575,2028399433919380983149711151349784),(1576,113812742463633),(1579,1121523862846480534),(1580,932323194298843162),(1581,4624869764775942602002249773301894),(1582,1116991675178483832),(1583,50033282637850),(1584,1089988765688963158),(1585,53882177314858),(1587,128103306305670),(1588,6936818040514165268627),(1589,968375087236792473),(1590,522480785270988887),(1591,9150675030637351862389),(1592,74962256293718160435437736),(1593,8412557571359201657000),(1594,1026919682631073959),(1595,134706416476340),(1596,1090003059340124272),(1597,247606446115881703097323814922),(1598,1116992770998689846),(1599,517963990832963609),(1600,5050926655077383331691285249196232),(1601,123615100178949695544115210),(1603,896317493198766215),(1604,544971291791458321),(1605,1103498469489172659),(1606,824254950485901447),(1607,6936818046012461760659),(1608,968375087236792467),(1609,1040432681274720431),(1610,69823878640316744065187990),(1611,16175128745),(1612,1121529363692978356),(1613,517946396499173398),(1614,1026919682631098536),(1615,8486430115490425069607),(1616,828762948898177171),(1617,119857236893723),(1618,981870484633419790),(1619,75264524642109965081100456),(1620,1035947768780972122),(1621,117659959230487),(1622,837769589873303595),(1623,118761685925911),(1624,8928908745346887942176),(1625,6862873409089941487648),(1626,837755298705260571),(1627,963872585039691799),(1628,1035926881885814886),(1629,13623984170),(1631,9150620988537844391975),(1632,119859855179931),(1633,43435675926575),(1634,463918595677175855),(1635,47832514355238),(1636,136123914136696357036982884273683326713862),(1637,1819518574713471015),(1638,7932973744041330139274),(1639,539805937133561809179447034001),(1640,62128984121391),(1641,544971292731113504),(1642,1067448230181216398),(1643,6936696433977169379421),(1644,25840670949393),(1645,1824012830908153922),(1646,788217906257338507),(1647,101709188128800),(1648,19940793260981850140194676532354359330),(1649,788216256721461387),(1650,7583793185),(1651,963849490866233359),(1652,1837523629790265410),(1654,828762947891437703),(1655,6863017558368784269427),(1656,222109000056931),(1657,1837530777085780034),(1658,66528238829641),(1659,18943527341845757527274319778310062112),(1660,16949685320931284596141119062757670946),(1661,10847144907794660253719),(1662,74962256293718159898493070),(1663,123617129618052973334986786),(1664,7896048723000072126550),(1666,120410415964299),(1667,127007485730951),(1668,113806701576207),(1669,13624500322),(1670,102816082436235),(1671,113811198918795),(1672,8523413693231168536719),(1673,100617059156103),(1674,113811735830663),(1676,707149263868641416),(1677,12470512453119216607250),(1678,14351864159359312551942),(1679,1121530463808970936),(1680,4362559544),(1681,7584104490),(1682,16174039082),(1683,4362567736),(1685,15053083660431359901748),(1687,117660227911766),(1688,247611886577276429150529642530),(1689,2213875032562933694490),(1690,11745411087),(1691,779210707002597518),(1692,96218677100583),(1693,96218676256783),(1694,14351864157160289263626),(1695,96218408665131),(1696,117570950840356346630725647),(1697,32989308665885),(1698,10884029392041627942946),(1699,11745443855),(1700,66498926925102680015872140),(1701,508942495980576800),(1702,108807751488354105707266086),(1704,7785373756),(1705,7584153648),(1706,2028404386283927211470834052063238),(1707,32989308665903),(1708,14942159963120948363279),(1710,123314861323729655803740198),(1712,1040438178900009135),(1713,19940691821695221934719340174572306466),(1714,2028404388097315963414624241598479),(1715,8929061902373466005673),(1716,14362001441),(1717,1000285777286424601998200684576),(1718,9150404801458388541468),(1719,282270278373146871828672757766),(1720,136354072559709),(1721,1117012562409095200),(1722,6973711533059362496566),(1723,113811198886023),(1724,75264229273503114548084790),(1725,5839020054),(1726,11141234734),(1727,3288653839),(1729,292764215100571665),(1730,66497856824778177679360139),(1731,133057014022223),(1732,960671696029278924051612762146),(1733,1121528813870096557),(1734,927776710764789782),(1735,927837185045168150),(1736,2028461339989211299521756143894534),(1737,932341341542989959),(1738,9187527987483609186358),(1739,1121523314097201318),(1740,1103503417291497651),(1741,83568857112640),(1742,102816082665614),(1743,68916594038347704447410317),(1744,74962329742866202929520672),(1745,896279553872953431),(1746,50033617797145),(1747,7158165463545855164550),(1748,1080983767000743968),(1749,119856431865872),(1750,50033080877071),(1751,1080949679992610877),(1752,1080983767806246939),(1754,414381199336103968),(1755,8929264565456276480169),(1756,102158438020457321854566473),(1757,409863304178425888),(1758,2250768515762013560846),(1759,1837523629790322754),(1760,8121000024),(1761,55313890563351764820819982),(1762,1121528813870317752),(1763,981902378725490711),(1764,16617195854582279560451134473835200518),(1765,12027736552154121953286),(1766,1277985),(1767,6107537434),(1769,7637672708777528352904),(1770,247616118039010515035940519970),(1771,119859250946183),(1772,837769592356388891),(1773,66498483964537087903039633),(1774,55617266144289887205113992),(1775,50033618018336),(1776,9150566911255240990752),(1777,297140974715045566830390820916),(1778,4464621008333423632416),(1779,138851822372180542020913183647253517320198),(1781,75263602219316446341030067),(1783,131953878229050),(1784,132498063933478),(1785,1121529912375025817),(1786,463924643528040486),(1787,16616688715104353277841031299877453839),(1788,131955220652110),(1789,64684505060910222651138134),(1790,9150512902143969075257),(1791,1080981568514555993),(1792,131955221282874),(1794,87970662154255),(1796,8929174493463661822102),(1797,9187573055923462537397),(1798,156546505898354161178027518096747805097990),(1799,8965941876967049003055),(1800,6107578379),(1801,13825064993),(1802,517971138664914991),(1803,32437740740622),(1804,10470162465),(1805,1116994972639232047),(1807,1080966172666880043),(1808,927843781712404495),(1809,1245217),(1810,981883686357368922),(1812,9150666037730405482528),(1814,66800715464475091397607563),(1816,927820691229900822),(1817,113260167405646),(1819,10201727009),(1820,1080977166441234492),(1822,8043708259918338588694),(1823,113812741292054),(1824,981863889845477391),(1825,113812742217867),(1828,9596829718),(1829,8043618164836046995478),(1830,720662261774008459),(1831,1022435325195247754),(1832,62265066780993344697008150),(1833,15435874337),(1834,8117553796212875042955),(1835,32438814629926),(1836,9150675063618673508408),(1838,1040450275608486038),(1839,109412615086183),(1840,80273610948641),(1841,8929305122037950185522),(1842,66528171925564),(1843,981870484633419798),(1845,963872585039945786),(1846,9150675063626592550962),(1848,117660294266966),(1850,9150566962938931773472),(1851,7158178974346951868550),(1853,117570471157442691138142214),(1854,127005942538415),(1855,8412553067759641419948),(1856,8892366589103936454790),(1857,544999334170386519),(1859,7416311777693990502540),(1860,127005942538286),(1861,17282053281010712182678097677928431687),(1862,544998784414572582),(1863,1293597046426616812937545711566062309217730594),(1864,65893320060433420574384160),(1865,9150548929847785488473),(1866,101553901269623918823596043),(1867,20106946762928426961919654196513439778),(1868,968376736571383955),(1871,100617059377291),(1872,1094492919300546707),(1874,779210707002597512),(1875,986407080079843475),(1876,4464621008332886638617),(1880,66524816039961),(1882,69521167552049472674619526),(1883,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5a267cc491cc1 0x18b431589a5086a 0x2ef412886490c96 0x6cc3f787790fee) (w 0xc741018325068a 0x36c071886f0646 0xe7c66084cf01c2 0xcfc0aa8e231ca6)) (q (w 0x1fea070c0d5074e 0x19741de433f8366 0x3545d38dcd19ba 0x2e3a1cfc3a70342) (w 0x39c15683bd8c42 0x221a267c0e9022e 0x1b9c26a83cd18a2 0x2004267847d093e))) (q (q (w 0x337473081b30d2e 0x388c5d38dcd0342 0x384729839f01aa 0xb3c073439f874e) (w 0x45c074839f0946 0x3540d08cdd1cc2 0x3846e68ba71c46 0x3846e68229074e)) (q (w 0x2dec3dd40d5874e 0x122470640e18fda 0x136c4568832873f 0x28921d3cb99033a) (w 0x118c23280b90816 0x13c447144cf8142 0x3314568846b082e 0x43c33784cf1066)))) (q (q (q (w 0x1d2c0de83a70216 0x1e7442084851b4a 0x21a4025885b1042 0x105e4318da100d6) (w 0x20cc1aa80fb1731 0x2474393841713c2 0x1bac0d9884d013a 0x1fb220bc0d51006)) (q (w 0x105c3dd44cf9b76 0x1204307441781aa 0x10d436482e30566 0x331423589fb0682) (w 0x216c410879d020a 0x2d722dacb990136 0x34144198b9901f6 0x6cc32f80e10e4e))) (q (q (w 0x3543dd86eb1006 0x197426740e1882e 0x3843dd88030366 0x38432d80d5109a) (w 0x1c9c4808c4a81c3 0x2b2a20bc24716fa 0x21042fcc463090a 0x13b41e68c0a8c5b)) (q (w 0x25a454e8b6903de 0x158443c80fb0c5a 0x21a437588630152 0x7ca31ec7ed02d2) (w 0x27cc3938b7d0466 0x1fb40b4863d1066 0x6cc431884d082e 0x21a407086eb1006))))) (q (q (q (q (w 0x3474377441781aa 0x7bc6058d4d07b2 0x349c2ed821f1832 0x19d4419837f1502) (w 0x105c2b0865f0fda 0x20843ce85e910d2 0x1bac40181b310c6 0x105e04e80e101aa)) (q (w 0x20ca31ec0a91441 0x213429d863d148e 0x197432d80d50fda 0x35437580e1082e) (w 0xe9c07d822681c3 0x38475b8841090a 0x200c3dd88690366 0x6cc42684cf01aa))) (q (q (w 0x89e06a87bb1006 0x2e2c2ff43a78cbe 0x301420a85d108ba 0x1eec4a2856112a6) (w 0x105e3f6886910c6 0xf842998a931c35 0x127c2e784ed082a 0x251420b85610242)) (q (w 0x1eec434882310ba 0x2d2c373441790c6 0x59410f828d0b6a 0x66c69383a301f6) (w 0x20cc04d8d311732 0xbfc1d387ed082e 0x216c410879d013a 0x1eec07088030366)))) (q (q (q (w 0x89c06a886910c6 0x21046d2874a844f 0x21021d3ceb710ee 0xb3c75a81b31bc2) (w 0x89c42683a70fda 0x35440181b301c2 0x29fa113c2270cb6 0xaf4358800507b6)) (q (w 0x182c708861105be 0x1e7417f83570ac2 0x18b21d3c4851042 0x1fb40b488b70106) (w 0x200c4318841074e 0x213443480e10186 0x9fc5b443a781aa 0xf341ba84ed09d6))) (q (q (w 0x7bc6938c0b06ee 0xb2c74c8abf064a 0x223a20bc1211006 0x1fb40b481210366) (w 0x89c43483a7082e 0x2134431880301c2 0x2a0c26d43a781aa 0x11ac1ea84f10e06)) (q (w 0x30d220bc48515a2 0x1fb2267c3750482 0x349c1bb84cf06fe 0x248419183250406) (w 0x21040908b4901ca 0x21a41d38833082e 0x218c42d879d013a 0x89c07080c31006)))))) (q (q (q (q (q (w 0x39d21d3c0d5109a 0x6cc1d3865d028a 0x38400780d51006 0xbc14440e1844e) (w 0x2432d865f153a 0x159c2c741458416 0x2d5c2548966844f 0x2451f43a78012)) (q (w 0x1634601831e882f 0x139218fcb590c36 0x2d2a267c3b50762 0x10241fa44e58242) (w 0x2b240e98b588b1b 0x36da2dac3eb0f52 0x32044bc461b93a6 0x217c0fc88be8c5b))) (q (q (w 0x76c2df463d8fa2 0xe344ae4697839a 0x18f631e87b68d6f 0x2bb235dc9df0ca5) (w 0x1adc41e479b8bee 0x2fec65346b78eba 0x215440d83ca8f53 0x1ede06c80f88f5f)) (q (w 0x13aa199c3330f7d 0xc8a3ddc033005e 0x139c27586190dfe 0x1e14523878c8dff) (w 0x186460647fb8246 0x132c3fd84e71826 0x694383461995d6 0x1e042a747fb835e)))) (q (q (q (w 0x21c64cb8c150976 0xdfc58988330d76 0x1aee29a87f30e76 0x200c39a85070c95) (w 0x14d40af48778666 0x1bfa43dc82702d2 0x1bfe08f8989069a 0x2f74447c16902bd)) (q (w 0x225e5d3853510f6 0x21dc1bf8b091a4d 0x15440de887110ef 0x21c62fe8591112e) (w 0x5f402e8c670171 0xbcc1788ccf1bae 0x153c32b844906a6 0x305425084bb0c26))) (q (q (w 0x197443b89970b66 0x17f42c888970aa2 0xcbc690444990e2 0x223c3e4884d0fee) (w 0xd3c3bf8e248aa3 0x12ec30989330cae 0x265c2d98c1508fa 0x17f443d84490aa2)) (q (w 0x6cc3fb44498a6a 0x184e7098a470aa3 0x24ca224c4490a6a 0x3ac439f48718976) (w 0x1bfc523884d0fee 0x3054438801090ef 0x21dc4cb85b3153e 0x1bfc29a86190d76))))) (q (q (q (q (w 0x112622485f70bfa 0x20bc41381b90fe5 0x18644478bd08c33 0x384c0d98b9c8c33) (w 0x112622485350c32 0x255230cca4717a1 0x15740af84af02c6 0x1aee30084cb0efe)) (q (w 0x1aea37fc933176d 0x1f5c0d9846908d6 0x1f8c3ee87e10a6a 0x2802224c65d0892) (w 0x184c2ae46bb8836 0x184e224853509de 0x1572224c5a30891 0x21de27788718a6a))) (q (q (w 0x37ba43dc0410181 0x197430987dd0892 0x184e0d587f08893 0x11241e083bf0a9d) (w 0x223e0fc827c8893 0x225e19881f50619 0x31aa456c8b10ffd 0x15e44bc491b869a)) (q (w 0x24f61968a48923b 0x264a4bcc32d1371 0x4640a5497d8836 0xcdc33b498981d2) (w 0x22a645487fe933b 0x1d6a4ddc38d0ed5 0x37e433349cf947a 0x1c840fc870e93bf)))) (q (q (q (w 0x1ff444787be93c3 0x83c59549f39766 0x284e27f89549403 0x288603580770495) (w 0x1f5a512cae509cd 0x8146cb4a2d8366 0xfc4107858e9473 0x28fe20d8458947b)) (q (w 0x29160b9816f0f09 0x271a536c247039d 0x1f42538c4bb0982 0xc7253fc85f03f2) (w 0x29c46004a099412 0x20ca541c449138e 0x34ec1864a9197ce 0x4840e74aab833a))) (q (q (w 0x2d3a55ec32317b6 0xbc6464acb954e 0xfdc2218a2695af 0x197c4254a278bf6) (w 0x2826504861c95cb 0x2bbe0418465172d 0x11945a5c039190d 0x227a5b4cc3f16bb)) (q (w 0x6a451a4b6f8472 0x2dc60d48712946b 0x273a5bdc031042d 0x273e4128827090a) (w 0x2e5e0cc88791969 0x105a5e3c1ef1a99 0x1ac0c34417805e 0x140428286c897a3))))))) (q (q (q (q (q (q (w 0xbd617a835297bb 0xe841928d6100ad 0x304432b4353918a 0x159c5e24c0d868e) (w 0xfbc1134c119402 0x197c3f54c3b8422 0x3242626c84b1893 0x4844814c53858a)) (q (w 0x2c0e0918b029207 0x1d24bbc9770be5 0x3f433e40758bc2 0x1c007812698ab) (w 0x12c406786be98cb 0x320610d82768d7f 0x14c012821b1699 0x66c13d8279018e))) (q (q (w 0x268a5a6c2e1033a 0x27f43414c85893e 0x29d2341cce90cfe 0x29d610485ab0692) (w 0x33e2539c22514e5 0x2d341d14c819902 0x3140cc4b4d874a 0xc82062c0fd0262)) (q (w 0x13ac32c840913ba 0x20c2204c515069a 0x6cc4004c8788ba 0x61c0a180c0991b) (w 0xd9265ac079194f 0x26cc4254cbd8466 0x337611c83669983 0x27f214ec29d10e5)))) (q (q (q (w 0x21ce1d283a10432 0x1cd2675c72f0fed 0x9fc23241a98352 0x345e06a88029a07) (w 0xc7410582cb0399 0x8342c74d218642 0x34b624285289a53 0x316a698c4850a59)) (q (w 0x327262dc0110016 0x1fa269dc351069e 0x169c1db4d4f856e 0xcce58483329ab7) (w 0x1f445a78651119d 0x6ac4a14b0990be 0x357e26788089287 0x276e4ed8c150ca5))) (q (q (w 0x275a600cc010949 0x36062d389d7876e 0x22e43f38b9b0f79 0x7e42b087d29b2f) (w 0x136a6d0c5810afa 0x2e5c3f04db3890a 0x37f43f94b979cce 0x37460d589869b6f)) (q (w 0x134e0cf84d308b1 0x14fc2968e111b91 0x1dfc1eb83cf0a82 0x2b21e7c41b0e06) (w 0x15ac3054dc99832 0x72c2e74de18ae2 0xea41e74de9838e 0x37a424287031bc2))))) (q (q (q (q (w 0x26c0cf43a98836 0x67c22b84da879f 0xf405f4de18a5a 0xdd26f7c0a31bdb) (w 0xbcc17481851442 0x2b865708c689443 0xfe01f811b11a9 0x35a446ac4ef1365)) (q (w 0x37f612d866c98d3 0x2fc0c0802f0295 0x20d20c0c03d0182 0x604373817718d2) (w 0x37ea0bbc6e71a02 0x6f40bb41818722 0x35a452b814a98d3 0x1ac0604d018106))) (q (q (w 0x3404074880903b6 0x367a0edc1bd0082 0x54411680c10826 0x3dc0ed802f0066) (w 0x6f441c88091a02 0x164432541db8082 0x210446c89168827 0x20e44048ba30a2e)) (q (w 0x76c2778041037a 0x34066b487b4922f 0x367e1bb85350311 0x145c42088d91a01) (w 0x1fd441c880900f2 0x245c41e81db09de 0x76e02081bd0182 0x76e0ed80411a31)))) (q (q (q (w 0x333c2608bf30295 0x36743c480f50312 0x76c0c0803d0cbe 0x245e0de81771a5e) (w 0x39c17e813b017d 0x131c25d88d30592 0x6240c28ccf00d6 0x197c6ce878901ea)) (q (w 0x5dc69781db0302 0x1e2209dc917037a 0x12ee0de80f51322 0x53403b8a210f11) (w 0x131e0c081bd030a 0x1e2401e824511a5 0x3a407a84bb1776 0x5dc0ed8181098e))) (q (q (w 0x6f409d855d09de 0x34bc32f88350a76 0x3a457044bb9ad2 0x20942328037025a) (w 0x5dc25d80fb1732 0x6f46b4813b0f5a 0x4ee69781db0302 0x4ec0418d6914ad)) (q (w 0x2cc558814a82ef 0x35a40c481850a6a 0x34bc0ed8181037a 0x3020bbc1770276) (w 0x17c5dd44bb807a 0x1e2403b84bb11a6 0x31a40bb80e901ea 0x6f40ed81810276)))))) (q (q (q (q (q (w 0xbc457b413b9a5e 0x194c17a865882ef 0x76e1bb83a08303 0xbd61438b7b0505) (w 0x118c23284251671 0x1e2607282d4898f 0x25da48bc2dd0cf1 0x195c30f8669072e)) (q (w 0x1fd446c83250ba6 0x13bc4d98e7092ef 0x25de6b48d2f12ee 0x32aa510c20f1b25) (w 0x1d7438c830d0276 0x25dc1d2898f054e 0x25de3e38d690fea 0x1ada570c53b14d1))) (q (q (w 0x26fa35bc75d0a92 0x11d434149bf95fe 0x21cc15282a1137e 0x4ec39e832d16a6) (w 0x1adc2e984790e32 0x35a44038787106e 0x1fd44bb85e90f8e 0x1a0e1118a2e8277)) (q (w 0x4ec41e89971081 0x18ec46c86468d6f 0x318439ec5fd0b22 0x1ade09d883d0d6e) (w 0x1cf609d873d1079 0x183437a83011a99 0xe941d1832b13fa 0x35a43c388370ac2)))) (q (q (q (w 0x2fec17a48739076 0x67246cc13b107a 0x15fc3068d7f060e 0x17f443985610b22) (w 0x20fc3e38d690fea 0x1adc41d813b107a 0x1584692473d8e7a 0x23644bbc23310e7)) (q (w 0x210441d813b107a 0x20fc35b873d0c42 0x347c5748dc48e7b 0x4ec2fe883c91b3) (w 0x20ec70a883e8277 0x1f1c09d85910d6e 0x34bc32e873d0f5a 0x1ade20d85cc8277))) (q (q (w 0x66c0ce810d02ad 0x1cf6066816c82af 0x1eb61c8838f1771 0x1f143e3c48518bd) (w 0x8e45b149bf8f92 0x1ff2517c27b04fa 0x8dc49a49b7936e 0x66c1b2804f003e)) (q (w 0x13d43644ae98332 0xf5426c4af789e2 0x964172893495ff 0x3140988221003a) (w 0x760ce8133074a 0x199a062c37f0cd9 0xa8c4ce41318c42 0x4ce1d183a1053e))))) (q (q (q (q (w 0x886239847711c5 0xc72172c3230fa1 0x21546398b5f05e2 0x23ac73649358406) (w 0xc9418e82ad1673 0x1d9a5b1c3770742 0x19745b18b7b834a 0x83449a83910ffe)) (q (w 0x13f44b4883c926b 0x219c72c874709de 0xc741a38325068a 0x219442a8c7316be) (w 0xab41888b3892d3 0x15844b4824106ea 0x217c101865d10ca 0x20f249ac935041a))) (q (q (w 0x34b429483cd14a6 0x5cc37149699816 0x150c4b44a5382de 0x217c0f781791092) (w 0x24d4529876702aa 0x197410688650416 0x1b8c02e8d9c9673 0x2ce610589351672)) (q (w 0x19742a1896910c9 0x55442f817b1092 0x219c63c8a2a92d3 0x1d9c1a387ff0cba) (w 0x5e442485431a42 0x2ce45af89690dc6 0x80c10681ef1036 0x82c49a8a530ece)))) (q (q (q (w 0xe924b4c321126b 0x91c1414a2b835e 0x24d41414b39926a 0x159c5bb8e6296c7) (w 0xb2c37182ad0512 0x24d44c288671672 0x2d7c1208b62930b 0xb0c4b489850696)) (q (w 0xd141a48b5e92d3 0x24d44b48322930b 0x7600e83a0926b 0x6ac0ce8199009a) (w 0x1ffc42987951032 0xa041238abc92d3 0x67427e8083107a 0x3ec40d89690356))) (q (q (w 0x24d41898315064a 0x26143a388670ffe 0xd1c1a58b5e9673 0xc541414b399672) (w 0x2ce659c8241126a 0x2d8e3ff81a50331 0xdd40aa8a530ece 0x2b5c07d828b062e)) (q (w 0x6bc4d34a53926a 0x2a404f882f0e46 0x3ec64786e314a6 0x1ffc49a8ad71672) (w 0x1d9c6d88b6294a7 0x24d407d88550f5a 0x294c1b4831b0406 0x2d02529cb390cbe)))))))) (q (q (q (q (q (q (q (w 0x206c1238b3904fe 0xcf44b44b41926a 0x1d1c41e84fd0ffe 0x294c5a0828892d3) (w 0x45c74c89689683 0x3ec5a0820b0dc6 0x24d459c824710ce 0xea4424496994a6)) (q (w 0xb0c60e8c9894a7 0xbc120831b18e6 0x24d442a8ad7006a 0x28ca56bc9691672) (w 0x187c2b0860b090a 0xc6c1068c4110be 0x24d440d8ad7168a 0x197443289691672))) (q (q (w 0x48409186e292d3 0x28cc4b4883c9467 0x1fec4d34969926a 0xdd43d6882f0e46) (w 0x215402e80a9013e 0xc5c4b4824701f6 0x1ffc5a08203126a 0x1fec47f89688ff7)) (q (w 0x281c6e384d88ff7 0x1fb419787d691ff 0x1f4c64689ae926b 0x21240b487e892d3) (w 0x2b5e028866e934f 0x9da59cc2b706cd 0xebc2e44b418536 0x12dc3174b638756)))) (q (q (q (w 0xdfc0628c1d8cd2 0x318672b87ea9883 0x33da634c8e9107d 0x9468e8b1d06f2) (w 0x9f40cd828d0526 0x33de11c88b9033a 0xcac1bd8d550335 0xe941d1810d064e)) (q (w 0x4446344d01833a 0xd8c1bc867698d3 0x362268cc1971a7a 0x34640cc830b1a3a) (w 0x24404b825d84ba 0xe94680837b0656 0xd641d04d018746 0xd6610c821f0612))) (q (q (w 0x21e265dc5d31975 0x6f45fc4d198206 0x1d3e08d874e97f3 0x5240a6840f12c9) (w 0x53c05a814c881f 0x25960b78184816b 0x2e9c68fc08314ad 0x10346f54d21813e)) (q (w 0xb3464c85bb078a 0x39840ce440d8586 0x349604182cb01f6 0x3ec2338e611ca1) (w 0x23ec69283b30762 0xa2a47dc2cb03a2 0xc5c47d8d2f86de 0x243c41248fb9a4a))))) (q (q (q (q (w 0x34964138831105a 0x159c2c78b9908ca 0x30fc18b80fb055a 0xb3432f80370246) (w 0xc4c47d811b1c46 0x362469780569b13 0x23ec1898c3f062e 0x30fe1ea8db291f7)) (q (w 0x1fd2040c4450101 0x145c0934ceb99d6 0x2e3c4254d2f9552 0x5745c787689b13) (w 0x5744234d899b12 0x36260cc8d890eca 0xab432b861f1b9a 0xb3416188d901f6))) (q (q (w 0x24ca46cc65f0626 0x34be6978db38792 0x4c00382cb11b2 0x242c64c85b30256) (w 0xb0c18982cd11f6 0x1c697865691b3 0x322a697c90b0026 0x34bc0b5cd9902d6)) (q (w 0xdc457e88d900e2 0xb3464c85b30256 0xc4c48582c30596 0x12a246cc31711f6) (w 0x348414044bd897a 0x322e47d8247062e 0x12142a84d2180ae 0x4dc32b861f0c1e)))) (q (q (q (w 0x1ac646865f030a 0x2e9c08f81731ad2 0xab40d08e231b9a 0x4de18988fb059a) (w 0x9aa697c09b0335 0x2ac432b4deb848a 0x4dc29a8d991bf7 0x131407c4d998626)) (q (w 0x6340c58657027e 0x4fe16182cb02d6 0x5cc09f806b1c61 0x366409b8d2101f6) (w 0x36220b5c31311f6 0x197c5f18dfb0c3e 0x3ec15685af02d6 0xb0c1898c99026e))) (q (q (w 0x11b46d8416b859a 0x2f8c4ef8d2f1bf7 0x138432b865f0c3e 0x4fa4efc5670b1e) (w 0x10344ef817300e2 0xb346cc816b0256 0x236447d83170586 0x4dc69083131216)) (q (w 0x1ffc6d783a280e3 0x5ae5d7882e827f 0x12f63d384bd0cad 0x2e9a038c36900e1) (w 0x4da05bc1a1016e 0x277e68f813786d2 0x36225d7c11f037d 0x187c2648153037a)))))) (q (q (q (q (q (w 0x49c09c865712e2 0x242c00380fb175e 0x2246a98722824f 0x197c093870d033a) (w 0xab420685b7045e 0x4dc47d80fb0596 0xb0c1898c990b22 0x236464582cd00ae)) (q (w 0x121438d412793be 0x339c26d80890e4a 0x178c6f54139833a 0x4e40368069084e) (w 0xdbc1b88afd079a 0x2fa432f858f0256 0x159c4ef81270b5e 0x236447d831701f6))) (q (q (w 0x326409b890b00e2 0x15c1618313059a 0x16cc64c406d9916 0x325447540718696) (w 0x4ac1a580710642 0x1c603682c3059a 0x29ca093c9291009 0xd1c70541378806)) (q (w 0x18cc5048a9e8273 0x28220a9c347058e 0x356c40d42c78c9a 0xa6c4cb8852859b) (w 0x1f2c42d8d6100ae 0x87c19288bd1022 0x35640ce437185b6 0x265c42981d9081b)))) (q (q (q (w 0x87c0e480570536 0x89a264c10505b6 0x41427c84d9079a 0x35040cc45af8c02) (w 0x271426c45b7833a 0x16bc23283cd0b0e 0x1c3c2db87c5014e 0x1ac43e882bd054e)) (q (w 0x1f2c3488677132e 0xc940e484c91cfa 0xdc46bd82db043e 0xdc6082833d065a) (w 0x39f40ec840d00ad 0x7241b887d510b6 0x35ec16d821f064a 0xdc6196833d020a))) (q (q (w 0x1f54206c9970fa1 0xa8414680571cfa 0xc9419e832d06e2 0x132659885fc86e3) (w 0x119a2d7c65d17cd 0x11922dbc3b10766 0xf0c21745e38b0e 0x228a46cc9dd15a6)) (q (w 0x662451c2151836 0x24542bf48af915e 0x23ee2b081ef11d7 0x1352485c06d0641) (w 0x484276497188fa 0x27761f584a1138b 0x1fd4400890f0fed 0x2e3c40049df8ffa))))) (q (q (q (q (w 0xfb44ba4a098ffa 0x13dc2ae49758156 0x242e485831a953f 0x2d0a569c2070696) (w 0xa6c70f4afd8aee 0x2ebe10388a29687 0x4bc7114be78422 0x260e1a2898297d3)) (q (w 0x1392645c0091d6d 0x133c56444e58012 0x1aee2a186ba9593 0xfda4e3c4cf138d) (w 0xedc55743f79252 0x2abe2bc8ab2876f 0x29c2559c4cf1829 0x7b462d4a71878a))) (q (q (w 0x305607284e683db 0x3692341c56d0d05 0xf1402241ad835a 0x2a0e2678a82808b) (w 0x32d235fc3ad0d7d 0x132c47f4c5b837a 0xe7e1d6839e91ff 0x18b218fc31f1345)) (q (w 0x194416343ad8af2 0x35631d80d4858f 0x3052316c3c114e1 0xfac18f4a7181ba) (w 0x102608f8408863f 0x26ba001c1690005 0x15a60ac687009a 0x110c2174cb58136)))) (q (q (q (w 0x347e146868299cf 0x34865ad8b7711d1 0x2d1a6a0c08311d1 0x1ab41554b478706) (w 0x267c42642ab8d1e 0x55466b468f8ed6 0x242a356c52d0a4e 0x80c02b4cd783de)) (q (w 0x1cfc08187c89aa7 0x358603b818c9ab7 0x1fb2132c2650311 0x84a6bdc733067a) (w 0x5a43ee4213992e 0x5a462f4d89904e 0x5f602e817c98bf 0x37326ccc4af12a9))) (q (q (w 0x200a6d2c1a10316 0x24d43de4daf8366 0x1ffc1978866926b 0xcbc55c4deb8fa2) (w 0x2622703c84d1c07 0x26c4174e0b9102 0x387604188cc9c1b 0x1d4a713c11901cd)) (q (w 0x2a1a715c37f071a 0x14ec4134e2f86fe 0x38d63cb86829c63 0xe9271dc0ab1245) (w 0x7644888e458672 0x142e28586c70d92 0x2652723c6c10ddd 0x265605e80bb037a))))))) (q (q (q (q (q (q (w 0x2b52728c1110f9d 0x14542734ad58982 0x36fe6df855c9caf 0x11b46748dfd0551) (w 0x22544a64dfd88d6 0x3a44b2489587c2 0x3a84327861c9cb7 0x15942618aeb059e)) (q (w 0x2bac16784a113ba 0x169c56a8ab48987 0x47c1a68aba8c9f 0x544179814a93bb) (w 0x2aee21983ba956b 0x2b5639f832d0fed 0x1c6a575c0610899 0x1f22731c7f7035e))) (q (q (w 0x6bc5a64dd99bb2 0x214c40c870d0e46 0x37aa733c7ff0f2a 0x1d42734c3a1118a) (w 0x14b2737cb37135e 0x134e04d841b09a6 0x2194424890f10bd 0x6cc6dd4e71907a)) (q (w 0x119403085b49ce7 0x15f22dac87f1122 0x245eb487f9d16 0x30bc29e8bde97af) (w 0x18041e3453d8aba 0x10d421e85c8878f 0x89410d857e886b 0x125428784e6887b)))) (q (q (q (w 0x39d62b087e6985f 0x38522d2c6f50b49 0x22ac6054e798b26 0x11e11780469d0b) (w 0x8be3ff81af0e45 0x1dea676c34d19d9 0x197c4ef4e8b913a 0xdc54e8323055a)) (q (w 0x1dec74583ef0072 0x383c32d87f687df 0xdc191828900ae 0x2eba707c0a508ca) (w 0x2944898e0f0416 0x15a1f7c3ef0ef6 0x6a40ce4baf9a2a 0x35520d4c0fb0236))) (q (q (w 0xab46ab8cdd0702 0xa540d4828f0646 0x1fbc3fc80891172 0x2f9c3eb801b0ef2) (w 0x1dec5d7871304da 0x2f9e1f7865f0353 0x25bc066810b033d 0x182c16f80891c22)) (q (w 0x2f9c4ef87f7090a 0x159c3b687fd0ac2 0xbfc02b865d1002 0x1dec00d87790fde) (w 0xfbc0d483570e26 0x198c6964be78fea 0x10844b785cb019a 0x18143b687fd12a6))))) (q (q (q (q (w 0x1fbc17f88010ace 0xd5c00d87f50ef2 0x8cc32e82df0fee 0x277a3f7c20b1b26) (w 0x1fbc32e85670eda 0x159c3b6871e8fdf 0x200424287ef1002 0x197c3fa87f70cba)) (q (w 0x1dec1f781a917ce 0xfbe0448b4c8353 0xfba38fc81d0e4a 0x1c2c23143ef8532) (w 0xe361c687648e17 0x30ea3f7c6210c19 0xf944fa4be78cba 0x16ee2dd8c3b8786))) (q (q (w 0x27042fd85e1085d 0xd1c0058e0f800e 0x15d432f8c3b0b7a 0x197c2dd8be7045a) (w 0x242a2bacbe7045a 0x16ee0038ad311b2 0x16e62dd8c3b0b71 0x20543c8884f07dd)) (q (w 0x31b441b45bb8e42 0x15c42b5884310ae 0x346108a26902b 0x15d40038be70b72) (w 0xcc5ea48378cbe 0x15d45f385b9106e 0x2e9c1d245758cbe 0x1c00481a90e1a)))) (q (q (q (w 0x2d722dccbaf064a 0xfba41bc5b90156 0x1c646b488070f0e 0x15c00380090352) (w 0x197432f8837102a 0x6bc48787208e33 0x243c2dd47879cc6 0x202c1f7871a8b77)) (q (w 0x1c643c385bb0f16 0x1c00481a900ae 0x197c5f38837102a 0x323438f45bb8cba) (w 0x256402b85bb0f32 0x205400380090352 0x16ee32f865d106e 0xab418e80350635))) (q (q (w 0x1c8a01ac5b90b76 0xbc49845b98112 0x270467385f48b77 0xd42ba865f000e) (w 0xc944ac83a4806b 0x96425b8e968aeb 0x192443288190f2a 0x192c7548b13074a)) (q (w 0x17d62ae843b067a 0x17d442081ad1099 0x197c00380090352 0x11d43638b0a8beb) (w 0x14dc4628bc90f6a 0x1d2c39587370e8e 0x157421d85f50e7e 0x205400380090352)))))) (q (q (q (q (q (w 0x17d66078e230cbe 0x217c3a2833d0f69 0x388c60785f510c6 0x15c00380090352) (w 0x339c2fd45f58cba 0x17d432f80071382 0x1c6629d81308beb 0x2946f647378ba2)) (q (w 0x20604089c08f0f 0x20403d842f1381 0x1c3c381bd0176 0xd4052803d0cbe) (w 0x29448985f50103 0x29468945f5806a 0x17d62fa80350f0f 0x201e5a5889d0069))) (q (q (w 0xaf406680ff0331 0x39c416e8b1d0d5e 0x20f440a83a105fe 0x1d1c1d2829b0f2a) (w 0x383c32e83a50536 0x201c19283470016 0xd5c00380090352 0x388c02b8ad30cbe)) (q (w 0x159a07fc5f50102 0x2f9c07f48078cba 0x15e42778c7e81ff 0x21143a1865d176a) (w 0x3fc0f581e91072 0x2042fa8ad30cbe 0x228a01ac0350f0e 0x33b410382111a2a)))) (q (q (q (w 0x2c7468e8dd08103 0x214c3ca87e91642 0xe9414d87471032 0x3fe19280570036) (w 0x17d64d38dd10e8d 0x2da23a1cd1d130d 0x1c00481a901fe 0xd468a80810dce)) (q (w 0x1e1e2d387a281ff 0x32dc0ce808f0039 0x1ccc3ec87751cd6 0xc943d1cab90fc6) (w 0x20400380090352 0x1f6601a8d1500ae 0x1c00487a30351 0x20468a8057006a))) (q (q (w 0x6740418b5c8f47 0xc940408035196e 0x196c2b347a38f46 0xc7c1d348378eda) (w 0x8440038e4f14f2 0x2a043d1431f8eda 0x388c68a80570536 0x1c00481a90102)) (q (w 0x17d43c38837063e 0x1c00481a90102 0x20dc18f80350dce 0x24615431f8f0e) (w 0x228c2dd83208beb 0x345418f85fd0b66 0x1e1e0408e230fb2 0x3a423d1cdbb108d))))) (q (q (q (q (w 0x375c07c8187194a 0x1e9c2b2865d02a6 0x10942228e2300ae 0x204c04180ab0382) (w 0x270455485150a22 0x259c5ab8923167a 0x17dc3c38b030246 0xc7e18f800d0012)) (q (w 0xc840f78e4104f5 0x259c4ac849d0aba 0x3fc58184ef0246 0x1eba24ec31f04da) (w 0xe9c21283cb0a3e 0x2d5c00689c1093a 0x3fc58185110246 0xc7c1368575063e))) (q (q (w 0x2cf418f80fe893b 0x3fe68a8057093a 0x6a43ff8b3d1161 0xc7c004800701fe) (w 0x3fc0408e2281ff 0x22cc5358b3a81ff 0xcfc01e80a507da 0xd146ee431f8342)) (q (w 0x3dc1f2851a893b 0x81c01f8ac70076 0xcfc24e89910016 0x29401e831f1b9a) (w 0x46c07f81a1174e 0x9ac223818a8077 0xec711426b80fa 0xc7e60d84ea8077)))) (q (q (q (w 0x1a21f2c1a50dd1 0x226c213806f188a 0xf943bd40698142 0x2a042f780c480df) (w 0x15743208d5087cb 0x83c67e44278742 0x8b42df444796ee 0x190c747451b8b16)) (q (w 0x17d228fc3370676 0x27f43aa45758236 0x1d343b085eb0cd2 0x19142ce8ce9044a) (w 0x155431087570ec2 0x15544c5876a8b3b 0x1daa2cec76b0b3a 0x33c22cec59d14d2))) (q (q (w 0x8e445c889f1ab2 0x356444785628bd7 0xa5c33b81d90d2a 0x8e466885eb0522) (w 0x1f2c3e08ae88523 0xb6c0e380c90606 0xd941b181990546 0xa8e1bf8a810742)) (q (w 0x15ce63a85731701 0x2d645ad89bd1245 0x143424a89c68bd7 0x352c3bd4641878a) (w 0x13840c046438dc6 0x71c0e58c628d2b 0x2d641f58d028e9b 0x1e1e37e8c408eaf))))))))) (q (q (q (q (q (q (q (q (w 0x172c5d889110c0a 0xdfc5c685d3170e 0x1e1e48887868fb3 0x2ae41b181910615) (w 0x204e1bf8327055e 0x10ec48884750d91 0x17ca41bc813018a 0x2ec43ec86051bc6)) (q (w 0x2e3425b8b870b96 0x174c062843b06fe 0x1f642018a108fb3 0x230c2f9832b0876) (w 0x3141bf8b8d096e 0x1e7441b87d98ba6 0x2e3425b885b1042 0x1fb42e980c506fe))) (q (q (w 0x3472062c7ed1026 0x204e0ce8199010e 0x20de0e381cb0b95 0x151c674846b0845) (w 0x15a41cc6d90a76 0x2c846aa489d8506 0x230e684819c9167 0x12dc20184691c69)) (q (w 0x192432582e704b2 0x1e641d08cb1074a 0x200419e81bb103a 0x2a0246cc7490a0e) (w 0x2ae2489c8010376 0xa34149837f12f2 0x6ec42b82391226 0x1d2462487b91002)))) (q (q (q (w 0x199c1c38d2a9227 0xa4c2fd85d113fa 0x15745a983a10a02 0x219442b87991962) (w 0x6ec3dc832d114a 0x1d24425853b1002 0x6ec4d949239226 0x2d02498c84b1002)) (q (w 0xdec12a87eb19ae 0xc9419a84710a16 0x20743cc88a5118a 0x20040dd87b910ae) (w 0x141c43485050a02 0xbbc48582d68a03 0x272432b821514e2 0x2840ee42d79b8a))) (q (q (w 0x1da403b8c8b0176 0x207c55c898f0fd6 0xd1c5da89971002 0x2fec02482d7064a) (w 0x1d64581850110ca 0x305c283883f10d2 0x1d240dd893109de 0x248c3e989131002)) (q (w 0x26cc4fe8bdc8a03 0xe9452482930376 0x215c40e8799064a 0x141640081bb0f72) (w 0x9543f58cd704ed 0x24c640087b906f6 0x2f742ae85371359 0x24c41d1495988d2))))) (q (q (q (q (w 0x24c640087b9051a 0x19fc19a89fd1491 0x207442b89590f32 0x212c23485051262) (w 0x20c42f488d910d2 0x244c49187d30a02 0x141640087490376 0x361a489c2931c89)) (q (w 0x140441889130a0a 0x20043a481bb0f72 0x215c3cc871e8a03 0x200439282990376) (w 0x6ee28087490f72 0x34740cc8e7b19b9 0xdec630821b0cee 0x2314170865f0fd6))) (q (q (w 0x2d3404a808f114a 0x1e64646829b103a 0x14063dc880110ae 0x272282c8a10331) (w 0x20fc1d388e90812 0x3ec084810b0fa6 0x6ec64681630332 0x10c05f471f9096)) (q (w 0x1b2403c84ad0796 0x1da40de8475017a 0x216442b881d0712 0x11c446281bb103e) (w 0xe264008c8d0f72 0x2bdc28584b51439 0xcec4d9853b0802 0xb84238838903b2)))) (q (q (q (w 0x19f442588a5118a 0x1c7c6ac8095011e 0x20c04d88310a02 0xa6c40e8b4d0bd2) (w 0x1ee44008857191a 0x58c28243898f32 0x23c67b8c488a03 0x212c24886e1000a)) (q (w 0x1ee442b881d0f32 0x12c429d8801191a 0x136426a810b021e 0x157423283cd136a) (w 0x24546d04505991a 0x1b74440871f9d4e 0x14ec4258d05084a 0x20fc1f583ed10c2))) (q (q (w 0x207c42c855d0a0a 0xf342318c8d0f72 0xe2443281bb08ca 0x218438f86dc8a0b) (w 0xf343dc83eb07da 0x16440408da087db 0x17f45bf886111da 0x20fc27b8869132e)) (q (w 0xf343dc8d0507da 0x20627781bb08ca 0x2f403c806b085d 0x14ac0ae8769037a) (w 0x1414040884b0a76 0x21940dd8463082a 0x76c4b240818712 0x52c05a80b3064a)))))) (q (q (q (q (q (w 0x1fac3b481bd01d2 0x1b740dd88b7166e 0x67407d80a1014a 0x200464680810106) (w 0x2cc549818687db 0x6f4074814b17f2 0x1da470b8c488a0b 0x21641f6884b0a0a)) (q (w 0x29436e81bb103e 0x5540ce80fb0142 0x323404080830336 0x323427789b087db) (w 0x349c19287928a0b 0x6240c383770166 0x14143b481bd01d2 0xfb4277855d0a6a))) (q (q (w 0x66c36e80fb02aa 0x20c05280a1033a 0x200464681bb0102 0x8c407b8af48103) (w 0x1dc5da803f0692 0xf401880c1093a 0x329a018c1bb037a 0xc405f43ed837a)) (q (w 0x6f407481430dba 0x12b41e540318376 0x52459180430d8e 0xddc6938325066e) (w 0xfb403580310312 0x145c41f886912d2 0x207c42c8c5b1102 0x20745a68b9901f6)))) (q (q (q (w 0x66c0aa88570f32 0x6ec0de87b90136 0x204418846b08d2 0x2004646855d0a6a) (w 0x62419281da8063 0x1145da41db829a 0x3041e5803300ee 0x216401e8ba3017e)) (q (w 0x1132022c1bd103e 0x1041e58bb50bc2 0x2f406080610086 0x3d402286dd00d6) (w 0xc40ed80e901ee 0x207c42c855d0a6a 0x2e6407d838910ca 0x20c404d819b02aa))) (q (q (w 0x200464687b90102 0x1d2018c1bb037a 0xf2c5da826b0306 0x17c03080430082) (w 0x1b7403580bd0182 0x3a407b80f5008a 0x1160de881f10b2 0x27f466784ad0d91)) (q (w 0xe84235837708d2 0x5340ed83251526 0xc4277804517f2 0x6ec40f8859037a) (w 0x2e6407d838910ca 0x1e6440e8b4d0526 0x26c0cd815510ae 0x32343dc80811062))))) (q (q (q (q (w 0x385c62640319002 0x66c018876902ba 0x1ee404088310136 0x1e641f74031991a) (w 0x32343dc8857103a 0xc601887251002 0x1042022c4151349 0xc2040c03116fa)) (q (w 0xc412380811202 0x3ec42880308103 0x6f40438724817f 0x25540c38c171336) (w 0x26342208445095e 0x230c20a842f0bae 0x20c42b879908c6 0x26cc200819d009a))) (q (q (w 0x664425815d0ed2 0x266c6cc4183991a 0x20c404b84690efe 0x26cc29d84010306) (w 0x13442b87991096 0x197c6468199033a 0x36c06180bf0466 0x3ec04086dd01a6)) (q (w 0x2060188bf3191a 0x105405fcb0f0b99 0x36e39280a708c6 0xc941978e7d0fa5) (w 0x1fac1bf80310742 0xb0404888168307 0x31a4184883105ba 0x43408480831afe)))) (q (q (q (w 0x20743cc81990336 0x35bc0b38ae48377 0x11920edc357103a 0xbf2135c2890992) (w 0x20c0cd42c1869e 0xfb61a6831c8713 0x1116243810b1bc1 0x23b423180671841)) (q (w 0x141662a8bdc80cf 0x27f45c682e30741 0x1344724471f9222 0xe406a44d1991a) (w 0x1d262758b4f0642 0x219423885d314b1 0x15542008857103a 0x17ec30f8a188ed3))) (q (q (w 0x32341d283250cae 0x18ec3b4855509de 0x20fc3a487d28ed3 0x1da443484f719a6) (w 0xe94192803109de 0x323454087eb0102 0x2044d98ae48103 0x2066468a810fd6)) (q (w 0x10541e68451190d 0x336c52c855c88a3 0xa7c23b847303b2 0x2bf405382d90e4a) (w 0x7bc10c82830512 0x323442b881d0f32 0x17ec2e88bfb0c76 0x31323a4c0810062))))))) (q (q (q (q (q (q (w 0x1b242688b151366 0x1c9425684730ede 0xe240538aed004e 0x117423284431c92) (w 0x1d242c083cd07f6 0x215c40e8799089e 0x17ec646881f10b2 0x17f42c8899710c2)) (q (w 0x127c66044d18062 0x3ec27584ed09de 0x27c05186dd033a 0x20fc05f8c8d0062) (w 0xf3422883d508aa 0x17ec2e8899710c2 0x134420888310062 0x9643548dfc817f))) (q (q (w 0x9455b866f0cfa 0x30c0cd819d00aa 0x2bf405182d90dba 0xa0c60c828908b2) (w 0x15f40f782191afe 0x104423780bf0b02 0x21842c884d11062 0x2fec4cb85fb0bfa)) (q (w 0x9b442b881d0f32 0x2fe0188081191a 0x263c55c841b0d0d 0x20743cc832f021a) (w 0x2afa208c055191a 0x1f4c06a8183041a 0x66c0ce8a570822 0x20c436e84590186)))) (q (q (q (w 0xc4053809f0146 0x20c05f8869191a 0x1b1c27f855c8823 0x11dc23981d919b6) (w 0x134658b8c89053e 0x82e105820d01a9 0x16040ed81bb10c1 0x9643558223021a)) (q (w 0x2ae41d0830d0fd6 0x82c3e9832f117e 0x9b4208828903de 0x1c9458b80310bd2) (w 0x20405f886909a2 0x1e6440e8857191a 0x66c02786a48377 0x42433281db0b9a))) (q (q (w 0x191c45f830d021a 0x96435582230432 0xcbc55c83a10fd6 0x9b442b881d0f32) (w 0x76e6468b170062 0x236408b8abf0305 0x28c41886dd01aa 0x82c60c8289014e)) (q (w 0x6ec22881db0fa6 0x2fc43484d10e4a 0x215c40e87990bd2 0x2fe0408c8d0062) (w 0x11e42f780db1061 0x20405f886508da 0xc2a018c8010062 0x2060cc83a106b6))))) (q (q (q (q (w 0x30da05fc63f0741 0x39f41418bd9045a 0x281c3fb40db841a 0x8342fd851a8307) (w 0x6ee3d28e7d0ace 0x2f1422c8ea71781 0x34a41e6820d0fe6 0x28d43fa41db8f4a)) (q (w 0x76c0538b590e26 0x6ec1a686510e6a 0x2ddc04188cf041a 0x7743d28e7d0ace) (w 0x17c5bb8c31049a 0x1e942b3820d0fe2 0xdbc3d2820d0512 0x197c27e81828377))) (q (q (w 0xd143fa88030e6a 0x91c5df8abd068e 0x45c4b541838fe2 0x30640edc24d03ba) (w 0xdc4e981830fe2 0xf340dd88db1926 0x83401885671a52 0x29c5b841838f4a)) (q (w 0x20c55e8bc5033a 0xd3439a82891832 0xdc07d820d0fe2 0x6ec6498d2911b6) (w 0xde0c187a50ace 0x45c3fa8a350e69 0xdc14141838242 0x236a01bc7a5041a)))) (q (q (q (w 0x2a43bd82cf0306 0x60e3d280370156 0x36a0ddc02f1b91 0x60c0dd88db0c2e) (w 0x1e9410680370e26 0x23bc0198dc881b7 0x60c3d2820d01b6 0x1e9410682890e26)) (q (w 0x60e1068d3481b7 0x76a06dc7a501b6 0x348c3ff41bb8cba 0x6ec1a38afd13e2) (w 0x157c46d82331cfa 0x1dec1678abd178a 0x1fc41418c19006e 0x28041068289014e))) (q (q (w 0x78206dc7a501b6 0xdc73e80db0cba 0x30540cc40db8f4a 0x76e32d80308377) (w 0x2a02116c65d0061 0x39f2208c2a7035e 0x28ec55c4451864a 0x15844be461786fe)) (q (w 0x1b762ad8afe8cb7 0x238a392c5590a55 0x2ec229cc5370a72 0xad41484749856e) (w 0xa460fb82b7055e 0x1f42157c1b10e4d 0x3532083c747020e 0xf3452642b58dde)))))) (q (q (q (q (q (w 0x185630a84e68ed3 0x160a3ccc5911859 0x351c0cd47a58ed2 0x69c3b547b982aa) (w 0x1ee60b787b90fa7 0x1fae6c980391249 0x302c1e689a91325 0x218c2fe88670ac2)) (q (w 0xa0c0f782050456 0xbd2115c65d0062 0x20062bd822b191e 0x1c9c0d187ad0ed5) (w 0x213442e8083014e 0x200414381a38cbe 0x44442848018456 0xfac1c788410fa6))) (q (q (w 0x8ac4a7846518ba 0xda464987d50346 0x205e40088630456 0x21040888daf10a1) (w 0x1f545a280e51346 0x218c40b8c8f06ea 0x3c00488231002 0x27a442048018f72)) (q (w 0x3943ea82f51346 0x208c15682cb168a 0x205e192800f0012 0xbc462e81a3129d) (w 0x8ac400881706ea 0x1fac37541a38f72 0x2a474288628457 0x118c20a898c8f73)))) (q (q (q (w 0x11941f58841090a 0x2a414581ef0f72 0x197442680310456 0x182a0d1c1a30cbe) (w 0x106c2e4877f0cc6 0xf644f586c28457 0x173c11f86a50d46 0x14c4d2428b8836)) (q (w 0x8ac24584830516 0x173c2e485d70bb2 0x197c2b0884d0836 0x2084431865d0062) (w 0x20cc136835710b6 0x27c375422b8346 0x12bc2ae428b8146 0x19bc29c88e30efe))) (q (q (w 0x11640cd802702ce 0x20c0ce846b08d2 0x106c3ce885b1042 0x30c419865f109a) (w 0x36bc62587270516 0x198e5eb80308517 0xc641a483451939 0x4143ea874b0596)) (q (w 0xb2e07d885d0222 0x1b243b587d302ad 0x219c073859501d2 0x18342ff847d0966) (w 0x15f418385910c22 0x208404183cd0b06 0x2ac375879d10b6 0x40c3a580fb0152))))) (q (q (q (q (w 0x2a8c3ea837308ba 0x172c21c85d1082a 0x218c01885610b9e 0x1bac165884116b2) (w 0x9fc12080a90156 0x68c119865d0ace 0xa2c0d1836f0516 0x55c157819c82af)) (q (w 0x55e041828b014e 0x3bc0c2807f165d 0x38640f3816f071e 0x39943ff407f8342) (w 0x22a45bd83a28517 0x14a2157c7e90ffe 0x14aa165c3631452 0x36ec3ee431988a6))) (q (q (w 0x2c9a21ccd2f104e 0x58c22245ff890a 0x19764db87fe888b 0x1a8e2158a931ca9) (w 0xc2393c09b1009 0x187401846338c66 0x18de30086368c3b 0xb522b3c6010acd)) (q (w 0x180425442d58c02 0x125624a80308953 0x129224dc49b0061 0x180425544a58c02) (w 0x128e25180308957 0x1982250c4a10061 0x180416946618c02 0x18c6318803085a7)))) (q (q (q (w 0x2602167c2cf0061 0x1804525474b8c02 0x1ee650180308ed7 0x30a23e9c6011515) (w 0x18043ac47eb8c02 0x20063008a9c8eb3 0x2dca40bc6011585 0x1804557481d8c02)) (q (w 0x20863008a1a903f 0x31ba418c60118f1 0x180472c483f8c02 0x21463008b829097) (w 0x39b23d8c6010f61 0x18046b348578c02 0x21863008b3e90b3 0x382220bc601082d))) (q (q (w 0x18041d348658c02 0xd563008354874f 0xc230dc6010c35 0x18041d644498892) (w 0x21a63008a90875b 0x3042450c6011801 0x180463b48b78c02 0x4e609c80309187)) (q (w 0x326246cc60113bd 0x180425e48ef8c02 0x24463008d24897b 0x1e9a489c6011411) (w 0x54c01847a78c02 0xb1e163803082a7 0x193a261c4c30061 0x180440a464f8c02)))))))) (q (q (q (q (q (q (w 0x17d630085f4902b 0xb5a2bac6010ae9 0x30bc01842d78c02 0x1e263008788922b) (w 0xda320c6410061 0x180411340378c02 0xc66f98030844f 0x23f2300c8a90fd1)) (q (w 0x145430a48a9837a 0xd3446f891b023e 0x23f62358a168c2b 0xe8248dc54317f9) (w 0x13bc3254923865a 0x24c60318d84924b 0x20b24b2c6b70f89 0x32a42e549679712))) (q (q (w 0x13dc42649698d6e 0x8cc2e8896892d7 0xdfc302866892f3 0x158473a87fd1762) (w 0x17444bc865f0b96 0x174411989670466 0x25e61bf86688c0b 0x92402f820d0511)) (q (w 0x3bc0c6497d84c6 0x26a619786469303 0x1d263f687490fa9 0x188432389791269) (w 0x250440147498e92 0x1d243eb87bf056e 0x11f44cb85fd0b22 0x179c2f2853312fa)))) (q (q (q (w 0x298411985d10cc2 0x1d2613180630c0a 0x25e63ee86b70fc1 0xadc4bec111061d) (w 0x13bc6d2855c935b 0x4c44dd866c936f 0x26ee5f18da51b1e 0x26dc27389bd81f6)) (q (w 0x2f924dbc4a917c6 0x63407a89950342 0x2bf432f89b70316 0x2d542c58bc50b56) (w 0x159c2e887a90426 0x18c00780070c0a 0x91c1b5805f00b2 0x179449783c90bce))) (q (q (w 0x26ea109c2630e92 0x325463580fb1b02 0x18c2e88577068a 0xdbc1b5865f00b2) (w 0x24bc1e185e7048e 0x159c10989ab15fa 0x98c3a485e50c0a 0x2ec6d2853c868b)) (q (w 0x159c4d58049181e 0x14f44de84068a7b 0x315a203c65f0ba2 0x36041a382d709c2) (w 0xb5e4d585a715b6 0x1640318345080d 0x12a42f3836b00be 0xb5c007865f0792))))) (q (q (q (q (w 0xf0c10989ab15fa 0x91c13185e5125e 0x159c30280070e92 0x9f42c38aee85af) (w 0x15c0f785fd0176 0x3d417980490636 0x26ac57e82d7031a 0x24bc2f283c30426)) (q (w 0xdac1b782470bce 0x18c02c805f0e92 0x159c1318233000e 0x1a3c43440598c0a) (w 0x17445f186670262 0x73c4c089970cbe 0x16ac57e83bf17b2 0x18142b3824b0bfa))) (q (q (w 0x179c497844b0bca 0x164126837306d6 0x1adc426405984c6 0x1fcc35d875480bf) (w 0x150c35b875a80c7 0x25e40318e2b0cda 0xbc42f382f31262 0x93412481e115fa)) (q (w 0x16411681db04c6 0xd92031c5d10466 0x1f843af83851946 0xbc4179893100c6) (w 0x92411981e115fa 0x76c131824d0bce 0x30d2031c059045a 0x9241268e9f1cfa)))) (q (q (q (w 0x78613185e5045a 0x13bc07d84eb0dcd 0x1bb4325830d0e02 0x158c2c881ef1662) (w 0x2dac2bd85fd1862 0x202c42187c90b96 0x179412482330ba2 0x76c131892f0866)) (q (w 0x16403181e1045a 0x3ec5e7861c8427 0x2594184830d055a 0x191c325861f09de) (w 0x2cc42c2800f03b6 0x17442c88c1903de 0x8b412682490466 0x784131892f0792))) (q (q (w 0x17f4109805900c6 0x9245b582630bca 0x16411682630bca 0x174435b8db680c7) (w 0x18c19281e10466 0xcbc3fb421380b2 0xc940f082130f92 0x18e02c81db00c6)) (q (w 0x1744031805f1065 0x17e02c81db0466 0x4e4031c56502a5 0x17944cb805e83c3) (w 0x85c618421384c6 0x78412680070426 0x8b41248bfb15fa 0x76c13185e500be)))))) (q (q (q (q (q (w 0x2b3c45d405980b2 0x2cdc3b2405f879a 0x260403f8213959e 0x112c2f38bfb15fa) (w 0x73c0538083079a 0x132c02f836b06e6 0x16441e189c111da 0x8b412584630bfa)) (q (w 0x1174622824d0cbe 0x98c49783bf0886 0xccc492424980b2 0x36406980e909ce) (w 0x55c5d38213031a 0x132c55e805f0492 0x112c1e185e711da 0x29c041845d079a))) (q (q (w 0xefc4e081cf04fe 0xdac116865f06e6 0x17f42c8824d06de 0x3114125844308c6) (w 0x17e1318059125e 0x1d7407d88db1cdd 0x371a109cb37033a 0x84c0ce80fb11b6)) (q (w 0x325c57e898100fe 0xdbc2b3805f0eae 0xdcc32f822d06d6 0x92c04180a7039e) (w 0x311423189c1049a 0x24bc1df84430896 0x179402c82630bce 0x4dc2f9405984c6)))) (q (q (q (w 0x2aa455d86e080bf 0x139a03fc6e7091a 0x38543de413790ca 0x12145d042138fce) (w 0x98e23a8afa8493 0xb5e3df82b71225 0xd163fe8e150f7d 0x1d1c3e8832d1935)) (q (w 0xadc66e436f8ffe 0x1f3c6558afe870b 0x13bc0d389b0877f 0x14469844078ea2) (w 0x19bc0b3819b0897 0x43c2ae83fb0a72 0x1efa254c72f0216 0x50c05c453d8366))) (q (q (w 0x13bc29e89b28ac7 0x1b9a2bbc65f0f92 0x182c520855f0f62 0x19fc36686c90962) (w 0x1f141d1837b0d1a 0x220c23685f10f9e 0x1f043b887cb0fa2 0x13bc2ae843b0f7a)) (q (w 0x18fc19d83370806 0x188432245858faa 0x17c627787d50bcf 0x1b241bd8a0b0749) (w 0x188c31280bf0c7e 0x19242fe8584817f 0x17c42c88403017e 0x1efc0d9855d0876))))) (q (q (q (q (w 0x1f043b887cb0faa 0x2fe2bb87bd09de 0x2ae22c2c1a10181 0x117a2f8c7bd0a7a) (w 0x17ec598892f0886 0x181605382890bfa 0x3982312c77f024d 0x18fe0068013002e)) (q (w 0x358a121c2431a1d 0x177c33646bb8526 0xc2c67d83088bbf 0x340098e608ddb) (w 0x1d2600b8e0a8e03 0x1efa00cc1b10031 0x1e8429e87579a96 0x2bc23adc65f0f7a))) (q (q (w 0x1dca3aec7a91122 0x1374351853302e2 0x27042b3875d1182 0xf0c2a6842508ba) (w 0x1d7620387cd0f86 0x2aa43ea8c7d1709 0x1d7e27787cd0f86 0x10544a9865f1959)) (q (w 0x1d743e7875f12ae 0x1bcc521475d84da 0x19142018a628ebf 0x31f42ae843b0a8a) (w 0x1f2c2bd87a90faa 0x1f44277853d0f82 0x1f443ae880b8ace 0xd745c6475d84da)))) (q (q (w 0x264c2e68603130e 0x1dcc0b88533082a 0x174c2bd8d071482 0x238c36084790e1e) (w 0x1f2c21d854508ea 0x1cc4554813b0f82 0x197c3de86a30a2e 0x1f0c3e683cb0972)) (w 0x13bc2ae8535080e 0x301c44f0a7a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,34458149404667973535653902),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413281),(14,16617134962784302054722305859055173642),(21,126455515504777),(24,1121515066619011186),(26,963884132261617799),(27,1040432126954569774),(29,113811735502881),(31,6752269527285920596103),(34,13623844890),(35,128102769434758),(43,1425454),(44,1941675),(47,2434168959531839468935591106019362),(49,9187514496480701751410),(51,569518312424582741827056156806),(52,113813211979915),(54,1121499123834839191),(55,702641815480746017),(56,9187505472239016763564),(58,8892321548159524642955),(63,22747161811312141194631152268229247545600039731218),(64,2398342472750273396758),(78,1117024664419754118),(90,65288783350142316842197135),(91,78074721927201),(95,1117012016814252086),(98,9150422796068910014519),(106,126456119214201),(109,127005874454574),(112,9150621008333282427014),(127,136903090692231),(131,8855256894083166822423),(138,118477903405421912725274630),(147,1597518),(148,117659959230615),(149,1026919683100868776),(152,66528171884636),(153,960678044181140017559575461905),(155,65289927196911817687482483),(156,9187564043223428407410),(157,14362787926),(159,1080949679992471584),(160,6826015967335553310860),(162,120408805597319),(169,9187496482082192269426),(171,1116995523670302840),(175,968324503526703130),(181,1080977165501472815),(187,136904768463029),(190,981886983751221391),(192,9187523502580377649304),(193,127005875363855),(209,9150517408498885935224),(212,7896138809285666750528),(214,6107619353),(218,8855364982675931365464),(219,292766414593564689),(220,508956790034489376),(221,122516108784774659316484582098370105065478),(223,684626867483926664),(225,80273610948643),(230,873790146729820294),(231,873792345753075846),(232,873796743799586950),(233,124804368777350),(234,13282196227155414196269),(236,14905419600110310195234),(237,1794162),(238,873793445264703622),(239,873797843311214726),(240,9187564036076602826866),(246,8412526041763293757582),(249,517970588103991338),(251,30225580726326076968919074),(255,10847144907794660253702),(256,10847144912192706764806),(261,100617059360889),(265,69520097636354958578630703),(266,1035923583082487942),(267,1035927981128999046),(272,1747451636638826513),(275,127006881923187),(276,986374640459890721),(277,9150620991290315456632),(278,1532018),(279,131951059927073),(287,10994520702001000833034),(289,113811198943371),(292,517963990832963639),(293,95669055742090),(294,102266125508746),(295,102266259726474),(302,1115127105272572548936901141727482351823437830),(305,279804675123336585552798818338),(306,66497783078335928956305556),(309,1085481321865011342),(325,1080930438740443196),(328,34155844050198030786617378),(334,62125561430033),(337,6714907609243796586513),(341,2271877482961575959455378239143952),(343,1080966175620202544),(346,117270232225656509930209318),(350,11289668611578937106450),(351,11289920813158069854226),(352,75264635128894884081246356),(355,616564567832022154393968590962),(357,4243165518150721036314),(358,136904701403248),(359,100617327632498),(360,837769598330101906),(361,837769598330101875),(362,819754100241612915),(363,8486321992817967628347),(370,8855238887383789076534),(378,1035927981598785704),(396,414381198798962703),(399,69521204589650608743833750),(409,136351656902713),(415,1876001),(416,614054529363309102598229131288),(418,8486321992267473616943),(425,69822624243666292723646496),(426,569518312461471699435135221875),(428,19647221532263342242340896),(439,72542264476330953554747414),(440,4685452039657519251372295651008530),(450,517946396431999002),(452,9596829722),(454,1035913683047817277),(463,2332724718724998253256490438705158),(467,8043748803866770071667),(468,63228026216527),(470,75264487744115471537471603),(475,8560329705974532849870),(477,14794739153262386675778),(478,66528171843634),(479,569517102317923747472431767606),(483,1121528812863561843),(487,43433863626774),(494,12027664488512367419398),(495,12027736546106405347334),(498,508957339790303264),(502,1121496924475826326),(503,30225580753343275612766225),(505,963883583378350214),(506,1035941177416278150),(507,1035945575932575944),(515,119309226704950),(516,9187559539076192723097),(518,1121523313022992438),(519,4624936620792319960538468557439124),(520,62126769528849),(521,128101225529400),(523,981902925864427635),(526,2028466290842674116885172300431366),(529,12175256455500821782538),(531,4464526447035571208224),(534,113263389532298),(535,119860459298954),(536,119860593516682),(538,802893),(540,65894058065260926329946138),(542,56631425966121),(546,50033618182163),(547,9150666051479267565703),(548,995415378846400626),(549,4243161012349788348427),(552,127005875363897),(560,113813011087375),(575,53881036300299),(582,12470404365078758055954),(583,12470512451469814947858),(584,12470512453668838203410),(586,118211795902578),(589,117112149532786),(590,55315034689386229911437448),(592,118211661160562),(593,120410684416114),(594,981902380739747955),(595,981902380739747986),(596,2332724719934108589850905001869344),(597,981902380672106611),(605,720660062750736519),(606,9187460449436949430387),(609,968387731620257906),(611,69823878784447326914625678),(612,132504507302055),(615,14497276099),(616,299611715087815370900712456209),(617,409875400148508698),(624,119310837670039),(626,8486488680436113793171),(640,50032745381907),(642,2028461336664185536115473922473990),(645,89804983568082739536354086099199807894533472874938400),(651,9187505488733100589209),(652,1121523314298642585),(653,9150666051479267647654),(655,164715941687832997718625112885712858325026),(658,4243192539749491818523),(668,14315123812294747291714),(670,12214255649),(677,66196547657538609962229900),(680,14630469665),(681,932353984919879819),(689,65590129361329886120231052),(690,1884387),(691,1859699),(697,75264524642111064458494120),(698,6863013050369298194547),(699,119309562462262),(700,16711983320),(706,79723989368865),(710,1049465170840576134),(717,544992186337779753),(718,1116978477213294620),(719,544997684566941737),(720,13282160193960348811304),(721,132505983983810),(722,15053083657681976754216),(727,927844335696650318),(730,8523368657784718016706),(731,13893132430),(732,1080943082922696719),(733,13892771975),(734,1117020816129196200),(735,9150666051479267508390),(736,66528171491357),(749,6751801097942783492122),(750,98414076256354),(751,50582702751789),(753,1049465720663236750),(754,16108069036),(755,66528171851864),(757,69823804979453883109982376),(760,837769590611574838),(762,6863013050369096867955),(763,1974501),(764,7637591620890867195930),(767,544998783407841367),(768,1080966175620202557),(769,338959623354018030801555221773783023886390),(770,8892262988718173159569),(777,13086498841),(778,1121514517198987417),(779,9187451376808766169120),(780,1080983763511009339),(781,8523413677836462268531),(782,1099002567986659442),(786,107208558469202),(790,1035949424760234190),(791,13724918087124272185396),(792,136905641074802),(793,136905640812658),(795,134704402956403),(796,136355885252788),(798,594280738807008908822534692914),(799,1597473),(800,9187514494833447780466),(801,72540936247717693487439904),(807,616566985868173862585851461747),(813,517976086467534927),(814,8855473049821910712384),(816,14631256179),(817,8486470661086043594866),(823,14351864145614343323654),(824,120410415939723),(825,14499438098204019736582),(826,120410416210059),(827,14315123789751604543522),(828,2312442300355490579888528234397714),(829,14942159955973048975366),(830,15089733908562725388294),(831,15089887040847405711394),(832,7718191139),(833,277330306866150144393750085666),(834,65288783476248604570755222),(835,1825580289944514897476308764278790),(836,3318043),(837,3350811),(838,14499591230488700059682),(839,1117012564825276495),(840,14794739135668052885538),(841,14499591248083033849922),(842,616564264862611900152912478359),(843,614090803558139176332473483398),(844,3186983),(847,3350823),(848,247605539200129040543652315146),(849,564566854351322172346376364171),(850,163425616307353245215308726278),(851,3350827),(853,2271877479334687806636249575604240),(854,56825417187133271686398026),(855,3186995),(858,3350835),(859,59379735453738),(861,1338197175528056898270826382047299242083794978),(862,1035908187906162790),(863,2028471242300489109506482273075206),(864,3187015),(865,14647165200672710262850),(866,3219787),(867,14942313105852063088706),(868,15052993570294320398402),(869,3285329),(871,3318087),(873,3187019),(874,3318099),(875,12212194965348715659298),(878,463918595676839958),(879,3187027),(881,1080944184179867760),(883,14362820694),(884,702641815480746012),(885,1116972981198831736),(886,88859811129698100147765288),(891,7896138818633998917771),(893,297140974714950986839901093940),(895,616566985167044446154762027066),(896,13087424545),(897,3357699279667998572614),(901,9150670554527864258702),(902,131951059410991),(907,16107815056),(908,66528171884635),(911,1012669107979486753800077983776),(914,50032745390106),(915,113262784274447),(918,684627416971264024),(919,517963990832963606),(923,130300249006171),(926,85232590958001442349342730),(929,963143647135838420857589538822),(932,564565645203929936007949082760),(933,1121523865061326963),(934,6107553827),(935,824242854582894678),(939,6715123782027386937376),(940,9187460451637516640371),(941,986388385630134326),(942,542283329070482418915915251759),(943,122105972415622520628772936),(945,810742502202245148),(948,113808983547975),(949,8043753311868605218931),(950,1040455772629557383),(951,247614002861602096447494873094),(953,819735405792378934),(955,837749804301860922),(957,80273610948672),(959,50583642456143),(960,16175046861),(962,927821796849270862),(963,19940732411275647949252554162543403042),(964,950359589014364275),(966,981864992377716826),(969,55616380669045303061651592),(971,2454431560583041301546289728946210),(972,128100822999078),(973,1121528812595151042),(975,981851246938292284),(977,69521277867660214989611040),(978,7637591614294267093030),(979,981904029939548275),(980,9187564043226314096814),(981,1040449725315375251),(982,8412566580757211185309),(983,1080980472493310064),(984,74962256293718162583183475),(985,1121523315976560841),(986,4464621020978478514208),(987,954879131560116373),(988,9187564043225643262066),(989,118761685377159),(995,517963990765789210),(1001,8523377665534265466995),(1004,19940712096666908263757180505124372514),(1007,1117010367815032890),(1013,9187519000082476769395),(1015,66528171802674),(1021,1080966727188471920),(1024,6863013045421294633075),(1027,1859771),(1029,69823472789423622196166710),(1033,117570471193471488761184273),(1034,119861129666661),(1035,134704403030131),(1038,569508639874179046496250486899),(1039,1121523865396904051),(1040,75264487744095128156168307),(1045,927840490828922958),(1048,1080930438875078768),(1051,884771),(1052,15052993575242055565322),(1055,9150395803062139527283),(1061,9150665987699942031416),(1064,616566683599636299254683041907),(1067,9150666050922062151730),(1068,6863017558368448749683),(1072,1035891140911956006),(1074,7785363769252576936051),(1076,1117005965138223182),(1077,873791796601307182),(1078,136355549659256),(1079,945858186396508249),(1080,14831779872),(1081,132498869510186),(1082,35738087710746),(1083,14832836640),(1084,50031738748950),(1085,761196308224680076),(1086,113813010899089),(1087,2109625644654627951987072470450248),(1088,8412692696941886718105),(1089,544999334170386520),(1090,1035947773545725979),(1091,1035945575864393792),(1092,594245071879327059109264850984),(1093,968389932254576791),(1094,13892149319),(1095,463901001343385614),(1096,127008023109834),(1097,74962256293719262832951494),(1098,118211393167499),(1099,544992183451983894),(1100,68916594069877852527411339),(1101,13892804747),(1102,11409866798),(1103,463901001410535466),(1104,569518312498392242719450267763),(1105,1035941725427007655),(1106,508942495779250208),(1107,113813010628679),(1108,542279700448223087761007190156),(1109,13892698183),(1110,16107307072),(1111,6789226010846232313882),(1112,9664602176),(1113,136123914217843325402955460236763042357254),(1114,50031738748942),(1115,69823362217046124174385267),(1116,32438814629902),(1118,282280554095039643588122443794),(1119,544971292731129894),(1120,1035948325181448397),(1121,134704335847539),(1122,508942496047685664),(1123,66527701721141),(1124,109962371203209),(1125,544997684231733304),(1126,3691192334),(1127,1044962122311065775),(1128,1121523864993988761),(1129,963850593868234838),(1130,14563368992),(1131,707150362641645626),(1132,8486484176280622727218),(1133,1040432131183337622),(1134,1117010367546597430),(1135,1121530462063755417),(1136,2434136759790973803798492227059736),(1137,14315123807345938333762),(1138,7932924192900087103622),(1139,14430003350),(1140,127008023109774),(1141,132498064162854),(1142,1035945575462789254),(1143,1121523862913581171),(1144,1085494518420791503),(1145,35737349390365),(1146,102810176348224),(1147,15503745190),(1148,544997684231585830),(1149,132502359269479),(1150,284756435575738609517805649926),(1151,8043600134497370824774),(1152,113812004266123),(1153,972895731307700371),(1154,118211795427475),(1155,282280555275775397087943393303),(1156,1035930179346415643),(1157,1121499123901980838),(1158,842274297670213779),(1159,517970588104056882),(1160,69521278372140892583215154),(1161,1035891693687668786),(1162,968391028141899890),(1163,2312442301262406305528384630046738),(1164,32989308641306),(1165,50033080901658),(1166,9187577558973267247304),(1167,1974381),(1168,116010826260627),(1169,292766964819165209),(1171,119856432029786),(1172,1695939),(1173,8486484158686758821927),(1174,7969898772231695442056),(1175,15906472108),(1177,1121528812595069101),(1178,1116994974383554617),(1179,247607957051772772851671777286),(1180,32438747447310),(1181,13623984226),(1182,35738154885145),(1183,113810661818503),(1184,66528171671602),(1185,391856602652991513),(1186,1116994973847191595),(1187,66528171753532),(1188,463924642386993199),(1189,16107814929),(1190,118211393175753),(1191,103915594293390),(1192,517946946456313882),(1193,63228831416362),(1194,282280555275775397087943393298),(1196,123314123359377918959812633),(1197,1080943079768596527),(1198,7584055356),(1199,1040449725315760270),(1200,85766202433595),(1201,118211594215559),(1203,8486430078658799058986),(1204,8486484121854327513130),(1205,1117012560395837527),(1206,102258876735531),(1207,1338782651207984607975840436797446),(1208,116004383023174),(1209,126451555524672),(1210,8080642292017880490119),(1211,132502627704935),(1213,66497856761726133561598091),(1214,47832447205414),(1215,8486326530506415587462),(1217,100617461899411),(1218,8855270421928506237040),(1220,65289927079803932852248712),(1221,66528171720760),(1222,6107578442),(1223,35737886261277),(1224,6383294111765278867592),(1225,7584104522),(1226,7342560832395194515596),(1227,16712081639),(1228,932323194366025787),(1229,2028466291749516060052333485178886),(1230,960678044181140015910979174434),(1231,6107553821),(1232,32437740740630),(1233,1040449725517127830),(1234,6107512858),(1235,1080983769819512859),(1236,544999333566095415),(1237,1085494518957400233),(1238,517961789863288870),(1239,47832447057934),(1241,6107627552),(1242,48384350666807),(1244,2312442300960211771139970346336296),(1247,65894058047274018295693338),(1249,1121530462130856089),(1250,968389381894627475),(1251,8486475169637500305608),(1253,50031738896431),(1254,47832447057946),(1255,8043744299717789376590),(1256,13893156879),(1258,1121523315976364201),(1259,8560329705974331457736),(1260,1040455772629491847),(1261,616567892931419408538531381442),(1262,75264229494199290384801945),(1264,8486322008206566809616),(1265,891353100192596835057327996998),(1266,32887555829238513381268620384438596216240074252360),(1267,1121530461929537689),(1268,47832514355250),(1269,56631426097222),(1270,128101225758808),(1271,1040450275608510671),(1273,8486430115489485545514),(1274,119860660633798),(1275,1085481319180066914),(1276,66499000698578623949652111),(1277,123615875086320927827410954),(1278,15089887047995372142626),(1279,13892698187),(1282,16617114724944771795730637837180223498),(1283,517963990832963654),(1286,1026942225639629000),(1287,12507189738243388162054),(1289,2454453842597238586166346861051922),(1290,12175256455500821782571),(1291,2332724720236450689190755142156294),(1294,7785554012),(1295,522480784868335698),(1296,1040445325121503367),(1297,8486466158039527440518),(1298,7969961796231957798986),(1301,35737886392337),(1302,12482723873),(1303,8855274904079267315726),(1304,544759813907237043329574289551),(1305,8855405529915917942896),(1307,2068998919981883390543564107759622),(1308,1121523314097250473),(1310,1040455773166362759),(1311,50033081237518),(1312,98531217830747915955060808),(1313,108807788399861599707005000),(1314,7600900817820719300686),(1315,50583642431547),(1319,1085494518957662409),(1320,123615579938415747535069194),(1321,8855419003328787046479),(1322,16174129257),(1323,10133700622),(1324,2434171435411844410366175868420162),(1325,972895730301067417),(1326,34458149440711615975153682),(1327,102158438020457321854566470),(1330,1378133375638200343),(1331,102158511920029105136517204),(1332,66528171925596),(1334,7158178969948368552070),(1335,118761685434439),(1336,118761685672083),(1337,297137347494716231541116469282),(1338,8892371075658583056529),(1339,127008761258150),(1341,132499272261720),(1342,63475173277808086433841299),(1343,8855473083357954695207),(1344,35738087718944),(1345,69521389070625237620080840),(1346,463919145969926223),(1347,544986136809275424),(1348,968382784086392978),(1350,16175128777),(1351,118761684885527),(1353,8412710713539151020189),(1354,522480784196984851),(1355,1012665177679282912195445588002),(1356,66499000730108219589451930),(1357,8560329705972183711912),(1359,66526628208672),(1360,63229502742570),(1362,63227757641747),(1363,101709188136992),(1364,9187505488733838868674),(1365,6457126068525012877334),(1366,1040450275608289415),(1368,14563377184),(1369,8597218685024632193230),(1370,7969808679346279465096),(1371,29922832695026112912244742),(1372,35738087784480),(1374,532372856547274895651708911754),(1376,1044962122311327951),(1378,10402136086),(1379,65288746528717261354746001),(1380,972895730300936330),(1381,69822218379288215059660832),(1382,1040451924875927757),(1384,4243215057748501389391),(1386,981868287690743863),(1387,117570803266390011985125382),(1388,78621188775968),(1390,1121515068766748853),(1391,127007486197961),(1392,66528171925595),(1393,9187564044322335940742),(1395,64383048328715367900954771),(1396,16616688734915927710272063885044563986),(1397,8707854107418469433483),(1401,409875398806396960),(1402,1117020815256895700),(1403,15052993573043837698114),(1404,299616854756740847033538379810),(1406,130304208887976),(1407,463919145969901590),(1408,113261912653878),(1409,972895730905047175),(1410,131953610326070),(1411,131955221250102),(1412,5050914270840438401461761145094198),(1414,59379802398749),(1416,113813010899083),(1418,15089733922307694616582),(1419,66524815990816),(1420,50581561876533),(1421,50581897388064),(1422,117269494144196338226946082),(1423,14942272563556993163270),(1425,122105197422654854925770786),(1426,819754099772031030),(1428,113812741644303),(1429,96218408689799),(1430,932356186829086859),(1433,127005338452137),(1434,544755278406032920444406988938),(1436,517946396431958042),(1438,118211392708743),(1440,508942495175229478),(1441,8855274860648692310059),(1442,873796744135131270),(1443,7785111597),(1444,8486470663288824971398),(1445,109413756493959),(1446,247607957531392624566368206862),(1448,7158124910807975280774),(1450,8523413684433464967302),(1452,1040455773166624934),(1453,69823804979453883109982342),(1455,1080962878159519856),(1456,2089335797133173826439968242941962),(1457,884803),(1458,517946396499173414),(1459,74962256293718162583183510),(1462,13623902250),(1463,463903200903561263),(1466,118207567044679),(1467,127008760782983),(1468,66528171851832),(1469,1080949679992610849),(1470,96218677125259),(1471,132505044328590),(1472,1121528813870399654),(1476,63229167198250),(1477,1049465171377447046),(1478,7785553980),(1479,63779392774194),(1480,136905372827849),(1481,13825351744),(1482,131951059927119),(1483,981886983817396246),(1484,43433863675926),(1485,463901001410535438),(1486,16106774592),(1487,119852673531936),(1488,48384350765111),(1490,16107814976),(1491,1179681),(1492,131956832059494),(1493,7600896313664087523350),(1494,1080966175620202523),(1495,113811735502894),(1496,35738087735338),(1497,113253993013263),(1499,837768498281513018),(1500,1026919682832433320),(1501,56826413423925238221193362),(1502,98967590600768),(1505,13825605696),(1506,8523413693231168536710),(1507,108809485518330779562426408),(1509,127008760971335),(1510,995415378779332754),(1512,66496823744058005491163275),(1513,131956026753114),(1514,132505782575302),(1516,127008761045127),(1517,968374537145409671),(1518,15052993573043099418649),(1519,119860593033306),(1520,136353267449976),(1521,14631010397),(1524,270361),(1525,56826413423925238221193367),(1526,1035927977571672118),(1527,83572548313112),(1528,1044962120163614886),(1530,1582191371073917348503010435743750),(1531,56825306493165181198278796),(1532,65289410557456870878118033),(1533,16712081577),(1534,50583642431514),(1535,7637825846010816356518),(1537,131957033476281),(1538,59380205051951),(1539,1121523315976298665),(1540,65894353330339971014918343),(1541,63228831383590),(1542,1121515066753458342),(1545,6752183951195412414550),(1548,11745411211),(1550,112434528956207940929814580),(1551,8597218683924583137414),(1553,927841582420713487),(1554,657604719695413361),(1555,119311374590104),(1558,63228898762790),(1561,130305752514731),(1564,11745214503),(1566,132503634829478),(1567,4243215057748434214934),(1569,69521278372141444151459974),(1571,75264635363083714307678358),(1575,2028399433919380983149711151349784),(1576,113812742463633),(1577,968375087236817043),(1579,1121523862846480534),(1580,932323194298843162),(1581,66498926889056840163991697),(1583,50033282637883),(1585,53882177314858),(1586,117657945956491),(1587,128103306305670),(1592,74962256293718160435437736),(1593,8412557571359201657000),(1594,1026919682631073959),(1597,247606446115881703097323814922),(1598,1116992770998689846),(1600,16949685328359529442341665865445228578),(1601,123615100178949695544115210),(1602,8523382168583599734931),(1604,544971291791458321),(1608,968375087236792467),(1611,16175128745),(1613,517946396499173398),(1614,1026919682631098536),(1615,8486430115490425069607),(1616,828762948898177171),(1621,117659959230487),(1622,837769589873303595),(1623,118761685925911),(1625,6862873409089941487648),(1626,11677589519),(1627,963872585039691799),(1628,1035926881885814886),(1629,13624025130),(1630,94012271190042),(1631,9150620988537844391975),(1633,43435675926575),(1634,463918595677175855),(1635,47832514355238),(1636,136123914136696357036982884273683326713862),(1637,1819518574713471015),(1638,7932973744041330139274),(1639,539805937133561809179447034001),(1641,544971292731113504),(1642,1067448230181216398),(1644,25840670949393),(1645,1824012830908153922),(1646,32438948847642),(1647,101709188128800),(1648,19940793260981850140194676532354359330),(1649,788216256721461387),(1650,7583793185),(1652,1837523629790265410),(1653,8043744249685446492182),(1655,6863017558368784269427),(1657,1837530777085780034),(1658,66528238829641),(1660,16949685320931284596141119062757670946),(1662,74962256293718159898493070),(1663,123617129618052973334986786),(1664,2028436574841048498591740620718112),(1666,120410415964299),(1667,127007485730951),(1669,13624500322),(1670,102816082436235),(1672,8523413693231168536719),(1674,113811735830663),(1675,1117019163707097152),(1676,409860005374984217),(1677,12470512453119216607250),(1678,14351864159359312551942),(1679,2271889873847502041422045460684834),(1680,8523413693780991590574),(1681,7584104490),(1683,4362567736),(1684,1040455772025577647),(1686,517964540790104090),(1687,43433863675930),(1688,517963990765748250),(1689,2213875032562933694490),(1690,11745411087),(1691,779210707002597518),(1692,96218677100583),(1693,9187505471138766872729),(1694,14351864157160289263626),(1695,96218408665131),(1696,127008023109647),(1697,32989308665885),(1698,10884029392041627942946),(1699,11745443855),(1700,66498926925102680015872140),(1701,508942495980576800),(1702,108807751488354105707266086),(1703,8855274888140710928435),(1704,7785373756),(1705,100616656707630),(1707,32989308665903),(1708,14942159963120948363279),(1709,981884784526180375),(1710,123314861323729655803740198),(1711,14497112150),(1712,66497856833785376934101137),(1713,19940691821695221934719340174572306466),(1714,2028404388097315963414624241598479),(1716,14362001441),(1717,1000285777286424601998200684576),(1718,9150404801458388541468),(1719,282270278373146871828672757766),(1720,136354072559709),(1721,1117012562409095200),(1722,6973711533059362496566),(1723,113811198886023),(1724,75264229273503114548084790),(1725,9150422813657874776121),(1726,11141234734),(1727,3288653839),(1729,292764215100571665),(1732,981897980947316763),(1733,1121528813870096557),(1734,927776710764789782),(1736,2028461339989211299521756143894534),(1738,9187527987483609186358),(1739,8486340043495864393742),(1741,83568857112640),(1742,102816082665614),(1743,5903665253400881897533),(1745,896279553872953431),(1746,990895282450432033),(1747,7158165463545855164550),(1748,1080983767000743968),(1749,119856431865872),(1750,50033080877071),(1751,16643981345),(1752,1080983767806246939),(1753,1121528812125307053),(1754,414381199336103968),(1755,1117005969499996217),(1756,102158438020457321854566473),(1757,409863304178425888),(1758,2250768515762013560846),(1759,15052993572493544931360),(1760,8121000024),(1761,55313890563351764820819982),(1762,1121528813870317752),(1763,981902378725490711),(1765,12027736552154121953286),(1766,1277985),(1767,6107537434),(1769,7637672708777528352904),(1770,247616118039010515035940519970),(1772,981886985562406939),(1773,66498483964537087903039633),(1775,50033618018336),(1778,4464621008333423632416),(1779,138851822372180542020913183647253517320198),(1780,606243),(1781,1117024661197946937),(1783,788217905988903047),(1784,132498063933478),(1786,463924643528040486),(1787,16616688715104353277841031299877453839),(1788,131955220652110),(1789,1080983767805976603),(1791,1080981568514555993),(1792,131955221282874),(1793,544971292999606304),(1794,87970662154255),(1795,74961444001882850747408416),(1798,1080977167783157775),(1800,6107578379),(1801,13825064993),(1802,517971138664914991),(1803,32437740740622),(1805,1116994972639232047),(1806,9597018137),(1807,1080966172666880043),(1808,927843781712404495),(1809,1245217),(1810,981883686357368922),(1811,64987511238522682488291475),(1812,9150666037730405482528),(1813,102265050898493),(1814,66800715464475091397607563),(1815,544986136809267232),(1816,119860592615502),(1817,113260167405646),(1819,10201727009),(1820,1080977166441234492),(1821,118211392954503),(1822,8043708259918338588694),(1823,113812741292054),(1825,113812742217867),(1827,2957639),(1828,9596829718),(1829,8043618164836046995478),(1830,720662261774008459),(1832,1035927976699158551),(1833,15435874337),(1835,1121514518809354390),(1837,56826413324833400894414988),(1838,1040450275608486038),(1839,109412615086183),(1840,80273610948641),(1842,66528171925564),(1843,1080943082922696718),(1844,74962256072953259752808480),(1849,50032141623343),(1850,1035930176594927674),(1851,7158178974346951868550),(1852,4464630041924178731055),(1854,127005942538415),(1855,8412553067759641419948),(1856,8892366589103936454790),(1857,544999334170386519),(1858,932323195909627942),(1859,7416311777693990502540),(1860,127005942538286),(1862,544998784414572582),(1865,9150548929847785488473),(1866,101553901269623918823596043),(1871,100617059377291),(1874,779210707002597512),(1875,986407080079843475)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e242e4823d0845 0x1ef430187cf17da 0x1b4c2e985210cbe 0x10ec2a2847511c6) (w 0x113c277853d0aba 0x1722301c7c10f96 0x1f3c5f68b89142a 0x238c3e886d30ba6)) (q (w 0xf141fc87b30f36 0x1f143e187c10f96 0x1d0c47143f98ace 0x2fb42be83d307b6) (w 0x17f42c885a71b2a 0x180c3e8865f0f7a 0x1dc43e587c507f2 0x2aa409d843b0f82))) (q (q (w 0x1f0c3e685170e62 0x26cc3e4855d0a8a 0x4ea1fcc53d09de 0x2aa44cb84ef077e) (w 0x1f443e187cd0a2e 0x29021dfc3f908da 0x31f43af43f9890a 0x1f543e087cb19b6)) (q (w 0xefe1df80be8c07 0x14f44d9875b0f91 0x202c5f646d389de 0x27943e747438da6) (w 0x1d0c05f863b1016 0xeec3708cdb0de6 0x1b4c3ae87c508d6 0x1f2c4d987c90f42)))) (q (q (q (w 0x14f4277855d0a8a 0x1b4e3e083bf0866 0x10363e2846d0819 0x1d0e0b881750ee5) (w 0x1c3c0de8c5b1bde 0x14f42ae853508de 0x43c58a475b89de 0x11dc26c819b0d92)) (q (w 0x1c3c1e680830a8a 0x109443e845d08c6 0x1dc43e5875b0f8a 0x1b4c21984070f82) (w 0xf0c28e85770f7a 0x4ec2ae83bf0792 0x34c223bc4ef0a7a 0x9c08588e315ae))) (q (q (w 0x22d429b816907f6 0x11dc3e488ff0e5e 0x1f2c277813b0aba 0x10cc29e87c10ee2) (w 0x11de2bb87bd077e 0xd9c29686090b9d 0x22d40b4804f00a2 0x8845fa451d8a7a)) (q (w 0x147433e866f12b2 0x21e429b810101fa 0x1dc43e5855d116a 0x9b4277853d0f82) (w 0x1cc42bb87bd0da6 0x1032110c4770a2a 0x19f46df440d959a 0x25d407e87c50122))))) (q (q (q (q (w 0x1d0c0cd81990036 0x1f043b887cb02aa 0x1cc436983bf080e 0x8843e484770a2a) (w 0x2ea28ec4ef0a7a 0x24cc12682851192 0x1c3c3e880790146 0x25d43e2846f08da)) (q (w 0xf241e187c3000e 0x2fec10b8c3c8147 0x1f14212887c842f 0x85e10b87d108da) (w 0x1f142128a9908b9 0x28c10b870f08de 0x1f242a6840d0a3a 0x101c23b85150442))) (q (q (w 0x2fc2bb86d3077e 0x2fe25c84a48147 0x1c5a10bc2eb05a5 0x3ec6e14221932e) (w 0xefe19783a0850b 0x2582145c28b1005 0x13dc3da44079c56 0x48c2fa440d865e)) (q (w 0x48e09183a688ef 0x1e3c2b4871f19e5 0x7945de82a5101e 0x17dc42a81e903d6) (w 0x2ef41f28a81074f 0x7942fb88550fca 0x12e619f81eb03d2 0x27f228ec34d11a1)))) (q (q (q (w 0xe8c1d285f3044a 0x1e3c2b483a719d2 0x7ac0f28bbd101e 0x21542e9847503d2) (w 0x11c428543a78bee 0x157458d838b096a 0x11d41d3895d143a 0x132c407878f0ad2)) (q (w 0x7ac0f28bbd067e 0x18ec2fb885503d2 0x8b41d38a688a17 0x17dc42a850b10ba) (w 0x21121d3c33f0972 0x12e625c853b0cbe 0x7ac27785791d25 0x15741d381e903ca))) (q (q (w 0x39820f2c33f0972 0x12aa0f4cba70142 0x136a0f5c22d0cbe 0x226422e433f9156) (w 0x38fa1d3c1e5112a 0x38fa255c0fb174e 0x3ec3bd872d0356 0x47c26f8b0301be)) (q (w 0x1fa445287d68973 0x12e472184aa8a17 0x12e607d8e3e8957 0x12ac06f81a90366) (w 0x10ac0f4845e8ad3 0x154c0c34577800e 0x1c0f48ba700d6 0x61a2a9cdcd0342)))))) (q (q (q (q (q (w 0x154a02dc05b00ca 0x15dc5e684a7097e 0x129c1e286f680cb 0x154e2b480df0956) (w 0x2e5c02d81bd1c95 0x19407d855300ae 0x129c25f8bcd18ca 0x37c255856903d6)) (q (w 0x2cb4725805680b7 0x1ac56281868aa7 0x16c5cb8553037a 0x2f3425384bf03d6) (w 0x15a4632806501f6 0x67202dc0df0956 0x10ac03280fb08c2 0x12ac06f856900b6))) (q (q (w 0x19623e84da80b7 0x3ec0f586e7079a 0x16e02d84e301be 0x4b20f5c1bd17a1) (w 0x4b602d80df0b76 0x101e2038e2b0fad 0x118609684e30971 0x129e298888b0259)) (q (w 0xed427184df0b69 0x1dac1e489f48957 0x129c09684df09c6 0x129c24a83a6894f) (w 0xe9e1da812d09c6 0x38fc00c811d1c6d 0xe9c27180df01f6 0x8b43bb4019825a)))) (q (q (q (w 0x4b427184648973 0x223c11c84b8897f 0x12fc041802f0d7a 0xe9c25580df00ae) (w 0x118429e812d094e 0x138c00c8c5100b6 0x159430e4019825a 0x1cc716818a805f)) (q (w 0x29fc137829c80b7 0xa762d988d0825b 0x22021d3c1e50795 0x79444943cb83ca) (w 0x560f2801488c3 0x2a008c1e50021 0x794554400b83ca 0x12ae0f28a92894f))) (q (q (w 0x4aa25cc1e50a2d 0x794506412b83ca 0x137e0f28bb8897f 0x3272271c1e518e5) (w 0x79469d451783ca 0x7b60f281ec8aa7 0x103a2b4c1e50f59 0x794038440f83ca)) (q (w 0x15de0f28e7e80e3 0x131a2bcc1e518e9 0x79432744c783ca 0x15ce0f285728b6b) (w 0x1fa2ddc1e50d45 0x7943a4407f83ca 0x33c507849083cb 0xf5457f84db095e))))) (q (q (q (q (w 0x6740cc804d012e 0xe8c25b8ce08923 0x12de5c6895d0742 0x2d8a2fac3050749) (w 0x6472e45f7923e 0x5c40c4464f93de 0xeac4c946a38956 0xeae2fb8819075e)) (q (w 0x185a1d7c53b150d 0xdf46a145f789de 0x1b4e69a819c86fb 0x302237bcd3508b1) (w 0x59c0cd472d89ba 0x3f464147318122 0x58c52847438756 0x1cc43a18199033a))) (q (q (w 0x1fe439a8e2312b2 0x173a3a4c3ab0ef2 0xa9c515475b92e6 0xf3423e84e88ebb) (w 0x19fa274c57d0c22 0x32d23afc28d0526 0x1e3e041878516a2 0x128427683e10cc5)) (q (w 0x1e8624b8ae687c3 0x1ce23d6c6bf09ad 0xeac13146138c26 0xfac4da813a84c7) (w 0x48464247c1879a 0x219c70187e88243 0x22923e6c7ff0fa2 0x2d323f2c82f1b6e)))) (q (q (q (w 0x9ec0e285f50f96 0x202e1d58b990136 0x19ba407c7e50536 0x24e1d580990126) (w 0xeac69780531a79 0x2c74049827d0133 0xc2466980c905ba 0x29fc4338deb061a)) (q (w 0x203c42987950fa2 0x66a049ce690fca 0x34f46ac827d00a6 0x32416e8b1d1646) (w 0x39a4669863d061a 0x1e54429826d14fe 0xeac6f588670fa2 0x1b8c2b384a08c7b))) (q (q (w 0x2d9c47480a1014a 0x26bc07d813b1346 0x19da052c7d1033a 0xc341848d3d05ba) (w 0xa4c0528273011e 0x39a4669828d12b6 0x219c3e8879510a6 0x2961d5863d1bd6)) (q (w 0x1340b18023146d 0x6740cc84db09ea 0x203e1d584850e5e 0x16642be83fd0c89) (w 0x15b42b5857c8b33 0x72c6fa87909033 0x34f429c4845838a 0xeac2ae846b0e62))))))) (q (q (q (q (q (q (w 0x21761d58a0490ab 0x1b9a440cca119dd 0x222e1e683db138a 0x19bc37881331a99) (w 0x7bc2c1888b0ce6 0xeac06189211102 0x222e0d987fe8267 0x224e32785150f61)) (q (w 0xe820d3c1a70ecd 0x25fa44ac7ff0c02 0x37dc70b489984da 0xabc1598253043e) (w 0x6641b18365112a 0x1d9c3f488530f2a 0xeac3ff8b7b0c02 0x55406181db055f))) (q (q (w 0x26e244ac17102f2 0x22ee1d183a1043e 0x2fda464c6f50b41 0x115426c492180f2) (w 0x4140ce8dff08ab 0x24960d9883d0e8e 0x1fa43008bad06c5 0xd3445b809c8c03)) (q (w 0x9942a6840f0622 0x2d1406b81db037a 0xb14004800f002e 0xab43008717112a) (w 0x251c1a688668c03 0xdfc29a854d081e 0xdf43b381bd04ca 0x180402b8e0d1cce)))) (q (q (q (w 0x2d1406b82ad112a 0x1fa4004800f002e 0xb163ff82c503b6 0x1d9a1becb95105d) (w 0x103e0d081bd1342 0x1a8c3b381a71341 0x35c20781490086 0x240078017168a)) (q (w 0x1f443f4837d0222 0x76c16982e9042e 0xdba0a4c83d058a 0x20f40ed87e9020e) (w 0xc4437b41078292 0x175c2e28c4710ba 0x251c336862710ce 0x214c3ca80c30cd6))) (q (q (w 0x240078017168a 0x1fa411e87ff06fe 0x309c48e8856842f 0x10b41e183f31a52) (w 0x2ec410b85350a66 0x3c15688950ace 0x76c3f480e50012 0x1ffc0a4883d105e)) (q (w 0x250c02b4107820e 0x5243a387ff020e 0x31c2083c82f107a 0x2ec470f80571612) (w 0x1ffc2bd85670c36 0x76c17f84e51d4e 0x5c5a287e9055a 0x212a10bc009001e))))) (q (q (q (q (w 0x24f43a342c59bd6 0x13bc1bf82c50a2a 0x1ffc0ed87d109ce 0x5c5a28107042e) (w 0x1fa40728009001e 0x1fc1e689ea820f 0x30c27384ed10ae 0x12cc265852110a6)) (q (w 0x217c2b0860d0c22 0x39408382ad190a 0x240078017168a 0x19ea03fc3ab03b6) (w 0x27a41878ccb03fa 0xaba188c3ab0222 0x76c06182af975a 0xa2425589f886fb))) (q (q (w 0x8346948c710b5a 0x159c00b861b119e 0xe840d58746881f 0x215c6238325069a) (w 0x15c1be81db081e 0x1fa43ff837f1aae 0x3c00b8b45055a 0x39444a81070012)) (q (w 0x29c11789ae8357 0x79c12682870106 0x15c0d587d105a6 0x76c3ff837f1aae) (w 0x41c3f4800f055a 0xa2203fc07f107a 0x41e694820d08b6 0x20f423e8111067d)))) (q (q (q (w 0x14c423141ab893e 0x7bc742433f8106 0x1f4446d885f0512 0x37c07281db0356) (w 0xfb441888668357 0x182c0ce81050e8e 0x236c117885f0ac2 0x20f4072847d03b6)) (q (w 0x29c19f80df093e 0x6c40ce422f8356 0x6ac0538723067e 0x20f411787d10222) (w 0x44417241ab893e 0xf3449c84db03de 0x14c4231845d0106 0x359413b41b188fa))) (q (q (w 0x6c2117c3ab1272 0x127c41e80e501be 0x197c3f481ab00ae 0x1e54061822e81bf) (w 0x1ffc5d882b310a6 0x2fa455c41ab83b6 0xc6c08b83250e8e 0xab40d581ef0646)) (q (w 0x387c3f487ff1762 0x1e540fb41ab80ae 0xadc1d587e910a6 0x76c02b81ab0fa2) (w 0x6cc0ce41ab8fd2 0x19dc68e830f0042 0x214c3ca832b064e 0x326c1d587e90ffe)))))) (q (q (q (q (q (w 0xd843f48237056e 0x76c15b80fb06c6 0x6c63f487ff06fe 0xb4a172c1031935) (w 0x1fe0ed807f05de 0x1d1c169c32d05c9 0x1ffc0d880e701d2 0xbfc03f87e903b6)) (q (w 0x385a0d8c89501be 0xadc1b382331a8e 0x69c5d687670fd2 0x69e0d581db0362) (w 0x29c1438d0b08cd 0x4cc6058723079a 0x22bc5ff816503de 0xe8c1d0821f064a))) (q (q (w 0xdfc4298795002e 0x217c3f485610ffe 0x69c3e8837d081e 0x76c44a80df0356) (w 0x249206fc65f1116 0x1fc10b87ff0292 0x1fe32f80df105e 0x4ce41789250ffd)) (q (w 0x59404b8d9108a9 0x5261d58199033a 0x5220d3c469073d 0x214c3ca80c31116) (w 0x197c3f480df105e 0x26120d5c83d0222 0x6f402187931322 0x15c0578e0d1cce)))) (q (q (q (w 0x2be08b800f0012 0x27646d83ed0139 0x383473380791151 0x126402b80af074e) (w 0xabc07480e7013a 0x4cc0d587d1022e 0x225406180170012 0x1fc0ed865f01be)) (q (w 0xc947118ab8813b 0xabc0738c9101d2 0x30c0078a330ffe 0x27424f807f112a) (w 0x2be32f87e903b6 0x1f443a3810306dd 0x389c07482ae8267 0x225406180af0266))) (q (q (w 0x1fc0ed865f0fd2 0x15a03fc09d093e 0x2cd204ec3ab07de 0x326c3f440af81e2) (w 0x45c16783ec81e3 0x1ffc0d989cc8267 0x1cc474a41ab8fa2 0x14e43618d3d0db6)) (q (w 0x139a0d8c3ab0a6e 0xeac49b42178232 0x161d58004855f 0x19f2172c3ab0cf5) (w 0xeac4fd431b8756 0xdbe1d586c2867f 0x1b1a1bec3ab0775 0xeac47143bb8756))))) (q (q (q (q (w 0x10b61d586c8881f 0x19ba22dc3ab0d25 0xeac33944998756 0x17161d58a588a63) (w 0x2c7a300c3ab0df5 0xeac57c466f8756 0x19ee1d58b148ce7 0x2d8233ec3ab0d49)) (q (w 0xeac3cb46938756 0x1b0e1d58cda8d4b 0x33a2363c3ab1991 0xeac6ac46c98756) (w 0x1bee1d58d3c8def 0x1a1a3cbc3ab1a39 0xeac6b746878756 0x21761d58b4c9097))) (q (q (w 0x2ba244ac3ab17b9 0xeac12e48a98756 0x761d5801c84bb 0x2bda457c3ab1a01) (w 0xeac5fa48b78756 0x24961d58dbe91c7 0x1f621f7c3ab07dd 0xeac28f47d98756)) (q (w 0x22ce1d588b28a3f 0x25ba41cc3ab1071 0xeac40949318756 0xa461d582909027) (w 0x6ea268c3ab09a1 0xeac6ea41bb8756 0x14e61d58538926f 0x7da282c3ab0a09)))) (q (q (q (w 0xeac25441f78756 0xeae1d584908953 0x1f4402b8a7f0619 0x2a405280568923) (w 0x23a44d184a10dc6 0x255e71d8056927b 0x268a4acc0a90dc5 0x1d524adc64f0f4e)) (q (w 0xe8a4b0c7d71c2e 0x25be0cd89659b7a 0x1f5a0d7c1af0fad 0x6bc3ba87e3013a) (w 0x10ac5888d050e22 0x13f44638c4e813b 0x17ec32286470ba2 0x200c37385910c42))) (q (q (w 0x265c3fc8b590b16 0xa3c14a81ef038a 0x20c13c89390532 0x8e40ed82ff0ce2) (w 0x159c2158b1100ae 0x16ea0d7c09d03b6 0xa401286e700ca 0xb945ac8a770e0e)) (q (w 0x24e459181ef02b6 0x12c00980831172 0x118c682871d0e12 0x355c48c82b30576) (w 0x34140d7871306fe 0x76c2b38b1100ae 0xa632f809d0856 0x2e9c0ce80fb1039)))))))) (q (q (q (q (q (q (q (w 0x76c00780830152 0x197c33880291a0a 0x19602e86708053 0x1c8a04ec8c512c1) (w 0x1ffc3f48767036e 0x2a402b870d013a 0x373401480830142 0x67204ec671080e)) (q (w 0x20c40e80fb03d2 0x76c00780070ce2 0x20c0508a2e835f 0x21940f78463036f) (w 0x4c56f85bb0032 0x6bc02b81db0856 0x197c014809d0cea 0x2762648c188053))) (q (q (w 0x19c4003800f03d1 0x1b6421185cc835f 0x71413780250636 0x6740cd80c71272) (w 0x2782109cd970426 0x4b605081b7025a 0x17442c884330425 0x25342fd85fd074e)) (q (w 0x159c5ad8d97025a 0x148422784930cbe 0xa40258013000e 0x19c4041867500ae) (w 0x6de21581db035e 0x4b42d18a5709cd 0x197c29988911b2e 0xa42158013036e)))) (q (q (q (w 0x19c4041867500ae 0x3a0409641b7835e 0x15c21580071b2e 0x197c33880830cea) (w 0x2c12096c029036e 0x84e0508083135e 0xcfc2e688390261 0x1dc43e58cad0faa)) (q (w 0x1ea42fd85d1135e 0x76c2b3812d0426 0x19d402b804b0cbe 0x4ec0d786710106) (w 0xa60328029036e 0x522032c2b9061d 0x1a0a096c19902c2 0xe9423582e704b2))) (q (q (w 0x6cc324864b1a4e 0x6be24c840e8293 0x6de4658b7511f1 0x318c2e482570cf9) (w 0x23413c42138836 0xeec379408d8532 0xfec21d86be84af 0x1924303830a851f)) (q (w 0x11540ce4295865e 0xa2605382888533 0xcec33b442b841a 0x2c5c1d183a50716) (w 0x115620f847e8867 0xd8a23fc6fb0ced 0x1b9a264c36100a6 0x269c4e684fd91d2))))) (q (q (q (q (w 0x19c624c86768b77 0x1ada05fc0bf01cd 0x18e416686758ba6 0x16dc16887850c3a) (w 0x9343c6827f03ce 0x8cc0ed8b550b1e 0xf041d883b503a6 0x239c37342cd839e)) (q (w 0xadc18780fb0222 0xec42c781ef0eee 0x93a168c1d3039e 0xb443e1824f9a52) (w 0xb460e783b103a6 0x74c168824f0599 0x1892127c1cf0762 0xb363c686e90a86))) (q (q (w 0x20c168c1ef04f9 0x34a402b84670b1e 0x1ce40de87148783 0x106c4a1808d0d5a) (w 0x2341e08804811b 0x15c3bd83b3090a 0x2360e983b11a52 0x3ec3a786130339)) (q (w 0xed44af89a30106 0xb4447b43b58766 0x23446983b50e4e 0x74c1d88d2900ae) (w 0x23432f880c811b 0x1e3424282cc811b 0x3ec47342cd8cbe 0x234c1da8727033a)))) (q (q (q (w 0x97c046806f059a 0x93c116823304c2 0x73c1d88d2900ae 0x74c694824b03a6) (w 0x93a037c1cf0762 0x3ec187408d8cbe 0x173c469860911ce 0x106c11683a90efe)) (q (w 0x7bc13f85b70f0a 0x74c1198b550b1e 0x1dcc12781cf0762 0x2343c6853b00de) (w 0x2362fd881a80df 0x232125c127039d 0x13c420e408d9542 0x1214222870309ea))) (q (q (w 0x232127c3d515a2 0x73c11981db00b2 0x1162046c06f0d7a 0x158411641cf87aa) (w 0x1af420d82330b9e 0x2343c6824b00de 0x1ddc29d8a4680df 0x92c046878d00de)) (q (w 0x2366a787d080df 0x2af45ed801700dd 0x97e23786aa8497 0x14e2130c6830c8d) (w 0x25c50b42cd88ea 0x2c8c74442d18336 0x111607e82e4876b 0x1162233c46d10a5)))))) (q (q (q (q (q (w 0x2f4a1ecc09707b2 0x5a43eb4459947e 0x6c416846098fee 0x4520d8c1990336) (w 0x21e404b81158a62 0x103a309c731116a 0x1cc437d885509fe 0x11ac23681b08c3b)) (q (w 0x86435541b188d2 0x334c45f837906f6 0xfc42c74625877e 0xf455a42118422) (w 0x251c6d743f1823a 0x6d65f181b48c73 0x1b32356c6f703b1 0x16743b346b78a62))) (q (q (w 0x6dc07d830c8b3b 0xfa449641b783f2 0x1e403b83a70016 0x1eec05c400b801a) (w 0x388c5d381a1007a 0x52c07b800a87d3 0x2e9c01e83f102a2 0x6841f48e23023a)) (q (w 0x68425d400b9b9a 0x373400683cb00f2 0x2e711800b174e 0x5d40c583771cc9) (w 0x2e9c6e681a100d6 0x127c0b88532823b 0x36bc0a088de8297 0x99c2fd888b023a)))) (q (q (q (w 0x62c07a88170726 0x1ac0ba81eb0a96 0x6840ed814b1cc2 0x2e9c6e68e230016) (w 0x39840358584823b 0x388c0218dcd0016 0x47438084ab174e 0xf2c5fc41419b9a)) (q (w 0x5c08c80e90956 0x388c08e854d0282 0xe9a08ecba71b9a 0x184214854b1d0e) (w 0x373471181a100d6 0x7920a0c3b3174e 0x52e2a684ab0086 0x52c0c482eb04c9))) (q (q (w 0x3984074849f1c4e 0x388c00581a10282 0x8a41d98ba71b9a 0x4760058dcd023a) (w 0x251a0a0c4ef0c9d 0xe6464d414b86fe 0xa0402b415192a2 0xbe318802e8313)) (q (w 0x29c02b4229892a 0x17ec619828684cb 0xa245d34281814e 0xa0444588f903de) (w 0x29c2318465079a 0xa067298daf174e 0x14f2144ca7112fd 0x17f44458289036e))))) (q (q (q (q (w 0x53402083250b7a 0x7a408c80e91312 0x2e9c6e6800b0342 0x6de02b8e531b5e) (w 0x2d94175c4a109cd 0x53429e832503f2 0x68408c80e90512 0x3982144c0570016)) (q (w 0xa040db82891c9a 0x37345d3800b0342 0x39820dbce53145a 0xf0c0218dd303ca) (w 0x2c0d08dcd036e 0x2c06a41b7974e 0x381449c42819b5e 0x15c140853d03f2))) (q (q (w 0x1e47298a2d0342 0x18fc289850f074e 0xa060db8dcd174e 0x68414080a70179) (w 0x144c28783a700f2 0x6dc6e68ba70c7e 0x156c44141b79c46 0x174431085fb1116)) (q (w 0x15446d78e530e32 0x19fc2164281823a 0xe4e08c86628513 0x13ac1fa840b0181) (w 0x2d2423e8c5e8733 0x384c08e8551145a 0x3021f4c00b036e 0x67a09ac06b026a)))) (q (q (q (w 0x154423e852d08a6 0xfc409e89c687e3 0x5540be80b90086 0xfa407d8135030e) (w 0x2e9c7098e6100d6 0x11246e6800b0342 0x388c1408393023a 0x34dc00840b9836e)) (q (w 0x6840508dd30082 0x4f65d38dcd1c46 0x4f4730811905d5 0x145400584490062) (w 0xd3c00a41b79c46 0x3a4482814d1266 0x237a0a6c5150232 0x1a43cd8635069e))) (q (q (w 0x2fec0a68e61027a 0x37340058759075a 0x388c28a863f174e 0x14f209ec1b70342) (w 0x3ec08f83251936 0x7942c683550cb2 0x18b41e180430ed6 0x2c0db813d1506)) (q (w 0x388c28a8ba71b9a 0x2acc46840438342 0x14f464d8325097a 0x2c1aa80fb023e) (w 0x2fe4450413d8a2a 0x46407489051692 0x2e9c6e6800b027a 0x376a09ece230a2a))))))) (q (q (q (q (q (q (w 0x241427383a701c6 0x3932071c11901d2 0x38c0a6ce6103d2 0x3734005813d0eb2) (w 0x388c28a863f174e 0x2e40d08a2d0086 0x6840a6413d823a 0x38a0a6cba71b9a)) (q (w 0x2f20dbc11907c2 0x1ac0f5828182fa 0x4d60d0813483d7 0x53403581eb0732) (w 0x10c09e81b71cc2 0x2e9c6e6811d0016 0x388c28a863f145a 0x1dfa021c0b90342))) (q (q (w 0x154408c84e708fa 0x222a05cce13023a 0x2244709846d0b46 0xe9c22088910172) (w 0x14d40218905002e 0x4f62898bf88173 0x14b42e484b114b9 0x106c22685d10a56)) (q (w 0x30c007857b0862 0x536709855102aa 0x1c920dbc9510a79 0x53439b844d082a) (w 0x5543d585511b5e 0x1e407181870a2a 0x132c09e83a70172 0x46400b811d0342)))) (q (q (q (w 0x2e9c0748043120a 0x2df402b40b99b9a 0x207c4ee81b681c7 0x14d42a881690c72) (w 0x193c2248a2d06fe 0x67a09ec043023a 0x14a404b847d195e 0x18243fc877911fa)) (q (w 0x154429a8449027a 0x10c3278e13023a 0x6841408186827b 0x2e4730806b023a) (w 0x4f45d38dcd0016 0x2e409a8e60829b 0x37340a68ba70016 0x99c57580bc826b))) (q (q (w 0xf9c1d3887b0022 0x357c0d0813509d6 0x398403580430996 0x4f45d3800b0172) (w 0x37340a680f701ea 0x4d41408da4826b 0x2e9c730806b027a 0x47400581a11b9a)) (q (w 0x5f42b141358172 0x37340d08da5031e 0x106c392413d974e 0x6840a1818502aa) (w 0x144c25f88911c26 0x68409e80c11b9a 0x1ac08e85510086 0x373400580b91cc2))))) (q (q (q (q (w 0x251a021c135174e 0x2e9c6e68c5b0a6a 0x3042248c5a8183 0xe9c08e81e902fa) (w 0x36bc31f850f0a26 0x373400580b90a2a 0x10c1bb8135174e 0x2e9c730806b017a)) (q (w 0x2c0d080b91b9a 0xe3c0c240439c46 0x20c51f40b981ea 0x1a402d83cd1c26) (w 0x47c2a8854f1512 0x61407b8bbb0cbe 0x39840b982450316 0x79c03b83911cb6))) (q (q (w 0x388c021800b0342 0x161202dcba71b9a 0x2e9c02d80110082 0x388c6e681730172) (w 0x52060c1a10086 0x39840b780b910f6 0x10c00581a10182 0x16c5d38dcd1c46)) (q (w 0x5416487a08173 0x3a45fc8041074e 0xf2c0f2816f0232 0x2e403580791cc2) (w 0x37345d3863f00b6 0x10c00581a11c46 0x11ac25a86008017 0x354416584271636)))) (q (q (q (w 0x373c1bf853b1366 0x2ec02e818c8083 0x1c007804901f2 0x16e14d885c8087) (w 0x7642ac82590cd9 0x11c433983bb0be6 0xca432284750c56 0x17627b864b0662)) (q (w 0x2e60cc8a8f0a51 0x1872060c0590bf5 0xdf207cc87908d2 0x238435c83830bbe) (w 0xb8458c41198686 0x13c426b41198232 0xfec26c411d8902 0x4d62a386c9116e))) (q (q (w 0x4f620786c107bd 0xc3a0a1c0970cf5 0x5360ce80831872 0x5f61dd86f30b41) (w 0x302a0dbc1630331 0x173a0f2c0210046 0x15a0f5c05300aa 0x155430b42418482)) (q (w 0x96651c8056848b 0xa063048d2d0fed 0xbae3c583ab108d 0x21321a1c37f1245) (w 0x13400e43558e5e 0xdf61bd8c80803b 0x20ca1c9c44700ad 0x135a1ccc84d0752)))))) (q (q (q (q (q (w 0x12a45034295852a 0xeb60f5819a8757 0x8c026843b0f59 0x6640ce855d07f6) (w 0x1cbc3c5884309b2 0x20a43c1828e87c3 0x13401182990aba 0xa3e26b8199033a)) (q (w 0x6640ce8ad50039 0x1e2c42187f70f92 0xfa63218056803b 0x1e2c421831b0269) (w 0x33c026855d0a46 0x1364011819909ae 0xa3c26c43f1833a 0x102e01188e2851f))) (q (q (w 0xfec1fc86c10a71 0x103a1fcc55d140e 0x11ac52f83fb8dbe 0x11062ae843b0a8a) (w 0x362c3dc84c11a91 0x15a223c0771266 0x1540e74287850e 0x2a141cf80910336)) (q (w 0x1574087843b08d6 0xb9434e405595fe 0x67a240c1ff0893 0x1a6c298809102ca) (w 0x326c187833103fe 0xd3c34241ff856e 0x33ac14a8354869f 0x128630d8c7086ab)))) (q (q (q (w 0x26ca254c07f0dc5 0x12ee3f084b18fbe 0xc6a25fc47911c5 0x373c45b810b021e) (w 0x3844260c3f9101e 0x1dc402a87c48a1f 0x14ae08887cb0222 0x1e444238e51101d)) (q (w 0xa3e295828e8a97 0x1bba295c471073d 0x10443f0454d8932 0xb94591454f8e36) (w 0x15661d487c88aab 0x156e0e381c504f9 0x3764260844b1169 0x112e24286810f7a))) (q (q (w 0x1a042258111101d 0x112e09d8485102a 0x12da2b1c9cd137d 0x164c02e458586fe) (w 0x1ef42c287d080bb 0x16f63df87cb0ee2 0xb3c08b817114f9 0x2a7c41944a38946)) (q (w 0x351437645df88da 0x185e14688ba8c03 0x2c7230dca810472 0x2d0c13d461d962e) (w 0x370442d462b84fa 0x60e0c1819a8c5b 0x32cc277811f026d 0x1fb425d853b1366))))) (q (q (q (q (w 0x4de0c1820d02d2 0x4dc3f084511571 0x98209bc26d006e 0xe9423582618716) (w 0x1fb41df8621162e 0x5a46ec8775126a 0x36b40cd46398c12 0x17a42bd86390c87)) (q (w 0x11bc3124639826e 0x1fdc42687c9056e 0x18e43c588430fc2 0x4de13685e9026e) (w 0x1896516848518bd 0x4dc0058d690aa2 0x27f427f842c826f 0xa4c29d89b3084e))) (q (q (w 0x1fb4234846b10ba 0x34bc45a86090fc6 0x4dc02b809b0ab6 0x2c3128d68884f) (w 0x26a41004427884e 0x10b434d85a10c46 0x9418d85310dea 0x189649c85318526)) (q (w 0x38f44b2816502c2 0x213423584691a5e 0x210c2a887e10fee 0x15c04d855b084e) (w 0x113c2f4857b026e 0x11ac509877e826f 0x26cc3f187ed153e 0x5a40b184690a76)))) (q (q (q (w 0x4de09b8643084f 0x14f40888dad033d 0x18e60058d6902d2 0x36c141837f1979) (w 0x5a41368639041a 0xa0c26980568507 0x2c6b48a2d02d2 0x1b0c1da4137826e)) (q (w 0x11ac58b83250f92 0xdfc69383bf150e 0x1f843fb884d1502 0x4dc3c588430aa2) (w 0xe2c2848682826f 0xe841d2898b0c8e 0x18843ba87331af6 0x34d452b42838fda))) (q (q (w 0x134e1068acb076b 0x1f54284c37f12a1 0x3ec56546399006 0x1b9a321c37f10f2) (w 0x22d404188e90bf2 0x50437345f982d2 0x20cc70187c48283 0x262a325c7f30fba)) (q (w 0x22d2331c7ed126a 0x368c22e46739a82 0x36ec32180568d07 0x1a6e04184fc8d0b) (w 0xafe15f86f70d65 0x21404382dd1095 0xe840ce81990616 0x1ae60e68b58810f))))))))) (q (q (q (q (q (q (q (q (w 0xe82360c6850fe5 0x1f741bf86c11b6e 0x742360c1370fe6 0x3ec46d8c19059e) (w 0x36a366c20d0da6 0x1b9a321c26d0c86 0x235432746d99bbe 0x1b6425846c18d82)) (q (w 0x20c49c44b18d82 0x1b062c7846503de 0xdfc2fd85d10cd1 0x1f8442686e98c42) (w 0x1c1e012819c8e03 0x1b3238ac6f70f2e 0x209c380880d1a2a 0x1b3430d80568d9b))) (q (q (w 0x210c17f837f0e02 0x12c43fb87e1026e 0x2b0427784128c37 0x380c3e444138c9e) (w 0x1f843fb884d0c36 0x16445bc44b18962 0x10ac43a80568c37 0x2e9c2a88a2d02d2)) (q (w 0x1b3625881371c26 0x2c6b4853b1a59 0x12c42a886cd0c12 0x20c02284628e03) (w 0x1b3430487d70006 0xbfc21580570e02 0x384c5d385510af6 0x1812022c1370962)))) (q (q (q (w 0x67a302c0a71a6e 0x13dc366c7c113a2 0x4445168daf02d2 0x154470980450a7a) (w 0x4dc258800b1ad2 0x34bc0c18056808b 0x10e60b48438826f 0x10e621c864300ad)) (q (w 0x12c64178e3107c9 0x114700843917a5 0x13c152847e8873 0x22d443c837b06f2) (w 0xadc1b18367115e 0x216c3ce87d510ce 0x140c42a464382d2 0x37ac07880f981f2))) (q (q (w 0x190c3e8879510a6 0x1f12078c46d008a 0x38040b480f10a12 0x1145e980450872) (w 0x10e60b4813681e3 0x15ec0ce880f0d35 0x15a321c775089e 0x65c02d842b8856)) (q (w 0x1c443ba87e30c86 0x1304373464388f2 0x15c041808f11d2 0x190c0c1819b0d37) (w 0x1dd43f1844f0af6 0x13bc32787de8c87 0x190e32187e88e03 0xfbc3ae845100ad))))) (q (q (q (q (w 0x1fa43ba87e30e22 0x11432187e088a3 0x60c34d464381e2 0x5a4227857b116a) (w 0x1c8e42d879d0d37 0x1c963ca88530d35 0x337411c81c91901 0xa6c19b837b102a)) (q (w 0x15c45288c511d2 0x15ec45a81830106 0x1c8c392816905fe 0x1c8e32180f1008a) (w 0x190c392c37f06a5 0x1c8c0228849101a 0x212440687248c87 0x1fa456c85ba8e47))) (q (q (w 0x190c07880450fa2 0x1fb449a87b48b77 0x193c27786730e6f 0x3c4227857b0896) (w 0x1cda225c5bb0c86 0x5043da45bb8e02 0x21243e4840d065e 0x1142258141909a)) (q (w 0x3c60d9864301e2 0xff401184f30279 0xf3c26d872f033e 0x34b4242852d086e) (w 0xf3e0f78880827b 0x21e409b80f90f7d 0x1fdc3fc87790fe6 0x1f5a21bc7d70c12)))) (q (q (q (w 0x44427e444b8bf2 0x13ce45a88790106 0x112e3fb844b086d 0x35a440184f70d05) (w 0x182469884150016 0x1fdc225800b1ad2 0x200c02287ff1726 0x3e443c40f181e2)) (q (w 0x1fa441781370fa2 0x219c42488530f2a 0x1fb207cc045134e 0x33e221cc8330872) (w 0xcdc19d837b0472 0x15c45288c50536 0x1e0c3ee8d890306 0x15ec21c846d1052))) (q (q (w 0x3e221ccbd305fe 0x3844471444b88da 0x1d7400f810912aa 0x20a445a88791b9e) (w 0x140c27f87dd0f06 0x1f946db840d0f6a 0x112c6c488330f8a 0x11407880f90872)) (q (w 0x1c9207cc04517a6 0x1a143f4440d9046 0x266c0e383668873 0x11d43168c59117a) (w 0x26ca1b3cdcf09ee 0x42c1b3444b8e02 0xdec04188e90dce 0x23c43c83370676)))))) (q (q (q (q (q (w 0x231414d896f012a 0x10340c18057114a 0x11421c844b02d2 0xd9e07c82ff01e2) (w 0x10362b6856f0be5 0x1141b387230fc1 0x10e62dd87e886cf 0x27a2225c8dd0f69)) (q (w 0x23a428086e7122e 0x1c4443e80a7082a 0x1d7402b82a1054a 0x1fa46f28cd30742) (w 0x1dd43f687bd126a 0x3e407880450fc6 0x2ac49e44fd86ce 0xfac43c846501f6))) (q (q (w 0x1b9a2ddc0a500ae 0x3c402285bb0356 0x13f40b4836701f2 0x16ee27987d48357) (w 0x42c2168a971151 0x21e46e7853708ea 0xcec3e587711b6a 0x14de0b4832f066e)) (q (w 0x1b9c29b8af30895 0x3e40d585bb0ce6 0x25620d5c4fd06ce 0x6ac0a044fd8156) (w 0x3e602280f906ce 0x50607c84371005 0x12643fc82cd1b69 0x21e404a808f0216)))) (q (q (q (w 0x36c33986e7116a 0x1ffc3eb87f70ef2 0x6ae0a0804501f2 0x5040d584f30f7d) (w 0x3e607c87f70fae 0x1145d241418366 0x1f044e840458282 0x135c24382be8357)) (q (w 0x337448c819505ba 0x15ec17f80db0006 0x1b32001c00b1ad2 0x13dc001853d0222) (w 0x2c6b487f70ef2 0x18243eb8803008a 0xe07880f90282 0x19fc022c8951249))) (q (q (w 0x35aa078c469066a 0x141449240f9866a 0xb9407c8ab88283 0xd0207cc37f0202) (w 0x1702166c2b301e2 0x2a021b3c753080e 0x20a43c187970c3a 0x1f7a21bc09b012a)) (q (w 0x204a26bc4ef1d4e 0xe1c13044f38df6 0x1dd433183a10a06 0x9863f68621126a) (w 0x66406586231529 0x19fc3cb8499085a 0x254047837b0cee 0xcdc19d847108ea))))) (q (q (q (q (w 0x1416452805b118a 0xdec1bc82a50c01 0x804029827c8a6f 0x5243cb899c80a7) (w 0xa4c146862d0ab6 0xa64697896f021e 0x52623684f70136 0x2c8c36f8db90d85)) (q (w 0x2a1c19b8545163a 0x13dc1bf8d271502 0xa5608882948533 0x386a1b3c3670fd9) (w 0xc9473e8057128e 0x14d420385bb8742 0x56c4a386388b83 0xd9c20383a11ada))) (q (q (w 0x1fb22e0c5c10a6a 0x26c49c45f9953e 0x15c2fc8a9f1066 0x29dc37388cf03de) (w 0x16a62b38a4f0b52 0x18763ed8e2f1045 0x4b2311c7df0cc5 0x216c3ce87d50222)) (q (w 0x1b9c311864b153e 0x16a62b38a4f0b52 0xf9c714851314b5 0x2a7c2ef886687cf) (w 0xf9e1f386e70a27 0xf9c325846d0f99 0x170430e84ab0b52 0x36ba1f3c5350006)))) (q (q (q (w 0x14d41f38a2d0296 0x156c3b085308297 0x5940b0893908d2 0x4dc04d846b02b6) (w 0x386c5d5857b1c66 0xe841928e7d00ae 0xd9c20385bb0746 0x25ec3bb43678bd2)) (q (w 0x135c3888377155a 0x1574237894709de 0xf9e3f6813702aa 0x11f4025873d1281) (w 0x135c4378aad0eee 0x1a2c3798a4309de 0x47c1f386c90d86 0x1f8c0bf85210af6))) (q (q (w 0x5fe3f681370c42 0x5fc3ef89ed13ad 0x188458b846b0506 0x17a42bd87dd0fda) (w 0x9408a417f8ace 0x26c5cc893901f2 0x5940b084d300ae 0x1e74419813706fe)) (q (w 0x45626582ff10b6 0x802141c20b1879 0xf9e10c80250892 0x5940b088b90ab6) (w 0x4dc04d8b991272 0x8ba203c2ff0af6 0xaec21b87970e0e 0x2c5c5d88365163a))))))) (q (q (q (q (q (q (w 0x1e0c11c837f1502 0x15a15dc4071052 0x45608a82bb0506 0xcfc141c8b71249) (w 0x4b42348165032e 0x1e744198137080f 0x2d2c1f9443790b6 0x2de402b83251a52)) (q (w 0x275c2c884370576 0x5fc2b381150dce 0x2a34001814b06ce 0xc9c11b825e822b) (w 0x2ae46ab8bb1043e 0x1f5415b88af06fe 0x17a442d879d0fda 0x334a0a5c1150c96))) (q (q (w 0x1aaa0bfc7bd04c2 0x2d1c3e587710676 0x18847018ab9162e 0x15ac1dc8a6684bf) (w 0x1429886e10ae2 0x11a4012816502c2 0x2e6449c8d2f0ab6 0x11ac237825f0136)) (q (w 0x52c0bf8a810996 0xc290857b0c96 0x97a0bfc1150bd2 0x188c540814908de) (w 0x5fc373864b0296 0x4562bd85e9022a 0x58414d88530c49 0x25bc2ad846902ca)))) (q (q (q (w 0x26c09b8b9908d6 0x141441741498af6 0x38040a488290f06 0x159c250805710da) (w 0x34bc3764149822a 0x86433b86990f2e 0x2d941bd8379021a 0x23466983bf0102)) (q (w 0x1e5442987d11bd6 0x15ec2368081905e 0xe9415b8536811b 0x36dc3e287e51a4e) (w 0x20404688290f06 0x5244368e010af6 0x24e2040c1b3022a 0x5940b088b907ce))) (q (q (w 0xdc09b8bb31732 0x1fcc3bc857b05fe 0x10b427f8924811b 0x1bb208ac46908d6) (w 0x33fc3238b65043a 0x2d1c0fb81150d3e 0x2343df82b70c42 0x1fe43eb88030fe6)) (q (w 0x526040857b0ef2 0x19144c8849d107d 0x34442c8811b005a 0x7bc2c5858f178a) (w 0xdc4d58bb31272 0xb640187d70ace 0x12241eb81f703fd 0xadc0888ba1136a))))) (q (q (q (q (w 0x2e9208dc00b1ad2 0x13dc08d853d005a 0x35a47118dcd174e 0x1fcc0a481a10016) (w 0x1de43fc87d71006 0xd02016c57b0102 0x355c14682b306e2 0xc9410f8e7d00ae)) (q (w 0x1b9c1bf8a811572 0x1db437580c30242 0xc014856705fe 0x321437540818fda) (w 0x17ac18789d901f6 0x2b045ac85ab03de 0xd8208dc7d50052 0xcac12e837b046e))) (q (q (w 0x26bc4f481650042 0x46c37389ad139a 0x1fb404087d5056e 0x159c001885b0f3a) (w 0x1b1c34e82008103 0x5f208dc0950dee 0x1514322833b0806 0x157421d86211316)) (q (w 0x17a42bd87e30e02 0x2d6409081cc8293 0xe8a090c76d0052 0x14ca08dc96f0236) (w 0x41c1e6815512e2 0x8ba083cd290306 0xcec19b811b1bce 0x7245d8411b8472)))) (q (q (q (w 0x13640878ab90236 0x1b0411c83cd154a 0x18b429a810700ae 0xbfc2bd84f7153e) (w 0x48437380810292 0xc2b3802d1252 0x28c1978412820f 0x33d4301411b8c9e)) (q (w 0x13dc14a86210293 0x1b9c2f4857b153e 0x20408385670236 0x25141be4081805a) (w 0x15c42d879d0fda 0x11d449b410785c2 0x1f8c3ba85f90237 0x2314083833b0dce))) (q (q (w 0x22942bd82ff0536 0xc014876d0952 0x128402b802d0f62 0x15c6a585670102) (w 0xa43b684a10952 0x159c01680810006 0x219c06287d4820f 0x12b41318a808297)) (q (w 0x24a427b862d098e 0x29c02d805682fb 0xcdc387817d0106 0x1dc43e8844b08f2) (w 0x52c27b862d052a 0x1ec437381070872 0xb42b380030102 0x8344408da68103)))))) (q (q (q (q (q (w 0x2060d98080820f 0x48437384f714f5 0xf2a0a5c7f10ace 0x193c2098333159a) (w 0x13dc0d589ae82fb 0x159c001817d0dce 0x1efc40187f1005a 0xc016814b0102)) (q (w 0x24620a5c0811006 0x1364351819106ee 0xdc36083cd07c6 0x2c6b481a10ace) (w 0x18140fb805682fb 0x3a40be853d056e 0x2e9c27b8d071cc2 0x2c6b48e231b9a))) (q (q (w 0xb4014814b0342 0x1fe43bc87f10006 0x52e04088030fae 0xe7c04781650335) (w 0xf3426c84d5021e 0x1de423a84710d82 0xdc40184f70ff2 0x3734074817c806f)) (q (w 0xa40d480371c46 0x13dc2b387b10fe2 0x89a01bc7ff1006 0x1efc3e089ad03de) (w 0x1ec437384f7006e 0x2043eb88030296 0xb60018567005a 0xe01681db0005)))) (q (q (q (w 0x1e52016c10d0339 0x398201bc1c51682 0x50c0cc40818946 0x42418d4143833a) (w 0xc3a0a5c143021a 0x26c02d417d86be 0x60e3cb8b1c82ff 0x259a0c8cd4b1c19)) (q (w 0x34fc02b41ab92d2 0x87669c805683ff 0x5a43cb88430ced 0x97e048819a844f) (w 0xb2a020c1690081 0x9864268d7102d2 0x191a14ac7970ced 0x220c27f85030a3e))) (q (q (w 0x1fa43f385930c42 0xaee3f187750fda 0x4c42eb84d108f5 0x1b2c36181150866) (w 0x1ac435986b50d5e 0x13fc21a86a486cf 0x198c1b8c6470716 0xaf417f832f077e)) (q (w 0x166430680d106ce 0x188430585e9162e 0x1fb43f38e750576 0x183215dc7e30eea) (w 0x1e7442d8b47059a 0x8dc2ec85ca859b 0x3c4314834086cf 0xb363ce885b059a))))) (q (q (q (q (w 0x19fc37381050269 0xab41598c910682 0x1e7442d860d0cd6 0x204a09ac2ff064a) (w 0x1aac45487970202 0x4d431483410cee 0x9b468a86eb0186 0xbfc10f879d10b6)) (q (w 0xacc349822e826b 0x24646ab816502c2 0x1e7442d8057128a 0x20cc01481348683) (w 0xe8410f82ff059a 0x1aaa09aca8106fe 0xc9c0b2867709e6 0x9b409a87d50c72))) (q (q (w 0xe8410f83670682 0x218c2b08a8104c2 0xdfc2f4885b0f3a 0xaec37480030576) (w 0x11d436441358006 0x219c4ae871f04c3 0x1662166c85b0f3a 0x399442f88890ac2)) (q (w 0x19a42a3854504b6 0xb343108b17150e 0xdfc5408ab9043e 0x4d600182bb026a) (w 0xaee11b825b0b95 0x22cc17280850335 0x1aac409810101fa 0x87c19a81d90cee)))) (q (q (q (w 0x32415988a8859b 0x296a19ac19906c6 0x86c3df8581079a 0x1b2439a81d919fe) (w 0x140c28386e70d86 0x191c32284ef09ee 0x151c2a283830d4a 0x1de40988669118e)) (q (w 0xd0631087d70ff2 0x5941ad86bf128d 0x19142a286a48773 0x66407d886f0aba) (w 0x3542eb801b0772 0x1ff43fc87790682 0x1f5c1598621168e 0x1ff42cc82d708fa))) (q (q (w 0x188448989730c16 0xc09a87d71006 0xd0658180d4826b 0x22da1dcc1f5117d) (w 0x82c19043cb88e2 0x123c18d86e487af 0xfce09a81da87cf 0x35408a801b0635)) (q (w 0xd0646a83408807 0xa6606a8299175d 0x27a40b381fd1095 0x1ef449a89cd198e) (w 0x4d400187e70fc2 0x109e21387e08827 0x1fb421383411b11 0x14fc1f344278fc2)))))))) (q (q (q (q (q (q (w 0x106c5fe85010a5a 0x6640cd801f0122 0xf9c1a087dc87cf 0x1dd43f687e1084e) (w 0xd0626581350006 0xf5c00d855500ad 0xcf439f811f01aa 0x2a041d08325066e)) (q (w 0x584426878b1086 0x176c1bf816902ca 0xcde001834106fe 0x100a19ecb7f0e15) (w 0x210c3c5816102ca 0xa646c4434182d2 0x21343c588430682 0x12ec1bf85db02d2))) (q (q (w 0x4d400183370dce 0x225c48b830a8533 0x212c1dc8676866f 0x58c19b810d0df6) (w 0x14ec0af433782ce 0xefc1c5833702bf 0x1f843de8935162e 0x1f8c3ba87ed0fce)) (q (w 0xcde09a82990006 0xd066ec81691c0d 0x7c47186130f91 0x34cc0e480c9009e) (w 0xd8c1b2819b1232 0x4bc1a082a30332 0xcdc1bf8ab90666 0x104a00fc2990996)))) (q (q (q (w 0x1f22199c7ed162e 0xccc1a089cd1bbe 0x7e14c801f0dce 0x1bdc24c8b230865) (w 0x7a14ccb17011e 0x15bc334401f87e6 0xc6445a43338ae2 0x14ec4cc43198fe6)) (q (w 0x13fc4838528866f 0x2e7c29d8ddf0a06 0x1fdc6e788790ff2 0x1f5c3048803026a) (w 0x266a00fc3f3003e 0x25c0488aff09f6 0x35a429681cf032a 0x2ff420d843b0016))) (q (q (w 0x6560d9801e826b 0x2c6b488450269 0xd0601d8d16826b 0x2b1c2628af50461) (w 0x2ef401f8349040e 0x345c01e8ea5093a 0x2bfc4da80fb0a7a 0x2e9c71187fd0342)) (q (w 0x1fcc6b4880309ee 0xc6e6800b110e 0x24e201ec01f032a 0x119402b808303f2) (w 0x1f5c4da83cd18a2 0x200c27b8ba70ffa 0xd043df800b1ad2 0x654001801f007a))))) (q (q (q (q (w 0x217201ec997003f 0x32d445a403f8ab6 0x81e15283a4832b 0x269c3f485090fa1) (w 0x380402084b08463 0xcac103404197a6 0xb604b802c840f 0x2632020c03d0081)) (q (w 0x1b9c22989c708fa 0x26cc2778c3f033a 0x12b400d841c854b 0x13ac51288a107ea) (w 0x43c1274341938e 0xa9407d83410dce 0x13bc16883c702c6 0x1f7429d89b308d6))) (q (q (w 0x93e3f187750fce 0xb2a152c34718a5 0x93c0b4837f0a76 0x24cc26f42cb803e) (w 0x247c2e242d197f6 0x14ec4d9846908d6 0xd0631d87e30fba 0x357c4738317058d)) (q (w 0x1b9c16885fd187a 0x6560ca82c783c2 0x20145fd89331055 0x19042b281e1032a) (w 0xb2c1a08ddf0dce 0x9120cac01f0082 0x584349424589de 0xb1c00f42cb82ca)))) (q (q (q (w 0x19ec0a042c78996 0x8e430b82788283 0x190416380570136 0xdfc413884305fe) (w 0x10433085650fc2 0x1102163c195003e 0xb1c37383d5048a 0x211c42188270cc2)) (q (w 0x7c02081950fc2 0x9160b4815e832b 0x14ec30c42c79c02 0xdfc4ae43179c02) (w 0x380418b882f1c62 0x6560ca8bd3032a 0xbaa127c24f0fc1 0x93c00f42eb9b8e))) (q (q (w 0x158c0af86e6849f 0xd06127831782d2 0x1454084801d0e7d 0x132c4ed848d09de) (w 0x7623e87c9101a 0x7437384890621 0x52c30f84b30dca 0x115415d8b8f0c22)) (q (w 0x1f2445782b70ac2 0x211c3c58843104e 0x7600f824f0682 0x74700831717a5) (w 0x263200ec1950082 0x52e26589b31a36 0xf5408888b709b1 0xc6c370814b0dce)))))) (q (q (q (q (w 0x11a4398802d000a 0x1f743de841b0a02 0x52e3f187750fce 0x9160a586d9048a) (w 0xa7411382511c49 0xcac19385150062 0x2ae439f83251a66 0xb43c5837f0686)) (q (w 0xbac373424f904e 0x1f8441387c9049e 0x1b641638245848a 0x9145e982451c02) (w 0x654020801f003a 0x10629a8532803b 0x66a0cac03d1c01 0xed4400424f975a))) (q (q (w 0xaee236820d00fe 0x12a2163c4ab049d 0x79c02142118422 0x1ebc22685e504ce) (w 0x2ec03085330926 0x1c024806b02ea 0x18607e80f88087 0x93c10886150085)) (q (w 0x387c13c870d058e 0x7c2d6856713aa 0xf415d80570136 0x2e62021c46d003a) (w 0x8443a3804b00c2 0x11b42b3879510a6 0x159c46780570a3a 0x5c69483e880c3)))) (q (w 0x10c00683b10026 0x7400f856700c2 0x101a021c03d032a 0x4dc236879510a6) (w 0xf40ca80430dce 0x87 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16644890810),(2,1805962143481282566),(5,1761313),(8,98967590600843),(10,98967590600851),(12,14161666199),(14,981897980947210272),(15,2031802),(20,14698537099),(21,126455515504777),(22,43434400546823),(23,9187514493733734596722),(24,1121515066619011186),(26,963884132261617799),(27,1080899647851282467),(29,113811735502881),(30,16175128762),(31,3689641575109122850830),(32,986403780672307293),(33,571990564692568857784875491360),(34,15052993567545541001241),(35,128102769434758),(41,5963280979563838061115823297224710),(42,284757342565237719271223869472),(43,1425454),(44,1941675),(45,34155844045687832680071182),(46,299615645461945826779125268513),(47,2434168959531839468935591106019362),(49,9187514496480701751410),(50,517944196267687955),(51,569518312424582741827056156806),(52,113813211979915),(54,1121499123834839191),(55,94018043199622),(56,1121499123834839212),(58,8892321548159524642955),(63,131956093378672),(64,542273051356210695453641949217),(67,282269976141709984769247461393),(70,69823066965525161197396000),(73,614090803521155609590000640032),(76,963141228878316783730038145047),(78,1085476923818500235),(81,119309226369078),(82,614090802672497257325397401632),(87,4462657536921223530864991035064458),(90,65288783350142316842197135),(91,78074721927201),(92,7969961764346053001242),(95,4422102624257213091369524367876211),(96,1974443),(98,9150422796068910014519),(106,126456119214201),(109,127005874454574),(111,1080984320984899696),(112,9150621008333282427014),(113,93468220284974),(120,2028436574538521828220662286909465),(127,136903090692231),(131,4685716995400618433632805984452723),(138,1837535175132176416),(140,163352153338187453136410934093309165191192),(141,34155844171798519663099938),(142,63227757764630),(144,69823804997472681343860919),(145,8043748803868984664179),(147,1597518),(148,117659959230615),(149,98968060395688),(150,30226355579651363266887702),(152,66528171884636),(153,1121496922798055538),(154,569488991877797958166117621786),(156,9187564043223428407410),(157,14362787926),(158,2454456319082185917624028070363158),(159,1080949679992471584),(160,136126074436442978508807575115857521623046),(161,15089792469102850474006),(162,120408805597319),(164,41209759567496809263121624232876507190),(165,569514684613993593086499307552),(166,788160174715306006),(168,34759015656392787813941270),(169,9187496482082192269426),(171,1116995523670302840),(175,118203607154714),(181,1080977165501472815),(187,136904768463029),(190,2176963522319282823190),(191,34155844108748123940339744),(192,9187523502580377649304),(193,2028401910403848663232130681364486),(196,93469629595694),(200,72543149528202533344116751),(202,127007418957882),(209,9150517408498885935224),(211,2332724718724998266767289320816646),(212,7896138809285666750528),(213,8486484171882576576554),(214,6107619353),(215,247613398103517339262421909510),(216,284756435538791064980718616602),(218,8855419053359519432792),(219,50029926727699),(220,508956790034489376),(221,14955579665833489807141253473431076870),(223,684626867483926664),(225,80273610948643),(230,873790146729820294),(231,463918595677175822),(232,873796743799586950),(233,124804368777350),(234,13282196227155414196269),(236,14905419600110310195234),(237,1794162),(238,873793445264703622),(239,873797843311214726),(240,9187564036076602826866),(242,63228830932999),(244,932325396812185633),(245,6576889867),(246,810744151738220686),(249,517970588103991338),(251,3689614557359850774562),(255,91268994940971),(256,10847144912192706764806),(259,508942495712092192),(261,100617059360889),(265,242663753677177564408425037830),(266,1035923583082487942),(267,972895731106128019),(270,93468018196519),(272,136904701493392),(275,539759690702924679678257225734),(276,9187514494833447551090),(277,9150620991290315456632),(278,1532018),(279,2028401910403848654222182916046866),(280,72543592795063481814351937),(287,10994520702001000833034),(288,102815948431406),(289,113811198943371),(290,41377109999038298726043417744639533088),(292,517963990832963639),(293,64986515114354248252702858),(294,102266125508746),(299,1625854446699905096),(300,1121523314097201198),(302,136123747942639491146247041674997001175046),(303,43432856993803),(304,224307956187229),(305,34155844131266122412859426),(306,113809185431598),(309,1085481321865011342),(320,8043618148896148742208),(321,15052993571943789199392),(322,55310754540297489769226254),(323,11409670190),(324,247613398103517349159771635746),(325,1117024656701259836),(327,62266394842966820676886560),(328,4169414553060380106786),(330,247605841431574934802063908870),(332,2454419169696487913173230742003718),(334,9187564034427402395801),(337,6714907609243796586513),(338,1121514516997644435),(341,2271877482961575959455378239143952),(343,30225064163442219831934982),(346,117270232225656509930209318),(350,11289668611578937106450),(351,282266651374322593258453221391),(352,75264635128894884081246356),(354,9150666024533783085144),(357,255045873415228716078413963291),(358,152463117049030461470998291764158765727769),(359,100617327632498),(360,9187564032778806132911),(361,517949695235383321),(362,819754100241612915),(363,8486321992817967628347),(370,1823976541990764550),(378,1035927981598785704),(392,2373296965571504171608923126775818),(396,62263074320925719477354522),(397,1841990940500246534),(399,69521204589650608743833750),(409,827452),(410,284756434395002852171841798170),(411,113808983679035),(414,1117025214175764622),(415,15089828484155839725578),(417,292766415063351321),(418,8486321992267473616943),(423,75263602079690012673384598),(425,69822624243666292723646496),(426,614084153838442039529173344278),(428,19647221532263342242340896),(435,6577152045),(439,1787984033285242952),(440,20106926450806146230621367346831720482),(446,1137474128873044994436125022074286727720419362),(450,517946396431999002),(452,9596829722),(454,1035913683047817277),(457,9150666051479267237934),(460,9150566958536456036439),(463,2332724718724998253256490438705158),(467,116561924391106),(468,63228026216527),(469,34760307072611281124212768),(470,53878217359371),(471,544985587053461536),(475,8560329705974532849870),(477,1824012830304206920),(478,66528171843634),(479,544971293066715168),(480,69823804943422338385764394),(483,1121528812863561843),(485,1837530777085747287),(487,6863017558366569259047),(492,56630151036935),(494,12027664488512367419398),(495,12027736546106405347334),(496,8043298378478862467094),(498,508957339790303264),(502,1121496924475826326),(503,3689641574558494621713),(504,981833103117123606),(506,1035941177416278150),(507,1035945575932575944),(508,284757040333796326963105349664),(509,1526775254897754184),(516,9187559539076192723097),(517,193140106259071069617402273802),(518,7584129072),(519,1747451636638908488),(520,62126769528849),(523,981902925864427635),(529,12175256455500821782538),(533,1040445325658169390),(534,1837523629186318408),(535,119860459298954),(536,119860593516682),(538,802893),(542,56631425966121),(546,14942015835837506338822),(547,5050916748230825687511508096000114),(552,594281041186078310107380662304),(556,8855419053354351378446),(557,1769969634775760968),(560,9150666051479267770566),(563,16106954831),(571,7932937721842857205875),(575,247604632505755320172889169930),(576,252553672137058329290067755014),(582,12470404365078758055954),(584,72544035498902454085812246),(586,118211795902578),(588,1751918947952836614),(589,117112149532786),(594,981902380739747955),(595,1121515618656944322),(596,1080984316354281584),(597,995415927595483293),(603,297140067983764839266519367712),(604,1121515617918664857),(606,9187460449436949430387),(607,279798024629232014461329555462),(608,19109721492803252272932525194952785930),(609,968387731620257906),(612,32989308665867),(615,14497276099),(616,36573695684918190541111313),(624,119310837670039),(625,842273747646120104),(626,8486488680436113793171),(628,534855082268629758326092873778),(638,8855369496720516964464),(640,50032745381907),(645,8855274856800871374880),(647,19109721492803252272950563782852345882),(649,9150666037726378909728),(651,98967590625448),(652,1121523314298642585),(653,9150666051479267647654),(654,1121523864993980569),(658,4243192539749491818523),(661,2332756909095176192368969701736454),(668,1747451637243011144),(670,12214255649),(677,569518311243576736611975151648),(678,1625818158386462726),(679,8043618164840476655681),(680,14630469665),(681,1121498023584948377),(684,8043600134497303650358),(685,3154403342),(689,65894058047274018295513114),(690,1884387),(691,1859699),(692,851283145655648413),(697,9187564043223227007144),(698,6863013050369298194547),(699,837770148085883052),(700,98967590600871),(706,297140067983764839266452258848),(710,1049465170840576134),(716,544999333499256905),(717,544992186337779753),(718,1117024659453141020),(719,544997684566941737),(720,13282160193960348811304),(721,132505983983810),(722,15053083657681976754216),(727,927844335696650318),(730,75264524642107217510154355),(731,13893132430),(732,1080943082922696719),(734,72542412185394280965521440),(735,9150666051479267508390),(738,297140067799297413374777327688),(749,6751801097942783492122),(750,98414076256354),(753,1049465720663236750),(755,66528171851864),(760,837769590611574838),(762,2398324453952643661847),(763,9186892928805704785952),(767,544998783407841367),(768,16949685325883951595234815622439567394),(770,72845418403579273717981329),(772,119859250200603),(778,1121514517198987417),(779,18943527341845757527274322527424692256),(781,128101225750584),(789,8855274860648558018574),(790,16643825752),(791,13724918087124272185396),(792,136905641074802),(793,136905640812658),(795,134704402956403),(798,614090803521047484716036775968),(799,1597473),(807,127008090284239),(813,517976086467534927),(814,8855473049821910712384),(816,14631256179),(823,1824007879146037254),(824,247603725516224686323537100806),(826,62128514523178),(827,14315123789751604543522),(828,2312442300355490579888528234397714),(829,1842004685469474822),(830,17531121683048928624328710),(831,15089887040847405711394),(832,7718191139),(835,222846737750257574251306500102),(836,3318043),(838,14499591230488700059682),(839,1117012564825276495),(840,14794739135668052885538),(841,255045873156951779398740230154),(842,616564264862611900152912478359),(843,614090803558139176332473483398),(844,3186983),(845,38385657297646408939485564441500860448),(848,247605539200129040543652315146),(849,542278190656160757165270925459),(851,3350827),(853,2271877479334687806636249575604240),(854,247603725626923168463912583183),(855,3186995),(859,1472695771055865862),(860,571996610391686217032166097030),(861,1338197175528056898270826382047299242083794978),(862,1035908187906162790),(863,2028471242300489109506482273075206),(865,222657816272968),(866,3219787),(867,16616587303057544092882480982233595910),(871,3318087),(873,96218407763990),(874,3318099),(875,12212194965348715659298),(878,463918595676839958),(879,3187027),(881,1080944184179867760),(883,14362820694),(891,1823983689890152463),(893,1751930493898776586),(895,616566985167044446154762027066),(897,3357699279667998572614),(906,8215339024662880556470296627077138),(907,16107815056),(908,66528171884635),(914,69822624243666292723638304),(915,113262784274447),(918,65894464010804413272228039),(920,50033080926219),(929,1841990940970115082),(932,83568991264832),(933,1121523865061326963),(934,6107553827),(939,6715123782027386937376),(940,9187460451637516640371),(941,1035891141180391466),(943,123616354697173141394153506),(945,810742502202245148),(948,113808983547975),(949,8043753311868605218931),(951,247614002861602096447494873094),(955,837749804301860922),(957,80273610948672),(959,50583642456143),(960,16175046861),(962,927821796849270862),(963,19940732411275647949252554162543403042),(964,950359589014364275),(966,981864992377716826),(967,7600932336969656090639),(969,55616380669045303061651592),(971,1751932692922064902),(972,128100822999078),(973,1121528812595151042),(975,981851246938292284),(977,69521277867660214989611040),(978,7637591614294267093030),(979,981904029939548275),(980,9187564043226314096814),(984,74962256293718162583183475),(985,1121523315976560841),(986,4464621020978478514208),(987,954879131560116373),(992,8523328116590300037175),(995,517963990765789210),(1001,8523377665534265466995),(1004,2434168957112622779653727040438306),(1010,614090802635603750486280626208),(1013,9187519000082476769395),(1015,66528171802674),(1021,1080966727188471920),(1024,6863013045421294633075),(1027,1859771),(1029,6714970662938188570656),(1031,284757040001736913736708653078),(1034,119861129666661),(1036,6913040454),(1040,75264487744095128156168307),(1048,1080930438875078768),(1051,884771),(1058,126449676312611),(1061,34456525915544701768908806),(1064,616566683599636299254683041907),(1067,9150666050922062151730),(1068,6863017558368448749683),(1070,30225543783293934528364558),(1072,1035891140911956006),(1074,7785363769252576936051),(1076,1117005965138223182),(1077,873791796601307182),(1078,136355549659256),(1080,14831779872),(1081,132498869510186),(1083,14832836640),(1086,113813010899089),(1087,2109625644654627951987072470450248),(1090,1035947773545725979),(1091,1035945575864393792),(1092,594245071879327059109264850984),(1093,16107044897),(1094,13892149319),(1095,463901001343385614),(1097,72544072590571531473723507),(1098,1837523629521862681),(1100,8486326530504804843567),(1101,13892804747),(1102,11409866798),(1103,463901001410535466),(1105,1035941725427007655),(1106,508942495779250208),(1107,113813010628679),(1109,13892698183),(1110,16107307072),(1111,247611886540355916106073128992),(1112,9664602176),(1113,16616668450025910065458444061949239302),(1114,50031738748942),(1115,1837523629521952844),(1119,544971292731129894),(1120,1035948325181448397),(1121,134704335847539),(1122,508942496047685664),(1124,15053047625036465766440),(1126,3691192334),(1131,707150362641645626),(1132,8486484176280622727218),(1133,1040432131183337622),(1134,1117010367546597430),(1135,1121530462063755417),(1136,2434136759790973803798492227059736),(1137,193132550029904561722414415878),(1138,7932924192900087103622),(1139,14430003350),(1140,127008023109774),(1141,132498064162854),(1142,1035945575462789254),(1143,1121523862913581171),(1144,1085494518420791503),(1145,35737349390365),(1146,102810176348224),(1147,15503745190),(1149,132502359269479),(1151,8043600134497370824774),(1152,113812004266123),(1153,972895731307700371),(1156,1035930179346415643),(1157,1121499123901980838),(1158,842274297670213779),(1159,517970588104056882),(1160,69521278372140892583215154),(1161,1035891693687668786),(1162,968391028141899890),(1164,32989308641306),(1165,50033080901658),(1166,9187577558973267247304),(1168,61964384938171274156474513),(1170,1837523629454778400),(1171,119856432029786),(1172,1695939),(1173,8486484158686758821927),(1175,15906472108),(1176,143617366974359995321851920390),(1177,1121528812595069101),(1179,30226576909058350736801826),(1180,32438747447310),(1181,13623984226),(1183,113810661818503),(1184,66528171671602),(1187,66528171753532),(1188,463924642386993199),(1189,16107814929),(1191,103915594293390),(1192,517946946456313882),(1193,63228831416362),(1195,118211392626734),(1197,69823509831548701609443443),(1198,7584055356),(1201,118211594215559),(1203,8486430078658799058986),(1205,1117012560395837527),(1206,102258876735531),(1207,2398342468351690014734),(1209,126451555524672),(1211,132502627704935),(1214,47832447205414),(1217,100617461899411),(1221,66528171720760),(1222,6107578442),(1223,35737886261277),(1225,7584104522),(1226,7342560832395194515596),(1227,16712081639),(1231,6107553821),(1233,1040449725517127830),(1234,6107512858),(1235,1080983769819512859),(1238,517961789863288870),(1239,47832447057934),(1241,6107627552),(1242,48384350666807),(1249,1121530462130856089),(1251,8486475169637500305608),(1253,50031738896431),(1254,47832447057946),(1255,8043744299717789376590),(1260,1040455772629491847),(1264,8486322008206566809616),(1265,891353100192596835057327996998),(1267,1121530461929537689),(1268,47832514355250),(1273,8486430115489485545514),(1274,119860660633798),(1275,1085481319180066914),(1278,15089887047995372142626),(1279,13892698187),(1294,7785554012),(1295,522480784868335698),(1296,1040445325121503367),(1297,8486466158039527440518),(1298,7969961796231957798986),(1302,12482723873),(1304,544759813907237043329574289551),(1310,1040455773166362759),(1311,50033081237518),(1314,7600900817820719300686),(1321,8855419003328787046479),(1322,16174129257),(1323,10133700622),(1330,1378133375638200343),(1332,66528171925596),(1334,7158178969948368552070),(1335,118761685434439),(1337,297137347494716231541116469282),(1338,8892371075658583056529),(1343,8855473083357954695207),(1344,35738087718944),(1348,968382784086392978),(1357,8560329705972183711912),(1359,66526628208672),(1360,63229502742570),(1362,63227757641747),(1363,101709188136992),(1365,6457126068525012877334),(1368,14563377184),(1371,29922832695026112912244742),(1372,35738087784480),(1376,1044962122311327951),(1380,972895730300936330),(1390,1121515068766748853),(1392,66528171925595),(1393,9187564044322335940742),(1406,130304208887976),(1408,113261912653878),(1410,131953610326070),(1411,131955221250102),(1414,59379802398749),(1419,66524815990816),(1421,50581897388064),(1422,117269494144196338226946082),(1425,122105197422654854925770786),(1426,819754099772031030),(1428,113812741644303),(1429,96218408689799),(1433,127005338452137),(1436,517946396431958042),(1438,118211392708743),(1440,508942495175229478),(1444,8486470663288824971398),(1448,7158124910807975280774),(1450,8523413684433464967302),(1452,1040455773166624934),(1455,1080962878159519856),(1458,517946396499173414),(1462,13623902250),(1463,463903200903561263),(1467,127008760782983),(1470,96218677125259),(1471,132505044328590),(1472,1121528813870399654),(1476,63229167198250),(1477,1049465171377447046),(1478,7785553980),(1479,63779392774194),(1480,136905372827849),(1484,43433863675926),(1485,463901001410535438),(1486,16106774592),(1487,119852673531936),(1488,48384350765111),(1490,16107814976),(1491,1179681),(1492,131956832059494),(1495,113811735502894),(1496,35738087735338),(1497,113253993013263),(1499,837768498281513018),(1501,56826413423925238221193362),(1505,13825605696),(1506,8523413693231168536710),(1507,108809485518330779562426408),(1509,127008760971335),(1513,131956026753114),(1514,132505782575302),(1516,127008761045127),(1519,119860593033306),(1520,136353267449976),(1521,14631010397),(1525,56826413423925238221193367),(1526,1035927977571672118),(1527,83572548313112),(1528,1044962120163614886),(1533,16712081577),(1537,131957033476281),(1538,59380205051951),(1539,1121523315976298665),(1541,63228831383590),(1542,1121515066753458342),(1545,6752183951195412414550),(1548,11745411211),(1550,112434528956207940929814580),(1551,8597218683924583137414),(1553,927841582420713487),(1554,657604719695413361),(1555,119311374590104),(1558,63228898762790),(1567,4243215057748434214934),(1569,69521278372141444151459974),(1579,1121523862846480534),(1587,128103306305670),(1597,247606446115881703097323814922),(1598,1116992770998689846),(1602,8523382168583599734931),(1604,544971291791458321),(1611,16175128745),(1613,517946396499173398),(1615,8486430115490425069607),(1621,117659959230487),(1622,837769589873303595),(1627,963872585039691799),(1628,1035926881885814886),(1629,13624025130),(1631,9150620988537844391975),(1633,43435675926575),(1634,463918595677175855),(1635,47832514355238),(1638,7932973744041330139274),(1639,539805937133561809179447034001),(1641,544971292731113504),(1642,1067448230181216398),(1644,25840670949393),(1646,32438948847642),(1647,101709188128800),(1649,788216256721461387),(1650,7583793185),(1655,6863017558368784269427),(1662,74962256293718159898493070),(1667,127007485730951),(1670,102816082436235),(1676,409860005374984217),(1679,2271889873847502041422045460684834),(1680,8523413693780991590574),(1681,7584104490),(1686,517964540790104090),(1687,43433863675930),(1688,517963990765748250),(1689,2213875032562933694490),(1701,508942495980576800),(1702,108807751488354105707266086),(1704,7785373756),(1705,100616656707630),(1707,32989308665903),(1709,981884784526180375),(1710,123314861323729655803740198),(1711,14497112150),(1712,66497856833785376934101137),(1713,19940691821695221934719340174572306466),(1716,14362001441),(1720,136354072559709),(1721,1117012562409095200),(1722,6973711533059362496566),(1723,113811198886023),(1724,75264229273503114548084790),(1726,11141234734),(1727,3288653839),(1729,292764215100571665),(1734,927776710764789782),(1741,83568857112640),(1742,102816082665614),(1743,5903665253400881897533),(1747,7158165463545855164550),(1748,1080983767000743968),(1749,119856431865872),(1750,50033080877071),(1751,16643981345),(1752,1080983767806246939),(1753,1121528812125307053),(1755,1117005969499996217),(1757,409863304178425888),(1758,2250768515762013560846),(1761,55313890563351764820819982),(1762,1121528813870317752),(1763,981902378725490711),(1765,12027736552154121953286),(1766,1277985),(1767,6107537434),(1772,981886985562406939),(1775,50033618018336),(1778,4464621008333423632416),(1780,606243),(1781,1117024661197946937),(1784,132498063933478),(1788,131955220652110),(1789,1080983767805976603),(1792,131955221282874),(1798,1080977167783157775),(1800,6107578379),(1801,13825064993),(1802,517971138664914991),(1803,32437740740622),(1806,9597018137),(1808,927843781712404495),(1809,1245217),(1810,981883686357368922),(1816,119860592615502),(1820,1080977166441234492),(1823,113812741292054),(1827,2957639),(1828,9596829718),(1832,1035927976699158551),(1833,15435874337),(1835,1121514518809354390),(1837,56826413324833400894414988),(1839,109412615086183),(1840,80273610948641),(1842,66528171925564),(1844,74962256072953259752808480),(1849,50032141623343),(1850,1035930176594927674),(1851,7158178974346951868550),(1852,4464630041924178731055),(1857,544999334170386519),(1860,127005942538286),(1862,544998784414572582),(1871,100617059377291),(1875,986407080079843475)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1862a2862904c5 0x10c41788050e49 0x740ed8195007a 0x1ddc47d8c188087) (w 0x1d0c6ae40f988ee 0x1854400873303de 0x3ec1498e7503d6 0x38846978b9910ba)) (q (w 0x18ec27280f900ae 0x1f9c3ba87e30bd2 0x1bc42b089e281f3 0xf5427884f508b6) (w 0x11a407c86e700aa 0x18ec3f187750fce 0x66a07cc01f0bd2 0x3045be40fd9212))) (q (q (w 0x271a09bc7210d7a 0x14bc2ae84ef078e 0x14344e341958a6a 0xbdc3db42118926) (w 0x1cc299818b030e 0x2c40e0842902ea 0x1af41088137074e 0x93e28883c682eb)) (q (w 0x5d409b808b01f9 0x1e6462b408b803e 0x80c21480750022 0x3ec40088e503de) (w 0x3c2008c477033a 0x2a0455c8367043e 0x1c7438487050ac2 0x1e3c74f8049037e)))) (q (q (q (w 0x22c23780110106 0x3e423b8615032a 0x93c10883a709ca 0x4600f801d0086) (w 0x3ec40081ef1271 0x4402b809b1732 0x7402180f909ca 0x1d62fb855c8023)) (q (w 0x14ca045c84f0505 0x302c20a81ef10ca 0x14d404583d5039e 0x43c0aa867b00ea) (w 0x11a40ce819b01f6 0x65c2ed408b908a 0x2114427837f025a 0x4de45b805481fb))) (q (q (w 0x10ec552831b1032 0x24403a80fd07aa 0x1d6422808b012e 0x7407c80110dce) (w 0x2162008c043003e 0x29bc605408b8696 0x222207cc55d09de 0x182c1e8822305c6)) (q (w 0x2a0455c854506ce 0x11b42b08c0b185a 0x200423e81ef01f2 0x11a40ce80fb1692) (w 0x1aa207cc47709ca 0x176c10f82a90f2e 0xdfc5408ab906ce 0x11bc23687950ac2))))) (q (q (q (q (w 0x2ea413680f9012e 0x7402180111c02 0x1d1c08088b281f3 0xa6c149828d10a6) (w 0x34bc5cc855b12de 0x3e402b84090136 0x10c0088e01003e 0x19ec429813681f3)) (q (w 0x6740cd846d021e 0x11a409b40fd88d2 0x24418d846d10a6 0xf5455280fd012e) (w 0x3e437388451752 0x4602180111c02 0x2ae42b083670599 0x9b430a873b1502))) (q (q (w 0x17a43ee87831052 0x24e415982ca81f3 0x66c146837f1aae 0x3e402b87dd12de) (w 0x3f600f8829105a 0x2ec41b282b30305 0x2541bf8a8104e2 0x20b407c805701fa)) (q (w 0x7c3c187dd1052 0x1bd45e3832081f3 0x3f60ce833f01f6 0x7946bf87970569) (w 0xc9421e816501fa 0x2a0455c85610bb6 0x1b9c2f4878306fe 0x20b400f863b01f2)))) (q (q (q (w 0x2a9c18e40f98fba 0x11f430882ad06b6 0x6740cd80fb1692 0x176c0b088e282eb) (w 0x5d40f2837f0822 0x11dc3c2804b0ac2 0x1e0c3ee882d04da 0x6620bac4e5105e)) (q (w 0xdec45981d9088a 0x254047833906f2 0x16c45288c50e76 0x7c0ba80570812) (w 0x1f743c18829003a 0xf920bac0f9105e 0x66c087867b04c2 0x1e0c3ee8829033a))) (q (q (w 0x7944714183905e 0x10442ed816502c2 0x1e0c136818306fe 0x3e441787dd105a) (w 0x10c00881750dce 0x15c0c8805a82eb 0x1e0c07c882f02ea 0x10c00888290fba)) (q (w 0x3ec0a189248023 0x1d46af8c1309de 0x1df400b8013001a 0x4440287db1022) (w 0x76c021801f003a 0x278449c4011803a 0x136c04881a68087 0x4444d7802d09ea)))))) (q (q (q (q (q (w 0x1f743de828f07aa 0x1d63f187750fce 0x31ec35082530745 0x1724616841f03ea) (w 0x17442c882d91712 0x17ec49985fd176e 0x1f6c3f1826d17f6 0xa4c04c82b48123)) (q (w 0x7e4447880b1732 0x39d404880571c42 0x1dd43f387dd0f7a 0x24610885e90c76) (w 0x24cc6bc82d90d55 0x1d2c5408367087a 0x1dc405185f117da 0x9b42f487cf0f96))) (q (q (w 0x94c19386aa8133 0x2ae45d88333043e 0x174441b837f1502 0x17a404c82b70bf6) (w 0x1454092409984da 0x3400b88e7099e 0x1634019899481f3 0x1d2c27580790b66)) (q (w 0x2ec2019c0a30ea2 0xcc0a1c2b70472 0x26c0ad80fb0086 0x26402b8d2f1732) (w 0x3e41d3809108de 0x237a019c24f0422 0x1cec19280438c3e 0xadc1698ab90c1a)))) (q (q (q (w 0xcc41687c50ac2 0x4b2019c24f0122 0x246088837f0666 0x43c33d825f0635) (w 0x11a409688b7154a 0x1f3c3e5828f07aa 0x7fa048c8450122 0x2ec404181ef193e)) (q (w 0x1f1415b89af135a 0xcc37380750122 0x4400e801f007a 0x22ba03ace010067) (w 0xcc583409188ce 0x58433840998022 0x1324195832704a6 0xdfc55c8bb112a2))) (q (q (w 0xb43ca88530122 0x72c6914091856e 0x11b404840f9838e 0x1d6019809900ea) (w 0x2ae42a2832704c5 0x20bc048c3e51502 0x1d441487dd0f06 0x266019809900eb)) (q (w 0x264096c1db0039 0x86c0e2848082b7 0x60e4d98bd282eb 0x13bc28a89b31ab5) (w 0x65618d81148323 0x326c0b08175061d 0x74c35c4175856e 0x7d63e08e3e834f))))) (q (q (q (q (w 0x37620ffc3cd1c7d 0x18c44f3420383b6 0x321447381a68423 0x64c6de41a78052) (w 0x257423e804084bf 0xd7c1ae84150c22 0x1f3c5f68aa11326 0x165c338404182aa)) (q (w 0x183427480cb05ce 0xa0e07d83630c22 0x14ec27780b90dcd 0x123205cc9b31bbe) (w 0xa3e308860d0966 0xfea154c4710b89 0xc444ae848d0a8e 0x18441b3835d0966))) (q (q (w 0xadc2b08aa1171e 0x210c3c5816102ca 0x211a15ac47502d2 0x166c6b942bb82be) (w 0xa0c33b84ef0322 0x183437d857105ce 0x2ce42b08255047a 0x6640868951056e)) (q (w 0x7e40be888e8323 0x2c6b481110326 0x2c02e8d6882fb 0x29e053826a80bb) (w 0x355a11ec3cd1be1 0x21ca135c2b30702 0xafc0cd42838472 0x24640cc80c905ba)))) (q (q (q (w 0x1adc1ee42bf99ba 0xb1e088810d0212 0xb2e15c82b1055d 0xb360ce830f012a) (w 0x1f82169c2db1095 0xc320a5c1db0296 0x7e404a830f05a6 0xb4e0cc819d009a)) (q (w 0x144c6b884f70305 0x85e24f821685c7 0xbae41683bd1065 0xbde2e985491619) (w 0x34b218bc47d138d 0x74c34b433982aa 0x2ae055805683a7 0x15a107c20f00ad))) (q (q (w 0x83402b4247848e 0x9fe13f8056841b 0x15a054c0a900ad 0x81402b409f813e) (w 0xd064808056840b 0x15a10ac26d0429 0x9b454d4349929e 0xd765a8805686b7)) (q (w 0x15a1afc26d16a9 0x21f402b43639666 0xed61368ae28703 0x15a1dccd9d00ad) (w 0x338c02b4145828a 0xae136802a877b 0x15a1e3c26d0f51 0x301c02b43d19556))))))) (q (q (q (q (q (q (w 0xf9e51e805687af 0x15a125c24b00ad 0x15a402b41ed83da 0xfce46d805687d3) (w 0x15a1fdc7fb00ad 0x288402b42f585ea 0x101e2bb80568807 0x228a208c26d1a41)) (q (w 0x343402b441384da 0x109e5ec8056883b 0xc7a214c57500ad 0x35dc02b431f84da) (w 0x8ae11580568867 0x15a0abc15700ad 0x82c02b41a38346 0x10de53680568417))) (q (q (w 0x15a21cccfd00ad 0x90c02b443b93b2 0x110636980568487 0x15a136c26d0921) (w 0x53402b409d813a 0x11165958056829b 0x15a053c0a700ad 0xb4402b444989fa)) (q (w 0x22e045805685a3 0x15a083c10700ad 0x2c6b440578c0a 0x11562d883a68897) (w 0x6ba22dc54312b9 0x15ac30641af89f6 0x71414a44678ae2 0x26bc4d689cd0042)))) (q (q (q (w 0x352c6dd8848852b 0x12062f7878688ef 0x123e3fb860902bd 0x124629d85f71365) (w 0x12e410884550cb1 0xce01987d688ab 0x155c27a821b0231 0x26d44d689e9023a)) (q (w 0x388c097844b0222 0xc6208cc2b708ce 0x4763fb86090a76 0x200c3fb84f707f1) (w 0x8640e286008633 0xe945b2837b06f2 0xdee15b84670742 0x1f5a1fcc29b0be5))) (q (q (w 0x11b441444938132 0x12865168492893b 0x136a140c53b0501 0x99438944a3879a) (w 0x1ffc3fb833708f2 0x10541c08710866f 0x39d43f4899308f2 0x1b8c0e180908703)) (q (w 0x145410b41c38ef6 0xadc2338090895b 0x40c0a6409181f2 0x37c25680910e6a) (w 0xe0415b84670386 0x246014801f12ae 0x17541e883270d41 0x10542e785c90466))))) (q (q (q (q (w 0x2734041804d08c6 0x1fa41038111135e 0x4ec3f18e750fae 0x254a06fc2ff0122) (w 0x9740ba8415046e 0x20c0b2802108c6 0x4444d789cd135a 0xadc23382ff0276)) (q (w 0x18a410d86768387 0x27344d689e90f2e 0x1de44b982d706ce 0x8de15b846705fe) (w 0x5d412e856106cd 0x4444d789cd02ca 0x81c12ec2b708ce 0xd6412e42d781f2))) (q (q (w 0xb5c3ca8a811762 0x53211bc2b7046e 0x37c15b82370226 0x24617f80910276) (w 0x1d604880751749 0x1ffc304819111b1 0xadc17f87790ffa 0xbfc15a81908123)) (q (w 0x221415d40df81f2 0x3e410381c301be 0x1d417f80910462 0x7408e40918702) (w 0x7603a80910942 0xc44470816502a1 0x26b44f481c50436 0xadc233844b0222)))) (q (q (q (w 0x183431083670c52 0x158403ac6110912 0x388c097844b056e 0x7600e8e53145a) (w 0x217a048c38718f5 0xa9c1d140df8ac2 0x1fcc32d87f68227 0x30120a8c7fd0ffe)) (q (w 0x25cc1a28b6f0bda 0x1f5c17f87fd0ffe 0x117c3ee4191803a 0xf3420a84570106) (w 0x7e44a489930c56 0x743f38e750fd2 0x740c881430322 0x23a413288ac803b))) (q (q (w 0x59401081748323 0x26b408889af139a 0xbfc0c881758276 0x1f5c00e8ba50af6) (w 0x23a470e87328323 0x742b384931126 0x1d1c1328bee8387 0x2e320e2c89311d2)) (q (w 0x136c3038a1d126e 0x238c0108023061e 0x13d401487770186 0x203c0fa804d0fc2) (w 0x4ec08889af139a 0x11e4227843b0386 0x15ec2b382ff0942 0x1fa410387e30eea)))))) (q (q (q (q (q (w 0x5d2010c01d0fae 0x159c17f815b038a 0x6442bd837b065a 0x462010c01d0042) (w 0x26b431d81ef1796 0x112c2b38779003e 0x222c73280c48233 0x3160108a2d06fe)) (q (w 0x18a43ec839d13d1 0xdfc233844b171a 0x222c15b8bb1038e 0x7408c80c50c76) (w 0x1ffa010c021145a 0x1f5c3bc87f90522 0x29ca08cc021018b 0xfe4193838b08ea))) (q (q (w 0x174c0bac8a5118a 0x4642bd87750fd2 0x8400e80030c76 0x352c3ca81f68007) (w 0x8400182b708ce 0x71c01b40038232 0x174c1c5805e803b 0x70e51680028323)) (q (w 0xe146ab839b04bd 0x8408c81c3056e 0x12d431740038006 0x1bf408d8a1d0aba) (w 0x18ec25b838713fa 0x1f5c3f18775003e 0x1fa43eb82070006 0x4666f281748043)))) (q (q (q (w 0x123a010ca2d0041 0x76c19b411b83b6 0x3140018021174a 0x5d60ed89a6818b) (w 0x2a0431d80f90901 0x34ca0e1c37f0666 0xdfc1d0800302ea 0xc9c0e180c50042)) (q (w 0xc00f837f0742 0x3392001c021018a 0x314010888b06fe 0x76c3fb40038006) (w 0x3161f183a68043 0x5d611a828d113d 0x70e40186211225 0xc2a042c0850759))) (q (q (w 0x7f417286fb0572 0x76433b86f51a9a 0xe841c3838b13fa 0xc4414f88f2838b) (w 0x26bc24481e50376 0x237c09d890f0222 0xbfc30686110c3e 0x7942a641bb810a)) (q (w 0xc0c180819d1a9a 0xcb439981bb0572 0x360c04281c5064a 0xbfc01980a70e22) (w 0xc00f863b0bd2 0x39d43eb87e30eea 0x25dc17a40338fce 0x395c39a41bb97f6))))) (q (q (q (q (w 0x27a407d81030276 0x71615b82ff1936 0x1b540cc81610919 0xa540ec81031a32) (w 0x11f40e2843d11c2 0x189c31483670c22 0x1de448987fd12e6 0x58615b84670c76)) (q (w 0x2ec41198bfb05e9 0xcc15b82ff02c2 0x1aea019c003003e 0x5861d083a5070e) (w 0xc9c0e2c32b1ac5 0x1f9c0fc817502c2 0x1dd43f187d71cea 0x30120fac0030bd2))) (q (q (w 0x244c4b98d570cca 0xcc0fa8143056e 0x28b4019c01f0c76 0x158409780748287) (w 0xcc2258e531c46 0x57a019c143056e 0x76c0ec87e10cde 0xc24086813b0432)) (q (w 0x1dd417f830b13d2 0xe1c1d280330fc6 0x1d63eb83a10716 0x360c04381090cf1) (w 0x1c44053814a810f 0xe1c1c58075010e 0x1dd401982ff0742 0x1d600187d70fc6)))) (q (q (q (w 0x174437c8c1d0cd9 0xe8c14f85fb0d22 0x4441f840878c76 0x237c277813b1182) (w 0x24cc5db86330062 0x115410882ff17f6 0x1f6c3eb832d0e66 0xc0198075064a)) (q (w 0x76c1224075803e 0xc17f801f00ea 0xbd203ac7d70066 0x1bfa097cbfb0182) (w 0x1ccc48a85150062 0x4440818bfb0276 0xbfc00f82d301f6 0x1f9c3ed80330006))) (q (q (w 0x8f4232403180ea 0x4ec6ef802080eb 0xc401982ff0236 0x19a402183f68043) (w 0xf0c2fd85d10886 0x21c382404388aa 0xbfc05380430e56 0xcac19383250666)) (q (w 0xd0c0198003025a 0x10e0188ab906fe 0x5a402181db1019 0xcc1bf8ab91a66) (w 0x10e0188021003e 0x89a043c03303b5 0x1e2c49c8d33012a 0x21c3d1849103f2)))))))) (q (q (q (q (q (q (q (w 0xa4c146837f003e 0x2ae419380431502 0x1e6a010c0210062 0x1b7470940319182) (w 0xbfc5d380a70222 0xc01087fd0896 0xbfc03a89f28087 0x1ff4447808303f2)) (q (w 0xc3eb80430472 0x21e51680208087 0x335405e8079125d 0x106c0e785fb0106) (w 0x15c70981db0aa2 0x6846e68ba71ca6 0xcc00182ff0896 0x5f448c40338042))) (q (q (w 0x21c0198e5306fe 0x118a010c0210086 0x27f4464403396da 0xc01e80208087) (w 0x8621284628007 0x1ef43e881b90f91 0x2e202bc0030f7e 0x21e3eb87f70c12)) (q (w 0x99445a854f1091 0x10f419a40b98106 0x15c2f8837f0082 0x1f443e587710f7e) (w 0xc3de87cf17da 0x3a9c01084a68083 0x7c07f802906ba 0x15e33085b70082)))) (q (q (q (w 0x127c75388771461 0x2f405c87f6817b 0x66c07d81551826 0x20c054819d116a) (w 0xe0407f84cb00ae 0x264a02bc01f0082 0x79c428411b92e6 0x2ae41928287049a)) (q (w 0x3fc01484a90236 0xe0423184150cc2 0x9820a1c01f0082 0x22c41bf83e50666) (w 0x66c0b280f9067e 0x3e4254884881f3 0x20c13280a9116a 0x3fc02b86e70286))) (q (q (w 0x10600f80410702 0x16f202bc11b0ffd 0x10400f80f98c76 0x11d4154411b8006) (w 0x1f842e9853b1366 0x101a0a1c7e30fd2 0x130c1ae814b8486 0x3fc0ed81530b6e)) (q (w 0x46c00f80410aca 0x16141bf83328237 0x377c42441539bd2 0x50c04386e702a6) (w 0x76c08d8463082a 0x46e00f80410c76 0x2a41328c250891 0x50c05c808682a7))))) (q (q (q (q (w 0x10431d811b03b6 0x1845c64041803e 0x1dc41bf8a8107ca 0x1efc3de87d10f96) (w 0x8346be40618006 0x114466f81068173 0x23dc05c82650152 0x18407f820d01b6)) (q (w 0x3e4030c01f0082 0x2e407cc003003e 0x3ec22040b98082 0x2e40a982cf07e6) (w 0x7c106806101fe 0xa1a020c04101f2 0x118c20a89530466 0x1865d38e5304ca))) (q (q (w 0x76c143806708c9 0x2c5d3826500c2 0xc020853d0076 0x14f42158ba680cf) (w 0x10403380b98006 0x19e5c6813e8083 0x175c21182b30dad 0xd9c5c485cf06c2)) (q (w 0x3e411982f481f3 0xa8c10f816917f6 0x2142f88a8106fe 0x1dc43de87bf17da) (w 0x7c00187cf0f96 0x3e410182a281f3 0x10422780a70e1e 0x3e600187bd0f7e)))) (q (q (q (w 0x7c07c89970081 0x129c56e83a681f3 0x240c1d34107849e 0x1e3208dc24f094e) (w 0x3b40a7413f916a 0x45c4778637008e 0xd3425c89c31306 0x2dfc08d8a22808f)) (q (w 0x7c330802906ba 0x8407c8baf0082 0x295c40040218cc2 0x19840148baf039a) (w 0x2ba076c08301f2 0x2be1e281710956 0x1ca20a7ccb70339 0x53c0ce81051c2e))) (q (q (w 0x46c0e086e7015e 0x11e014879b008e 0xc449982a50029 0x99407680470792) (w 0x22c5d780210106 0x3e4020801f0cc2 0xd72010c44f024e 0xc62db8c430986)) (q (w 0x52017c49b005d 0xb3c017893317f6 0xbe0ed81e1002e 0x20c017813f0eed) (w 0x76c0f0814b0062 0x104010801f01fe 0x159c5c0402181f2 0x10401e80208063)))))) (q (q (q (q (q (w 0xc2023c0610043 0x10400f8047041a 0xc600180210a7a 0x52c05c802f1cc1) (w 0x7c07f81db03c2 0x104010853d0062 0xde41be40218006 0xbe14d88c5114a)) (q (w 0x8429e87570f79 0x1f3a018c0030fa2 0x37641b2404190e6 0x1efc02081db06fe) (w 0xc0108cad0f7a 0x11e2b383c68083 0xc400f89970081 0x1fe434d87f68063))) (q (q (w 0x10601887d70ef2 0x2a82030c69b1091 0x12a401087fd12da 0xa4018801f01fe) (w 0x30c04a82ae815f 0x1ddc02d843d1542 0xb843f187e71cea 0x352c01088a5118a)) (q (w 0x12a40578021003a 0xa4018801f01fe 0x76431383ba815f 0x8d4333847508e2) (w 0x2314170843d0a76 0x142c3f08aa10ba6 0x1f8c3f487e71cea 0x21c0108477003a)))) (q (q (q (w 0x182415f40af815e 0x8400187d70ef2 0x7c31d81428173 0x840ed80b908ee) (w 0x1bdc14b81d881db 0x3e6349893904ee 0x366a057c0af01d9 0x6407284d507da)) (q (w 0xf0429983cd08fa 0x1d5420a84ab02e2 0x6a42e982f70b9a 0x1ecc09080290dce) (w 0x2bc01885670082 0x25b43ff87f10fae 0x2e200cc01f0042 0x64200cc01903b6))) (q (q (w 0x65c407404185c2 0x2292093c4c101db 0x1fa41a9829b0082 0x742bd863b0fb6) (w 0x12a209fc01f0042 0x8407f80291a96 0x8e40174143803e 0x84001829b081a)) (q (w 0x214c030402f8af6 0x7409f8143005e 0x352c010402f8042 0x50e01484a880c3) (w 0x4fc03082bf134e 0x3fc001801d005e 0x2bc00c8021003e 0x1a406240198062))))) (q (q (q (q (w 0x222a017c01308ca 0x8451682391542 0x2cc23140618032 0x3a40b88793030e) (w 0xa42558e61022e 0x2e9c31f81a101fe 0xa02057ce23069a 0x28b401085511ce6)) (q (w 0x12a2059c0190896 0x2cc01480af1976 0x159c0308e530f66 0xc46e6801f01fe) (w 0x6451680210472 0x14a424380f880c3 0x1ffc4d2853b0842 0xb741bf83830ff2))) (q (q (w 0x5a44e589190392 0x112c72981db0aa2 0xa404040af8472 0x4cc73040819c46) (w 0x7c07f80191c46 0x84401740b38062 0xd345d380b30142 0xc400f80191c46)) (q (w 0x845168061015e 0x24ec1fb40198032 0x17ec05e85b10ba2 0x66c07d81550bfa) (w 0x1ddc4fb8083033a 0xc407f87e71cea 0x18600f80290032 0x1af2050c8730ff9)))) (q (q (q (w 0x2462057c23910e6 0x2c8c1178b1d0e2a 0x213c1358a8106fe 0x2bc06182830f22) (w 0x3fc03082390142 0x8400f80190062 0x189c50f40618052 0x11ec36d836f095e)) (q (w 0x26cc29d8401086a 0x1f8c73a87e107de 0x286010844f0eea 0x28411c88730f45) (w 0x18404380190bd2 0xf600c803d0042 0x8a424a831309cd 0x2f543188b8b0cae))) (q (q (w 0x16cc2778bb71266 0x78407f85fd1366 0x6449481db0fc2 0x18601e801f0062) (w 0xdfc54083330c2d 0x76c00180b90472 0x265c0308021007a 0xfda01ec01f0032)) (q (w 0x254c2e884151722 0x5473040619712 0x8440f080691266 0x8e4030808108aa) (w 0x2c49480ff1ca6 0x2fec711834d1b9a 0xc45168997174e 0xf400f80190042))))))) (q (q (q (q (q (q (w 0x69c2778b9e8033 0x2643df40218c9e 0x2e92018c0190006 0x64008403d8032) (w 0x1efa018c03d0062 0x18600c8003025a 0xc403080110079 0x22d43fb40318032)) (q (w 0xf600c87d71766 0xc400c846d1c25 0x1542018c0311116 0x82c222406183b6) (w 0x2063618b2280d3 0x33ba034c06901a9 0x16442c081ef181a 0x21e02a84ef0cb2))) (q (q (w 0x221c04381db0239 0x1ff41a686150dce 0x1de43fc87f30f7e 0x21e00c80030fae) (w 0x21c04cc01902b5 0xc7c1904087803e 0x2861a68515053a 0x1dec024809f037d)) (q (w 0x11bc272824f0e26 0x1fdc0ed808b028a 0x643f980870e92 0x7c00187bf0062) (w 0x1b9c27c80548093 0x1d243fb81db0092 0x1cd43f987f90ef2 0x2643fe8019010e)))) (q (q (q (w 0x4040b281408093 0x1f5c6c68d2f08d2 0x643f987f90ef2 0x12404c80870e6a) (w 0xc06d87be8093 0xc04687be810f 0x6402484a10032 0x264043408b8132)) (q (w 0x2640ed803c810f 0xf6024808b010e 0xef443083cf0ef5 0xf546e68429174e) (w 0x394c22580191c26 0x6cc001853d069a 0x12601e801f1c46 0x15846028a550af9))) (q (q (w 0x394c1ea8a2d0062 0x12401e8e130896 0x1e40c740498032 0x16d425c817701ea) (w 0xd3428c8dc511de 0x14f40d08e231b9a 0x1242d38003007a 0xb42024c01f0062)) (q (w 0x182031c1db00c6 0x394c0318cc50836 0x84400c8e130896 0xc29e8e23069a) (w 0xf45d380310092 0x29d42b94061803e 0x388c0308139088e 0x14f45d380491b9a))))) (q (q (q (q (w 0xc00f803d0342 0x24cc00a401f8062 0x42018c2a51206 0xc3e180190c7e) (w 0xd5c001c01f0fe2 0x662368db68023 0x25cc3ad888d0cb9 0x2a84431401f9006)) (q (w 0x7bc44e403d90ce 0xa030ce8d0093 0xb0c00140638cbe 0x22e1648002810f) (w 0xa046c38f0005 0x5e4001409982f6 0x2ce1b68002815f 0xa05cc1730005))) (q (q (w 0x5bc00140bd86e6 0x36e1ba8002818b 0x8fa07cc0110579 0x440b641178022) (w 0x4b61168002823b 0xa099c36b0005 0x91c00141398482 0x5061b48002827f)) (q (w 0x235a0a2c3910005 0x2434001414b8022 0x54e1a08002829f 0x19f20adc8f50005) (w 0x2a2400141658022 0x5b65f5800282d3 0x29920b7cbbb0005 0x2fc400141718022)))) (q (q (q (w 0x5e6271800282e7 0xa0bdc0110d41 0x44343417d900e 0x63e1dc8002830f) (w 0xa0c8ca450005 0x35d400141a787d2 0x6e61fd80028353 0xa038c0710005)) (q (w 0x1b400141bf9216 0x7062d7800280db 0x24c20e6c41d0005 0xd400141cf8022) (w 0x76e1158002806b 0xa0abc1570005 0x10dc00141a38346 0x79e73b800283c3))) (q (q (w 0xa0fac0110425 0x4404840039cb6 0x1f44089870e8023 0x2fb430840918f7e) (w 0x44e08480c90196 0x26bc18780830439 0x354c0df41f78222 0x31f430541fd8696)) (q (w 0x1584431420397da 0x8461c482868417 0x2ae055893f0865 0xe456487a712c5) (w 0xe600484171afa 0x84e73283bf0fa1 0x211a10ccdab14d1 0x7bc746821b95c2)))))) (q (q (q (q (q (w 0x11e410c82651afa 0x37c15883708433 0x20c46f58857058a 0x84c3ca885f0fa2) (w 0x87655087ce8427 0x7c01e82190425 0x2e9a00fc23300c6 0x23fc1e6846504ca)) (q (w 0x7c225803d09ee 0x84a00fc23300c6 0x6ac01e81510ba6 0x7c0a881b30357) (w 0x86a00fc0630466 0xddc06d406180c2 0x20c442b8d51055a 0x84e0ed80611092))) (q (q (w 0x84a10cc6211d05 0x7e0968063003e 0x12bc3b74213817a 0xc1c2c189b3021a) (w 0x373c4e685990c16 0x20c442b80df0332 0x214c42f88490fa2 0x68c227815500c2)) (q (w 0x4b4031801f0426 0x112c124855080c3 0x68c22584f70a7a 0x18c1098061025a) (w 0x1f240f987c480c3 0x7cc41742138f9e 0xe8a10dc85f1092 0x44c0b2825304aa)))) (q (q (q (w 0x6640cd810d009e 0x18c58381ab02a2 0x4b4030801f02aa 0x211c6d6882c82a3) (w 0x67c2e9883700ba 0x20ba02ec44b0222 0x17442f8849026a 0x55443684f70c5a)) (q (w 0x1840a8853d0896 0x24200fc01f00c6 0x371a02ec19d0222 0x18609d81991a62) (w 0x12143c5852b1091 0x119400d83cd09b6 0x20c02684f51886 0x205408889af07c2))) (q (q (w 0x1dc425f87d08123 0x66c028810b021e 0x4ec0308199139a 0xa1c132892680c3) (w 0x4d64238aa10466 0x187c48e41519092 0x26cc29d866709de 0x5963ac81510ba6)) (q (w 0xb1c0d5c6ef13c5 0xf340d542278df6 0x20c0f284650932 0x26cc2008227033a) (w 0x214c42f87d101be 0x58c0b381650f2a 0x57c0a8844f0c76 0x1abc207416582a2))))) (q (q (q (q (w 0x13c416f80f90832 0x243c4c9860b09ea 0x58c3e88bed1366 0x1842a584850122) (w 0x5440b2813b102a 0x7c0318153089e 0x37e44b3401f825a 0x184236821a80c3)) (q (w 0x5462cb887e8123 0x954173862702f6 0x37e471c86670ac2 0x12742368471105a) (w 0x7d20b2c1670a76 0x59406f882f005a 0x132c0af816302ce 0x136c229840a8357))) (q (q (w 0x26bc0b181670a4e 0x4ec2b184850222 0x100404881c70356 0x60c5e9853b1296) (w 0x18c00f812d160e 0x9940558c42803f 0x2e9c5ce8e1302a6 0x18c00f800b0366)) (q (w 0x2460aa815e803f 0x1fdc38d84d119a5 0x2ae426878b1086 0x13fc2ec85d70511) (w 0x2e242cd82b10a06 0x1ff44b981c3173e 0x17f20c1c7f90ef2 0x5ea0d5c32f0c36)))) (q (q (q (w 0xac438c80850bb2 0x70c38981830b36 0x2ac3fc87fd12e6 0xca042c0a70356) (w 0x55c0d1820b0466 0xce031801f010a 0x10b458b8c890cfd 0x1efc2ec850309fe)) (q (w 0x1c3c38c89b308e6 0x1dc43e587d50f92 0x18c00f80a70066 0x7fc6054033825a) (w 0x2ae0dd8846810b 0x5ee2b8856f0ccd 0xce00f812f0065 0xca097c1bb0f9d))) (q (q (w 0xce00f80a7174e 0xb439882b90635 0x1fdc3bc81c3022a 0x200c3df87f30ff2) (w 0x4542cd89fc8307 0x210c42383bf0ac2 0x1f24413884d0f16 0x1cc424581f48387)) (q (w 0x20cc105877f005a 0x6ae0e181ab1ae2 0x354412a86a7022d 0x31f41098731022a) (w 0x6ac3e587d50f8a 0x18c00f81830386 0x4b208bc12d0066 0x6ec41640ab8156))))))))) (q (q (q (q (q (q (q (q (w 0x120c3bf4183825a 0x58c18d842d0357 0x14ec0bd846b0362 0x1d343988469005a) (w 0x4bc055812d0306 0x7c0318117025a 0x30fc096401f8066 0x394c2a88e130222)) (q (w 0xcc00f844b0a7a 0x3540d1401f80c6 0x397c1254033975e 0x218c05984651886) (w 0x354070813f02ae 0x7c0318baf0066 0x2ae27b83aa8067 0x6aa059c783104a))) (q (q (w 0xc6c24c842d0a72 0x11a4398846b0a02 0x2f7c059841b0e9a 0x1c01c40b3902a) (w 0x1a400d80b3000f 0x8cc0ed401b81aa 0x218c426883303e6 0x1a45d3801a8073)) (q (w 0xcc00f80630072 0x3ec042401b825a 0xd1c0df831d03de 0x9940c781ed02f2) (w 0x189c0a8403383fa 0x106423a87130022 0x2a844ae8a1d0842 0x158429d899308f2)))) (q (q (q (w 0x4423c871c8023 0xce22784cb0066 0x226c06d8c1f02ed 0x7b46218179027e) (w 0x3fc0fe8265031e 0xddc0aa80da8073 0xab429480698466 0x121429d8aa112ba)) (q (w 0x205401c8011121e 0x6e409a844f0066 0x98c02f83a48023 0x287458d838b0c4e) (w 0x1ff429d85d312ba 0x4d40088791109e 0x63a008c1b90c76 0xe45d3403384ca))) (q (q (w 0x16414340398016 0xc202cc2650bf6 0x2a4143403183fa 0x6fa042c1e100bf) (w 0x4e413f8517068e 0x2143c640b383fa 0x36cc712408581fe 0x7f404282a50236)) (q (w 0xc432885fc810b 0x67407d88e5063a 0x3fc05481e70106 0x4be2b089f6822f) (w 0xc40f0805f0d79 0x45c09789b309de 0x17e008808501fe 0x67407d88fb0645))))) (q (q (q (q (w 0x2a40f380858106 0x45e00880ff025e 0x22dc7088197067d 0x121440781359a5a) (w 0x20ec29d89b308e6 0x45c3c888470e42 0x4402c844f102a 0x7c00d803900be)) (q (w 0x11d40b2401180c6 0x11b4265806102be 0x1a4696403997a6 0x38c403082ad1c72) (w 0x2f4c23688251222 0x4403181b90072 0x1e042264039803e 0x46c00a85e100f6))) (q (q (w 0x734218878d054a 0x7f4413846f0e36 0xc546be4059800e 0x271c03684bd010a) (w 0x26cc277803109d6 0x1c12783f5105a 0xf640fa400780b2 0xc5a018c41b0ac2)) (q (w 0x106c4d9898d09de 0x1e1278059000e 0x13c427a825713c5 0x158423483d500aa) (w 0x209c3c58847106a 0x187c4e14055902a 0x26cc39d860b09de 0x20942b081ad090a)))) (q (q (q (w 0xea441d4059905a 0x1cc420d85010062 0x18ec003805500b2 0x6c03180390bd2) (w 0x1c0a003c011003e 0x384c1ea84850836 0x1c2258e530aa2 0x1e09680630022)) (q (w 0x1f42008c21d0fa1 0x1d5200dc7d51cca 0x7e3f987f71236 0xc605780990d79) (w 0x2374242811109b5 0xe609d88ff12d6 0xf34232827f0b1d 0x18c2b387b10072))) (q (q (w 0x78202ac12d000e 0x17e2b380070726 0x20c32384590381 0x1c0b984390b22) (w 0x724131406180c6 0x8142bc88bf05b2 0x11841e6806103de 0x1ed427784ff0fa6)) (q (w 0x18c2b38007093a 0x652030ccd3065e 0x21244178731005a 0x18c030879510a6) (w 0xb8c583813b10da 0x15409c8063174a 0x1fda016c05f0186 0x29a202ac7f30cea)))))) (q (q (q (q (q (w 0x3a44458e651b3e 0x6847118dcd1b5e 0xb6096805f005a 0xcbc02fc157050d) (w 0x2342bc40618742 0x6942ce4069828a 0x16fc145806100d2 0x4b41bb83630036)) (q (w 0x1c01680db02fa 0xcc27b8da88037 0x1fda030c08b002a 0x54c0e9406d82ba) (w 0x18c1b18061000e 0x100c0d187b10276 0x159c016801b000e 0x74c0e6871680c3))) (q (q (w 0x1ee2b380070726 0x28c16280190611 0x39406e84e709de 0x16fc0f782ad00f6) (w 0x4ea00cc567000e 0x18c00d801905c6 0xb4003836300c2 0x16fc0f7897c8033)) (q (w 0x6c15680070ace 0xd8c00c853d0896 0x66096802d000e 0x9fc232401b8182) (w 0x35f2016c3eb16b2 0x15643e240618bc6 0x2161df879e80f7 0x1e7c04283af0f91)))) (q (q (q (w 0x1d54036801e810b 0x1f244cf8750803f 0x1a3c419406d8f8a 0x1fdc1d487f28133) (w 0x18c1d48550815f 0x112c5d380a71c26 0x17c1bb8084814f 0x444724818880bf)) (q (w 0x17a042c1a900d2 0x17e00d80db00c6 0x358206ec8f1000d 0xa1c27380ad0b46) (w 0x4ac0b6800f01ae 0x1c1b182d50f12 0x5a407d830a81cb 0x2f0c580832f013a))) (q (q (w 0x77c0718be101c6 0x50415680e50116 0x6c03180dd07ce 0x642b3805f000e) (w 0xcbc0248308813b 0x27400f806d0132 0x17c03182ad01ba 0x1f2200fc0190036)) (q (w 0x26bc3b887cb0156 0x68c14380830276 0x444197830a8093 0x1241cc80af00f6) (w 0xab4031801f0276 0x64053801b00be 0x6e05e8019825a 0x84200fc083050d))))) (q (q (q (q (w 0x6c00c804982aa 0x52c3e3819080bf 0x314435409982aa 0x6c00c805f1b9a) (w 0x83428d8e888033 0x304003801902fa 0x1c00c820d113a 0x196427788fe8033)) (q (w 0x2fc0c0401b8276 0x6c2a982f30252 0x22c0308465079a 0xb409c83d70a2e) (w 0x159c003801900c6 0x39c31a84a48037 0x3ac02fc08b05fa 0x67407d8cab0aa6))) (q (q (w 0x18c016801b0106 0x159c1eb85170266 0x6e00c8139000e 0x13b432680d905f9) (w 0x195a016c08b09d6 0x3ac17d83a7184e 0x16b4016805f01e6 0x159c1eb85170b12)) (q (w 0x6409980630272 0x1374073402d800e 0x195432c82fb076e 0x145c045802d0b0e) (w 0x1c00c856707ae 0x2484110402d8272 0x754150806680bf 0xc6c17286f503b2)))) (q (q (q (w 0x17c6d889cf012e 0x13418688150656 0x5340cc819d0392 0x4ec09480af00f6) (w 0x16b432683a70ed6 0xb6431d857b0b12 0x6c09980630186 0x18d430f80d301f6)) (q (w 0x1c2b383d70a2e 0x1962026c0190272 0xbf4026858709c2 0x4cc045802d01a6) (w 0x1c2b383d70a2e 0x7bc00d80190272 0x136663807a805b 0x17e2c48c0309d5))) (q (q (w 0x17c2c3872d0e95 0x17e3f580e7092e 0x1862c48c031591 0x17c03085870d29) (w 0x154c179804d0276 0x4fc0f7802d064a 0xf5c28b80630116 0x6409c80070ace)) (q (w 0x28fc39d402d8036 0x67458388cd1ab6 0x195c17d80b5009b 0x4e42b383d70a2e) (w 0x20c003801900c6 0x18628a804c80bf 0x4fc02f8ccd0099 0x13202fc08300c6))))))) (q (q (q (q (q (q (w 0x2b4030805f0aa6 0x35f45e283cd0106 0x18c00d802d0b1e 0x642b381e1027e) (w 0x1a00dc139000e 0xb02016c567084e 0x2343518ccf0c6a 0x37347118ba701de)) (q (w 0x22c00380190f66 0x6cc02a404d8342 0x6c445804d00c6 0x145c119802d03c2) (w 0x1c00c856707ae 0x49200dc0bd0272 0x772016c95b1126 0x1d8a026c3490152))) (q (q (w 0x1345af8e2508b6 0xd8c0b78377010a 0x6c0be802d0276 0x77a016c00700c6) (w 0x268a016c02d02a6 0x51406d816d0f12 0x1361f58259002a 0xcc02ac1f71609)) (q (w 0xd8c04280db055a 0x1341b180150276 0xb400d80070032 0x17e5f18ab0809b) (w 0x172030c0070c9e 0xab402a405d86ee 0xa1c041805d01b6 0x54030813b0066)))) (q (q (q (w 0x134003801b06c6 0x195a019c02d00c6 0xbc417c804d80be 0xcc04580db011a) (w 0x18c00d8019005a 0xce0d3816e805b 0x1f402ac8710319 0x6427384a709de)) (q (w 0x25f403d405d828a 0x4ec5e281ef00bf 0x1e2406b805d00c3 0x51406d816d055a) (w 0x159c1b18033002a 0xb4031801b000e 0xd2404f82208067 0x1c00c839503ba))) (q (q (w 0x20c6fd819a80bb 0x38e402e80150692 0x139a00acbe306ee 0x36c0b687891562) (w 0xd8c0198be3002a 0x18c016801b000e 0xcc00a80da80bb 0x1c1b1802d00c6)) (q (w 0xab402f40158036 0x2f140f780150067 0x1c2b3805d0276 0x15200ac02d00c6) (w 0x36c0e884a700e6 0x18400c865709de 0x22c17682ef05d2 0x1c04680db055a))))) (q (q (q (q (w 0x6c00a817d00c6 0x237c0da4055805a 0x26bc09d405d89de 0xa1c041805d00bf) (w 0x1b417882f90cae 0xbbc174804c80bb 0x5402a805d01b6 0x6c00c8063005a)) (q (w 0x2dda00ac01b0092 0xb6107818902fa 0x1265d38265050d 0x7bc034803301b5) (w 0x1245e28dcd0896 0x2c2b3836300c6 0x1c00d802d002a 0x12404c8dcc8067))) (q (q (w 0xb400a844b0066 0x5609680070036 0x6400a8997000d 0x35f4059889c802b) (w 0x1c00c8015041a 0x13dc0888354800f 0x5609d88030f7e 0x331a00cc63d0ffd)) (q (w 0x373200dca7f1bd6 0x27ca016c1a1030a 0x2943ff40338126 0x5600580148093) (w 0x24ac72881930279 0x2d0413c889f197e 0x5429e844b0536 0x56003800b102a)))) (q (q (q (w 0x1246f28aa10ff9 0xce01e80110066 0x18c00a8deb04d9 0x44019844b0222) (w 0x1efa00ac233000e 0xf63fe88031cf2 0x1a024c22507f1 0x124157404d807a)) (q (w 0x25406180330ba6 0xb84206885d02de 0x229414d801d06ee 0x54003804d1cd2) (w 0x6a00ac0070032 0x112c29e81b3007a 0xa3a00ac007002a 0xc6c32d82b10dca))) (q (q (w 0x43408882c7055e 0x165c11d82cd0226 0x7e45508c0b0b2a 0x1de43fc834512e6) (w 0x30c0b740198ffa 0x7e444f86c70466 0xddc19380950082 0x74103840d10ba)) (q (w 0x6414d88c5114a 0x20c3b48c228037 0x16c4c982751816 0xf63df8bed0022) (w 0x6c3b887cb0f9e 0xc9c184401b8c76 0x7140b040498562 0x124026c0df02ea)))))) (q (q (q (q (q (w 0x1f4442f8a7f0ffe 0x1c00d879510a6 0xb2a00ac0150c76 0x302c2cb830f07b6) (w 0x1fe41a281f91542 0x1c08881b30ffa 0x222c00dc53d0896 0xd4414e4015802a)) (q (w 0xc3202ac7450276 0x1246698b1d0df6 0x2ecc6db88290f06 0x10a024c08f0136) (w 0xefc3238649080a 0xca41844043865e 0x15b40ec405d8562 0x158470a82e50b36))) (q (q (w 0x44c086823b046a 0x1740ce855b111e 0x1e0c356406183f2 0xabc5c4827704b6) (w 0x20a42b082b90b36 0x25404d807505d6 0x7e402e80610106 0xc6c6ae4067800e)) (q (w 0x44c08682230476 0x15fc0ce8b9b111e 0x82c475406d83f2 0x19e00381f900ce) (w 0x1bcc36f866f0919 0x12bc20285a10dde 0xc1c4c586470c1e 0x43431081f1060a)))) (q (q (q (w 0xcc4111864680e7 0x17413d827d055e 0x44c086807b80e6 0x1e440ce89af0336) (w 0x20b203ec621109e 0x1f4041809b067a 0x17a4003806710c6 0x21842cc82c680cf)) (q (w 0x15b4323407d92e6 0x44c03e832f0532 0x26c04a862103f2 0x218203ec061011e) (w 0x1f2042c32f1156 0x21418683090392 0x7e403080830092 0x26c232883280fb))) (q (q (w 0x252403683cd0106 0x17a403e879d0416 0x1764028867080fb 0x223c5c485cf03ca) (w 0x19a421f86be80a3 0x3440e782dd128e 0x7ec0138c0a810b 0x6740cd81eb010a)) (q (w 0x308a042c5990c1a 0x31f40428083067a 0x1f3c1018bed0faa 0x1c03387710f96) (w 0x894663408b802a 0x15fc6a683ff07ba 0x152046c1f91292 0x1560ce89af0206))))) (q (q (q (q (w 0x1b62ad856100d9 0x1c04181f900e9 0x146157805080eb 0xc3c06682db087a) (w 0xffc1138199061a 0x1e0c2b08e151816 0x26c04780751052 0x17a40fc806d012a)) (q (w 0x211a049c0070c76 0x1dc337818b0956 0xe1c1c68b23037a 0xe841d2872106ee) (w 0x1644192834507de 0x139c46186530cae 0x4ec3a2824f0a2a 0x32e407d810d0206))) (q (q (w 0x1540ce89af0336 0x24c4278791000e 0x23b410b842e80ab 0x240078c67028e) (w 0x9a466a816f0176 0x17ec1e4826715fa 0x24cc23184650bfa 0x20b43908cb916fe)) (q (w 0x20c04d808917f6 0x22c003809300aa 0x18c3e44009802a 0x182c16e866b0a46) (w 0x94434986290c1a 0x2fec592400f8f96 0x88c18d85a480ab 0x30b413d802707fe)))) (q (q (q (w 0x3c02a40779816 0x66c08981eb00ee 0x1dc431d85e9033a 0x308a007cbed0f9e) (w 0x3c02ac083025e 0x1c04580090f9e 0x1fe41554009802a 0x223c1ce821f04a6)) (q (w 0x17a45d380b11736 0x26c03a8e12801f 0xc3c0e482b1001e 0x14f408881f9061a) (w 0x1d672980070896 0xb1a004c009002a 0xb1c166401587fe 0x71c00c859702fe))) (q (q (w 0x38541ff856d0476 0x122045c1f91816 0x219c3ff8061014a 0xce0fc80330116) (w 0x7e400c808b1681 0x214c02687fe8033 0xcc31d80190f2a 0x102019c2d903f2)) (q (w 0xa6c46288a5065e 0xcc3c8885f0ffa 0x1f3c01e87d08067 0x1c01987710f96) (w 0x41c09d40338012 0x1360848064807b 0x8d411d81f108fd 0x18613c827b033a)))))))) (q (q (q (q (q (q (w 0x1bdc4908aa50079 0xe2c3a281d901ea 0xcb4195876506ee 0xe9447983a3064a) (w 0x1c8423283cd0ffa 0x20c04d8089105a 0x1e4416c800700c2 0x6f41a7403d909e)) (q (w 0x1d140ac85150eca 0x3ec08186fb0276 0x1e440ce89af0336 0x9cc02686f680c3) (w 0x2c8c58e872100c2 0x19c01e87fd07de 0x1c019800905b2 0x23201ec84f0f22))) (q (q (w 0xc6c36886f50ac2 0x17a402680950136 0x13c0e3863b03f2 0x1c01e889f1736) (w 0x2eca027c03300ce 0x23aa030c083025e 0x184149828d156e 0x1340368095011e)) (q (w 0x13c0fc85e905b2 0xcc00480670c76 0x1a4a01ec007007a 0x67411d82350226) (w 0x1a4a027c27904f6 0x18ec03b87bf051a 0x1f2c3b885e905b2 0x80c63e808480cb)))) (q (q (q (w 0x44c0f580650faa 0x1540ce819b009e 0x1f3c3e5877105b2 0x1c019803d17da) (w 0xcac15740338012 0x331c026809500c2 0x394c0fc889f1736 0x2c00388150896)) (q (w 0x14f400482d900c6 0x8c028400b8066 0x1fe44b98861001e 0xc3c1ce821f0392) (w 0x394c0fc8cc7009a 0x2c003844b0222 0xcc29e800905b2 0x222c00d80328013))) (q (q (w 0x10a004c0330012 0xc14363400b8c42 0xaea007c207064e 0x542bf401b8062) (w 0x7e43ca80df1292 0x1c8459e801a802b 0x1c66c8d2f105a 0x24c03e401b82aa)) (q (w 0x5544e6813b0036 0x52011c009000e 0x4ec00d80230032 0x6640cd89cd011e) (w 0x1c00481551a5e 0x71c01b8778802b 0x264c13a87a48033 0x1f3c5f687d10022))))) (q (q (q (q (w 0x1f1404189f70106 0x2fb43e78d2f0336 0x1c0048155002a 0x229400788c48023) (w 0x20a43f9882f02d6 0x2734084813b11d2 0x26c04a80830332 0x7540ec400f8032)) (q (w 0x9cc66940158de6 0x26c3f988330092 0x8e20880068037 0x2e82018c5f504f5) (w 0x1bdc2448aa51b96 0x6420680150d9e 0x2294462832b064e 0x379400ac0950536))) (q (q (w 0x214c00588668067 0x202c14d8293003a 0xc9c4c7400b8fca 0x106c37d8187163a) (w 0x13ac1e68cc3083e 0xa6c42987470a2a 0x42407d855b0062 0x66c5ce810d0206)) (q (w 0x1c0ce89af0276 0x20bc02d87f2803b 0x1c2ad801d1052 0x37e408c8bb2803b) (w 0x7404d8e0d0f06 0x7600380110af6 0x214c433883100f5 0x4242ad857b08da)))) (q (q (q (w 0x66c4d7819d021a 0x15ec00587f3000e 0x18c718400b800e 0x26c4198df90262) (w 0x1c008801d0016 0x76157827c8017 0x1574018c4ef1449 0xde4268d710836)) (q (w 0xcc41818467055d 0x1cc323827d00ba 0x164403180370c42 0x17a42bd8c9706b6) (w 0x1c2ad819b078e 0x674086810901f6 0xf62b389af0276 0x20a4434807b1065))) (q (q (w 0x156c084810d007a 0x15ec0ce89af0336 0x1c2b383c70bd2 0x4400583c70036) (w 0x17a005c0070ace 0x17ca00dc5670046 0x9c4166830d044a 0x10542e985cd04ea)) (q (w 0x18ec00a84630ff2 0x560038083089e 0x167c2e682750599 0x27fc40187f90ba6) (w 0x20c22780150066 0x341c3714015800e 0x128a014c02900fe 0x341c424835f090a)))))) (w 0x65c00a85b90052 0x159c011800f0276 0x2c2bd80070036 0xf8022))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,6936696433977102327948),(2,1805962143481282566),(3,1589294),(4,1035934579138183283),(5,7600932356759321239584),(7,8855310953771570749472),(8,1035934579137863712),(12,16106512419),(14,247603725626905152964817698822),(15,11408883727),(16,69823399115024125177364512),(21,126455045496879),(22,846761402274250785),(23,8523350638984000815243),(24,7932775542222855282762),(26,117661637206151),(27,74961444564879537506738208),(28,9150566962938663297094),(29,113811735502881),(31,3689641575109122850830),(32,297139765346323937801433120802),(34,15052993567545541001241),(35,9187564043223360757807),(41,5963280979563838061115823297224710),(43,1080990362124238912),(44,5050889508412469442652308184350752),(45,34155844045687832680071182),(48,8891848614114295668751),(49,219),(52,103915124482205),(55,94018043199622),(56,136901480046764),(58,8892366578107141742625),(59,163354646046374776091453165768989286187018),(64,247616118039006004288682319906),(66,1349352994639095790724929358418317121048281102),(67,12282405043),(72,118207902605344),(80,616566985831221806749401137199),(81,119309226369078),(87,981897976182661184),(91,78074721927201),(92,10537361547),(106,126456119214201),(111,1080990362124550243),(112,9150621008333282427014),(118,2332729671694228797331117286055951),(120,2028436574538521828220662286909465),(124,1378131176279400466),(126,2051917664898095277671158337223403857632149514),(127,136903090692231),(138,1837535175132176416),(142,10404368996933625331722),(144,69823804997472681343860919),(145,8043748803868984664179),(147,19109721492803252272932525194952695818),(150,114),(152,66528171884636),(154,156546505999786020166476824451323407892503),(155,8275507875632446766181751873355808),(157,14362787926),(161,1080984320984793200),(164,41209759567496809263121624232876507190),(167,101167351931027),(173,5839151168),(176,1338197175528056898270826529612242982835339296),(180,118210788769938),(181,1080977165501472815),(184,168229104672791),(215,20106601897586841973482080276253327366),(219,50029926727699),(223,136901547188390),(231,16322417255883433553510406),(243,873798945037435014),(244,932325396812185633),(245,6576889867),(256,10847144912192706764806),(261,1117019159479083107),(266,1035920284480225327),(268,544998784414572631),(322,55310754540297489769226254),(327,102158474949975365736874002),(332,2454419169696487913173230742003718),(370,1823976541990764550),(396,5030577358323123591058196586299424),(397,1841990940500246534),(409,827452),(412,698121170335785047),(415,15089828484155839725578),(431,8523413684433464639535),(460,9150566958536456036439),(463,2332724718724998253256490438705158),(468,63228026216527),(474,9187564044321865908271),(483,9187564043226314096687),(485,1837530777085747287),(494,12027664488512367419398),(495,12027736546106405347334),(496,8043298378478862467094),(502,1121496924475826326),(508,508966138500620335),(516,9187559539076192723097),(520,8523413693780991590447),(521,1035941725024346159),(529,12175256455500821782538),(534,1837523629186318408),(542,56631425966121),(549,704545),(563,7718346802),(608,19109721492803252272932525194952785930),(647,19109721492803252272950563782852345882),(654,1121523864993980569),(658,4243192539749491818523),(670,12214255649),(680,14630469665),(685,3154403342),(691,1859699),(750,98414076256354),(755,66528171851864),(767,544998783407841367),(807,127008090284239),(832,7718191139),(836,3318043),(838,14499591230488700059682),(841,255045873156951779398740230154),(844,3186983),(855,3186995),(859,1472695771055865862),(866,3219787),(891,1823983689890152463),(915,113262784274447),(929,1841990940970115082),(932,83568991264832),(943,123616354697173141394153506),(972,128100822999078),(1015,66528171802674),(1029,6714970662938188570656),(1031,284757040001736913736708653078),(1034,119861129666661),(1040,75264487744095128156168307),(1070,30225543783293934528364558),(1072,1035891140911956006),(1076,1117005965138223182),(1093,16107044897),(1098,1837523629521862681),(1100,8486326530504804843567),(1106,508942495779250208),(1107,113813010628679),(1122,508942496047685664),(1134,1117010367546597430),(1140,127008023109774),(1143,1121523862913581171),(1161,1035891693687668786),(1170,1837523629454778400),(1179,30226576909058350736801826),(1184,66528171671602),(1187,66528171753532),(1205,1117012560395837527),(1209,126451555524672),(1227,16712081639),(1241,6107627552),(1274,119860660633798),(1278,15089887047995372142626),(1294,7785554012),(1295,522480784868335698),(1321,8855419003328787046479),(1323,10133700622),(1338,8892371075658583056529),(1359,66526628208672),(1360,63229502742570),(1362,63227757641747),(1376,1044962122311327951),(1392,66528171925595),(1411,131955221250102),(1419,66524815990816),(1421,50581897388064),(1422,117269494144196338226946082),(1425,122105197422654854925770786),(1428,113812741644303),(1476,63229167198250),(1484,43433863675926),(1487,119852673531936),(1490,16107814976),(1491,1179681),(1497,113253993013263),(1507,108809485518330779562426408),(1533,16712081577),(1541,63228831383590),(1558,63228898762790),(1598,1116992770998689846),(1633,43435675926575),(1667,127007485730951),(1679,2271889873847502041422045460684834),(1687,43433863675930),(1702,108807751488354105707266086),(1720,136354072559709),(1721,1117012562409095200),(1747,7158165463545855164550),(1751,16643981345),(1761,55313890563351764820819982),(1766,1277985),(1798,1080977167783157775),(1800,6107578379),(1809,1245217),(1827,2957639),(1833,15435874337),(1840,80273610948641)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x6dc1ef86810d6d 0xe44b583fd099a 0x444227813b07c2 0x18c04a808f0276) (w 0x3c1e3857b033a 0x159c208813b0222 0x2e00380110016 0x1efc4058b170ebd)) (q (w 0x1f543e58771022a 0x2c1c3e28567078e 0x3e0058011000e 0x121440784710269) (w 0x18c3e489b30a76 0x113c3e587710af6 0x28c327813b0fa2 0x560058011001e))) (q (q (w 0x4ec46e8149153d 0x17a40238c7d0faa 0x28c007864f002a 0x1c008857b0016) (w 0xd2c10481be8017 0x26c1428b98801f 0x564fe80448023 0x6e58b875f0229)) (q (w 0x2e94011c29b0021 0x229402088c48053 0xa43c187f302d6 0x18ec003800b0af6) (w 0x2874313842c8053 0x11d421e893713fa 0x2294462856108e2 0x8c41688290f06)))) (q (q (q (w 0x1c0058029174a 0x287419d89368053 0x21a445288c508ea 0x8c41487831066) (w 0x1c0058029174a 0x14742c381be8047 0x13bc3a384eb069a 0xa64298925112a)) (q (w 0x2254014811f0e8d 0x27f42348853124a 0x20bc3ca88530742 0xa600387ff0526) (w 0x147408f858709d5 0x3c43a340338a2a 0xa419281bf0066 0x214c003828d0526))) (q (q (w 0xfc3ff882f0f2a 0xa63ff8853000e 0x20bc41e806314a5 0x7ac3a180448067) (w 0x11a40ce8d2f0e8e 0x1c01480df0812 0xa6417879510a6 0xa4433801b10b9)) (q (w 0x383441787ff0066 0x2c01188530f2a 0x295c6e1401b800e 0xa6042860a8047) (w 0xa3a019c9970035 0xab437081370e92 0xc8c002831b069a 0x1dc0f781fb037e))))) (q (q (q (q (w 0x11a407d80c703d6 0x1ff44b98b991a5e 0x1fcc5d987790ff2 0x541d040058c76) (w 0x211a00ac46901e2 0x28441d83a900c6 0x3ec42780150e8a 0x44149828d1732)) (q (w 0x1a4a00ac09b0ab6 0x15841c3816103d6 0xe842ad828d018e 0x7ac08081ce8073) (w 0x15ac0eb84670e82 0x7bc03b403d818e 0x158419281eb037e 0x18ec17f803d0072))) (q (q (w 0x446978b99018e 0x23ba01cc09b0ab6 0x6fc04381ef0f32 0x5401c834d07da) (w 0x562f48b9901f6 0x2c7434c82010039 0x391c1ee401d8526 0x302c6168d4d07fe)) (q (w 0xe62b0809504e6 0x1a4c19186290bb9 0x31c0f5807703de 0xe40ce819b01f6) (w 0xe62b0828d0526 0x1a340df86f1178d 0xe2c1c38325087a 0xf631d83a3074a)))) (q (q (q (w 0x7ac39d834d01f9 0x18ec0ce819b020a 0x1b14378403f8f06 0x173c6a685d70846) (w 0x23c13882731712 0xe42658059007e 0x1e0c2b0803d0526 0x1400a882d1052)) (q (w 0x1c019863b0bd2 0x14a002c01b0016 0x2c8c58e82e50d32 0xc200ac55b0526) (w 0x1fdc5cf841b0a76 0xc65cc80fb00c6 0xc43fa8063015d 0xce03180368063))) (q (q (w 0xe5c4a383330101 0x2c5c2358d1f0c8e 0x171c30640378c42 0x9407c8cc304fa) (w 0x2c7400e86af004e 0x17a401b8032804f 0x156c5cc80fb0af6 0xce00380110136)) (q (w 0xdc42080630731 0x156c01880110066 0x6c2bd80050bd2 0x46003809b0016) (w 0xc629d85490239 0x9e04d855b004d 0xa6406780cd1281 0xce0cc819d012a)))))) (q (q (q (q (q (w 0xc413e85c30261 0x3e400080250c1a 0x1a240cb80c7003a 0x658e86af1646) (w 0x9606480cb0c1d 0x2c8c00086f70335 0xa62000c033004a 0x442e8031812a)) (q (w 0x1c58b8033004a 0x1e0c414857b05fe 0x1441986210fe6 0xa2008c00b0022) (w 0x1ff4401862112e6 0xbfc5d987790ff2 0x1400880070016 0x18340b883a0806f))) (q (q (w 0xb9431483870d66 0xa3403b81fb0d26 0x218c105885d03d6 0x31c04d855b10b6) (w 0x217201fcb991a5e 0x26c2ad884f004e 0x9e5cc8d2f018e 0x18842ad85610051)) (q (w 0x7ac0fd81ce8053 0x15b42b58467185a 0x188458b80270052 0x34bc2ad80c7007e) (w 0xc2013c09b1732 0x21a40148033004a 0x20b441487831066 0x140088037004e)))) (q (q (q (w 0x17a400582ff000e 0x19941d040058036 0x9bc0df8b89064a 0x1a343788d4d03de) (w 0xa4c146863b0c52 0x49c4244011807a 0x15bc1fc88528037 0xf2c5cf40278ada)) (q (w 0x18c3fb8167067e 0x1fd40cd87f90ef2 0x3fc0ce80fb0042 0x1fdc076850e8043) (w 0x1de4227806302b6 0x23a43fa857b0ff2 0x1fda010c0210106 0x226403182ad0a4a))) (q (q (w 0xa60ce819b01f6 0x20c13a88a710c1 0x25cc20a8aa10052 0x1ffc01080570ffa) (w 0x1a4a010c0ff000e 0x1c448982510c52 0x59c44c8077055a 0x6740cd80fb018e)) (q (w 0x1ff43fc87790c76 0x1fdc4cb87fd00c2 0x1c01085e900c6 0x86005800501fe) (w 0x74327810f1079 0x14ec4d98b1b09de 0x31c013805b0af6 0x212200ec19d0336))))) (q (q (q (q (w 0x8c02d801d0286 0x9c00c80ff05fe 0xa6c020401d800e 0x1c31d88a5118a) (w 0xa400d883c8053 0x20c04788e900c6 0x1c00c8027003a 0x144cb857b089e)) (q (w 0x177200dc0210016 0x217c06f88990022 0x640ce805b01f6 0x78c410401d804e) (w 0x229419281bf042a 0x175c1cf4029800e 0x182c6058b8907a6 0x4413982710072))) (q (q (w 0xa442f80df007a 0x9c00e808f012a 0x18ec22780070032 0xe43a2401181fe) (w 0x2c8c172810f0202 0xc941a683a1070e 0x854233804b037e 0x22645fd82ad03ce)) (q (w 0x156c01180fb018e 0x18ec003819d0336 0x17442e640198bd2 0xc941d282710bf6) (w 0x118c1da8415037e 0x4400c80830bfa 0x113c00380210036 0x46005800501fe)))) (q (q (q (w 0x188401980250531 0x217200cc0951082 0xa6400ac19b002a 0x2c5c019810b021e) (w 0x193c27785e68037 0x2b0427785911ae6 0x762b3864f0242 0x1fe43fa80630631)) (q (w 0x8600e857b089e 0x42c08781970029 0x35c440784c11636 0x21342428e110f3a) (w 0x20542bd80071082 0x64000885c802b 0x63108b170036 0x660e481cb0fdd))) (q (q (w 0x5400c88150001 0x1c00e802100c6 0x2c2bd844f05fe 0x382000c0050022) (w 0x48c06a884d0122 0x14008800100c6 0xce407040158016 0x3544208d71109a)) (q (w 0x400a8063006a 0x600880050016 0x403180af0895 0x6fa002c0010366) (w 0x2ca4296400b869a 0x341c1af4011833e 0x44426d83cd0ace 0x12145d380050a7a))))))) (q (q (q (q (w 0x422580070aa2 0x3dc016401580c6 0x3984017806b0172 0x2c0a7806903d2) (w 0x5401d800f069a 0x388c6e68ba7000a 0x2b84445400f8002 0x42a8800f1b5e)) (q (w 0xf34008400f80c6 0x1ac05b401189b6 0x4200cc02b03d2 0x14f4004811102aa) (w 0x1544242800f000a 0x26000844b00c6 0x2c0a780191b4d 0x1c004803b069a))) (q (q (w 0x37345d3800f000a 0x36ba004c0011c46 0x394c44580090432 0x26000844b001e) (w 0x2a9426a810f035d 0x1e4001400f89b6 0x11944fa806903d2 0x150400783cd0b1e)) (q (w 0x15ac7088a1f0a7e 0x6842ff855f0396 0x12146838e231b9a 0x5453a86210896) (w 0x265c6d780630aa2 0x388c0048005174e 0x403a80038002 0x104c005400f8012)))) (q (q (q (w 0x3546d7400b97f6 0xc007803b0016 0x2400280071c46 0x34000c12d0002) (w 0x161d880008007 0x2003c0130001 0xecc0004009802e 0xc004806e8017)) (q (w 0x3ec0b44003800e 0x24404844b033a 0x7a003c001000a 0x1c9c00340038006) (w 0xea409640098002 0x20340008805001b 0x26000800900c6 0xe0048003000d))) (q (w 0xc031800d1019 0x2c22e8001100a 0xa 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h40 h48 h53 h55 h59 h61 h62 h79 h88 h95 h96 h112 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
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
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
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
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4076 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,Z941,(R u40 (R u34 Z1810 34) 40),Z2912⟩,⟨(R Z298 u66 66),(R (R Z1176 u88 88) u95 95),Z2067,Z3382⟩,⟨(R u15 Z517 15),Z1343,(R u48 Z2236 48),Z3866⟩,⟨Z702,(R u62 Z1507 62),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3992⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4099,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z982 18),(R u53 Z1872 53),(R u62 Z2966 62)⟩,⟨Z330,Z1197,Z2106,Z3517⟩,⟨Z554,(R (R Z1392 u95 95) u123 123),Z2276,Z3912⟩,⟨Z777,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2670,Z4017⟩⟩,⟨⟨⟨Z184,Z4122,Z184,Z184⟩,Z1051,(R u98 Z1936 98),Z3087⟩,⟨(R (R Z405 u88 88) u104 104),Z1260,(R u98 Z2154 98),Z3633⟩,⟨Z605,Z1418,(R u62 Z2337 62),Z3932⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u98 Z1732 98),(R u53 Z2706 53),Z4036⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4155,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1108 82),(R (R Z2007 u104 104) u119 119),(R (R u125 (R Z3175 u117 117) 125) u126 126)⟩,⟨(R u65 Z449 65),(R u18 Z1299 18),Z2205,Z3703⟩,⟨(R u15 Z630 15),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u53 Z2499 53),Z3953⟩,⟨(R u82 Z906 82),Z1777,Z2795,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R u98 Z1828 98),Z2932⟩,⟨(R u15 Z308 15),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2080,Z3447⟩,⟨(R u15 Z524 15),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2243,Z3898⟩,⟨Z720,Z1514,(R (R Z2641 u119 119) u123 123),Z3996⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4106,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z999 82),Z1887,(R u62 Z2972 62)⟩,⟨Z342,Z1205,Z2115,Z3545⟩,⟨(R Z561 u79 79),Z1398,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3918⟩,⟨(R u15 Z782 15),(R u34 (R u1 Z1663 1) 34),Z2679,Z4021⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4129,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1071 u117 117),(R u98 Z1949 98),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z420 1),Z1267,(R u98 Z2163 98),Z3641⟩,⟨Z612,Z1428,(R u62 (R u48 Z2345 48) 62),Z3937⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),(R (R (R (R u53 Z2721 53) u55 55) u61 61) u181 181),Z4040⟩⟩,⟨⟨⟨Z244,Z4165,Z244,Z244⟩,(R u82 Z1121 82),(R u48 (R u40 Z2013 40) 48),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨Z486,(R u82 Z1316 82),(R Z2220 u123 123),Z3756⟩,⟨(R u15 Z634 15),(R u125 Z1480 125),Z2541,Z3958⟩,⟨(R u82 Z912 82),Z1781,Z2859,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4089,(R u65 Z29 65),(R u65 Z29 65)⟩,Z963,(R u98 Z1841 98),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u15 Z315 15),Z1186,Z2089,Z3491⟩,⟨(R u15 Z531 15),Z1369,Z2257,Z3902⟩,⟨(R u15 Z725 15),Z1534,Z2647,Z4005⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4111,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1021 u88 88),(R Z1904 u117 117),Z2994⟩,⟨Z353,Z1239,(R u34 Z2122 34),Z3559⟩,⟨(R Z588 u140 140),Z1403,(R u125 Z2319 125),Z3923⟩,⟨(R u48 (R u15 Z786 15) 48),(R u98 (R u65 Z1689 65) 98),Z2690,Z4026⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4142,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1076,(R u40 Z1959 40),Z3117⟩,⟨(R u1 Z426 1),Z1282,Z2179,Z3651⟩,⟨Z616,Z1440,(R (R Z2378 u112 112) u126 126),Z3944⟩,⟨(R u82 (R u65 Z864 65) 82),Z1752,Z2753,Z4046⟩⟩,⟨⟨Z281,Z1132,(R u48 (R u40 Z2025 40) 48),Z3318⟩,⟨Z492,(R u82 Z1325 82),(R u48 Z2224 48),Z3794⟩,⟨Z651,(R u125 Z1492 125),(R u34 (R u18 Z2561 18) 34),Z3983⟩,⟨Z922,Z1792,(R u40 Z2878 40),(R Z4066 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4095,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z971 18),(R u53 Z1860 53),(R u125 Z2957 125)⟩,⟨Z319,Z1190,Z2097,Z3498⟩,⟨Z542,(R Z1388 u95 95),Z2269,Z3907⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z1618,Z2655,Z4011⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u53 Z1038 53),(R u34 Z1911 34),(R Z3017 u126 126)⟩,⟨(R Z401 u104 104),Z1251,(R u98 Z2145 98),Z3585⟩,⟨Z598,Z1411,(R u48 Z2331 48),Z3927⟩,⟨(R u48 Z793 48),(R u34 Z1726 34),Z2694,Z4031⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4148,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1087 18),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z441 65),Z1288,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3670⟩,⟨(R u15 Z620 15),Z1452,(R u48 (R u40 Z2450 40) 48),Z3948⟩,⟨(R u18 (R Z900 u2 2) 18),Z1765,(R u62 (R u53 Z2762 53) 62),Z4051⟩⟩,⟨⟨Z288,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u48 (R u40 Z2031 40) 48),Z3324⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),(R u48 Z2230 48),Z3847⟩,⟨Z663,Z1501,(R u98 (R u82 Z2587 82) 98),(R Z3987 u96 96)⟩,⟨Z935,Z1799,(R (R (R Z2908 u88 88) u104 104) u119 119),(R Z4071 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4077 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,Z948,(R u40 (R u34 Z1811 34) 40),Z2920⟩,⟨Z300,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2070,Z3385⟩,⟨(R u15 Z518 15),Z1344,(R u48 Z2240 48),Z3868⟩,⟨Z716,(R u62 Z1509 62),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3993⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4100,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z983 18),Z1874,Z2968⟩,⟨Z332,Z1199,Z2109,Z3521⟩,⟨Z558,(R (R Z1393 u95 95) u123 123),Z2283,Z3914⟩,⟨(R u15 Z779 15),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2671,Z4018⟩⟩,⟨⟨⟨Z185,Z4125,Z185,Z185⟩,Z1052,(R u98 Z1937 98),Z3091⟩,⟨Z406,Z1262,(R u98 Z2157 98),Z3635⟩,⟨Z606,Z1420,(R u62 Z2339 62),Z3933⟩,⟨Z830,(R u98 Z1735 98),(R u53 Z2707 53),Z4037⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4156,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u62 Z3194 62)⟩,⟨(R u65 Z450 65),(R u18 Z1303 18),Z2211,Z3704⟩,⟨(R u15 Z631 15),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2512,Z3954⟩,⟨(R u82 Z907 82),Z1778,(R (R Z2800 u117 117) u126 126),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,Z960,(R u98 Z1829 98),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u15 Z309 15),(R (R Z1181 u95 95) u119 119),Z2083,Z3449⟩,⟨(R u15 Z525 15),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2247,Z3899⟩,⟨Z721,(R u62 Z1515 62),(R (R Z2642 u119 119) u123 123),Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4107,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1000 82),Z1893,(R u62 Z2977 62)⟩,⟨Z345,Z1208,Z2116,Z3546⟩,⟨(R Z563 u79 79),Z1399,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3920⟩,⟨(R u15 Z783 15),(R u34 (R u1 Z1666 1) 34),Z2680,Z4022⟩⟩,⟨⟨⟨Z194,Z4130,Z194,Z194⟩,(R Z1072 u117 117),(R u98 Z1950 98),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z421 1),Z1273,Z2170,Z3642⟩,⟨Z613,Z1429,Z2362,Z3938⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R Z1745 u66 66) 98),(R (R (R (R u53 Z2722 53) u55 55) u61 61) u181 181),Z4042⟩⟩,⟨⟨Z275,(R Z1126 u88 88),(R u48 (R u40 Z2016 40) 48),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨Z488,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3765⟩,⟨Z637,(R u125 Z1482 125),(R u34 (R u18 Z2551 18) 34),Z3959⟩,⟨(R u82 Z914 82),Z1789,(R u40 Z2871 40),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4090,(R u65 Z30 65),(R u65 Z30 65)⟩,Z964,(R Z1850 u104 104),(R u125 Z2944 125)⟩,⟨Z316,Z1187,Z2091,Z3493⟩,⟨Z532,Z1370,Z2258,(R Z3903 u96 96)⟩,⟨(R u15 Z726 15),(R (R Z1548 u96 96) u126 126),Z2652,Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4112,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,Z1905,Z2995⟩,⟨Z380,Z1242,(R u34 Z2125 34),Z3560⟩,⟨(R Z590 u140 140),Z1404,(R Z2324 u111 111),Z3924⟩,⟨(R u48 (R u15 Z787 15) 48),(R u98 (R u65 Z1692 65) 98),Z2691,Z4027⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4145,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),(R u40 Z1962 40),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z434 65),Z1283,Z2185,Z3661⟩,⟨Z617,(R Z1441 u96 96),(R (R Z2379 u112 112) u126 126),Z3945⟩,⟨(R u82 (R u65 Z866 65) 82),Z1754,(R u62 (R u53 Z2755 53) 62),Z4047⟩⟩,⟨⟨Z282,Z1135,(R u48 (R u40 Z2026 40) 48),Z3319⟩,⟨Z495,(R u82 Z1328 82),Z2226,Z3799⟩,⟨Z652,(R u125 Z1493 125),(R u98 (R u82 Z2577 82) 98),Z3984⟩,⟨Z924,Z1794,(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4096,Z88,Z88⟩,(R u18 Z972 18),(R u53 Z1866 53),Z2958⟩,⟨(R u15 Z320 15),Z1191,Z2100,Z3500⟩,⟨Z546,(R (R Z1389 u95 95) u123 123),(R Z2270 u112 112),Z3908⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z1620,Z2656,Z4012⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,(R u53 Z1039 53),(R u40 (R u34 Z1916 34) 40),Z3071⟩,⟨(R (R Z402 u88 88) u104 104),Z1254,(R u98 Z2148 98),Z3586⟩,⟨Z599,Z1412,(R u62 (R u48 Z2332 48) 62),Z3928⟩,⟨(R u48 Z796 48),(R u34 (R Z1729 u2 2) 34),Z2696,Z4032⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4149,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1089 18),Z1997,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u65 Z443 65),(R u18 Z1290 18),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3691⟩,⟨(R u15 Z621 15),Z1453,(R u48 (R u40 Z2453 40) 48),Z3949⟩,⟨(R u82 Z901 82),Z1766,(R u62 Z2767 62),Z4052⟩⟩,⟨⟨Z289,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u40 Z2034 40),Z3325⟩,⟨Z512,(R u82 Z1334 82),Z2231,Z3848⟩,⟨Z664,Z1502,Z2594,(R Z3988 u96 96)⟩,⟨Z936,(R u40 (R u34 Z1800 34) 40),(R (R (R (R Z2909 u88 88) u104 104) u119 119) u128 128),(R Z4072 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4080,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z950,(R u34 Z1813 34),Z2921⟩,⟨(R u15 Z302 15),(R (R Z1178 u88 88) u119 119),Z2076,Z3424⟩,⟨(R u15 Z519 15),Z1349,(R u48 Z2241 48),Z3895⟩,⟨Z718,(R u62 Z1510 62),Z2624,Z3994⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4103,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z985 18),Z1880,Z2969⟩,⟨Z333,Z1200,Z2111,Z3524⟩,⟨(R Z559 u79 79),Z1394,Z2294,Z3915⟩,⟨(R u15 Z780 15),(R (R (R Z1631 u31 31) u64 64) u160 160),Z2673,(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z186,Z4126,Z186,Z186⟩,Z1057,(R u98 Z1938 98),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z411 1),Z1264,(R u98 Z2158 98),Z3637⟩,⟨Z607,Z1423,(R u62 (R u48 Z2341 48) 62),Z3934⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R u53 Z2710 53),Z4038⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4162,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1119 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u62 Z3195 62)⟩,⟨(R u65 Z452 65),(R u18 Z1305 18),(R (R Z2217 u111 111) u123 123),Z3706⟩,⟨(R u15 Z632 15),(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2537 u117 117),Z3955⟩,⟨(R u82 Z909 82),Z1779,(R (R Z2801 u117 117) u126 126),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4084,(R u65 Z27 65),(R u65 Z27 65)⟩,Z961,(R u98 Z1839 98),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨Z310,Z1184,Z2086,Z3488⟩,⟨(R u15 Z529 15),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2252,Z3900⟩,⟨Z722,(R u62 Z1516 62),(R (R Z2645 u119 119) u123 123),Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4108,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),(R Z1901 u117 117),(R u62 Z2978 62)⟩,⟨(R Z348 u79 79),Z1235,Z2117,Z3547⟩,⟨(R Z564 u79 79),Z1400,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3921⟩,⟨(R u48 (R u15 Z784 15) 48),(R u34 (R u1 Z1668 1) 34),Z2681,Z4023⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4131,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1074 u117 117),(R Z1955 u104 104),Z3111⟩,⟨(R u1 Z423 1),Z1274,Z2172,Z3644⟩,⟨Z614,Z1430,Z2364,Z3941⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,(R (R (R (R u53 Z2724 53) u55 55) u61 61) u181 181),Z4043⟩⟩,⟨⟨Z276,Z1129,(R u48 (R u40 Z2019 40) 48),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨Z489,(R u82 Z1322 82),(R (R Z2222 u111 111) u123 123),Z3773⟩,⟨Z643,Z1490,(R u34 (R u18 Z2557 18) 34),Z3981⟩,⟨(R u82 (R Z916 u66 66) 82),Z1790,Z2872,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,Z1852,Z2948⟩,⟨(R u15 Z317 15),Z1188,Z2093,Z3495⟩,⟨Z536,Z1375,Z2259,Z3905⟩,⟨(R u15 Z729 15),(R (R Z1552 u96 96) u126 126),Z2653,Z4009⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4114,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u53 Z1027 53),(R u40 (R u34 Z1906 34) 40),Z3007⟩,⟨Z384,Z1247,(R u34 Z2131 34),Z3561⟩,⟨Z593,Z1406,Z2329,(R Z3925 u96 96)⟩,⟨(R u48 Z790 48),(R u98 (R u65 Z1694 65) 98),Z2692,Z4028⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4146,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),(R u40 Z1965 40),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z437 65),Z1285,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3663⟩,⟨Z618,(R Z1446 u96 96),(R u48 (R u40 Z2446 40) 48),(R Z3946 u96 96)⟩,⟨(R u18 Z890 18),Z1763,(R u53 Z2757 53),Z4048⟩⟩,⟨⟨Z283,Z1141,(R u48 (R u40 Z2028 40) 48),Z3321⟩,⟨Z497,(R u82 Z1329 82),(R u48 Z2228 48),Z3800⟩,⟨Z653,(R Z1494 u95 95),(R u98 (R u82 Z2583 82) 98),Z3985⟩,⟨Z926,Z1795,(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4097,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),Z1867,(R Z2962 u123 123)⟩,⟨Z323,Z1192,Z2102,Z3505⟩,⟨Z547,(R (R Z1390 u95 95) u123 123),(R Z2271 u112 112),Z3910⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z1623,Z2664,Z4013⟩⟩,⟨⟨⟨Z172,Z4120,Z172,Z172⟩,(R u53 Z1043 53),(R u40 (R u34 Z1917 34) 40),Z3085⟩,⟨(R (R Z403 u88 88) u104 104),Z1256,(R u98 Z2151 98),Z3613⟩,⟨Z600,Z1413,(R u48 Z2333 48),Z3929⟩,⟨Z814,(R u98 Z1730 98),Z2697,Z4034⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4150,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1094 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u65 Z446 65),(R u18 Z1293 18),Z2198,Z3692⟩,⟨(R u15 Z622 15),Z1455,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z3950⟩,⟨(R u82 Z902 82),Z1768,(R u62 Z2768 62),Z4053⟩⟩,⟨⟨Z293,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2064,Z3327⟩,⟨(R u15 Z513 15),Z1337,Z2233,Z3849⟩,⟨(R Z670 u79 79),Z1503,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3990⟩,⟨Z937,(R u34 Z1801 34),(R (R (R (R Z2910 u88 88) u104 104) u119 119) u128 128),(R Z4073 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4081,(R u65 Z24 65),(R u65 Z24 65)⟩,Z951,(R u98 Z1827 98),Z2922⟩,⟨(R u15 Z305 15),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2077,Z3445⟩,⟨Z522,Z1355,(R u48 Z2242 48),Z3896⟩,⟨Z719,(R u62 Z1513 62),Z2630,Z3995⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4104,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z998 82),Z1882,(R u62 Z2971 62)⟩,⟨Z336,Z1202,Z2112,Z3525⟩,⟨(R Z560 u79 79),Z1395,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3916⟩,⟨(R u48 (R u15 Z781 15) 48),Z1659,Z2678,Z4020⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4127,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1063,(R u98 Z1948 98),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z417 1),Z1265,(R u98 Z2160 98),Z3639⟩,⟨Z609,Z1424,(R u62 (R u48 Z2343 48) 62),Z3936⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),(R u53 Z2719 53),Z4039⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4163,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),(R (R Z2010 u111 111) u119 119),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z455,(R u18 Z1306 18),(R (R Z2219 u111 111) u123 123),Z3726⟩,⟨(R u15 Z633 15),(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2539 u117 117),Z3957⟩,⟨(R u82 Z910 82),Z1780,(R (R Z2804 u117 117) u126 126),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4088,(R u65 Z28 65),(R u65 Z28 65)⟩,Z962,(R u98 Z1840 98),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u15 Z314 15),Z1185,Z2088,Z3489⟩,⟨(R u15 Z530 15),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2253,Z3901⟩,⟨Z723,Z1532,(R (R Z2646 u119 119) u123 123),Z4002⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4110,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),(R Z1903 u117 117),Z2989⟩,⟨(R Z352 u79 79),Z1236,(R u34 Z2119 34),Z3553⟩,⟨Z565,Z1401,(R u125 Z2308 125),Z3922⟩,⟨(R u15 Z785 15),(R u34 (R u1 Z1669 1) 34),Z2682,Z4024⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4141,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1075 u117 117),Z1958,Z3113⟩,⟨(R u1 Z424 1),Z1277,Z2174,Z3649⟩,⟨Z615,Z1436,(R (R Z2376 u112 112) u126 126),Z3942⟩,⟨(R u82 (R u65 Z862 65) 82),Z1751,(R (R (R (R u53 Z2726 53) u55 55) u61 61) u181 181),Z4044⟩⟩,⟨⟨Z277,Z1130,(R u48 (R u40 Z2020 40) 48),Z3317⟩,⟨Z491,(R u82 Z1323 82),Z2223,Z3793⟩,⟨Z650,(R u125 Z1491 125),(R u34 (R u18 Z2560 18) 34),Z3982⟩,⟨Z917,Z1791,(R u40 Z2875 40),(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,Z967,Z1854,(R u125 Z2956 125)⟩,⟨(R u15 Z318 15),Z1189,Z2094,Z3496⟩,⟨Z541,Z1381,Z2265,Z3906⟩,⟨(R u15 Z735 15),Z1617,Z2654,Z4010⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u53 Z1032 53),(R u34 Z1910 34),(R Z3016 u126 126)⟩,⟨(R Z400 u88 88),Z1248,(R u34 Z2134 34),Z3582⟩,⟨Z595,Z1407,(R u48 Z2330 48),Z3926⟩,⟨Z791,(R u98 (R u65 Z1695 65) 98),Z2693,Z4030⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4147,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),Z1971,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z440 65),Z1286,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3665⟩,⟨(R u15 Z619 15),Z1447,(R u48 Z2448 48),Z3947⟩,⟨(R u18 Z898 18),Z1764,(R u62 (R u53 Z2761 53) 62),(R Z4050 u96 96)⟩⟩,⟨⟨Z287,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u48 (R u40 Z2029 40) 48),Z3323⟩,⟨Z498,(R u82 Z1331 82),(R u48 Z2229 48),Z3823⟩,⟨Z654,Z1500,(R u98 (R u82 Z2586 82) 98),Z3986⟩,⟨Z934,Z1796,(R (R (R Z2907 u88 88) u119 119) u128 128),(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4098,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z981 18),(R u53 Z1868 53),Z2965⟩,⟨Z329,Z1196,Z2103,Z3506⟩,⟨Z548,(R Z1391 u123 123),(R Z2275 u112 112),Z3911⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R Z1628 u31 31) u64 64) u160 160),Z2665,Z4014⟩⟩,⟨⟨⟨Z175,Z4121,Z175,Z175⟩,Z1044,(R u34 Z1922 34),Z3086⟩,⟨(R (R Z404 u88 88) u104 104),Z1259,(R u98 Z2152 98),Z3632⟩,⟨Z604,Z1415,(R u62 Z2335 62),Z3930⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1731 98),Z2699,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4154,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),(R (R Z2006 u104 104) u111 111),(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u65 Z447 65),(R u18 Z1297 18),Z2200,Z3697⟩,⟨Z628,Z1464,Z2488,Z3951⟩,⟨(R u82 Z903 82),Z1769,(R u62 Z2773 62),Z4054⟩⟩,⟨⟨(R Z296 u66 66),Z1167,Z2065,Z3328⟩,⟨Z516,Z1341,(R u48 Z2235 48),Z3854⟩,⟨Z671,(R u62 Z1504 62),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3991⟩,⟨Z940,(R u34 Z1802 34),(R (R (R Z2911 u88 88) u104 104) u128 128),(R Z4075 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
