import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2564744 : Store4 := (node (node (node (node (node (lf 90119) (lf 12550840499) (lf 53332287348761) (lf 3293523)) (node (lf 47832447000599) (lf 1414163272303001642) (lf 63229100089443) (lf 123154966773776)) (node (lf 15100780697) (lf 5436416071) (lf 16175177905) (lf 14630469699)) (node (lf 102266259734699) (lf 123709085573325) (lf 3490077) (lf 102266259734699))) (node (node (lf 15944059559947) (lf 7852171285) (lf 12765570287955625001034) (lf 3514795)) (node (lf 31337759301653) (lf 4094124077) (lf 1892455) (lf 16644243480)) (node (lf 125356406571176) (lf 58829174300683) (lf 133605831098546) (lf 133055269191766)) (node (lf 15906218155) (lf 12470404365078758056002) (lf 3162411) (lf 15906218155))) (node (node (lf 43433863536651) (lf 1396146674501730326) (lf 6241869901) (lf 3309933)) (node (lf 120407194837147) (lf 21475328048) (lf 132506789404873) (lf 123155906297886)) (node (lf 126456052383911) (lf 5436448781) (lf 1121530463204868280) (lf 16644833376)) (node (lf 97318524510351) (lf 7852466261) (lf 3506487) (lf 97318524510351))) (node (node (lf 1466517) (lf 11511025036863824265240) (lf 6510338127) (lf 3473789)) (node (lf 1302559) (lf 56630687899719) (lf 129207851638955) (lf 16644423726)) (node (lf 15637881001) (lf 114912858300615) (lf 3285391) (lf 15637881001)) (node (lf 97318524493969) (lf 47834326425623) (lf 3178821) (lf 97318524493969)))) (node (node (node (lf 4764852231) (lf 133603213631667) (lf 123709622509781) (lf 3490135)) (node (lf 10256777044238889312262) (lf 103916399648939) (lf 133606435250403) (lf 85772107743256)) (node (lf 123155772539024) (lf 7047094345) (lf 1990771) (lf 119860592590926)) (node (lf 3288703019) (lf 132505178595529) (lf 3473695) (lf 3288703019))) (node (node (lf 112161730035853) (lf 12685090997) (lf 121510733439179) (lf 3342691)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 1612345298024710182) (lf 113260167282716)) (node (lf 30239724199943) (lf 120410416455883) (lf 13724904574675183108148) (lf 15369715802)) (node (lf 15906349229) (lf 133605092925651) (lf 3359023) (lf 15906349229))) (node (node (lf 43433863667727) (lf 828762948696850582) (lf 6510321741) (lf 3391859)) (node (lf 12550660251) (lf 680003) (lf 132506789159081) (lf 16107421726)) (node (lf 3825541159) (lf 15906480331) (lf 208914994659388) (lf 1966181)) (node (lf 96768768688270) (lf 14564368595) (lf 3391803) (lf 96768768688270))) (node (node (lf 1728663) (lf 136901614297257) (lf 6376087583) (lf 3383707)) (node (lf 1288081172555022350) (lf 56630687883271) (lf 129758144315562) (lf 119858981978166)) (node (lf 58827026571307) (lf 114363102478534) (lf 3449251) (lf 58827026571307)) (node (lf 132503030800529) (lf 12617996332616565440534) (lf 3342661) (lf 132503030800529)))) (node (node (node (lf 109962438246537) (lf 1482805) (lf 123709622509721) (lf 3391835)) (node (lf 100615985504407) (lf 846779546229620890) (lf 827491) (lf 113259898847256)) (node (lf 811043) (lf 13490512009) (lf 1666395641519816786) (lf 126457662455886)) (node (lf 3288702989) (lf 132505178595473) (lf 3195173) (lf 3288702989))) (node (node (lf 17043571204103) (lf 16443220149) (lf 120960977551514) (lf 3539303)) (node (lf 50029859676187) (lf 4094009373) (lf 127008828350631) (lf 126454307012636)) (node (lf 88859811084653856798556166) (lf 119860593524939) (lf 1103514964915290292) (lf 133055537627226)) (node (lf 26941189349391) (lf 16309199059) (lf 3522863) (lf 26941189349391))) (node (node (lf 113811198713999) (lf 101167352037526) (lf 123709890977997) (lf 3309941)) (node (lf 1286173) (lf 1679561) (lf 59930565173291) (lf 13825064995)) (node (lf 7046897705) (lf 1695823) (lf 2040033) (lf 2031845)) (node (lf 3288719405) (lf 16443449557) (lf 3522875) (lf 3288719405))) (node (node (lf 945853788618670228) (lf 1116994424628740248) (lf 1843297) (lf 3506559)) (node (lf 87421510402190) (lf 118211393167559) (lf 7315742765) (lf 16107618358)) (node (lf 58827831861259) (lf 1712209) (lf 3383707) (lf 58827831861259)) (node (lf 63225610018867) (lf 118761685926086) (lf 3162443) (lf 63225610018867)))) (node (node (node (lf 2885804043) (lf 4094107701) (lf 9150593986187843240136) (lf 3318163)) (node (lf 14429708439) (lf 846779546229620890) (lf 1876195) (lf 10201374744)) (node (lf 1876137) (lf 1663051) (lf 134706483716307) (lf 123159664394326)) (node (lf 90673421238059478307651596) (lf 50033618231379) (lf 3326245) (lf 90673421238059478307651596))) (node (node (lf 43432789811215) (lf 31339772698647) (lf 53332555817037) (lf 3359083)) (node (lf 50031738740763) (lf 103916399599773) (lf 127558852591782) (lf 100066161770526)) (node (lf 127005875314855) (lf 5436448843) (lf 16712016089) (lf 126458870415456)) (node (lf 1360113478899417102) (lf 16309248211) (lf 3309875) (lf 1360113478899417102))) (node (node (lf 113261375783055) (lf 3825655849) (lf 1008927827197329612) (lf 3219847)) (node (lf 12684861589) (lf 125358554317000) (lf 1630362445917274154) (lf 2031651)) (node (lf 15637749927) (lf 12322848423588720623686) (lf 3187075) (lf 16644915306)) (node (lf 3288670225) (lf 1761367) (lf 3473729) (lf 3288670225))) (node (node (lf 1237015) (lf 33539064487979) (lf 1585320401323098192) (lf 86871082516496)) (node (lf 10671562897) (lf 117661570236615) (lf 130307900154029) (lf 119859250413626)) (node (lf 102816082665643) (lf 44535523123217) (lf 3293467) (lf 102816082665643)) (node (lf 11289920813158069854242) (lf 118211594469526) (lf 3457359) (lf 11289920813158069854242))))) (node (node (node (node (lf 1161964990027087878) (lf 133603213615283) (lf 53332287332377) (lf 3342675)) (node (lf 30238650327047) (lf 1414163272303001626) (lf 106993846205060452603936802) (lf 126453501706256)) (node (lf 15100780689) (lf 5973286983) (lf 16175145169) (lf 1966147)) (node (lf 128654538801323) (lf 132505178595533) (lf 3359007) (lf 128654538801323))) (node (node (lf 24740957921293) (lf 12416622771) (lf 12765570287955625000986) (lf 3539297)) (node (lf 14563877013) (lf 4094124061) (lf 1612345848116297798) (lf 86871887822876)) (node (lf 1368103) (lf 58829979607051) (lf 2007157) (lf 16644751446)) (node (lf 12685025453) (lf 12470512451469814947906) (lf 3244331) (lf 12685025453))) (node (node (lf 25840603750407) (lf 1396146124410372118) (lf 6241869853) (lf 3285391)) (node (lf 12550643867) (lf 21475295280) (lf 132506789404841) (lf 10604027934)) (node (lf 126456052433063) (lf 7315496973) (lf 7852630077) (lf 15435874405)) (node (lf 96218744414351) (lf 5973385237) (lf 3522871) (lf 96218744414351))) (node (node (lf 1728661) (lf 101717107974297) (lf 6510338079) (lf 3506557)) (node (lf 17044242358287) (lf 56630687948871) (lf 129758144512202) (lf 102266795671606)) (node (lf 8560118009301034123400) (lf 114912858300559) (lf 3293443) (lf 8560118009301034123400)) (node (lf 132503030849705) (lf 12617996333166656897094) (lf 3195205) (lf 132503030849705)))) (node (node (node (lf 2617434119) (lf 16308953267) (lf 136903762043093) (lf 3539287)) (node (lf 10671562903) (lf 103916399648923) (lf 128658297356515) (lf 86871619387416)) (node (lf 319523) (lf 14027399367) (lf 64329148555347) (lf 123159127523406)) (node (lf 4094009387) (lf 114912858284177) (lf 3490079) (lf 4094009387))) (node (node (lf 1171471) (lf 12416622741) (lf 120960977617098) (lf 3408231)) (node (lf 1269787) (lf 4094124061) (lf 128108608643271) (lf 117658213859356)) (node (lf 56628540203047) (lf 129206509478091) (lf 136905641320661) (lf 126458467762266)) (node (lf 8707709976289488486540) (lf 14430150867) (lf 3408175) (lf 8707709976289488486540))) (node (node (lf 81605370723237347941498886) (lf 101167352135846) (lf 53332555702301) (lf 3424627)) (node (lf 14698143899) (lf 811075) (lf 8855486620552901755048) (lf 133051511095326)) (node (lf 7046766631) (lf 14832771277) (lf 208914457788476) (lf 1966309)) (node (lf 96768768655502) (lf 14832804051) (lf 3440955) (lf 96768768655502))) (node (node (lf 1466523) (lf 136901614297241) (lf 6376054863) (lf 3408255)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 129207784521898) (lf 123157516910646)) (node (lf 58827831877675) (lf 114363102478478) (lf 3482023) (lf 58827831877675)) (node (lf 1080961228892078224) (lf 119311441748167) (lf 3162439) (lf 1080961228892078224)))) (node (node (node (lf 109962438312073) (lf 3825639475) (lf 136903762043081) (lf 3473755)) (node (lf 118208171548823) (lf 103366643826858) (lf 860261) (lf 117657945423896)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 1666395641519816754) (lf 16107814990)) (node (lf 7315267629) (lf 132506252353681) (lf 3227941) (lf 7315267629))) (node (node (lf 25839664226311) (lf 1499191) (lf 120410617757850) (lf 3178857)) (node (lf 50031738724379) (lf 499757) (lf 127558852821190) (lf 16107405340)) (node (lf 88859811120682653817520134) (lf 128656686547147) (lf 1117027413064843444) (lf 16644784218)) (node (lf 26941189316623) (lf 133605361377491) (lf 3211569) (lf 26941189316623))) (node (node (lf 113811198828687) (lf 100617260679318) (lf 123709890977949) (lf 3252619)) (node (lf 10478164998020038606868) (lf 1745097) (lf 59930564976683) (lf 14630469667)) (node (lf 11879653543) (lf 44535523139599) (lf 1974497) (lf 16108011622)) (node (lf 3288719401) (lf 14564368533) (lf 3350935) (lf 3288719401))) (node (node (lf 10537345173) (lf 1116994424628641944) (lf 1585320401457348696) (lf 3539327)) (node (lf 10671595673) (lf 127007486189767) (lf 13429720636300764741676) (lf 16644489270)) (node (lf 90067113590792198824411146) (lf 53331750412365) (lf 3244303) (lf 90067113590792198824411146)) (node (lf 63225878454323) (lf 972895731106496662) (lf 3244363) (lf 63225878454323)))) (node (node (node (lf 5033287691) (lf 3825639445) (lf 9150593986187708924056) (lf 3375457)) (node (lf 14429905047) (lf 102816283967642) (lf 1908965) (lf 126454038577176)) (node (lf 1482925) (lf 50033081294923) (lf 134156727894226) (lf 14362124374)) (node (lf 11879686315) (lf 63227757764691) (lf 3162407) (lf 11879686315))) (node (node (lf 43433863553039) (lf 30239992635415) (lf 6510321755) (lf 3391851)) (node (lf 10404369013426366930954) (lf 103915929829532) (lf 127008761233574) (lf 113260301500446)) (node (lf 127005875364007) (lf 6241755211) (lf 16712016057) (lf 128657893703776)) (node (lf 1360113478899384334) (lf 5973385299) (lf 3359031) (lf 1360113478899384334))) (node (node (lf 1187857) (lf 3825655833) (lf 1008927826794610844) (lf 3375485)) (node (lf 14832607389) (lf 1630279) (lf 1630361895557480490) (lf 119858445107246)) (node (lf 12416589993) (lf 12322848423588720623630) (lf 3195139) (lf 16242311282)) (node (lf 11215841098488869093392) (lf 48934106587207) (lf 3506497) (lf 11215841098488869093392))) (node (node (lf 17044108140551) (lf 33539064487963) (lf 1843421) (lf 100065222246416)) (node (lf 15100797081) (lf 126457663258823) (lf 1067481769849749676) (lf 123157785346106)) (node (lf 129204361732267) (lf 53331750412305) (lf 3326235) (lf 129204361732267)) (node (lf 11289920815357093109794) (lf 1777753) (lf 3490127) (lf 11289920815357093109794))))) (node (node (node (node (lf 1543626759) (lf 16308936883) (lf 53332287234073) (lf 3359063)) (node (lf 47830836371463) (lf 1414163272302936090) (lf 106994141352965631956762658) (lf 16107307024)) (node (lf 15100747921) (lf 7047028807) (lf 16175145137) (lf 2031683)) (node (lf 128655344107691) (lf 114912858316945) (lf 3408159) (lf 128655344107691))) (node (node (lf 95118293082253) (lf 12685058227) (lf 12765570287955624935450) (lf 3162467)) (node (lf 119309428007061) (lf 499771) (lf 1612345848116297766) (lf 100066027552796)) (node (lf 30239724216359) (lf 99740291179273090748661770) (lf 7852679253) (lf 123159932829786)) (node (lf 15906250925) (lf 12470512453668838203458) (lf 3309867) (lf 15906250925))) (node (node (lf 43432789794823) (lf 101717107957911) (lf 6510321749) (lf 3482023)) (node (lf 14698127515) (lf 581699) (lf 136904835915977) (lf 126454441230366)) (node (lf 1384489) (lf 14027432139) (lf 208914994790492) (lf 15436914790)) (node (lf 792729753094504590) (lf 7852499029) (lf 3211577) (lf 792729753094504590))) (node (node (lf 1269911) (lf 136901614297269) (lf 6376087639) (lf 3539325)) (node (lf 1288081172555055126) (lf 47834057990151) (lf 129758144512170) (lf 113261912113206)) (node (lf 1400875) (lf 114912858267791) (lf 3326211) (lf 1400875)) (node (lf 132503030849681) (lf 12617996333166656897046) (lf 3227973) (lf 132503030849681)))) (node (node (node (lf 4764917767) (lf 16308986035) (lf 119311441764505) (lf 3211609)) (node (lf 12282175639) (lf 103916399583387) (lf 133056343867619) (lf 10200834072)) (node (lf 352291) (lf 14564270279) (lf 64329148555315) (lf 13825253454)) (node (lf 7315234859) (lf 132506252353743) (lf 3522847) (lf 7315234859))) (node (node (lf 17043571204107) (lf 16443187381) (lf 990912328639266970) (lf 3424615)) (node (lf 17044376608779) (lf 4094074909) (lf 128108608643239) (lf 119857237147676)) (node (lf 56628003266567) (lf 129207314784459) (lf 136905641320629) (lf 128657491050586)) (node (lf 1433647) (lf 133605361361107) (lf 3457327) (lf 1433647))) (node (node (lf 96217938927759) (lf 101167352135830) (lf 6510321693) (lf 3539315)) (node (lf 120409073901723) (lf 630857) (lf 9150666052578913616040) (lf 16644292638)) (node (lf 3825606697) (lf 15906513101) (lf 3129438) (lf 16241279077)) (node (lf 96218677297294) (lf 16443416787) (lf 3473723) (lf 96218677297294))) (node (node (lf 1728667) (lf 136901614280857) (lf 6376054815) (lf 3441023)) (node (lf 10671579279) (lf 98531217785703672605851654) (lf 1941613) (lf 12214640694)) (node (lf 58827831894059) (lf 114363102445710) (lf 3514795) (lf 58827831894059)) (node (lf 1466419) (lf 119311441649815) (lf 3211591) (lf 1466419)))) (node (node (node (lf 1006739467) (lf 4094074931) (lf 119311441666201) (lf 3490139)) (node (lf 118209782161559) (lf 103366643826842) (lf 893029) (lf 119856968712216)) (node (lf 1417385) (lf 15638077641) (lf 1666395641519685682) (lf 16644685902)) (node (lf 7315365933) (lf 8265082710607389065360) (lf 3260709) (lf 7315365933))) (node (node (lf 43431850270727) (lf 31339772796967) (lf 1810525) (lf 3211625)) (node (lf 32437673615371) (lf 499741) (lf 127558852821158) (lf 16644276252)) (node (lf 100617059377319) (lf 128657491853515) (lf 16712114393) (lf 15033213024)) (node (lf 25841409253391) (lf 14698602707) (lf 3162419) (lf 25841409253391))) (node (node (lf 95668115996815) (lf 1515577) (lf 121510733455517) (lf 3449251)) (node (lf 10478164998020038606860) (lf 1876169) (lf 1630362445917470794) (lf 15435874339)) (node (lf 12416524455) (lf 44535523106831) (lf 16644964576) (lf 16644882534)) (node (lf 3288719377) (lf 16443482325) (lf 3375425) (lf 3288719377))) (node (node (lf 12147990677) (lf 1116994424494424216) (lf 1585320401457348688) (lf 83572547584016)) (node (lf 10671595665) (lf 127008023060679) (lf 132507057873101) (lf 113262180548666)) (node (lf 90068884478223274941366282) (lf 44535523155985) (lf 3211543) (lf 90068884478223274941366282)) (node (lf 63225878470707) (lf 118761685926038) (lf 3342667) (lf 63225878470707)))) (node (node (node (lf 2885902347) (lf 7852204085) (lf 1794139) (lf 3408225)) (node (lf 118209782210711) (lf 1548349) (lf 1941733) (lf 128653061865496)) (node (lf 1876141) (lf 58829979639883) (lf 134156727894194) (lf 128657222615126)) (node (lf 12684992683) (lf 63228026200147) (lf 3211559) (lf 12684992683))) (node (node (lf 25840603750411) (lf 1396146674501828646) (lf 53332555816989) (lf 3457387)) (node (lf 10671595675) (lf 4094107697) (lf 1908841) (lf 117658348077086)) (node (lf 100067236446375) (lf 6241787981) (lf 16711884985) (lf 16107962464)) (node (lf 1360112928808026126) (lf 6241820755) (lf 3408183) (lf 1360112928808026126))) (node (node (lf 114908697059465) (lf 3825639449) (lf 6510338139) (lf 3391869)) (node (lf 121508719730837) (lf 47834058006599) (lf 130307900334251) (lf 123156980039726)) (node (lf 15637815465) (lf 12322848423588720590862) (lf 3227907) (lf 2031856)) (node (lf 97318524526737) (lf 48934106587159) (lf 3522881) (lf 97318524526737))) (node (node (lf 30238650343447) (lf 33539064422427) (lf 1843417) (lf 113259361976336)) (node (lf 15100797073) (lf 126458200129735) (lf 1080994217999302828) (lf 16107651130)) (node (lf 129205167038635) (lf 53331750395921) (lf 3375389) (lf 129205167038635)) (node (lf 102816619602099) (lf 53332287348821) (lf 3539279) (lf 102816619602099))))) (node (node (node (node (lf 2617368583) (lf 12550856883) (lf 12691760790363645214744) (lf 3424599)) (node (lf 47832447049751) (lf 1414162721943142426) (lf 106994141370980030466244642) (lf 16644177936)) (node (lf 123155906789520) (lf 5973352521) (lf 1085497268139327664) (lf 117661569302606)) (node (lf 1417261) (lf 123709085573321) (lf 3440927) (lf 1417261))) (node (node (lf 112161729937549) (lf 16443154611) (lf 12765570287405265141786) (lf 3309923)) (node (lf 14564139161) (lf 4094124085) (lf 1612345848116068390) (lf 102265050841116)) (node (lf 56628003282983) (lf 99740291233316286277107722) (lf 7852679221) (lf 14630559834)) (node (lf 12684992653) (lf 120410953392339) (lf 3457325) (lf 12684992653))) (node (node (lf 43433863536647) (lf 101717107859607) (lf 53332555767837) (lf 3359091)) (node (lf 120409073885339) (lf 614467) (lf 136904835915945) (lf 128653464518686)) (node (lf 3288670247) (lf 14832738507) (lf 208914994790460) (lf 15704342629)) (node (lf 96768768688294) (lf 7852433429) (lf 3359035) (lf 96768768688294))) (node (node (lf 1466519) (lf 101717107875993) (lf 6376087631) (lf 3359103)) (node (lf 1288081172555055118) (lf 56630151012359) (lf 1062978719843958954) (lf 117659958689846)) (node (lf 32438747504683) (lf 113813078204559) (lf 3350935) (lf 32438747504683)) (node (lf 132503030833297) (lf 12617996333166656798742) (lf 3293509) (lf 132503030833297)))) (node (node (node (lf 92919001391241) (lf 1089973376620331187) (lf 123709622509769) (lf 3359067)) (node (lf 14429659287) (lf 102816351084699) (lf 133056612303075) (lf 100065759117336)) (node (lf 417827) (lf 15638012103) (lf 64329148424243) (lf 15369617486)) (node (lf 4094042157) (lf 123709085573265) (lf 3178789) (lf 4094042157))) (node (node (lf 25839664226315) (lf 12685058197) (lf 120960977617050) (lf 3457383)) (node (lf 32437673631771) (lf 499765) (lf 128108608413863) (lf 123155772080156)) (node (lf 56628540137479) (lf 129207314800843) (lf 134706483601589) (lf 16107913306)) (node (lf 26941189349415) (lf 14698586323) (lf 3506479) (lf 26941189349415))) (node (node (lf 113810124972175) (lf 828762948696850582) (lf 123709890978005) (lf 3277173)) (node (lf 14698373275) (lf 11953940565911115726914) (lf 1925227) (lf 12214255651)) (node (lf 7046832169) (lf 15906611405) (lf 2040049) (lf 2031717)) (node (lf 1450033) (lf 14832836821) (lf 3506491) (lf 1450033))) (node (node (lf 1728691) (lf 136901614182553) (lf 6375989279) (lf 3473791)) (node (lf 10671546511) (lf 98531217821732469624815622) (lf 7315742797) (lf 128655075131446)) (node (lf 58827026554891) (lf 113813011087502) (lf 3547567) (lf 58827026554891)) (node (lf 32439284441139) (lf 118211661586583) (lf 3342663) (lf 32439284441139)))) (node (node (node (lf 1812062219) (lf 7852171315) (lf 136903762043033) (lf 3539291)) (node (lf 12282224791) (lf 103366643761306) (lf 958565) (lf 123155503644696)) (node (lf 1482921) (lf 15638143177) (lf 1666395090623021106) (lf 119861129461846)) (node (lf 7315234829) (lf 1728595) (lf 3309861) (lf 7315234829))) (node (node (lf 25840603766799) (lf 31339772796951) (lf 53332555817045) (lf 3342697)) (node (lf 50029859659787) (lf 103916399665309) (lf 1044962122311188646) (lf 10603487262)) (node (lf 127005338443943) (lf 1679437) (lf 16712114361) (lf 15369764960)) (node (lf 1360113478899417126) (lf 16309215443) (lf 3277107) (lf 1360113478899417126))) (node (node (lf 113260302041231) (lf 3825655861) (lf 121510733389981) (lf 3187075)) (node (lf 12684861595) (lf 1745101) (lf 1630362445917470762) (lf 1966115)) (node (lf 11342766217) (lf 43435743043599) (lf 3162371) (lf 16108044394)) (node (lf 3288702993) (lf 14832803989) (lf 3408193) (lf 3288702993))) (node (node (lf 954862087519273109) (lf 1531963) (lf 1585320401457315920) (lf 85771570872336)) (node (lf 15100797085) (lf 127008023109831) (lf 132507057873069) (lf 117660227125306)) (node (lf 90068884532266470469812234) (lf 53331750412361) (lf 3244315) (lf 90068884532266470469812234)) (node (lf 11289668611578937106466) (lf 118761685827734) (lf 3359055) (lf 11289668611578937106466)))) (node (node (node (lf 5033385995) (lf 7852236853) (lf 51133398278171) (lf 3490145)) (node (lf 1253401) (lf 4094124085) (lf 2007269) (lf 16107372568)) (node (lf 1876149) (lf 50033081278475) (lf 134156727763122) (lf 16107880534)) (node (lf 11611234445) (lf 63228026216531) (lf 3309863) (lf 11611234445))) (node (node (lf 43432789794827) (lf 1396146674501828630) (lf 6241869909) (lf 3244397)) (node (lf 102815008792731) (lf 21475328056) (lf 1621353596925313064) (lf 119857371365406)) (node (lf 126455515512999) (lf 7315529805) (lf 136904835801273) (lf 133055940280416)) (node (lf 97318524510375) (lf 7852433491) (lf 3424567) (lf 97318524510375))) (node (node (lf 7674638247921714299016) (lf 3825541145) (lf 6510338135) (lf 3416479)) (node (lf 8117414155484147122316) (lf 43435608825863) (lf 130307900137643) (lf 16107552814)) (node (lf 12416524425) (lf 12322848423038629232654) (lf 3260675) (lf 16644980850)) (node (lf 132503030849709) (lf 48934106488855) (lf 3547567) (lf 132503030849709))) (node (node (lf 47830836387863) (lf 32439015923739) (lf 1859683) (lf 119856431841296)) (node (lf 10537345169) (lf 1646665) (lf 16175177937) (lf 16644522042)) (node (lf 129205167055019) (lf 53331750363153) (lf 3391773) (lf 129205167055019)) (node (lf 12282405043) (lf 53332287348809) (lf 3162451) (lf 12282405043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb623b0c3b307e1 0xc2c1b547638626 0xedc1f8476586de 0x19a42c1476785e2) (w 0x3943b5c5d50ed3 0x1dbe04783f48edb 0xb023b8c6690ba9 0x2e407247738ed6)) (q (w 0x1dde03282948eeb 0x161a2eec56f0bb9 0x176a3bcc62d0caa 0x1dee2c582c30ada) (w 0x1bea3bec0ab0529 0x1224259477f8172 0x105620a82d88f03 0x186a3c1c6690b51))) (q (q (w 0x19c42a647858ed2 0x1e262c5856d0f0f 0x199c2a6478b81d2 0x19a4333478d8ae2) (w 0x11dc333c54d0c36 0x1e4633485c68f1f 0x44c2f386190b2d 0x18ba3cac2cf0f27)) (q (w 0x1e5e254862f8ad6 0x16a23ccc1550499 0xcbc21545a98ee2 0x1e6e12a824c8ee3) (w 0x10aa3cec1590999 0xd143b1479f8766 0xb623d0c36d0ec7 0x9321c2c3850716)))) (q (q (q (w 0x16321c5c08d0416 0x5fc0e6458d8ade 0x1e9609581b68f47 0x1aca3d3c2090525) (w 0x16223d4c72f087a 0x1aca3d5c5ad0c8a 0x32414a47ad8546 0x14c0e547af841a)) (q (w 0x1ece065842e8f63 0xdba3dac0b901cd 0x58412547a18f42 0x6e23dbc1390972) (w 0x195c2da47b982da 0x7e608981f90b1e 0x14ca2dac09d01e1 0xc4c1fb47bb845a))) (q (q (w 0xa743be43138616 0x1ef63c885d48efb 0x1efe2b585ad0375 0x12d23e0c0e90b12) (w 0x1dac07447c38276 0x15c432d47c58582 0x187e310861e8f8f 0x19142fc47c98bb6)) (q (w 0x17ee31085fa8f97 0x160a2b4c5690b7d 0x1e1423a45838f8e 0x197432f85d68b7f) (w 0x1f36334860e8f8f 0x17223e7c56d0b9d 0x1f4e2c287d18cbe 0xb623e7c7cf0c29))))) (q (q (q (q (w 0xbdc1b447d5870e 0x1f5622887d48faf 0x1052336c66d0a99 0x15ac2d64415881a) (w 0x17663df85d88ad7 0x1ca21c0c38105b1 0x16ea394c73708ba 0x1efe2ea85bb8cd2)) (q (w 0x9043ecc56d0b81 0x195430347db8b16 0x18123eec5870c0f 0x15a42c346058cd2) (w 0x162c3ec82428fbf 0x1f863c685d48fb3 0x191433747e38582 0x6ec2d6c54d0b5a))) (q (q (w 0x16c62b785b08fcb 0x186a3f3c13b04a5 0x197c32e47e98c0a 0x15b62b6858a8fd7) (w 0x17542b885c70505 0x171432c85908b17 0x9ac12645c58226 0x1fb602981c88b8f)) (q (w 0x16540fd85610b6d 0x1fbe2f082ce8ac3 0x159e08985670b31 0x86e167821b0f25) (w 0x166614b806b0525 0x127c28e479382f2 0x1fce33384748fe3 0x3c23fac7c90581)))) (q (q (q (w 0xed41fa47f7819a 0x1fee0bf84e88ff3 0x16f23fec05301e1 0x16f612182830fa2) (w 0x13923ffc1ed0529 0x176416048018912 0x17de33485f69007 0x197c30848058c36)) (q (w 0x20262448520900f 0x202e09b84c30971 0x732406c05b020d 0xad43f1480f8276) (w 0x204e3bd80e89023 0x9863a785c504c1 0x146a2e2c4810e75 0x139a40ac499093e))) (q (q (w 0x139e195817b09f2 0x103427cc3ab07e9 0x19c63108670902f 0x23440cc2070499) (w 0x1abc22187249037 0x6740d484e8903b 0x18e63348638903f 0x2086155816d0509)) (q (w 0x9c6139811704e1 0xb0a139c1d50585 0x192a2ecc1d50bb2 0x19a4323464b8caa) (w 0x19a610382948c8f 0xafa411c0db0575 0xad43e3c5490f8e 0x209e09585d8904b)))))) (q (q (q (q (q (w 0x13ea414c37106d9 0x8a414a44fb893a 0xa5437b482b8446 0x162e2c582be905b) (w 0xa5414d819d0305 0x1c2c2338724905f 0x20ce32b85569063 0x20d608980030b1e)) (q (w 0xa5241bc16902de 0x197c3244839853a 0x20ee0b681bc8c93 0x16a60dc85a90581) (w 0xa41ec1d5054a 0xbf22abc5590aae 0x15661b7836b0616 0x1a8241fc19b0309))) (q (q (w 0x1ef4142484184b6 0x1bfc0b686e08f7b 0x1d0423087149087 0x211e066842e908b) (w 0x20c422e84610e11 0x21261c482d89063 0x1a4a2b7c56f0ba1 0x4ac25445d184b6)) (q (w 0x123624c848c9097 0x10ca426c17f0391 0x8fa427c0cf076a 0xfca428c2bf0f7e) (w 0x10ba1f9c415011e 0x191431e4853819e 0x6740d181c88c7b 0x215e0a981c890ab)))) (q (q (q (w 0x18ea42cc1f50505 0x7840e5463b8cbe 0x21762b7828090b7 0x1bea42fc0cd0535) (w 0x32437dc6f908ba 0x117439548618196 0x117439648638e72 0x195c2ff472d8e76)) (q (w 0x195c2f845ff8bc2 0x219606587328be3 0x20e23eac44f0fa9 0xcbc2194839819a) (w 0xc44187816290cf 0x21ae0ea868490d3 0x8b413a486d8dbe 0x18b632a862c90df))) (q (q (w 0xdba32ac799027d 0x114416c479985ee 0x21ce1e782d890e3 0x10ba43ac05306d5) (w 0x32c0784877868e 0x102420782d890f3 0xb641e7842e8813 0x21f608a827490f7)) (q (w 0x12d243fc44f10e1 0xe1c1c04881827a 0xe1e029836e8703 0x94a441c155027d) (w 0x196c2a548858caa 0x20cc2f045718ae2 0x20d22f0c2cf0006 0x8c4299483383de))))) (q (q (q (q (w 0x22261048252910f 0x122a445c2090535 0xc3417c448b8932 0x1fd63fa8472911b) (w 0x146a447c3b307e9 0xeb61d6842f07aa 0x44a448c32f06d1 0x21dc21945618ac2)) (q (w 0x11b403f80e490ef 0x225610485209127 0x161244bc4b10919 0x199c23948998cbe) (w 0x226e403866a8ccf 0x10ec44ec54d0842 0xc7c2f0489f88ba 0xc2c25c431b8636))) (q (q (w 0x122428d431f862a 0x8fc3ef80e89143 0x228e15a82be8fbf 0x183a452c0cd0529) (w 0xa6a2b8c4210ae2 0xc44009460f89c2 0x1fa423b415f82be 0x2264308431187ce)) (q (w 0xe661cc85e08c23 0x1fa618e80b10849 0x226611382310525 0xfe2453c0af01c9) (w 0x10ec21248a985ee 0x215e42b81cc9157 0xc942b285d30be9 0x82428e45f58006)))) (q (q (q (w 0x1e263c480e4915b 0x12d2457c0390f15 0x199a458c1390986 0x10d433348b38876) (w 0x22de05c8788916b 0x19c62a686710c11 0x187423948b987ce 0x153230ec65d0cbe)) (q (w 0x113433348bb8cd6 0x197432f866a917b 0x17a4167465d8a9a 0x19ae04d83f48bd3) (w 0x153245fc06707e9 0x2306322866f8cde 0x182236fc54f0dbd 0x21c45c46098c42))) (q (q (w 0xa1c2b786729173 0x177445142878a9a 0x177c2e148c38c46 0x153411f86730b87) (w 0x1b7e36f86e08bbf 0x90a462c2ab0505 0xbf41b448c78b86 0x4fe09f824a9193)) (q (w 0x932465c08701c9 0x179416748cd80d2 0x233e17c84b28bcb 0x1e76259879d0975) (w 0x17262e4865f1175 0x8c414a48d1850a 0x22ce22e88b291a7 0xb3a265c1590995))))))) (q (q (q (q (q (q (w 0xcb421545e78bce 0x1484113853291ab 0x52c25f48d78a36 0xb3a0a5c4a30952) (w 0x188430a45ff8bfe 0x17e646085f88c2b 0xa0a460c087047d 0x230c23945c98b92)) (q (w 0x236619884e29187 0x226e2a6889b0845 0x39a46dc2f707e1 0xb6c1ae48dd8072) (w 0x4e0ab801291bf 0x1eea298c49f0a61 0x127c29947bb893e 0x133624d84cc8a67))) (q (q (w 0x221a27ec49d09f9 0x4340ba488787aa 0xbbe16282ee82eb 0xc92193c2c7064d) (w 0x4340bb4325858e 0x12fe24984be82ef 0x7ea294c4970a51 0x43c0fb41fb821e)) (q (w 0x13ce24a84f283ef 0xe821d2c2c90749 0xb241d143a18592 0x5ce08681728747) (w 0x4c2099c10b0265 0xb1417641318216 0xbae16282ea85db 0x120a242c1110909)))) (q (q (q (w 0x44424344838222 0x205e0478816890f 0x22aa3bac4690ee9 0x118c3da48ab88ba) (w 0x7e608781f891c3 0x17d2130c6d904c1 0x43441b45f5858e 0xc4622f8310906f)) (q (w 0xe6218dc2c70635 0x158c00143998592 0x15962b280028ac7 0xa2adc55b0005) (w 0x157c001455d8aba 0x157e2c781128007 0x44a2c7c5910225 0x165408945918b26))) (q (q (w 0x44e2cb81128b27 0xb3a0ccc5a70331 0x19cc2a642cf8bc6 0x15fe32f857e8a9b) (w 0x16020ccc6450331 0x195c31245818c42 0x165e32b85ea8b2b 0x16822cdc6570b35)) (q (w 0x19642ad45a18cae 0x163e32c858e8ab7 0x1572167c659059d 0x194c2c8455d8ca6) (w 0x169e32985e48b23 0x164a001c6430005 0x18642bc45938c86 0x178e30c86008af3))))) (q (q (q (q (w 0x179a2b1c6190ac5 0x174c2bd45e58c32 0x15962e985648af7 0x120a242c2cb0909) (w 0xb2c24344838596 0x12162488484890f 0x121a241c4910905 0x126424744878922)) (q (w 0x127e24f8886891f 0x22e22e9c46d1195 0x38c1af45e788da 0x181c3e5842707d2) (w 0x22ec336866f100e 0x180605988c48bd7 0x227230cc2a3057d 0x1bc28e4621863a))) (q (q (w 0x190e18387948c4b 0x2212322c88304a5 0x1b4417465380d2 0x19662b185b88caf) (w 0x197e28e83cd0a41 0x1592339c33506d1 0x159a443c0e9010a 0x1f84161489d8566)) (q (w 0x17e62fc835a9173 0x147a462c5650c05 0x25c12648cb872e 0x7b43cd48e38416) (w 0x2ac1cb842e8f37 0xedc1fc48e587ca 0xd4173835c91cf 0x18ae3f5862a806b)))) (q (q (q (w 0xd7a3f0c7e1057d 0x143c21148e98f96 0x1522475c5490c02 0x68427e48ed8a1e) (w 0xfda478c4eb11df 0x179432048f380f2 0xfd2320c19509e6 0x2a247ac42f00ca)) (q (w 0x7b428948f78022 0x15942f782ec91f3 0x23f61cb83f491f7 0x23aa47fc2a50fc5) (w 0x108a475c4430166 0x194a480c0b10886 0xb6c1fc465380de 0xb3c2f682ee9207))) (q (q (w 0xe8e2ff83a2920b 0x13ca2ffc09307e9 0x130425944f38c7e 0x241e244863f85ea) (w 0x235a484c2b30225 0x1224271490b8912 0xcf419d8358921b 0x244611b81f6921f)) (q (w 0x244e27a832d09c5 0x23d248ac0c5085d 0x3c0b148f58766 0x12ec18784b4801f) (w 0x24661188532922f 0xb0a2dfc5bf01c9 0x1b4218491b8baa 0x247e035824c923b)))))) (q (q (q (q (q (w 0xfa232ec65d0a91 0x21418d4921810a 0x249617183e29247 0x23f232bc06f0cad) (w 0x824125492780f2 0x115c22a82d89253 0x13ac1a788ee9257 0x168c0ba48ef89c6)) (q (w 0xac46f41758b22 0x1d8a46fc0f107ee 0x13d427147638792 0x104c20582d8925b) (w 0x131626284b2925f 0xafa498c91d0855 0x12bc1284933854a 0xa94160493587ee))) (q (q (w 0x24e6014805e926f 0x24ee336864b0a21 0x14c249ec20704a5 0xc64213493f8462) (w 0x14fc25682509283 0x19c41cf89248a7f 0x8240be82928ce3 0x250e1dc8520924b)) (q (w 0xb624a2c07d01c9 0x82414a49478696 0x14b4101851e9293 0x253606682969297) (w 0x4fa312c6250a35 0x16542af413f8412 0x23ae15588ea929f 0x12ca4a8c8ef1261)))) (q (q (q (w 0xf243b8495385ee 0x17bc16682ec92ab 0x3400f85650bea 0xf941f184210846) (w 0x17d60d08180859b 0x76e0ed858f0b65 0xc963f785f10649 0x10c22d9c32f12a1)) (q (w 0x7c428945f19256 0x3417649518a4e 0xfda4abc3e507c6 0x256646d82f700d2) (w 0x2552166c39f0599 0xcac4964955879e 0xcbc48e8770925b 0x256e04380e8923b))) (q (q (w 0xdaa4aec21303f1 0x1944294495f8632 0xd1c43946518bca 0x87c1e08650868f) (w 0x19ae1db866a92c3 0x1512295c52b0a35 0x10ca4b0c54b12c2 0xda24b1c3b9019e)) (q (w 0xe0c42449658656 0x259e1db83f49093 0x10624b4c3350fad 0x1dd220cc2d105ae) (w 0xbc4339496b810e 0x25b6495842e8ce7 0xb324b7c20d0535 0x11cc30d86050f9a))))) (q (q (q (q (w 0xfe41b3842c859b 0x1f3616d88288c0b 0x24524b8c17109b5 0x1a446d49738772) (w 0x1b403288a891b7 0x12cc18b879c92eb 0x131617984c48f3b 0xf921a6c34d05b1)) (q (w 0xe7c1f14977873e 0x25ee106829492f3 0x9023efc07d0fbd 0x2cc211497d8b86) (w 0x14cc08d84fc92ff 0xd041e1821a9303 0x354069814d0322 0x86e2a786f08323))) (q (q (w 0x1f8a1e1c5530de1 0x113446149838546 0x26162a786f29187 0xd9c21949878de2) (w 0x32c4c4c3b507f2 0x26360bf829a9317 0x1a924c7c48909d5 0x2d42b2499181ea)) (q (w 0xafc10e85489327 0x74c2af4995855e 0x1ef449b499783a2 0x266605b85628f7b) (w 0x266e14f825d057d 0x26760e881d30225 0x267e14b82250535 0x26861e883c90a35)))) (q (q (q (w 0x26824d1c17f052d 0x77c0e449a58912 0x215c0a081cc934f 0x26ae28488969353) (w 0x732438c3cf10e1 0x12d241fc1cb107e 0x14c1b649ad826e 0x26c61a28334935f)) (q (w 0x26ce27283490661 0x5640a049b589d6 0x243424488f0936f 0x80c296851c91e3) (w 0x26ee09b81c69373 0x26f6058846901cd 0x6ea4dfc2f305b1 0x153c36649c18246))) (q (q (w 0xda24e2c6c91387 0x16c44e049c78712 0x268445f865e9383 0x26862a78740917f) (w 0x118c39e89c508c6 0x16c40dc49c9938a 0x20f60b6883c9397 0xc3443dc87710f5)) (q (w 0x21e24e6c3f907ea 0xa8c3de48798132 0x72c0e681cf02ca 0x214612d88508f7b) (w 0x68c4e7c2250575 0x274e033829493a3 0xf2c4a349d581e2 0xc2c4a3c4330862)))))))) (q (q (q (q (q (q (q (w 0x50408a81848617 0x1cf24ebc83f1352 0x26c41b649d99342 0xfda4edc3871363) (w 0x151a3b1c36d0ec6 0xc3417d49dd89e2 0xed417dc3f907ea 0x27861d9852093bf)) (q (w 0x27220c5c18b1069 0x117c230870710f2 0x21124f1c83113b2 0x11843838109082e) (w 0x1c3c418896d08be 0xfe41fa830d08c2 0x13407680ef076a 0x118438389c913c6))) (q (q (w 0x211641889d908be 0x25b641880cb1391 0x3c24f1c13b04a1 0x279e02989e5812e) (w 0x20b24f4c9c9108a 0x136a416c29d054a 0xc642a4871d0a1a 0x10cc21a816502fe)) (q (w 0x18e43f588530536 0x7d42ea85d70dee 0x17444168851057e 0x19c4f486e700f2) (w 0x3c4045869300d2 0x1c844e4884500a6 0x1f1a31cc9d908be 0x148c21a85d1105a)))) (q (q (q (w 0x22c31c851f085e 0x117c373806700d2 0x211402980f113b2 0x14c43c89e91392) (w 0x272406589c9108a 0x4240f2872e8ba3 0x26a40e4824d014e 0x1b41fa897500d6)) (q (w 0x174422f8717017a 0x14c07889d908ba 0x24e231cc9c9108a 0x9d408482d70236) (w 0x14f4053815f0836 0x1cba0afc24d026a 0x275c4db84df0a0e 0x1ef431c81bf02be))) (q (q (w 0x1ac06486f90156 0xd8405e86ad12ea 0x1b41fa83f905e2 0x2724422805301e2) (w 0x117c22e85d10e2e 0xe44397415f93b2 0x2f40af88750212 0x2724422805301e2)) (q (w 0x18e62e889d908ba 0x123427184ff0e5d 0xf4429a85328def 0x50408b86f70a3e) (w 0x21d4064805313ae 0x1b4035838705ee 0x9340538638870f 0x1ab41fa87bd070e))))) (q (q (q (q (w 0x2ac05e806b00da 0x14c07880c90df2 0x117c4e4815f0e2e 0x21144ec845d0ba2) (w 0x174422f87170132 0x57e4e489d908ba 0x12cc25d81590279 0x17461c88680870f)) (q (w 0x17d627585f509c5 0xdaa31cc2f70975 0xb62185c36f0616 0xbdc1c346f785ea) (w 0x4b409388348df3 0x12a43158548824f 0x148428f847f0a46 0x34c050823c8c57))) (q (q (w 0x105c2c085690d2e 0x16f43a085cf0b96 0x18ac39f81f50c02 0xfd405584430556) (w 0x272407583f905b6 0x57c36e812b0e4a 0x221443186af0dd6 0x2864e480eb02be)) (q (w 0x65c18481510f29 0x152c11083c70682 0x35423c823d0a92 0x15a432d84a701a6) (w 0x1e4431785810c3e 0xa0c2e685cf0b96 0xaac315873103ea 0x1b4c39380ab089a)))) (q (q (q (w 0x117436d812b0e02 0x117435686e902be 0xfd416d83fb0142 0x1b4431888507f2) (w 0x25d443080bd00d6 0x2724075815f0196 0x28407889c88143 0x65e2d0855e8143)) (q (w 0x6da110c6490a29 0x117433f43098b62 0x117434a44798d02 0x117436d44a78d2e) (w 0x7d411e45bd8dba 0x126c4a987448b97 0x117437445cd8932 0x57c2de462b8dd6))) (q (q (w 0x1e643b188a88b7b 0xfac3d046db85ee 0x117439843eb8792 0x117439946dd8e7e) (w 0x124441a471d8e82 0xbdc25c42cb8596 0x272404c80a08e43 0x1c3c23087368143)) (q (w 0xc5c18783f688c3 0x17542dd823c8e1f 0x27244b680f08e63 0x2864e480990142) (w 0x2844e480ef13bd 0x6a427e47459062 0xfd417a887a8ec7 0x1ef61da879987f2)))))) (q (q (q (q (q (w 0x1d1423080ef01da 0x11864e480a11062 0x1d160b2829d0b51 0x262a416c3b7091d) (w 0x2724050846101de 0x21160ea85bc9063 0xa5420b806f07e9 0x96c37d829d094e)) (q (w 0x1c7441389370582 0x4ac0dd87830baa 0x16f407780ed0056 0x11840278479108a) (w 0x129e41889c90142 0x12341fc83670be9 0x2214103820b00de 0x57c43184a7130e))) (q (q (w 0x20c44e4846101de 0x140c2aa471d8142 0x1c3c29c82d912ca 0x22a44ac84b90792) (w 0x2724077871d05ee 0x20c4050872908c2 0x22a441684ba8a07 0x20f437d470f85ee)) (q (w 0x129c4c38885040e 0x140c396870f10c6 0x57c41885bd08f2 0x118402780ef0056) (w 0xfd2253c9c90142 0xc4c33945038836 0x75449b431385a2 0x13c42284788ce7)))) (q (q (q (w 0x1c3e23089c90142 0x1bec14d87450529 0xe1c23f851703ea 0xbdc076815f0466) (w 0xedc36e806f072e 0x272407784611152 0x1c3c0dd85ab0c92 0xac2de84a70246)) (q (w 0x9542ec45ab8142 0x1bc2d5862b049a 0x129c091802b1152 0x13c23c85bd01de) (w 0x16ae4e480a108c2 0x12a424085f50e59 0x123410388630246 0xd9c16d820b0dba))) (q (q (w 0x50c442806f07f2 0x3bc253815f0b56 0x50e05084611392 0x18c42d888450375) (w 0xac2de84790286 0x11842538123009e 0x11844c489c90142 0x272405080ed01de)) (q (w 0x32c03480f08143 0x3be1b8895e81db 0x9440a1c0670495 0x1c7c22f873c82bf) (w 0x117c3a044618142 0x147a23cc4610a9e 0x11e439144a780d2 0x28605084610a9e))))) (q (q (q (q (w 0xa02230c123036d 0xbf20f7c1ef054e 0x8c41a42a7861e 0xd2427540218042) (w 0x12433c402389ca 0xdc33e44798076 0xd7223cc4790d76 0x16b40de45ab85c6)) (q (w 0x1766024878a8b7b 0x1aba315c12b0fc9 0x2bc3594631856a 0x139233cc6fd0d92) (w 0xb8c1af46dd89ee 0xa5a37dc7130ea6 0x1c3e01184e50ec6 0xa9438ec85d0a99))) (q (q (w 0x5cc2b185a48e53 0x1d162a986c88e5b 0x1d8e28e865f0f75 0x22c3f2c0c901e1) (w 0x20b605385fe904f 0xbe2418c06f0865 0x122425d483d922e 0x21461148292908b)) (q (w 0x71a42ec06d0a3d 0x12ea430c15b02aa 0x5ec41f486385b6 0x215414b4875839a) (w 0x88c428487982f2 0x21ee1bd871290a3 0x24e617d813b00b1 0xbea1acc31d06b1)))) (q (q (q (w 0x21dc199495f876e 0x23a430943338866 0x3c2309c42105b6 0x113435648e980b2) (w 0x5fc4da496d8876 0x262e0bf84ea9313 0x2072465c5231195 0x21744bd481d92da)) (q (w 0x25b60bd86dc90bb 0x21821cac2d70729 0x24424dac115030a 0xc742fc49118426) (w 0xc7421245f988ce 0x275e0b684d69393 0x27a618b830d0f01 0x22024f5c4c70969))) (q (q (w 0x4540bd8881899a 0x27be3b1824c93db 0xb624f8c2d70661 0xdaa4f9c4f50982) (w 0x96c45c49f5865e 0x12043cb866e9173 0x27de18a84cc8f2f 0x1c8c35084010e81)) (q (w 0x1a44200870693f3 0x27ee24585208e0f 0xe361c6839308f1 0xe4e0ae81590395) (w 0x27f616883350ec9 0x20724ffc2010529 0x21c2500c435085e 0xf5449f440f881e))))))) (q (q (q (q (q (q (w 0x132e24d84ca90e3 0x1fa24bbc46512ed 0x11a448047e988ce 0x237623788dc9203) (w 0x256a3dac4690f69 0x118c3c3495b88da 0xb2e08882ca9407 0x235a24ec49d13e5)) (q (w 0xb241d14815902a 0x194624b86508747 0x19c2163c2c70649 0x434396432588ce) (w 0x49e08581268ce3 0x17aa236c46d110d 0x117416645eb88de 0x11962328978859b))) (q (q (w 0x1882396c20d10b9 0x14c4ed462188ce 0x15742b9804a90bb 0x197c299851c8097) (w 0x221e21a842e8ae7 0x129246bc2f90f01 0x12bc4db49798902 0x19dc1bd86a893b7)) (q (w 0x27ce112824c8cef 0x281604b820b04a5 0x2174503c9fd05f9 0x12d448b84cc90bb) (w 0x139401184fc9413 0x28363a881209417 0x247a41ec83d0975 0x247e04b87fd012e)))) (q (q (q (w 0x1cfc39289770e31 0x1cfe18e84da8e33 0x13ea507c17b038d 0x14402f4a118692) (w 0x284e104876280bf 0x144250ac6570a3d 0x12640904511873e 0x28660fe8120942f)) (q (w 0x1cca1e6c3cd0a61 0xa5250dc6b50886 0x1482418c0cf1062 0xecc28d4a1d80da) (w 0x288603d8564943f 0x288e50c82b9052d 0xa6a512c1e50391 0x19414d4a239446))) (q (q (w 0xfe41868872944f 0x194129487387ea 0x6942724a298276 0x26c1264a2b9416) (w 0x28be09d824a945b 0x1522443c397110d 0x196c465c4231196 0x28c63c3878d0c2a)) (q (w 0x278a519c8870a29 0x7d411f4a35813a 0x21444308a16946f 0x234e46988ac90a3) (w 0x28e63c385fb06bd 0x1c9251dc13504a1 0x1a4a51ec70b063a 0x1b9a349c08700fa))))) (q (q (q (q (w 0x1a4e349868f00fe 0x1b9e095807d0d35 0x1d52184c3090a99 0x273251fc6f30256) (w 0x1241af49cd8766 0x21c1204a4185c6 0x1f6604387d89487 0xee414d84e11129)) (q (w 0x22b2522c0cf12c6 0x147a456ca130a6e 0xf443dd4a478a6e 0x292e1c885069493) (w 0x28aa526c25b057d 0x932280c4e50a02 0x129a527c20b094e 0x1243e044a780ce))) (q (q (w 0x294e02480e894a3 0x204a38cc6090e31 0x147a52ac1d5006e 0x46c43e4a578412) (w 0x296622285e490fb 0x166244ec2af1139 0x5fc2728a0b0352 0x296e10689429417)) (q (w 0x5da52ec0691129 0x11142f44a5f8032 0x297c0dd44458892 0x112452c4a5f836e) (w 0x4ec0a189e294b3 0x298626189ac8287 0x4c24ffc0c313fd 0xee44294a638016)))) (q (q (q (w 0x299e21e87f294cb 0x1c8a534c63d09ad 0x24f2535c71f0a9e 0xa6a536c13b012e) (w 0x2d42ab4a6f840e 0x27ae09b89ea94e3 0x16442794a738912 0x164623187e089e7)) (q (w 0x13d627a832d09d1 0x134e2a584d30849 0x232e3f588071195 0x44a53ac02b0395) (w 0x48c0e24a7794b2 0x29e60418556838b 0xf1c00283070bc1 0x11d42a48341002a))) (q (q (w 0x34c07380e508e6 0x15b430f865b01aa 0xa0c2e787910b02 0x118c15580af089a) (w 0x34e21e897e802b 0x17221a0c59b0abd 0xc1425f43c783ea 0x157a3c8c4a50952)) (q (w 0x10ec2a44a7b94e2 0x1c760b6871c94fb 0x29fe021803d0ac5 0x1af20b3c167036d) (w 0x5ec27446bd8d26 0xb3c30684069503 0x66c0d284e8859f 0x101e0b68280834b)))))) (q (q (q (q (q (w 0x1dd2306c95d0501 0x120428b4a8380f2 0x22ec31d84da950b 0x2c5384a878902) (w 0x1240de80e70f16 0x19bc2b587870ada 0x2a2e31b87909513 0x8a41254a8d8ace)) (q (w 0x29fc4ce4225844a 0x250e1058942951f 0x1ba2548c13502bd 0x19640fd4a939166) (w 0x196621d873283f7 0x2a5623a837b0e29 0xa5414d819d0575 0x15742bb80ba952f))) (q (q (w 0x179419f854a8aef 0x6f254cc257133a 0x180a3d5c0e90f56 0x15ee1d280bb0af6) (w 0x180e16282c907d1 0x7ea54dc56d1405 0x272c2a641fb821e 0xff41be85e89397)) (q (w 0x7641614a9d87fe 0xe7c44d4a9f84b2 0x2a8e01b87c49543 0x157a552c2b50d51) (w 0x273c14d4aa784ae 0xc424e7c17f052e 0xc4616e83ff06ee 0x256a551c1d51545)))) (q (q (q (w 0x2a543434aa98056 0x2aae22686b4952b 0x21ec3424aad952a 0x17ec1ef835c955f) (w 0x2ac63c3878f0f16 0x2662559c4c70971 0x17541394ab58086 0x10ec32e4ab78f1a)) (q (w 0x7760ee81c88cbb 0x15da55cc8410de5 0x2043454abb8da6 0x1b7255ec3d90d26) (w 0x1fc52946dd82fa 0x78409a81ca957f 0x18541ee84229583 0x2b0e4ad86f087bb))) (q (q (w 0x199c3c383dd0f11 0x182420f83e487bb 0x107e3c386670f12 0xffc1fe844b0f29) (w 0x75401d85a8958b 0x2b260ea8686958f 0x10ec33f4acb8582 0x2b3615a86b28cff)) (q (w 0x1acc567c0b10e5d 0x112c22385e895a3 0x27064e0825095a7 0x270256ac0b907b9) (w 0xdc3c5854d00f2 0x2b5e09c815e9383 0x23442b681b10f69 0x2e4152878711fe))))) (q (q (q (q (w 0x39c13e89ca95b3 0x95412849cb9536 0x2a6e0dd82c30246 0x1c5e38b80870dd1) (w 0x190254ec5671539 0x15162a28549067e 0x1fcc40383390849 0xafa320c4391176)) (q (w 0xa740d54adb959a 0x2b7e05c86e295bb 0x2b86399843b15a9 0x222421c8430eb1) (w 0x9f454440898aea 0x272c2b6899701ce 0x15d614f80491406 0x940be84f70355))) (q (q (w 0x1d7c21e8aa0804b 0x12a20d5c7230d6a 0x642b149cb88fe 0xffc1bb878e9513) (w 0x1d2438187949543 0xe6c2f047958dae 0x1fa621e87e895c7 0xc8e05b8323084d)) (q (w 0x1d620cdc19b0241 0x2082572c6ff02da 0x1bfc35a86cd015e 0x1bf40b687569043) (w 0x100403f841e95cf 0x2ba63a58120883f 0x1aca575c2e30ea5 0x10ec54a4aed889a)))) (q (q (q (w 0x1e2430388e4952b 0x17d2472c07f0cda 0x22d44724aef865e 0x2a5439948b58802) (w 0x2a563ce83f691cb 0x1d62578c2d70835 0x5435a4af39042 0x1bfc38286d90e9e)) (q (w 0xbdc2e68a94802b 0x17343ce88da952b 0x2a5246dc4a105ee 0x126c2594a958942) (w 0x2bde17b83f695eb 0xfd41fc830d0835 0x560f68014861b 0x1c7a33bc44d0ced))) (q (q (w 0x1aaa57cc69f0802 0x27fa344c6890802 0x8cc55e46ab856e 0x16ae23585aa93ff) (w 0x34a1acc46706b1 0x118c45340d388ba 0xc8e2348322957b 0x2902234c0670eed)) (q (w 0x11bc528477788d6 0x234e0fe88d29483 0x92522c20d1489 0x8a44f9402583ce) (w 0x27ce1068a1483cf 0x2afa279c49509e5 0x1c0455d446b88d6 0x118e23185be8e03))))))))) (q (q (q (q (q (q (q (q (w 0x17622dfc10f1065 0x119c51c446f88de 0x117e22f8aac8bb3 0x2722012c2b90049) (w 0x117432e446788ce 0x19761bd835a88bb 0x9221cac2d30729 0x15bc14148338246)) (q (w 0x23ce16d88f29393 0xa0a46dc8db1529 0x23f250ac2ab015e 0x59414048fd87f6) (w 0x29461038a2c9473 0x28b254ac1790241 0x26c3fc4aad8416 0x234e46985729577))) (q (q (w 0x2afe10486551111 0x81c57dc09b1109 0x206c441893c95fb 0x187453e4883811a) (w 0x1bc129461d8876 0x2c0607c8aae95ff 0x24f2581c4710aa9 0x1a7a32ac2070caa)) (q (w 0x26c49e4b0581f2 0x2c260bf8a6e960f 0x2a22585c0ff0d09 0x108a544c113000a) (w 0x1e1c30a866711fa 0x8ac052827491fb 0x19ac1298071026a 0x26c10583b7155a)))) (q (q (q (w 0x8ae1978558814b 0x2c363c4807911f9 0x23f4587c09d0d99 0xf743914b0d961a) (w 0x124115871487bb 0x44428b422b8056 0x9544e04b11821e 0x2a124e0c1d5156e)) (q (w 0x122c4694a85873e 0x234e104829b02fe 0x2c4e0f18135038d 0x233258acabb14d5) (w 0xf543dd48cd80de 0x2c5e10588e30a3e 0x287258cc84906d1 0x10ec47e4a1d80d6))) (q (q (w 0x1b1c23386ba91fb 0x2c76240873e9637 0x20ca58fc39106d9 0x59415f81bd04aa) (w 0x81c334829b053a 0x1bfc33986e09067 0x2cc58681aa9643 0x1a1c07a86b5087a)) (q (w 0x16c441986ff1642 0x1ccc3c6854d0baa 0x1b8404b80f10056 0x82c32288e28357) (w 0xc6a0d5c0970356 0x197401a835d0606 0x1fcc3c785fb086e 0x1d543a786d90f0e))))) (q (q (q (q (w 0x13438a868706f6 0x3c401581ab13ce 0x20ca0d5c733012e 0x1e342a685d50b62) (w 0x1b8404b80f10056 0x2a8456986668637 0x1c14238872313f2 0x74c2b389df0e9e)) (q (w 0x1c544c1899b03a2 0x3e402786b50d42 0x1754590868701ea 0x1b6418d86ff0f1a) (w 0x25c07881ab0e9e 0x16ac58a431b8dc2 0x1e1c3c785fb07f6 0xdec3aa802b0356))) (q (q (w 0x25c078804d0d0e 0x6ae18d89e70e2a 0x1c5401582db163d 0x1824237878b07d2) (w 0xe6c28a431b8f0e 0xce42f4821d03e6 0x2ac4550846d04c2 0x1c1436c807f0eee)) (q (w 0x19b432585fb0e9e 0x1e1c2b68a530092 0x15641cf89408737 0x38c41944718e46) (w 0x10ec18d83dd00f2 0x27043918687073e 0x17543668b0315fa 0x1d7c2a685b10f1a)))) (q (q (q (w 0x1bfa18dc1ab0dc2 0x1b34399831b15b2 0x20ca18dc6e10356 0x60c350808d0456) (w 0xa6c391819d116a 0x1b341038afd0cd2 0x16c43c685d50636 0x8ae0d586e10a9a)) (q (w 0x6e41eec1cf1495 0x15641b4802b054e 0x2a1c4eb831909da 0x1b843ac88430902) (w 0xe4437f875f0eaa 0x10b44958820854f 0x136c1fc831905e2 0xa9c240809b076a))) (q (q (w 0x1d4457787591086 0x15bc2d8875f091a 0x1b8445d863b0a9a 0x277c53542a78eaa) (w 0x2d40a681d10736 0x39c2c887e300f2 0x1c54024857508de 0x1bfc5908687054e)) (q (w 0x1e342b685d50456 0x1b6458182330f0e 0x6ac366874f0e0a 0xc6c3af87550dc2) (w 0x1c8c20f86a08457 0x1c8a153cafd1106 0x82c57d831b95c2 0x8ac39982a70dfe)))))) (q (q (q (q (q (w 0x1dda153c1ab0d9a 0x1d5439187870bf6 0x107e04d89cc8737 0xc6419787150736) (w 0xee429084330916 0x1b84115820b054e 0x8ae0d586cd0ea2 0x16dc00182e91241)) (q (w 0xc8c28b821703ee 0x24ec30486150c96 0x1d6424087870cda 0x1b6411982771612) (w 0x11c2001c39f0e0a 0x15b430a88e10056 0xc37f8a030172 0x6ac36687550e46))) (q (q (w 0xe399875f0456 0xfe41fb81c307d5 0x1e5c14e82db0522 0x1d6412a81230b22) (w 0x81c5848a51127a 0x23f20fbc09b0ea2 0x7dc37f80b90136 0x1d54115875f0006)) (q (w 0xe0d586cd0e66 0x173c15f879b0505 0x248c1f441f78bb6 0x2a8417183fd0bd6) (w 0x1e1c304839f064a 0x19a415286fe842f 0x233412a8591053a 0x85c391809b05f6)))) (q (q (q (w 0x1b643af80030e2a 0x6ac36687550e9e 0xc6c37f40038e66 0x1b3400188d3014a) (w 0x2242001c22b0356 0xc2a052c32f128e 0x8243db41ab865e 0x8ae1528406842f)) (q (w 0x277a153c3491261 0x2bd43ce431b8136 0xd2604d88e6864b 0x10221cdc3b510a5) (w 0x27fc35e44098652 0x145607d8ab888e3 0x2842bac5530eb9 0x16de04c89668b23))) (q (q (w 0x1d822e7c3b90f65 0x148c3e346458dee 0x2842a885908cbb 0xcd619a836e8143) (w 0x1db223ac0a108e9 0x16460508a4d00fa 0x16f235ec0a111fd 0x1d5a2dec0a10256)) (q (w 0x12642b946e1863a 0x2843f946f7823e 0x199e05086668ec3 0x72a3b6c0a10f19) (w 0x199c39e477783ca 0x11ce05084728f1b 0x1f823cec0a10fc5 0x1242de47b78142))))) (q (q (q (q (w 0x80e1018a948f8f 0xa522d6c0a10b59 0x184a101c2970406 0x2841fa83f7072e) (w 0x1f8606189488c27 0x2aca3f1c1650531 0x30c4bd47f3826e 0x20ce01d86849043)) (q (w 0x1b8605086e106bd 0x1b9e09586e70d89 0x220e3a9812b0de1 0x1d4c37887c70d91) (w 0x19b6050866c8f8f 0x1f6e05087db14a5 0x1cf244dc0a11135 0x26c12948b59606))) (q (q (w 0x9540f6858a91a7 0x162e09d89e304a6 0x3a2072c0a101c9 0x2841f140e98142) (w 0x11de050847687c7 0x1092073c0a101cd 0x28421144258142 0x108605084208847)) (q (w 0xfa21f3c0a107cd 0x2841f243e98142 0x109e050842687cb 0xd721adc0a106b5) (w 0x2841af435d8142 0x1f1605087c486bf 0x1f023c5c0a10f15 0x28440947c18142)))) (q (q (q (w 0x204605088109027 0x1fd22b8c0a10ae1 0x28445347f58142 0x177e05085de914f) (w 0x22ea2a6c0a10a99 0x2843c348bb8142 0x19be050866e8f0f 0x1e22143c0a1050d)) (q (w 0x28447547898142 0xd6050803491c3 0x237a473c0a1121d 0x2844ab48df8142) (w 0x1bee05086fa91d7 0x1ca23c7c0a10f1d 0x2844bf47298142 0x1e5e050879691fb))) (q (q (w 0x22e247fc0a11275 0x2844a248b98142 0x172605085c8921f 0x134a490c0a11461) (w 0x28438e44d38142 0x232e05088ca8e3b 0x2a1a491c0a114cd 0x284184493b8142)) (q (w 0x25060508ad48613 0x230a315c0a10c55 0x28432048c38142 0x234605088d08c83) (w 0x2a8a301c0a10c05 0x28452a49458142 0x22be05088ae928f 0x2b624abc0a11305))))))) (q (q (q (q (q (q (w 0x2843ef49678142 0xf1e05083c68fbf 0x23923d5c0a10f55 0x28445e48e58142) (w 0x25fe0508ab6917b 0x22da30ec0a10c39 0x28452948b78142 0xe05080029307)) (q (w 0x1b7a050c6150f0d 0xac01d89c18392 0x277e30483e68077 0x11c634984710d71) (w 0x1a4e312852d0241 0xfa23eec7dd07d1 0x1f3c47e49e785c6 0x1614403842291fb))) (q (q (w 0x26de4db81c693ff 0x3a2501c1230f21 0xca43eb4a318072 0x23ce479835c9497) (w 0x17a23c2c78508e9 0x28b2526c403080a 0x10e423a4a5383fe 0x89c1e64a5586e6)) (q (w 0x39a113c24d07ea 0x31c51143cd815e 0xef61de85e094cf 0x7400581490315) (w 0x3a407381bb0372 0x62e10c858d0b62 0x159210cc3b51151 0x6ec0dc800b003a)))) (q (q (q (w 0x1da43c1898301ce 0x99c0074a878092 0x11d2007c1390986 0x194c17d4805900a) (w 0x2a5612a88c28ca7 0x1774161818b0581 0x2a862b680e48317 0x2a6e2ee85b11535)) (q (w 0x942113c2270a81 0xfdc113830f0996 0x1532187c41704d6 0x1fac45d44cb8b1a) (w 0x2ac62ee854c9547 0xa1a559c1cf0f39 0xa743ce428782da 0x161c2b48a42956f))) (q (q (w 0x191e323851695a7 0xdba513c207144d 0x1a419949b19362 0x191c30d4ad5819e) (w 0x2b66134824c8c8f 0x1c3a570c13b0975 0x226a57ac4e509ee 0xe7c2134afb873e)) (q (w 0x1a840828686961b 0x2c862408758962b 0x39a591c611084d 0x269a592c5fd0b1a) (w 0x482593c12102f6 0x174a136c26f04da 0x204379426f8fa6 0x75c2b34b298d42))))) (q (q (q (q (w 0x2c96592835a9657 0x2c8e05c8b230f69 0x39a48dc76d1235 0xe7c2114b2d806e) (w 0x2cc6043878a965f 0x19b2599c2551235 0x10d423a4b358c96 0x2ce63df8a42966f)) (q (w 0x170259dc6090f0d 0x110c4654aa19542 0x7760bd81dc967b 0x1e2259fcb3b07d1) (w 0x15b40734b41810e 0x2d160248b438f0e 0x1782110c2211175 0x201c220843f0646))) (q (q (w 0x22ec31082e505ba 0x23fa16ec31d0bd6 0x136a172c4970922 0xb7221fc10d0222) (w 0xe7c2f582e5058a 0xc7445d863b087e 0xb763e5866e858b 0x252a172c43b08e5)) (q (w 0x18f4337444180da 0x17ae0a081c68bc3 0x29e25a3c25b12fd 0xca44df40ad815a) (w 0x26fe1c2836b06da 0x1e3a5a4c2150ac1 0xa743db4b4b86e2 0x2d3e55888a2969b)))) (q (q (q (w 0x4825a8c43b0ec1 0x109a5a9c2b9056e 0x1bbc5aac39f063a 0x1b2a5abc6e90dca) (w 0x1aec35f86c716aa 0x1b2e551854a8d8f 0x149427884ef0c85 0x15242a587610cce)) (q (w 0x20d2321c76d0cb6 0xa1400c800502d6 0x1e1c2b6878901ce 0x17a2002c8bb0fa2) (w 0x2d0a5aac3fd07fe 0x11343b04b438056 0x277e4ef878696b3 0xa943654b5b85c6))) (q (q (w 0xdf41bf87ee8d97 0x2d7e240875296bb 0x9325b0c48111fd 0x1d2c50c8ae90452) (w 0x9545a74b63826a 0xae4359828b049a 0x2804321428b96c6 0x15441cb85270e7a)) (q (w 0x7b43ae85170a26 0xafc0a78255049a 0x18b432585dd094a 0x1204336854d1022) (w 0x1d2436b87030eae 0x1acc14e87530246 0x222c24684e50eb6 0x6a40ce82b90516)))))) (q (q (q (q (q (w 0x19a4145c13b16c6 0xa2c0bc829300d6 0x2064132875c8517 0xa2e09a828b15d2) (w 0x71c43081a315d1 0x99c57446438452 0xa2c49e4a0184c6 0x9941348ae88517)) (q (w 0x190c1494b4f8eba 0x91c1228b4f02f2 0x122c44a42458516 0x5fc494813b00d2) (w 0x190e162872e848f 0x2be45a988bd0d65 0x274c125808d026a 0x914145874b00ce))) (q (q (w 0x154439e87890156 0x1d74145807907b2 0x1b24145809b0e3e 0x136a122c28b012e) (w 0x1c5c35f424b8bc2 0x1bf2145c46507ce 0x153226dc72f0172 0x3a436445e1918e)) (q (w 0x2d3e3e98a14918f 0x24ca5b1c1e31375 0x24ca3dfca370f7e 0x132c3da4ab19562) (w 0xa8453d80e68f6b 0x1634041825704b2 0x15343c5891b0f3a 0xa0c14f855e94f7)))) (q (q (q (w 0x2a9a5b2c0e314f2 0x2d943c485df14e2 0x16fe2a6856f0b7e 0xa8412c803f008a) (w 0x175416082c314f6 0x195c1994a7b8eda 0x54c3d14aa7819e 0x26225b2c17f0392)) (q (w 0x78402889bb091a 0x1f7a5b3cb6502fe 0x1241af47df84b6 0x98c0fe824c96d3) (w 0x21c3ee895a96d7 0x9340f685c896db 0x2dc60ef812096df 0x2dce0fe8b13038e))) (q (q (w 0x19d22e2c5c50e71 0x221c1f246758802 0x2dd633686070cce 0xad44a24b7795f2) (w 0x1cf24a2c6b10d06 0x21b43ce4af995f2 0x2dee56682c096f3 0x2df6364846f0e25)) (q (w 0x1b7a5bfc0790f11 0x2abc39e4b7d96fa 0x2e063b0873c955f 0x2dba5c1c17f09c9) (w 0x10ec4a04b6f80f2 0x55441581209283 0x2e1e09d883c970b 0x44c5c4ca7f0f15))))) (q (q (q (q (w 0x43c36f854f0e92 0x2e2e03f8213029a 0x9545c581430435 0x2e2e03f825b0c06) (w 0x50c0898b890dbd 0x43c5c586f30e9e 0x180c109814d04aa 0x261a301c25b00fe)) (q (w 0x180c0e886df0286 0x24f2301c25504b6 0xd141b64b898272 0x2d3c453434586de) (w 0x229e5b7878886df 0x175a5b7c54f0e29 0x1ccc55582bf1196 0x291415c829d0156))) (q (q (w 0x122c50b87931612 0x22b41318267157e 0x8241c5808d04aa 0x2aac41286b49717) (w 0x20bc4f980c30a46 0x95445687e70912 0xe2e104838b011a 0xd225c6c09b07f1)) (q (w 0xe2c350434985ee 0x2e2c350438b8a9e 0x295a1c5c54f0716 0x33c036881d0cba) (w 0x1e4c4c682b9053a 0x122c0aa812104aa 0x94c1268abf16d6 0x153c10486f713de)))) (q (q (q (w 0x19761c58697011a 0x148c357881d1049 0x20bc4f980c3019e 0x27bc126848904aa) (w 0x1a5c32e808d0fce 0xe2e2a782090716 0x129c5278b8504a5 0x2524445819d0412)) (q (w 0x187453287328cbb 0x187614e8523093e 0x197652b806d0cb9 0x11a435a8a950499) (w 0x1876104861d0fc2 0x18741fd866b13f1 0x276410486f70cba 0x154c2a7838b013e))) (q (q (w 0x289c0ce84688717 0x1bde1c587128c3b 0x2e143f0ca170fe1 0x554104888b033a) (w 0x12c419a47f18452 0x146442a8abf1012 0x33c0aa822d142e 0x1eec16b82530fe2)) (q (w 0x93424c865d0a6e 0x2cf435143358412 0x175c3b480e70d7e 0xcd401582bf0baa) (w 0xae405580cf0192 0x285c12a829d0fe2 0x55424c865d045a 0xcd61048253049a)))))))) (q (q (q (q (q (q (q (w 0x16bc2b680e70d91 0x12c44d8802b037a 0x33c0b286df157e 0x1e4c3d789250156) (w 0x285c19a89490f4e 0x48c24c865d045a 0x824129824d02aa 0xcd6104824d115a)) (q (w 0x6f42d7856d118d 0x60c27085590056 0x91c09181390dbe 0x25c04d80791252) (w 0x187450b8a2702ca 0x297424c865d0462 0x152123c33508d2 0x13842ac88c9071e))) (q (q (w 0xb4c12281830912 0x91c29b85330aaa 0x289c04b861d0462 0x297424c809b0cba) (w 0xe2c37b833508d2 0x94c3f889488307 0x482123c209049a 0x7a400743358fc2)) (q (w 0x7a61a782a6801f 0x21720bac10d02e9 0xb241de42a780a6 0xa2e1ec828a869f) (w 0x2a62164c2c915c5 0x26c329438b857a 0xc3e04a830e871f 0x39a1dec17f15e9)))) (q (q (q (w 0x138601b81d50ee6 0x279a28cc1a909f5 0x73c53a45af810e 0x194e06589cc8c3b) (w 0xd363b2834d06d5 0x1a52154c2a913b9 0x2d64344465d80fe 0x75434046898f1e)) (q (w 0x1bde07a86828d2b 0x19de3c786770ccd 0x39a3b2c25b0f6d 0x2362211c4230c22) (w 0x5744dd461189fa 0x2e437a4773935a 0x14823f0c6bb0e12 0x7ea3f8c3b7041a))) (q (q (w 0x22e434848258426 0x124389485d8dca 0x23c03848c78d92 0xa9415a86a69193) (w 0x249621d87088d4f 0xf8a4eec1e316e1 0xce416349e785c6 0x27be2cb8632858f)) (q (w 0x58e09b81e302c5 0xfd24f9caeb0e25 0xddc2224a27882e 0x157a527c47308ee) (w 0x5342a589950326 0x5d252ec2c1057e 0xa0c140801d0312 0x954587824c82eb))))) (q (q (q (q (w 0x646183819094eb 0x82c1db834913f5 0x25413589348693 0x2860508466926b) (w 0x392233c31d06b5 0x5b446849fb93fe 0x2a5656f86e893ff 0x1d24381886b0315)) (q (w 0x1a7c0828a998dae 0x67c3d34adf88d6 0xb8c3cb419f834e 0x238c39181230ebe) (w 0x25c12a8a750492 0x3d434341a78d9a 0x59c2af4a758d6a 0x59e12b8259132e))) (q (q (w 0x5460a881490949 0x2872514c20b1451 0xea445f4ae38912 0x2bae42082be917f) (w 0x1e9257ac0531351 0x18dc25f4b0f82da 0x18de2fd835e897f 0x263259ec5a502ed)) (q (w 0xac5b64b71841a 0x178609185e096db 0xc9625985390649 0x26964d289e905b1) (w 0x24561d7892b1229 0xa1a4f4c37b0f1d 0x109a5c5c0ab03da 0x145a213c39f0172)))) (q (q (q (w 0xdc0c54b35966a 0xad43584b8f83aa 0x1d34288871a8d63 0x144624b84910e4e) (w 0x1ab658688110d59 0x1c6e34280370d91 0x1c663c3878f0e31 0x94412981611431)) (q (w 0x21b448d42518936 0x17d619585f48e9b 0x1a7a50ccb8f0a99 0x2e3e36484db1126) (w 0x1dae499876b0ee9 0xb0c15f81cf15b9 0x1b4034824695bb 0x33c5374895912a))) (q (q (w 0x2e265c4848c94df 0x2e46034806510cd 0x2ab6556853d0cd5 0x2cfa3fcc4170ff1) (w 0x153c3594b93810e 0x2e5e35387b6972b 0x2db25ccc4f709d1 0x141425a4b6d85b6)) (q (w 0xee41d688149737 0x58450443ad943a 0x2e5435a4161896a 0x2e5602786da902b) (w 0xb625cec5351141 0x105c2ff4b9f868a 0xedc04c88a88bff 0xbdc2e68b9e9743)))))) (q (q (q (q (q (w 0x2e7e015884c8b9b 0x2e8e39d80a10e15 0x29aa5d2c04d0391 0x1d7c49c879705c6) (w 0x9540d388e300de 0x4ec3aa80970f6e 0x2e940e381c90246 0x1c5437f827d0eb2)) (q (w 0x1b340b281cf0fda 0x3ec3a041a79086 0x158c006835d06f6 0x1b6455c82570226) (w 0x534379874f0e0a 0xec091823d0486 0x73c3f68715038e 0x1f2c2a685c30de6))) (q (q (w 0x5945d2403b8cde 0x9f43438ab30d9a 0xea1aec8430dfe 0x1b341ae879d034e) (w 0x5ac421817102ca 0x1bfc13e827f0eb2 0x3940188a708077 0x153c3af41a781d2)) (q (w 0xddc2f4427f8eb6 0x2934333878f086e 0xd763c3861f14aa 0x1d6e0e9825f1235) (w 0xd6a3afc2591069 0x10bc18c8435100a 0x2cdc21548058866 0x2c943b483190c36)))) (q (q (q (w 0x10ae40280ab01ce 0x2d643db85810321 0x11362268787117a 0x1f43c4827b047d) (w 0xf3241ac54d0b86 0x39a3e9ca150fa6 0x1e742c681cf173e 0x88c3f349398a9a)) (q (w 0x2cde2b28a4c964b 0xdb25cfc13b1279 0x271a4edc1cb13b6 0x1f3423b49c785e6) (w 0x1da4303861b07ce 0x54c25c47cd8b0e 0x225c0e3415382ba 0x214225cca0b02fe))) (q (q (w 0x9ec2ef48978346 0xa4a13dc7890f6e 0x4ec0e38a2f112e 0x614046887c912f) (w 0x147c29b886e974b 0x21be0f68a2e8a6f 0x1a7a16ec2dd06b1 0x9540a143598aa6)) (q (w 0xe44798a30974f 0x2116422827e91e7 0x1fba5d4c1670b95 0x191221bc4370872) (w 0x10e622b8455125e 0x23d222bc9e104fd 0xe438a48f5934a 0x20437849e18d0e))))) (q (q (q (q (w 0xe7c3994bab8d3e 0x5340dd4bad87d2 0x161c2b481251486 0xd622c3c5890ad6) (w 0x148413f4baf80fa 0x15ce2b9827e8a43 0x1d643cb806d1205 0x2ccc528490382fe)) (q (w 0x48c48181c9039e 0xd440c1827f160e 0x24e2481c9750eaa 0x24e63668599053a) (w 0x26c44fe890305f9 0x15b4073802b1352 0x19405589390f0e 0x128406486cd019e))) (q (q (w 0x1c8c5a086f285fb 0xbf43aa89750fce 0x19403580c90d9a 0x3a436642fd8156) (w 0x1b32481c02b00a6 0xac02989398f16 0x2cce55981c893fb 0xbf414b829d13fa)) (q (w 0x73c55b859893fb 0x19643334ab7838e 0x104443b8bb18e82 0x1a8405483fb082a) (w 0x1d44043807d0e46 0x240a5d9c06100de 0x2ecc12185c10ada 0x218414d81ed00ce)))) (q (q (q (w 0x55c09180530d9a 0x4d4379885705fa 0x21c4fe4157956e 0x1b342f588a90e46) (w 0x283437987fd0346 0x267c103806700de 0x55c17e85990536 0xbf61e8891882af)) (q (w 0xf463ac85f90e65 0xbea2fcc1030d69 0x19c542872302ae 0x25bc13f875500de) (w 0x21860f6866d0c96 0x1d6443083330e65 0x152a430c15700de 0xb8c391839b086a))) (q (q (w 0x28345b2802b06be 0x2e0c18c84ed0352 0x196c430898b1312 0x1c543c3876d0bf6) (w 0x25bc24681570eaa 0xa6c2cc829d0402 0xd7c180890490c3 0x1c14000801907a2)) (q (w 0x1ccc18e84cf0e9e 0xac51286868033 0xb7c16e835f06f2 0x5cc33885a30b4e) (w 0x1c14277875d0032 0x1e1c2fd81ad0e9e 0x1cfc18e84d5031a 0x66399866f0c7a))))))) (q (q (q (q (q (q (w 0xa7415c8a1b0a91 0x5ce4cf8297141a 0x123c3b980190a16 0x55c38a8277099e) (w 0xe743b6865b0a12 0x21842508733073e 0xcdc18085e48033 0xcc4292835f06b6)) (q (w 0x200440f827f0632 0x3417742dd8352 0x18841af83e10602 0xb743ac83d1063a) (w 0x9642af81130b2e 0x90c11e8173043a 0x1db42fd85c30cb6 0x1d3c38287870a9a))) (q (q (w 0x12840ab87150db2 0xa6c0f68733030e 0xae450d88790056 0x71c09d86f30246) (w 0x28340b9c2970346 0x2d8c3ae418790c2 0x5fc430899f030e 0x218455989ba830f)) (q (w 0x5fc10ec297053a 0x116c1ca850685bb 0x1bc423847b0aaa 0xcb40e384ad00ae) (w 0x68c42a81a90572 0xa5c0ab8a0d103e 0x21840c3899f0536 0x3c20c3c2dd02fe)))) (q (q (q (w 0x21e450641a9809a 0xb760bf899f16ca 0x1e6439187d912b5 0x19c379806f0d9a) (w 0x61c091813b009a 0x68c0b983bd038e 0xa5c4308751141a 0x5fc14d81ed133e)) (q (w 0x5fc10e82dd0056 0x1b340558b4282e7 0x24f20c3c1730192 0x25c3f388610386) (w 0x1d5210ec0c9040e 0x1cfc240875d14c2 0x80409083330e66 0x19bc31e829500de))) (q (q (w 0x1d444bd827f091e 0x5e40b287150eb2 0xb7e07986b485bb 0x1d041bd8aeb16b2) (w 0x1d743b685d50aa6 0x1c5406482dd053a 0x134343818700a6 0x217a10ec21d0de6)) (q (w 0x286a16ec33300de 0x18841bd874101ee 0xb74399801907a2 0xac10e896f04fe) (w 0x14c38a80c90eb2 0x660268687030e 0x256c12a82490de5 0x70c2ea856d057e))))) (q (q (q (q (w 0xa6c3b68787053a 0xed40378723052a 0xac067833315aa 0x8760c380190d9a) (w 0x2d8216ec101175d 0x2b843108755078a 0x91c13f848f073a 0x155c3f782dd0de6)) (q (w 0x3435a80ab016e 0xd7c4de88dd05b6 0x1f2c2b680790e82 0x22bc1bc837b06ea) (w 0x1c141e8866f0f0e 0x1ccc18e86d90e9e 0x64366802b0eb2 0xb7610e81870e2a))) (q (q (w 0x199a177c96f04fd 0x10dc3f786210776 0x39c00680b70aae 0xdcc3e5856d06be) (w 0x19bc3c3878b06ee 0x1d3c382802b07a2 0xc7400c86cd0db2 0x61c3ac821d0e66)) (q (w 0x257c13f432d8e2a 0x15b44de85f8866f 0x1d0434387330f0e 0xac10e82dd065a) (w 0x11a210ec0190d9a 0xfc41fc851f05fa 0x25ea16ec20d076e 0x287428e865f1232)))) (q (q (q (w 0x21c49c42fd841a 0x60c37986cd0e46 0x122c3f8432d86a2 0x61c015832d05ee) (w 0x24e2196c21d0032 0x1bca1bac02b0032 0xdd403c8087127a 0x1b3419682dd0e46)) (q (w 0x8740ab81c30032 0x99c131812085bb 0x1bcc35082070492 0x1e43a8808700fe) (w 0x12f4283875c8493 0xcb616d83650946 0x2c641c183ab07e5 0x1d4419683690eba))) (q (q (w 0x1bcc03e86a10382 0xc64336862d160e 0x19bc31e84d709da 0x1d5413f84810496) (w 0x5e412487230c72 0x123c0e180190d9a 0x5940c3875905ba 0x1b343c5821d02ae)) (q (w 0x1e72124c02b0032 0x23b216ec6fd0f5a 0x1db42e4889b0cb6 0x1c244b386f4865b) (w 0x190c3ab4365968a 0x64c27943758d92 0x2e4152828286f3 0xf1615b8a16873b)))))) (q (q (q (q (q (w 0xf46485852f1141 0x5340fa825702e9 0xfce0ef8a0e87c3 0x11ee1bd87851461) (w 0x9fa251c8330e25 0xecc13f44bd9002 0x816102827e8767 0x9fa285c52d04fd)) (q (w 0x147c13f451b8a36 0x1226244827e8a3b 0x9fa28fc5090a61 0x1424247420d841a) (w 0xea61d4827e891f 0x9fa1d8c3b104fd 0xedc13f43b98772 0x826104827e876f))) (q (q (w 0x9fa107c509041d 0x1ebc13f420b8416 0x1236284848c8a5b 0x9fa297c88904fd) (w 0x241c13f45319216 0x17963c0827e8b4f 0x9fa2fcc8e304fd 0x243413f46438cbe)) (q (w 0x1896312827e8cbf 0x9fa335c66b04fd 0x258c13f413f827e 0x1d463b3827e8deb) (w 0x9fa3b3c97304fd 0x26e413f478191e2 0x2006284893e8f5f 0x9fa419c50910e1)))) (q (q (q (w 0x1cb413f487192f6 0x1d8e3b1827e8e5b 0x9fa444ca1304fd 0x287c13f48af91ae) (w 0x1e9e3d3827e91af 0x9fa471c92904fd 0x252c13f48ed94ae 0x240e490827e91e3)) (q (w 0x9fa447c88f04fd 0x22b413f4905939a 0x241e522827e915b 0x9fa485ca5b04fd) (w 0x232c13f44a7894e 0x24364c7827e9197 0x9fa490ca6504fd 0x228413f492994e6))) (q (q (w 0x24e658b827e9143 0x9fa49fcabf04fd 0x107c13f49439286 0x252e50e827e883f) (w 0x9fa410c82104fd 0x80c13f479f8f3e 0x1916322827e8407 0x9fa2dbc5b704fd)) (q (w 0x222c13f45cf8b9e 0x89e28482269117 0x9fa187c509061d 0x1a4c13f495f948e) (w 0x1106220827e8d27 0x9fa4b1c50916cd 0x142436349499292 0x60e0c1827e8d8f))))) (q (q (q (q (w 0x9fa19ac33504fd 0x14ac13f4247848e 0x85e10b827e8a57 0x9fa1a4c34904fd) (w 0x67c13f47f18fe2 0x194e329827e833f 0x9fa4b7cae304fd 0x2e8413f4973934a)) (q (w 0x1446284851092f7 0x9fa4c5c5091711 0x22fc13f498f96e2 0x2696514827e917f) (w 0x9fa4dccaad04fd 0x142438c4895912a 0xeb61d6827e8e33 0x9fa4decb9d04fd))) (q (q (w 0x142425c49cd940a 0x142629b827e8973 0x9fa29bc80904fd 0x23d413f44398872) (w 0xbf617e827e9013 0x1bf213fc3d104fd 0xe5c44d43d18f5a 0x2a8c2a448f587ea)) (q (w 0x110c05049fd8a46 0x28161d983328143 0x61c2a784b907f1 0x32407882c1039e) (w 0xa7404c876d0baa 0x32414d806f0b32 0x1d642ff869c830f 0x1bc0c387b704b6)))) (q (q (q (w 0x3242cc829b053a 0x8bc06c82ba830f 0x153c3ab44b980e2 0x61e0c3817f0eb2) (w 0x21c41db81790971 0x2640c382ef041a 0x8bc03b41878192 0x1c405183d301b2)) (q (w 0x119c39740a387ea 0x150206ccaaf0e26 0x1cf4400878f07f6 0x8742a78551155e) (w 0xa5414e87b704aa 0xeae1db83ab00de 0x2d4a051c0a30529 0x2abc084878f0e6e))) (q (q (w 0x641fd854f082e 0x12d44d681c30b32 0x11f4051820d091e 0x1ff41d582fb07ea) (w 0x3c40c384cf009a 0x362051c0c90132 0x153c2a887870bf6 0xac3fe83b5043a)) (q (w 0x32404c80f1009a 0xfd429c801881b3 0x28c06c80c901e2 0xa4200cc099030e) (w 0x24f412a81c3169a 0x3c44c38a51040e 0x6606480190132 0x110c15584d30509)))))))))) (q (q (q (q (q (q (w 0x32c3de40a38166 0x61e47e860081b3 0x1a7a10ecab91235 0x1204534429184b6) (w 0x1d406f43ab8cde 0x1e43f3871680eb 0x101c10f822081bf 0x87e2a6856f03e6)) (q (w 0x34e3a080d30d69 0x1efa1e9c02b1051 0x101e34f86f104b6 0x92a143c1f5050d) (w 0xb44578446782ca 0x12e659d897688fb 0x141a00dc01b1619 0xe441b589db1422))) (q (q (w 0xec14044d380a2 0x14e60e98a8c8077 0x17fe08a81790bd5 0x1a7635a80b30e65) (w 0x8f239bc0b11689 0x20da3dec23f14c6 0x19c48248298252 0x151247ec4571296)) (q (w 0x196c23a84730806 0x95449949778c36 0x23ae1cf88ea941f 0x2e021c9c3930241) (w 0x233a508c81d155e 0x199a16ac2d50936 0x12e439948cf95f2 0x1e8c2474a138102)))) (q (q (q (w 0xb5624c82d49437 0x1a0224cc7070e15 0x2d1c34046758cea 0x2a6a34bc6970dd6) (w 0x123c41e470780f2 0x2074467873c943b 0x287e32c8740919f 0x3242cc81c313a9)) (q (w 0x3d4566879c944b 0x57428281cf03d6 0x123c02981cb096a 0x2eb441c82be8a0b) (w 0x17042dd86090baa 0x209c03c8ab90482 0x32450680f10402 0x277a2e0c0530de6))) (q (q (w 0x20ac118854107f6 0xadc5744839952e 0x4dc2a78a251072 0x3c403c80670192) (w 0x12bc16d80530192 0x4dc09182db0b82 0x1a244ec45058a0a 0x3b4429844f122a)) (q (w 0xdc416c89b1104e 0x26bc1a2849b062a 0x14c24785050966 0x126e064899e868b) (w 0x21345b28501142e 0x29ac029834502fe 0x5fc50e434594da 0xb4c28f85408a03))))) (q (q (q (q (w 0x3dc44682f90aaa 0x285c4ee815d02a6 0x324428899f139e 0xd1416a883d091e) (w 0x54e1a28501038e 0xb540aec49b0241 0xd140a981370386 0x1edc4138ab882a7)) (q (w 0x1e8a280c29d0937 0x218c4ef4505944a 0x123c535882713f2 0x3ac14a45c18a0a) (w 0x2ae437985df03da 0x1cca075c5c101f6 0x1d643568aa5063a 0x3c405580cd017e))) (q (q (w 0x3aa2e0c8bb100e 0x141453585c100f2 0x126c51281cb039e 0x3ae0a983450a02) (w 0x126e24783451079 0xadc50880f9119d 0xccc2a78a250aa2 0x126c3f280c900d2)) (q (w 0xb5424789eb0242 0x2d940ae449b868a 0x3ac16a849b02fe 0x2e1a075c153068a) (w 0x54c075813b1436 0x2052075c6df068a 0x954453415d81ee 0x4742a78a0c85ab)))) (q (q (q (w 0x89a08cc119023e 0x47604a826b082e 0xb0208cc1190e95 0x19fc23a411f90da) (w 0x10343d0449b8d02 0x1baa1f6c11907da 0x10363508a131526 0x105216cc11905b1)) (q (w 0x4641c044158232 0x140608c85308703 0x24ba090c1190241 0x46449545058232) (w 0x170608c86da8a63 0x1e62185c1190615 0x4641f546ad8232 0x1b6e08c87d487d7))) (q (q (w 0xd1a3a5c1191091 0x46451143478232 0x1e8608c88728f33 0x17c23eac1191209) (w 0x46458c45f18232 0x107e08c841e8fcb 0x1022052c1190149 0x46410144098232)) (q (w 0x191608c86448407 0x2c9a41cc11910fd 0x46413648498232 0x1a4e08c869284db) (w 0x2d4a431c11914cd 0x4640cd48738232 0xe1608c83848337 0x2e1243fc11916e5)))))) (q (q (q (q (q (w 0x4641a6488d8232 0x229e08c89dc869b 0x6aa467c119137d 0x46432941ab8232) (w 0x241608c89728ca7 0x202248ac1191729 0x46421c48098232 0x9fe08c827e8873)) (q (w 0x23f206cc11901b1 0x46420748fd8232 0x46608c8392881f 0xe921c9c3b90665) (w 0x2d6c59f83bb118a 0x1e2400b804505c6 0x8e448d43a58f16 0x1c162a78704918b))) (q (q (w 0x24da495c50512b1 0xf86152893307c2 0x2416244892d1209 0x20223f2c9550fc9) (w 0x244c46b82d907aa 0x1f922d3c4890b4e 0x1f96197895905ee 0x1be2381c7050e05)) (q (w 0x19c29b47058912 0x2a02404c7fd00d2 0x2c4c50b48d789ee 0x72a46bc8d709d6) (w 0x29c13a492f83c6 0x394055886692ab 0x3a24b9c07900d2 0x17742c682c30c3a)))) (q (q (q (w 0x26be0678b088c3b 0x260427281c306d9 0xb4c3c086250662 0x154426689f705a2) (w 0x21142f281590aa6 0x15ca0acc489070e 0x22540c0820b0236 0x21140ac813b0912)) (q (w 0x82c32144cd8aa2 0x12744c086248ae7 0x154426684bd0046 0x12242f281590ae6) (w 0xb64179833082b3 0x5642448023121a 0x72408a8880893b 0xd9c2a984fd1456))) (q (q (w 0x243425e820b0662 0x190c16981590046 0x8e2a88489093a 0xcae179832b05b1) (w 0x154428083b705f1 0xcac46c82d10663 0xcae32f81590912 0x60409081191359)) (q (w 0x1544105820513da 0x23642a98367041a 0xcac16982d70c86 0x8c0ac84890cbe) (w 0x6062a987808233 0x8c08c84df05ae 0xcac19881588657 0x137c168818082b3))))) (q (q (q (w 0x14ca0c0c0230232 0x225409e81170aa2 0x189416c81c30bea 0x6040ac834d0912) (w 0xcac011811909be 0x45c2638532827b 0xcc43498a088663 0x24b409e8625096a)) (q (w 0xcac0c082d902b2 0x122401181190342 0xfc05b80e68047 0x4f63818a208233) (w 0x80a0acc137125d 0x35c3d34181878a 0x6863bd80e681af 0x1ab2195c2450df9))) (q (w 0xcc61c783b50136 0x2d9443c899f0241 0xf2c3d0434d82fe 0xd3c1f2438f88b2) (w 0x290c00b8824878b 0x170c2e9895b0486 0x1e5c7030b1a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,9150621008333282426977),(2,17780452848009836217045239751548067866),(7,8892371075658583056529),(9,109962371203209),(10,9150422828507388977183),(12,118210050777247),(13,104576326557677773400432651),(16,2028404384167864260245419238465542),(17,1058472921126355058),(18,8892389092256384262289),(26,12322888955985366491143),(29,6369290704535132968235430133874715),(37,193138595101796550231355113478),(47,62871780364736984255660168),(58,8117414168678488031372),(68,14462634693044667080710),(80,481935193209544730),(81,114860719424477891580616733),(82,8670956116774760267930),(86,963137299869344482792659181591),(105,104581233990618068095221819),(107,6899906535768206827634),(108,1040451924875534486),(111,571994192503022884788084400151),(114,157232243359766),(115,157232243359758),(116,157232243326990),(117,69823362131476081516896302),(118,120410684514446),(119,113808983597131),(137,14905419600110310195234),(140,1288079526508879883),(142,9187523502030688821363),(143,1441283833832013884),(144,12081004712),(147,255045873673483133110347685898),(152,10847144907794660253702),(153,10847144912192706764806),(158,15089589791725851959306),(159,69520134538887693346340978),(161,127005942538415),(165,108816532097999145540321350),(168,1612345298024603689),(169,571992982581065577735075782771),(171,1117006519592149162),(172,1085494515534733454),(174,15100796956),(175,12349530278),(176,9150666051479267647654),(177,72846340961464289745772680),(179,7870322672225898957079418149060642),(185,1117021912754938010),(186,52174349017582079009859655311515041832),(187,10994736881380184383498),(192,562081301574764766021884788850),(193,102816619053134),(195,3394610782212584783901),(197,1072086299601816100144589037582),(200,3166841946426044148030950735741819418986127386),(203,11031603344631304355874),(204,128452353101016640017219596),(205,98967926169768),(207,842273747243212914),(208,252227969492402190),(210,129206173704365),(211,963203791195364248658964037649),(212,788217356300238993),(213,1058466322848104590),(226,792729753094307879),(237,247603725700719154157431570448),(238,1058442131310518414),(243,103916131229846),(244,15906595021),(247,1414162722278776874),(251,15791237168294584082458),(252,34458075451054643992690728),(253,34456821090472030252384262),(257,6936818041063652671602),(258,12148170866),(260,102816619585650),(261,12282388594),(262,12550824050),(263,837769598330101875),(267,8523287577596651708530),(268,1040451924875927702),(269,16711598134),(270,136351656902704),(271,4243233067197262110767),(272,63779392602162),(274,103916131229862),(275,616564265231618840321659682931),(277,1414189110826254383),(290,131953946189999),(291,842273745968218226),(292,136351992635535),(293,58830449360938),(296,8597025012095827361942),(304,74955503988154381854113816),(310,136901614207129),(311,1418681715068755994),(312,136351858475160),(313,175925618925585),(317,265743168031678486),(319,9150643533480057020530),(323,4243233054552609906714),(325,846816880043695580120248672326),(328,131951596347447),(339,70730646931632093517963423),(340,1711431637256331309),(354,4243233072146943696927),(355,262473514573408822846990909450),(356,2332724718724998253256490438705158),(357,3652689537967054733318),(358,156547503123621811077211596800599509188642),(359,247614909629780805311978291224),(362,6751778579394756599834),(364,14228750536),(366,131953878859824),(367,136350113407004),(370,193520556793944),(373,12027664488512367419398),(374,12027736546106405347334),(375,102815746965618),(381,1035946125889749142),(382,136354609979506),(388,26391433527334),(389,986402131404865678),(390,74961665925842512922214550),(391,75264487744112170787610739),(392,436896997912944662),(393,8634058129426230091926),(397,1035948325248549047),(399,127007620407462),(401,12765628834200420605963),(402,1080990919330308294),(403,12175328519691929477130),(405,131953677688890),(406,4243165518150721036314),(408,8080642291466648273050),(409,1053962723422486682),(410,810745801005662322),(411,1035946125620854898),(416,10884029392041627942946),(418,571992983318989385529126281331),(419,121510599155912),(420,1053960524197716082),(422,1058448728514576526),(423,247616118444883924500302872582),(428,15100739608),(429,1504246261309063182),(430,123314123386406114666496025),(431,1504245711217672206),(434,8043708259918338580506),(439,265739867886166038),(442,72544183234975834456121423),(444,32947139636544433706827810),(448,123709286916303),(450,116562259992721),(451,1040455772025569454),(453,4237277715955412646778460564567175162835099682),(454,8892344068353730928655),(455,8265136760400725508246),(457,1053962723153625202),(458,1008923428546789520),(460,2028466291749516060052333485178886),(461,120960977658043),(462,1414180314733232159),(464,1522266157846528083),(465,34458075595187426402336840),(466,2312449737668424247285254487007254),(468,118211795902578),(469,517973337956999210),(470,136354610241650),(472,14295916658),(473,120410953375858),(475,14430134386),(476,14698569842),(478,8670987630975357657242),(481,15100985398),(482,465522895184273126349768142905643779571718),(483,517946946456313882),(485,8782565635006407006921443971874822),(486,1288061931101593614),(488,131953878859837),(489,113812741693455),(494,8892393620597304860721),(496,792376530062711697818893344814),(497,1540279456911474758),(498,1540279456911474710),(499,1540279456911376406),(500,1540278906820018198),(501,977399330801049742),(502,8006855315719552426126),(505,1085496714558021798),(515,8855256894083367919638),(516,8302021240799134081227),(518,614085967375047190423897047127),(519,1013431426891849943),(522,119311441690777),(524,1117015867454570701),(527,986406528176308338),(528,1558296054712647754),(529,3394610782210705539086),(530,1558296054712582170),(531,104576326557677776622018591),(533,66196436693305054948745230),(539,117269494288334069109948482),(540,75264155662188648540119154),(543,199018785882147),(544,1121499123700424818),(546,15052993577442286829634),(550,247617326743442170384931332122),(555,1017933926738837618),(558,63778184716348),(559,106394622638975222121504855),(560,1360178899908419626),(561,3579082725447916797974),(562,12618090910408166268998),(563,94015425626186),(564,12617998487),(565,10551929466763308425241),(566,1012721393541574235948121702410),(567,43433863667734),(568,963870386419859479),(569,193520556802136),(570,193520556802128),(571,193520556769360),(572,927828394320977935),(573,3579082724898160951313),(574,1117015867454496920),(577,194620672491619),(578,194621209362531),(579,194621209395299),(580,129208120270962),(581,15705358563),(582,15436898419),(583,15705333875),(588,8265105228602035347534),(589,12987516754064487088144),(591,136355885326525),(593,1080977169930641423),(595,16375799922),(604,517963990832963606),(607,224307419086888),(610,1121523315976560841),(613,287),(617,596757828733772546724802691217),(621,1080983769818849307),(624,270241818246070289),(627,8670987641972487217325),(633,32947139636544433371283490),(634,1085496717511073962),(636,118761685950614),(637,130307833036972),(638,131957301805228),(640,9150643533480191475826),(641,614085967264501865862002835606),(642,136903762043084),(644,7748465774756885626994),(645,136905640812658),(648,1666451723256750181),(650,1117016414861123641),(652,130307833036989),(653,134155586912370),(654,134154512908402),(655,134704402956403),(656,124258908258418),(660,1675403390463148084),(661,1121520566325100658),(662,103366643671154),(663,842273746773524594),(664,121510733349021),(667,1058472920119394418),(668,59485042147181789892837731798043901986),(671,75264229494205337832972438),(674,7707602883516972952303497768403010),(678,432),(683,1751936541212622854),(684,1035945575932575886),(685,1769950939722104838),(686,1787965338231586822),(687,14315123789751604543522),(688,282280554242613596177798856738),(689,1823994135250550790),(690,1842008533760032774),(691,15089887040847405711394),(692,3449143),(693,3481903),(694,3514655),(695,3547451),(696,3984911101120263831612),(698,2031841),(699,222849156487367541195838406662),(700,3318043),(701,282277532887434866873424109578),(703,3416349),(704,3514653),(705,3121439),(707,86743637538542289527496718),(709,69822218379288214724108314),(710,3547423),(711,14499591230488700059682),(712,270246216292581401),(713,14794739135668052885538),(714,3187043),(715,3187015),(716,12617998506),(717,3186983),(720,3186987),(723,8892389116448727556210),(724,270242369075757070),(725,12322888959833724805134),(726,303),(727,103366957998188231465033759),(728,3547439),(729,1080993118353580239),(730,968374535870169230),(731,118761685508210),(733,3383607),(734,463901001343385614),(735,136123914096138964260731154650329780404230),(736,1040449725315334286),(737,3547447),(738,8634112177563386011744),(739,1121496924475826326),(740,32989308665882),(741,11437499272096421175334),(742,69823399137573463825432678),(743,120960977199218),(744,8892339564757392293904),(745,1288077325875011610),(748,409871001766641678),(750,3547457),(751,30790016974870),(752,91812912316438),(753,3318099),(754,1058473471284658290),(755,396364600662482975),(756,15052993570294320398402),(757,8486322025807343861928),(760,986399382491603098),(763,3383631),(764,101167351980146),(765,3514703),(767,8486344547104082747565),(768,1414180314733232157),(769,846820805547273054910897446937),(770,544759813907237043329574289551),(771,3449175),(772,3514711),(774,52174511276858908223245567086349860904),(775,8670992143371883397274),(776,72544220164525770350887084),(777,534855082268526168386226962446),(778,3514715),(780,175925820325917),(782,15975668589030484992022),(783,3514721),(784,481935743771099215),(789,463901001410535438),(790,3449191),(791,3481959),(792,123155772080189),(795,1932087675817869326),(796,1040455773166624934),(797,3416427),(798,3481963),(799,1085494518957662409),(800,53332421484570),(801,124259109585010),(802,69823546729544850863652978),(803,1589833896957722674),(804,3416435),(805,3449203),(808,35365286459720864111280180),(809,986406526565662834),(810,1035930730914758806),(811,128657021952174),(812,136354072371293),(814,8043465012764586795031),(819,6510313560),(820,103366643867802),(821,118761685704818),(822,420),(823,424),(824,19949416053143706691256326),(825,175925820252177),(826,8264825971336050040848),(827,927827294809759832),(828,1080966175754780699),(831,981863890114289680),(836,963856092365594704),(841,1121520563573293170),(842,1008885487811043375),(843,8264961083726608728111),(846,1117012564824776731),(851,12483526717),(853,12550840477),(854,8523382168583801094294),(856,126454307012669),(862,483376),(867,7018293144695921463842028973703194),(869,7248511035),(877,1013431426891784399),(878,1085496717980688557),(879,1425454),(880,100954161428869262558674958),(883,69519064483545852848431127),(890,120410080764018),(891,1035915336006549520),(892,8523413693780991590574),(893,100954161410918086504693774),(896,65889777844154731103076358),(897,67),(898,71032915266509249380204658),(899,15975704552955713871886),(903,8855495625550381531290),(907,8043744286519219970071),(908,67707889642668919230169110),(909,1080950781651574799),(910,481918149437308975),(912,1044962121573064870),(916,3959832618),(918,134153036587122),(920,1445686270402904102),(923,409870999954382877),(927,13355924648408021327914),(930,15100788766),(933,132505379938511),(934,131953073455160),(936,972895730905194610),(941,3154452505),(943,2028404385679575018158957764100102),(944,6510313552),(945,1117016964818419826),(946,4026982425),(947,120960977182834),(948,3383583),(949,409860005442084886),(950,413),(951,118761685926041),(952,1058466873409683663),(953,1040455770481967273),(954,1288079525166702614),(955,1085463728604979342),(956,2941215),(958,102816283074587),(959,8264979067335235330075),(961,3383599),(962,157786428899408),(963,428),(964,2080587798),(965,2080555022),(966,131956428472408),(967,6510280784),(968,13283268078368901627942),(969,103366643802285),(970,72538648572195291275821096),(971,517972787932479526),(972,6899906535768945041562),(973,100615380738099),(974,491568),(975,990912328974811250),(976,995413729243398294),(977,1058448728514674830),(978,11142297321521979711530),(979,846779546565165170),(980,1080983767806124125),(981,1734183115005848895502),(982,131951864815675),(983,1121520564580032626),(984,932341891634348191),(985,120960977617055),(986,50031738740750),(987,491576),(988,11142315338119512449038),(989,136355885252793),(990,767611684168065468537604784168),(991,517946396499173398),(992,1771099121151404851214),(993,1044962122311065775),(994,270242368001851406),(995,72544035498893655778123818),(996,2892097),(997,3481935),(998,86748065148960638346387478),(999,2842939),(1000,3416379),(1001,265739867886166030),(1002,986406526230118514),(1003,1040449725382910154),(1004,10588822941716789379103),(1005,23878351220449002249248790),(1006,1292580927314640918),(1007,247725469376651278),(1008,8043708259925788049435),(1009,846779546229489707),(1010,8892389116448727556303),(1011,1040432131183337622),(1012,104576031436796394391986205),(1013,3416445),(1014,932341891634380959),(1015,14315123807345938333762),(1016,124259243876466),(1017,1121523314097250473),(1018,436899747295887408),(1019,986391133402873998),(1020,1121516718168154262),(1021,1062978718233223343),(1022,932341340804694166),(1023,103366643630131),(1024,134704403030131),(1025,270242369075724302),(1026,66196436950019579625201678),(1027,3416411),(1028,71032915230462858631528562),(1029,1085494517078286505),(1030,123155906789393),(1031,1040432130981970062),(1032,393245),(1033,252227969492369422),(1034,1277980),(1035,14430150809),(1036,102816686727318),(1037,102816686727321),(1038,123159933321309),(1039,129206173802669),(1040,103366643654770),(1041,121508719919276),(1043,102815008759950),(1044,2170465435547891211119847178305575),(1045,102816753819802),(1046,968389381022015641),(1047,1053945129088696474),(1048,120410080772283),(1049,134705007009907),(1050,2250768520160596975641),(1051,264949393987766175309473579014),(1052,123709890977992),(1053,11142315338119445266446),(1054,1040455773099507878),(1055,1053944579131490446),(1056,136349642858551),(1057,1117021362932006955),(1059,990912328639144095),(1060,8892389088408227872910),(1061,13208332681418425950255),(1062,1058448728581857422),(1063,120410953302203),(1064,8375664084311025746090),(1065,120960977617083),(1066,103915594293390),(1067,96218677321870),(1068,11585073225236054728730),(1069,788222854663643278),(1070,927841588997636144),(1071,986391134678106271),(1072,9150620991290315456666),(1073,8080516178031825715357),(1074,136350113423450),(1075,1058466323049865370),(1076,7416487435123968778406),(1077,131951059410991),(1078,131953073455153),(1079,1040432681274695731),(1080,103366643630194),(1081,103916399558813),(1082,837765749569536142),(1083,120410617782426),(1084,842269349196808334),(1085,1080977166776803345),(1086,136351858401432),(1087,72844680538322124993282214),(1089,1080990366620311591),(1090,1035928531555958934),(1091,120406858768467),(1092,9150602976892477169778),(1093,842273747041992818),(1094,842274846687944858),(1095,986407080079573106),(1096,1058466322915647686),(1097,1288077324264357913),(1098,124257364795506),(1099,69823841746828046554751146),(1100,134702725243050),(1101,50583642456090),(1102,1842027227269890082),(1103,53332421525578),(1104,1099007517198532722),(1105,21475295261),(1106,986391685037965471),(1107,132503232192687),(1108,1040449725517127830),(1109,1558298803491651610),(1110,1017916332539568242),(1111,71032952232058840738758770),(1112,1085494518957400233),(1113,6510305368),(1114,16644964576),(1115,50031738740758),(1116,3691380761),(1117,416),(1118,6510280733),(1119,124259244089458),(1120,11437373169657520209951),(1121,53332219985949),(1122,30239791308823),(1123,1080977170870165519),(1124,7933045805483725889684),(1125,126037084249176273226006554),(1126,14161477815),(1127,8523382166934332252302),(1128,32989308600346),(1129,118209782366374),(1130,1058466873409683661),(1131,72846451511323793389117610),(1133,9150666051479267893455),(1134,1288072926217846801),(1135,827009236169709322316370542671),(1136,114860719424482289627127837),(1137,842274297670320242),(1138,12987624840459705253985),(1139,1504253408134668358),(1140,7600842272125008134288),(1141,6937391256114866212516770131591240),(1142,1098993770350174322),(1143,1080993118353596618),(1144,1121511768487010418),(1145,827030392408698227366784393233),(1146,7969961796231957798938),(1147,534850550051423518200377278608),(1148,1666430276203339874),(1149,252563344724350999822212349958),(1150,124259512541298),(1151,63779392733266),(1152,1558295504352436253),(1153,6567554351181762887706),(1154,8892389116448593272946),(1155,1058466321506164850),(1156,14905419605058649391138),(1157,124259512311922),(1158,1058472919582457970),(1159,1288059732078313497),(1160,1378133375638200343),(1161,1085496717980950733),(1162,8523364149783822516369),(1163,127008761258150),(1164,136355885252797),(1165,458800),(1166,129207382008015),(1167,932346290217803935),(1168,120960977428594),(1169,53332421509149),(1170,981897974974750798),(1171,118761684885527),(1172,9187537021625127215218),(1173,1121523315238363340),(1174,1085496717980852429),(1176,14765744330),(1177,21475319864),(1178,75264229494199290384801945),(1179,21475319856),(1180,9150580471538589622386),(1181,517972787932512298),(1182,102816619479190),(1183,8486344547653704138866),(1184,436899197472956447),(1185,124259512279154),(1186,69518990660566599514447894),(1187,252227419736555537),(1188,846779546565034098),(1189,15167873138),(1190,986391685037899935),(1191,13097638680886774136866),(1192,1666395090622799925),(1193,1044962122311327951),(1194,1117012017016111272),(1195,3959816221),(1196,127008090284239),(1197,1288077325875011598),(1198,34458075464566542386429992),(1199,1121511768352768114),(1200,7707597932361278720592461202784322),(1201,71032435525044950306791539),(1202,1058460275534569670),(1203,50031738871839),(1204,70730683825120790760251596),(1205,10551947485560669921311),(1206,1085496717980590253),(1207,129208119681138),(1208,13355924648406880313355),(1209,10552596076484711604255),(1210,127008023109787),(1211,8356639990833826428392205388890137),(1212,13208386729564038815782),(1213,1040449725315407986),(1214,1950089428668301334),(1215,3758481425),(1217,1288072927291629590),(1218,16174727222),(1219,1490998),(1220,8670987648019868377263),(1221,8375664083211111284851),(1222,1058448728716075162),(1223,1058448728514576498),(1224,819742553087066140),(1225,123615100291544634567647238),(1226,208928684867637),(1227,14315123789751940145186),(1228,122407096840658888262115334),(1229,175925820301337),(1230,14905419600110645796898),(1231,102816485294234),(1232,16175071328),(1233,1058449279075868826),(1234,1040432130981847154),(1235,1085463729074946190),(1236,1035927981598785678),(1237,124807925784691),(1239,1058466321506164911),(1240,1053962173465280654),(1241,8670987648019868508330),(1242,1053944579802652841),(1243,8597218666330316988586),(1244,136903627563122),(1245,1040428282691272873),(1246,9187537021627946123378),(1248,96768432914478),(1249,16174530590),(1250,1294366),(1251,1085494517682487497),(1252,1950091627960090650),(1253,1612413468081176614),(1254,100616455315570),(1255,8670811983992618975386),(1256,103915862761628),(1257,103366643630231),(1258,846779544954421390),(1259,13355929156955920621615),(1260,1835104),(1261,70427603770432002836521102),(1263,48384350666774),(1264,1117005966949474319),(1265,1040432681274695830),(1266,100615985512590),(1267,12618036865563303231567),(1268,53332220174353),(1269,1121523315976298665),(1271,2957639),(1272,119861063303371),(1273,1080990368231252039),(1274,1058466322915647630),(1276,1117015867252736089),(1277,3394610782210705539094),(1278,16442425404),(1279,481918149437284378),(1280,1080965627676819609),(1281,13283268113553609736232),(1282,8634062633025789968498),(1283,70730646931632093518160014),(1285,1080993118353318063),(1286,136351522848936),(1287,21476352059),(1288,8855446081557708898448),(1290,1414162721943052317),(1291,124806650757288),(1292,3689646078158121984017),(1295,136354476015709),(1299,1121514518809354390),(1301,1080993118353236138),(1302,118209849516210),(1303,1040432681274720431),(1304,1288072926217814033),(1305,111833718681875605451677746),(1306,8523364137141049614495),(1307,11437499272096421175318),(1308,1414224295265525810),(1309,828762948495548566),(1310,8265123242997524987979),(1311,1117019163639275559),(1312,2914801762269296582678),(1316,136355885293753),(1317,8523382168583667310797),(1318,123314123386405014953541657),(1319,123323420558933362301591618),(1320,118210050850999),(1321,118209849516213),(1322,1585320401255915597),(1324,14942313113000029519938),(1326,117279825469321911720181794),(1327,747805852612901954708832616486),(1328,1085494518957334697),(1333,1753174),(1335,120409074098346),(1336,117570471193471488694116358),(1338,136350112382992),(1339,2028481148842970340620963707944994),(1340,117570471175457090184601610),(1341,247611886577249404253492232223),(1342,1711431636585504828),(1343,14942159963120948469775),(1345,1288112512663248927),(1346,111829881547431942942285874),(1347,1022662088029662530512739385375),(1348,2028404384168011874736454016098319),(1349,15054155509445018583078),(1350,7261357683982152086525294183497762),(1351,247607957051781782249547227151),(1352,101167352111273),(1354,8043618185727237677083),(1355,842272098311438490),(1356,15975961310911032188942),(1357,15975704609030874193934),(1358,136129065463174158265326177157794008154129),(1359,175925551767569),(1360,170976138706966),(1362,113260167282749),(1363,1053962723153895598),(1364,1288108114348269599),(1365,136349911621725),(1367,1080987069696835665),(1368,483384),(1369,1450044),(1370,1002758937318736161087940681743),(1372,136351656902713),(1373,120411020517559),(1374,10551974491763392094230),(1376,824254950418817166),(1377,10552618574133829296142),(1378,136129065544308750253478729796626371854365),(1379,355817359065563153),(1380,136349105922095),(1381,1441288229864570927),(1382,16107405373),(1383,1080983759416959003),(1384,1080983767805583387),(1385,10588822942266880737311),(1387,127005942538409),(1388,1121496924475957398),(1389,175937967849528),(1390,11806979151805337927736),(1391,8782991532627495134653923331399694),(1392,1040455772025577647),(1394,1117021362930966571),(1395,1080992565912002603),(1396,131953476337832),(1397,1441288230401441847),(1398,131951865110621),(1399,8670987648569691291822),(1401,94909827478753528142594095),(1402,8486434619096563007647),(1403,1040450275608486038),(1404,1080987070233772121),(1405,517964540790104090),(1406,1035946124346056878),(1407,116010759012502),(1408,8855364984325265956945),(1409,16644964449),(1410,131952066830360),(1411,118210050842790),(1413,131951932678160),(1414,12765664862997775466522),(1415,91277847448039477437923375),(1416,203417369329699),(1417,1085468127255675049),(1418,136354541535248),(1421,856725236946700783730016108570),(1422,109412029908202684592807978),(1423,1085481322938507406),(1424,1117021358166696035),(1425,3357676757270472679438),(1426,8523229028602338467990),(1428,1116992773347270679),(1429,123616354638624696366809105),(1430,1288055334031802385),(1431,12765664863547799822362),(1432,47832447049742),(1433,96218677100604),(1434,63228495937586),(1435,2028481147634192094949027329687558),(1436,11843201539279130247199),(1438,14905446625006609326090),(1439,47834259308566),(1440,47832447049754),(1442,43433863667738),(1444,282280554353321082217820389410),(1445,14026547288),(1446,1548344),(1447,1292565532004048925),(1448,6510305360),(1450,123314123386405015691821122),(1451,7018293144695921571928420030791706),(1452,6510215197),(1453,463919145969901590),(1454,117269494288329120636485649),(1455,1080990362124509283),(1457,1085494515534741673),(1458,1058448728514699406),(1460,12322780866295170981919),(1461,842273747780182166),(1462,7342448203917374709791),(1463,16174923854),(1466,8080367511959618904086),(1467,594277415441506534358591922198),(1468,131953073455164),(1469,175937967849520),(1470,1080977171944816662),(1471,10133692442),(1475,8523413693231168676015),(1477,806229552631603247),(1478,118211594469559),(1479,86447051521488350528864343),(1480,129207314800791),(1481,391858252256043039),(1483,12483526712),(1484,1085496716369961130),(1485,1085494518957351078),(1487,1040434330542137494),(1489,70730425516595134570651674),(1490,74962034730104752700743831),(1491,127005875363897),(1492,64473846090296095888964230058988584994),(1493,1080963976328306711),(1495,1013393482733314071),(1496,136354476015704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564744,get4 s2564744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6c17b85e714d5 0x256418b895288b3 0x127604d8218862f 0x25c05e80f511d1) (w 0x74410a8566897b 0xd742ef87b70eb6 0x856381825b1172 0x1cba266c3b707e9)) (q (w 0x140226fc667087a 0x140624483b7117e 0x140426683b71379 0x2314376818a8a03) (w 0x11bc02481bb0216 0x1c0c337856b0a9a 0x11c02085568a67 0x7453c40418e06))) (q (q (w 0x1702023c703168a 0x179e535857380f2 0x246c02181b30795 0x17d6043878b0a9a) (w 0x1c0c0748ab501c9 0x197e08186848c4b 0xffc00b800911f5 0x12e43c58789167e)) (q (w 0x19d23bdc703073e 0x19d6344867706f6 0x11da16ac2d50f6d 0x13ec28344018802) (w 0x119a27dc11503c6 0x119e43885990902 0x4be2ab812f0f21 0x18d42a3801d09a2)))) (q (q (q (w 0x157c29185c90502 0x95c28d81ed0b1e 0x250c1dc86f10a42 0x15342b7876d0cb6) (w 0x1d2436b866d0c5a 0x18d409744d18e06 0x1bc412b858f0abe 0x4be38187490dae)) (q (w 0xb6c1748b8d14d5 0x156c31a879085d3 0x57c09184a905d2 0x5c40978703119a) (w 0x1bf426884810496 0x7640eb866d0c5a 0x1e7436b87b704aa 0xac055834c825f))) (q (q (w 0x2aba0b8c95b0ba6 0x1c4c2d58bab01f6 0x8fe550823e85d3 0x233414d817d1401) (w 0x11ca268c207019e 0x105c46d451b8f52 0x5f42cc468992b2 0x258c02b47818572)) (q (w 0x21b40dc482596ca 0x152a422c6df0946 0x1b2456680e70b06 0x26541a184f28b07) (w 0x2b3436b858301aa 0x5342c287eb0afe 0x17545bd86b31146 0x64c36480e70ed2))))) (q (q (q (q (w 0x1da42ea8b7b0b06 0x1eda06ac6c901ce 0x6c41e6434387a2 0x1e1c16e88d10ada) (w 0xf4435986fd0d92 0x31406580cf0156 0x237438944f38dbe 0x7740d28685065e)) (q (w 0x1da41e6802b0392 0x48430c817b0baa 0x94c12a822d02aa 0x122c28e84f3049a) (w 0x1ac03280ab1286 0x33c37e86c900da 0x69606280cb0d66 0x6240a68a890799))) (q (q (w 0xd0c16e856d03e6 0x1e1c3c485c911a2 0x1bf436487490dae 0x72638183d10d66) (w 0x33c06580ab034a 0x289c3ae41a5818a 0x243c34f85d30e3e 0x19405587870ada)) (q (w 0x1bc406586c900da 0x2d0438f41a5834a 0xd0c11b85c885bb 0x1bc41e886fd0f12) (w 0x19405584f30fce 0x69436480cf00d6 0x1832062c0cb018a 0x15bc16082bf029a)))) (q (q (q (w 0x91441741a58bba 0x104e209875c89e7 0x19e44bb84530e79 0xccc26787890eda) (w 0xb6417f84130ea2 0x1a7c28e852307aa 0x26404780670d92 0x21dc3a487d500f2)) (q (w 0xee4062842f086a 0x2eac5bb42ff8e06 0x104e17f871f018a 0x11fc29081ed0e51) (w 0x1d5c36f8ae70496 0x2c0437e88670ffa 0x10cc18c808b0ec2 0x1cf4209842f086a))) (q (q (w 0x2d722bfc3b9018a 0x19e45858703034e 0x199c3c4856d07fa 0x1d2436b87870ec2) (w 0x21c36486fd086a 0x1cf4209857f0d92 0x1c7c1dc80c5085e 0xbfe2a886f105fe)) (q (w 0x82c28e82a513f9 0xbfc3ae44138772 0x10d420986fc85ff 0xee417f80c5085e) (w 0x834307852085ff 0x3141dc843305fe 0x1fcc0bc83348827 0xbcc478882f05de)))))) (q (q (q (q (q (w 0x10bc28e83d505b2 0x104c245833310ee 0xbfc10683b90a42 0x127c4104335818a) (w 0x31428e842f066a 0x116c1dc82ff041a 0x83428e83d510ee 0xee4062842f05fe)) (q (w 0xcd62a8875c85ff 0x3fc35942ff85fe 0x277c1aa878e8827 0x1fc3c58af9093f) (w 0x15fe39e871f0d3e 0x160e35980ff155d 0x1bf41e886790b91 0x16ac0808aae8c1b))) (q (q (w 0x1c4c3a987870bf6 0x183c09d88748c1f 0x2ba45008a3a8c1f 0x1a1402b80390c1e) (w 0x19c0f6860d01fe 0x1b240ff871f0e26 0x2a6450a841283ff 0x231c45d854d0fa2)) (q (w 0x7b436481ff0dbe 0x2abc40241ff8dfa 0x3ec07c802b0e7a 0x19c06281ff01e2) (w 0x1c4a0ffc71300de 0x1cf4557802b100a 0x1f4a209c0fb01e2 0x1acc20986c90072)))) (q (q (q (w 0x104e34287130dfa 0x11ec0eb81d914ed 0xe415287c50622 0x404364873d010e) (w 0x1b5c342841301e6 0x1c4c37e80c50e92 0x1aca01cc7030de2 0x7b407f81d986de)) (q (w 0x3e436480870d92 0x1bc03381ed0072 0x83c10886f10dfa 0xe638f81ff05fe) (w 0x1cf457c89e90d09 0x1cf457c847283ff 0x10bc21a8335041f 0x1bc062876d0c36))) (q (q (w 0x1ab418d43118072 0xdbe062806f00ce 0x31418886ad05f5 0x10ba188c06f00ce) (w 0x31403388770f42 0x5440ed441380de 0x150c4998937025e 0x17543a486d70a4e)) (q (w 0x135431786fd0eda 0xbfc240866f0c7a 0x5ac3248513025f 0x24ec24088bb15ce) (w 0x1d5c37e81ed0ea6 0xc6417f8867091e 0x11ee062806f0866 0x1f0c09d853b02c1))))) (q (q (q (q (w 0x2b9c394416193c6 0x219c37e81610dbe 0x183e152871c8c1b 0x1d723a8c7570dfa) (w 0x1f4e29887c5898a 0x1bf43e981d90d91 0x1bc43648087085e 0x1b7c3fe871f0c1a)) (q (w 0x19c0f6847b0ea2 0x3141888867091e 0x76620982ff00de 0x1662188c4670ea5) (w 0x27ac18844679046 0x2ba423382890eba 0x804219831910a6 0xbfc433848f0eae))) (q (q (w 0xc4603781d9018a 0xd1c008853b0151 0x1f7c262869f0966 0x1441b385eb0eba) (w 0x5e443c81a30056 0x1b2418881150f26 0x19c03081ed0ffa 0x81c378843310a6)) (q (w 0x314433848f03b2 0x1aca008c2ff00de 0x36c073878b015a 0x1e7452e899d14fe) (w 0x26543a486d7053a 0x10d43b685d50cb6 0x6543ce40618e06 0x6cc26c82570ebe)))) (q (q (q (w 0x90c021803d036a 0x18f404388c112b6 0x1c0c33685690cde 0x6ec12b88288153) (w 0x21ac4bf8a9f0372 0x1fdc015804f0d0a 0x1d2436b80a90d92 0x1db42ea87870ada)) (q (w 0x2a6381866f0ad6 0x1b7c05487a10e3d 0x7b443387570022 0x1bc443b885300ce) (w 0x7642198319040e 0x2cc2008c0c500de 0xafa054c6c9118e 0xf3c2a082550e62))) (q (q (w 0x48c256855108b6 0x7b44e881c70eba 0x36c246829d0de2 0x2b643b89a31416) (w 0x1edc364825b1609 0x166414e8061023e 0x1db42ea86df0de2 0xbfc05687870ada)) (q (w 0x44199820710a6 0x186062806f03b2 0x2a407c80fd041d 0x19bc30f856b108a) (w 0x5940bf86df0f0e 0x1bc4429843500c2 0x1bc0088333040e 0x104c38f81d9018a))))))) (q (q (q (q (q (q (w 0x1e5c11d83e880c3 0x1b24554830a815b 0x14c4ad86c8832b 0x15b418c830b0056) (w 0x20bc3c3893b0de2 0x12342d9875709e6 0xa6c0b282ff0ea6 0x6520d1c71f018a)) (q (w 0xb620cac56d018a 0xca40dac3af0f8a 0x1b6c554836c8623 0xf4c4ad44138d92) (w 0x15b4209873d08ea 0x104e21a86c90c3e 0x1c2a4850f0485 0x175c02585bb0fd6))) (q (q (w 0x7ac160805b0baa 0x150400b89db039e 0x27ac13685d312b6 0x20e41a3875d15f2) (w 0xd9c1b083e907ce 0x10d420982db05e6 0x21c0ca831110a6 0x5e414e80eb0d92)) (q (w 0x263414d8295091e 0xbfc06286d7035a 0x15b437883510e3e 0x7ae38180610c12) (w 0xb641ea8061105e 0x214c1978329018a 0xbfc197848f0f8a 0xca4197848f036a)))) (q (q (q (w 0x1bc438f819505fe 0xe0423a873c832b 0x9b42a041b586e2 0x2eac1fd875d0956) (w 0xb6c1f483e311de 0x20bc0ce81b506d2 0x10d4419805310be 0xc2c1cb83af00de)) (q (w 0x31421984311062 0x187c304871f05fe 0x1ff432b426d832a 0x20cc4e9436180d2) (w 0x214c17f81eb0ffa 0x654136832f06c2 0x444174195818a 0x314136832f032a))) (q (q (w 0xbcc0da8890832b 0xaac2b78a3883d7 0x1acc0f4864d09d2 0x11fc2f882d90a2e) (w 0xbfc37e8aef03d6 0x10a41d78397086a 0x150c26c41e9818a 0x4a4165801f03d7)) (q (w 0x20ec28b818f024a 0x15ac31e86490f72 0x19bc45d8221043e 0x1d5c57382870e3a) (w 0x10a4185802b03d2 0x1bf40fa80c5072e 0xe1a0c7c6df05fe 0xd9c17f8867091e))))) (q (q (q (q (w 0x13ca136c0c50866 0x20ec37e8287840e 0xd9c13684bb0246 0x1d5c21986df0056) (w 0x219c337856b091e 0x1522136c2ff018a 0x1154353822b0a1a 0x1182115c6fd086a)) (q (w 0xb64467891710da 0x196c2b587d10456 0x1db433788bb0496 0x21dc36f826d15ce) (w 0x1d5c2198319085e 0x219c14382ff091e 0x19e40e4422b818a 0xa9409785488393))) (q (q (w 0x196c1258ae702d6 0x10d43a9876d0902 0x314433848f0eae 0x20fa097c6fd05fe) (w 0x8ac570813b06ce 0xc642178287025e 0x314433848f0866 0x14c43d6412f85fe)) (q (w 0x1bf4062842f0f8a 0x10c418c81ea8457 0x8ac1cb818f0442 0x1db4337861b0c7a) (w 0x1d5c2478ae70e3a 0xbfc37e81f5018a 0x11fc323418f8dbe 0x219c577839703d2)))) (q (q (q (w 0x7d4062818f123a 0x1d4a0c7c2ff0dfa 0x10a418541e9896e 0x48c18a81e883d7) (w 0x145c121836d0902 0x2cfc324856905b6 0xe5c04388bb0cda 0x1ff436483b50e3e)) (q (w 0x6ac247875700d2 0x2cd20f4c2ff018a 0x1bc40b087530902 0x1d5c034839703d2) (w 0xbfc06281ab091e 0x7a61d7832905b2 0x24ec0b282791665 0x1a40b0832b0ea6))) (q (q (w 0x3140d5848f0eae 0xac0f4831905fe 0x24ec188875282c3 0x7d437e829b02ca) (w 0xc640f481610de2 0x6ac247875700de 0x10c417f80c50056 0x586062802b03d6)) (q (w 0x1fc34f85c70eb9 0x1c7c03786c90f16 0x1a406287fd076a 0x5843c541e982c2) (w 0x1b240f486f1010e 0x1c7c03480c50ffa 0x6ac32b4161876a 0x7a60b080c500aa)))))) (q (q (q (q (q (w 0x229414e816116f1 0x22420f4c06f03d2 0x195c0f5c1ab16da 0x13c3fb422b872e) (w 0x2ba44c588ee84db 0xcbc537891d033a 0x314279866903ce 0x9e6037806905fe)) (q (w 0xe14136822b0d91 0x1c7c1d78069018a 0x9e43788161076a 0x18ac3a941e983d2) (w 0x7a40b086df031e 0xac076871a8457 0x1ee2136c1610dbe 0x9e636f87570b5a))) (q (q (w 0x224413987c90369 0x94c12684b104aa 0x8ac24684350de2 0x21ac13c8aef123a) (w 0x1b7c03783af00d2 0xbfc0f486fd02c2 0x29c20dac26d0d0a 0x1b2407480e7010a)) (q (w 0x1e1c2b686fd0dae 0x13c076422b8e06 0x20ec547830884db 0x9e6381866f0ad6) (w 0x246c0d9822b132d 0x9e4091824f04aa 0x1d2436b826d0d92 0xed438f806f00d2)))) (q (q (q (w 0x1d5c10f8ae7036a 0x58437e86df072e 0x145a10fc2ff03d2 0x1bc40fa818f16be) (w 0x1d5c45d8649043e 0x7a437e8161072e 0x19e406a418f85fe 0x123421a82f30be2)) (q (w 0x2474448802b009e 0x133c19781ab15de 0x7a40da8385031e 0xbfc06283af02c2) (w 0x1ca2097c12f01ab 0x2b9c09786f103ea 0x35443382ff0dbe 0x20fa0b0c6fd018a))) (q (q (w 0x1ff402980790bc2 0x58406280d510ce 0x58617f86fd03ea 0x1e2a0c7c7d11175) (w 0x19b42b48243000e 0x96412b855f14e2 0x1bf436487490dae 0x5ac0fa87bf0e06)) (q (w 0xa0437e88670eae 0x7d403c818f0506 0x354152816105fe 0x1efa0c7c6fd018a) (w 0x1cc34f825b00fa 0x1bf417f818f00e2 0x3540ec81610d92 0xbfc0b081c9018a))))) (q (q (q (q (w 0x58409786f082c3 0x58604787a0825f 0x152c0c9880d03b5 0x14c42ed866316f6) (w 0x68c2628345032a 0x96c34f855102c2 0x1edc3ae825904ae 0xa5414d829d033a)) (q (w 0xbfc24787490dae 0x1bc4429843510ee 0x31406a8867050e 0x46008812f035a) (w 0x1b240f680870485 0x20ba0b0c94d0532 0x5840c7c83300c2 0x1d4c441893b02ca))) (q (q (w 0x214c3ab871f032a 0x10cc18c82870de2 0x15a43c386df025e 0x35443380110cda) (w 0x214a0b0c2ff018a 0x219c17f8011031e 0xa5c06a80c5025e 0x1d4c240824b02ca)) (q (w 0xc6400881610df2 0x123c09782870866 0x31406a88670eae 0xf5428f401185fe) (w 0x18403782ff10a6 0x35606282950402 0xcc414d81650f8d 0x4438980c50d5a)))) (q (q (q (w 0x1cc54b412f835a 0x4bc38f846b0d3e 0x11bc03c8071045e 0x1e1c2b680d50d92) (w 0x4be06280110e26 0x37402c80f900ed 0x1c43fb822f07ae 0x1d9434f4071908e)) (q (w 0x1c404b808b0de2 0x4406a829d025e 0xcca038c1ad018a 0x4403886df131a) (w 0x134434f4071818a 0x1c7c054846b0de2 0x1b2438987870ada 0x1c41da898d0dbe))) (q (q (w 0x2b0a03bc0c50022 0x1c7c03480d503ce 0x1e1c2b68071076a 0x4436f88c70d92) (w 0x46c15c8a9681bb 0x13c40c484d88237 0x28c40a681db06ae 0x2dec0d688a30f16)) (q (w 0x84415b80dd0d66 0x1d2436b811b15d2 0x15b43b685d501aa 0xfa43ab866f0c7a) (w 0x1dc14386f1010e 0xed438f83970d92 0x1c4c3c3860900e2 0x216a06ec0c50022)))))))) (q (q (q (q (q (q (q (w 0x1b7c0158685026e 0x1c4c054878b1462 0x1b2404387870ada 0x21c1f489f301ba) (w 0x1b2403b82870de2 0x1c41da871f072e 0x31400887870c12 0x3cc07b81fe80ef)) (q (w 0xba459f40a981ea 0x9140a9875313e6 0x1c7c1cb82ff00b2 0x443c385fb076a) (w 0x67403880ed0056 0x37606a807710be 0x974180875b0f29 0xdcc1f1844703a2))) (q (q (w 0x83c0dc82bf0802 0x1b7c34f873d15f2 0x3740d480f901fa 0xac0b280a90d66) (w 0x15ac03b80ed10be 0x19bc2ea861b0c12 0xed438f876d0f0e 0x314038839700d2)) (q (w 0x35414e80110e26 0x184419842e80e3 0x31406a807100de 0x1c60ec806185fe) (w 0x1c4a03bc4810ead 0x1d8206ac6c90afe 0x4c41b982e311ce 0x158c2b2859f16aa)))) (q (q (q (w 0x1e2c05a8045093e 0x1e1c2fd846f0f12 0x15a412181490e06 0x1d2436b866d0bbe) (w 0x4419a873d0e26 0xbfc03086fd03ea 0x376364871f010e 0x2c0a08dcb4f1579)) (q (w 0x1bc4046812f8b8e 0xcd439e80d501ba 0x28b206ac0710022 0x175406a8071141e) (w 0x37603086fd0eda 0x1b2434f807d080d 0x1cc0e441538de2 0x31406e81531192))) (q (q (w 0x1c417f80610dfa 0xd0a038c0d5076a 0x1ce038806101e6 0x75c3c78ac508e9) (w 0x1b5c39e8aaf12ae 0x3ec38186850e92 0x96407980f90d66 0x1fe438f40d584ae)) (q (w 0x44039875d01aa 0x18437e876d0c36 0xe2039c0710116 0x3ec39e812f06de) (w 0x4404580730de2 0xd0a01cc07100c2 0x28b43f38255097a 0x184008836f0636))))) (q (q (q (q (w 0x1e52039c071012e 0x111c22581d106ee 0x1cf410789570802 0x12f43ad80fd0d66) (w 0x4438986df00b2 0x25c06280f10c36 0x1db42ea80711336 0xe434f80610dfa)) (q (w 0x10ca06ac0730e3e 0x50c37d8319119a 0x17ec008834304aa 0x3c401580610f0e) (w 0x31406a80730e3e 0x100206ec071012e 0x37407b873d155e 0x1cc38f80d50352))) (q (q (w 0x1c400880c5012e 0xe434f876d0c36 0x3561fd88de80e7 0x1e45d589e90e3e) (w 0x101c342873d155e 0x17ec38980f501ee 0x21ac45c40dd8f0e 0x186406e86b282a7)) (q (w 0x1a7c03986f104b6 0x3143b685d50072 0xbfc03086fd0022 0x15f40c8403980e2) (w 0x1ce07d873c80c3 0x11d412b82b11539 0x9cc08f8a9f08e6 0x1d2436b85d50c36)))) (q (q (q (w 0x1db438186850dbe 0x3ec359873d0f52 0x1bc401c80f901e6 0x209c1e840c58e3e) (w 0x3e4079811f00b2 0x284206ec76d0baa 0x1ff407c80f301f6 0x22c01c80c502c3)) (q (w 0x22c01c8160818b 0x1bf206ec0dd02c3 0xcc41385571752 0x15ac2b4802b005e) (w 0x220c337866d0c56 0x1b5c2db8af70ea6 0x1bc436f808b0e92 0x105c3ae402f8e06))) (q (q (w 0x3e4342886d005e 0xbe062816101ba 0x29c3fa8a5107a1 0xce01c87a907f6) (w 0x19ac57b830f1605 0x1bf2019c73d0066 0x82c103839f030e 0xe439785c703da)) (q (w 0x21b4019871f0eba 0x1acc07c808b0ffa 0x3ec39e80f30f52 0x2722019c039005e) (w 0x188c1e880b303da 0x11d4122832b025e 0x1ea40198aaf00b2 0x3e4078873d0d66)))))) (q (q (q (q (q (w 0x1cbc01780fb01e6 0x1ca017c08b0072 0xbc05e80390f52 0x255c03089228067) (w 0xf44333876d0686 0x1acc01980fb0e7a 0x2ac06480bd0dfa 0x1cbc3a486d7005e)) (q (w 0x2732017c7030072 0x26428040338276 0x1ce12d827280c3 0x82c28e89b91491) (w 0x3161db85b70bf2 0x2cc30c879b0b91 0x175413b86b307a2 0xac54d40dd8eda))) (q (q (w 0x1ff4078886d0dbe 0x153406e80bd01ea 0x18620b0c0390e5e 0x1754359818784b6) (w 0x1a7c0b086f10eda 0x3d40a9418f805e 0x63c05e87fd0dbe 0xbc34f81610de2)) (q (w 0x1b7c0e787b082c3 0x3d434280730586 0x61c12086b30246 0x146a039c69f04b6) (w 0x1ca0c7c73d15f2 0x1db42ea8079005e 0x25c378854d0b86 0x2cac1ae407382c2)))) (q (q (q (w 0x1cf445c8a9f1336 0x175407a80f70d0a 0x1a7c3a486d70eda 0x1c4c01c872f005e) (w 0x1c4a0b0c70300e6 0x1e3a054c0730152 0x3dc557873d01aa 0x1e1c2fd80a901ea)) (q (w 0x2f40b086f1012e 0x372039c0730e26 0xe43978073012e 0x1db42ea81868153) (w 0x1cc359802f0d3e 0x1e52039c0a90de2 0x10141b982ad0562 0x1d843ad87650806))) (q (q (w 0x3d435987a90cce 0xbc34f871300b2 0x26406480f10072 0x1cc37e80190dbe) (w 0x2a402781528153 0x3c439e802f0d3e 0x6436f80990192 0x6f2054c0730dfa)) (q (w 0x1edc2d8829d0fc6 0x2c1c12a81230a9a 0x2a4378820714a2 0x6407886df0056) (w 0x1cc37e80c90132 0x356459872e8153 0x2a457c873d0072 0x3f408f40a9805e))))) (q (q (q (q (w 0x1d942ea86f10656 0xbc34f8acd0eda 0x2a407b80a900e6 0x1ce14e8764805f) (w 0xedc574822d0a39 0x94c38f815510fa 0x1b2403c807f049a 0x2a634f820b005e)) (q (w 0x376061807310e1 0x91405489470dbd 0x1e2208fc02f0d92 0x136c01786c90152) (w 0x9542a88271023e 0x40401786c90072 0x932054c1030d0a 0x1b2401c84db16fe))) (q (q (w 0x2a610580a9005e 0xa740b28ac70dbd 0x252444582450306 0x40c34280a90186) (w 0x1bc406e869e8153 0x164206ec1010152 0x37437e84db106a 0x1a7c05486f104b6)) (q (w 0xbc36480390202 0x136c15282d48153 0xe401786c90dfa 0x1b5c50c865e81bb) (w 0x91436f87030e92 0x37601786c901ba 0x96c2ef80730ffd 0x136c0fa823e80e7)))) (q (q (q (w 0x30c039411f8dfa 0x2ebc34f825b023e 0x2a406e86f10202 0x1ce01c802f0d92) (w 0x1b240398ad10f11 0x23d2054c039005e 0x104403c872f0886 0x1acc5d780870e3e)) (q (w 0x2a401c807315a2 0x171a039c02f0d92 0x4ba054c08d0416 0x23419a873d0416) (w 0x47e4dc875c81bb 0x4be3b4861b05c9 0x47c38f8af91126 0xe439780dd0d3e))) (q (q (w 0xcd439e802f0d92 0x47e16e86f081bb 0x54e01786c901ba 0x1cf2097c12f01c9) (w 0xe439783350876 0x58419a878c82c3 0x201c19c842482c3 0x27ec23185850746)) (q (w 0x100c202843b01ca 0xfd403c808f0d3e 0x1b24397874907f6 0xf6419a873d005e) (w 0x61e01c8153076e 0x1dba097c07d025d 0x61c097869f082e 0x1bc40a983b70eba))))))) (q (q (q (q (q (q (w 0x1b2401c872f01ba 0x37619a873d005e 0x1572097c703106d 0x1c0c2b141538e06) (w 0x6563818564830f 0x1fba0cec70308d9 0x1c0c2f441a38e06 0x7263818556836b)) (q (w 0x25820ecc7030ab5 0x1c0c32841e98e06 0x83e381899883ff 0x264a10fc7030599) (w 0x1c0c338422b8e06 0x49e3818126845f 0x2962010c7030041 0x1c0c222423f8e06))) (q (q (w 0x9ce3818a7e84db 0x29c2141c70314f1 0x1c0c1c542878e06 0xaae38185768533) (w 0x7ea156c7030a89 0x1c0c0c541fb8e06 0xac63818a4c8317 0x12166c703150d)) (q (w 0x1c0c2df40058e06 0xb763818a7a85ab 0x2d52167c703059d 0x1c0c02542e98e06) (w 0x64638181908097 0x286217fc703149d 0x1c0c22643118e06 0x69e38181a6862b)))) (q (q (q (w 0x2cda195c703086d 0x1c0c1d243318e06 0xd1621a86668687 0x1b7c441897d0a99) (w 0x35c44543578de2 0xd76055878881af 0x58626683fb02c1 0x1943f8898f0915)) (q (w 0xb6c4e5436182c2 0x105c0f683f10a42 0x15a4316869f0486 0x220c336825b0eba) (w 0x1d4c1b086df06ae 0x1bc40b0806900f2 0x129a1abc3510306 0xcd42aa43618a6a))) (q (q (w 0xd5c4ac836106df 0x1df43db435782c2 0x1e42ef81ed01ca 0x15b400c86c902c2) (w 0x23c0b043618f0e 0xd8637883610522 0x11bc34f80930d91 0x1d2419a873d042a)) (q (w 0x1e401c872f0dae 0xd8436f86f102c2 0x2df210ac3570e26 0xd5c10a8245013a) (w 0xd320b0c16100f2 0x75435e42158192 0xb0413e81b886af 0x15b42ee85b101ce))))) (q (q (q (q (w 0x50213ec7870a9a 0x1f742e94361822a 0xdc43c24381810e 0x1bc20f5c1eb12b6) (w 0x1e40744385810e 0xe8e1d9842e8717 0x8ba0d1c1c90345 0xc7439f84d5031a)) (q (w 0x25e4317866e831b 0xe960c5854c845f 0x9321e8c2550f6d 0xd3a104c20908d2) (w 0x25721a7c301067a 0xc844b843d78312 0x172411b878887c7 0xa143e78b2e87e3))) (q (q (w 0x6141b0883e850b 0xad418a879c830b 0xd860918796862b 0x100617186370f0d) (w 0x1b7a06cc09901b1 0x2c944f1416382c6 0x10161fd86668807 0xdcc1ad833b0ec1)) (q (w 0x1b7a19dc7870bf6 0x1b84397435b8286 0x2260ec8088880f 0x104e102850b0a39) (w 0x88e11682230a39 0x90a116c1d90bd9 0xfb44ac44298246 0xbd416c43ed8b82)))) (q (q (q (w 0x8fe11f811285eb 0x66a217c83f0dbd 0x56e0e581cd02b6 0x13e221bc6a7078d) (w 0x14436f44458132 0xcde047833680a3 0x89e1358935044d 0x7fa223c1e50dbd)) (q (w 0xcb44ca83770782 0x10ec5a888b314fa 0x22ec3f58641054a 0xfe2225c76d0baa) (w 0x226a1f5c3f707d6 0xc9a226c789124e 0x11da193c1530be6 0x9b417483e70602))) (q (q (w 0x114115426d8892 0x1c004879688ab 0x7400f824a88c3 0x119e0fa824288c7) (w 0x1b7a235c1df0dbd 0x3d4557417982f2 0x11ee43c86de88db 0x1caa256c7f30dbd)) (q (w 0x1d92259c6d30686 0x127c3c544b7854a 0x5c60b886de893f 0x80a1a6c34d0dbd) (w 0x1c520c0c1810572 0x1ccc3ac86cd058a 0x5c19e83c4858b 0x199c30483010012)))))) (q (q (q (q (q (w 0x1e1c4ef87890f16 0x1b4c39387190e4a 0x1b441a7433d8972 0x127c333878f0e1a) (w 0x1e243c580170012 0xf9c3c3860907ca 0x1e1c5ad86090e16 0x1c4424f8738869f)) (q (w 0x24025434f869e 0x23ac2cb832a8013 0x1e3c30484650602 0x1b7a025c7870cce) (w 0x7c2004301934e 0x279c164803f01ce 0x181c3e588e706ee 0x199c3c780850b1a))) (q (q (w 0x2d6c2a6866d0cde 0x61c2cf403f85c6 0x1dfc39241318262 0xf1604384668657) (w 0xf9617480850329 0x12e025877b0c82 0xf820efc1df0bfd 0x22ec3e8876d0baa)) (q (w 0x43408581bc87c3 0x12c00d87b487cf 0x185437586e3152a 0x22ec3248b110f0e) (w 0x1dec195401b873e 0x2c4400d80870ba6 0x22ec2b686490a22 0x6e535839f0f0e)))) (q (q (q (w 0xb02195c5d316ad 0x56c4f14401839e 0x119e15187b688cb 0x12e65d2820b0fcd) (w 0x15b437989e112b5 0x13363668a6b0f0e 0x1c52268c087130d 0x135636c87550686)) (q (w 0x256a1a0c3410f79 0x7440d244e995a6 0x65431444f38a9a 0x100c23244f9890e) (w 0xd4c21244658276 0x9545cb44258ec2 0xac3bb89e08a17 0x1e401584648a1f))) (q (q (w 0x1e1c2b6878901ce 0x147e05c86fe8a37 0x2e9c49945458a36 0x39c21d84248aaf) (w 0x147c3a087870ada 0x23ca212c8bb100e 0x1094399451f87f6 0x14040338762884b)) (q (w 0x2b8448b82f90912 0x156e244813b0286 0x21622aec09b0b15 0x162a2b1c6f3054a) (w 0x154c212456580f2 0xe7412a886e884b 0x1dd42c287d10ed6 0xe7605c82a50aca))))) (q (q (q (q (w 0x50c0e3855b0971 0x15ca0f2c1e50276 0x17441b544b98056 0x2c3458883190096) (w 0x17045358511073e 0x1e4015803d006e 0x22dc3da88070c92 0x156e05c84a11176)) (q (w 0x1f8428d83650dbd 0x1bfa1b2c42501c2 0x10942a286df0ab6 0x1ed21b2c55306ca) (w 0x12e637f88b70972 0x6c1e1896b0dfd 0x15b438a84b914d6 0x109425083650f0e))) (q (q (w 0xd962ee82c08037 0xe764b3839d0dbd 0x1792212c4250e29 0x190c16c82f30982) (w 0x12e6244892d0416 0x22a21cec39d0dfd 0xac5918397011e 0x1f5c1b6847d0632)) (q (w 0x11f617b895912d2 0x2ae445480790ed5 0xe0c3a584150752 0x154c4ac890508fa) (w 0xe74212801b0dfe 0xe0e45587408037 0x29ac2a989410e81 0x6e399801b0dfe)))) (q (q (q (w 0xe765a2851b0dbd 0x119200dc01b0eb9 0x175401587691506 0x68605c82c30342) (w 0xba2212c4650dbd 0x2343f344658ace 0xdcc224847488fb 0x146e15882fe86e7)) (q (w 0x15161b9825d0ace 0x974099899d1005 0xcc417f425d84be 0x24cc2ed861f06e6) (w 0x7640c3859d04ba 0x766152807b027a 0x149c0f98a331329 0x74449981d904c2))) (q (q (w 0x11bc024827d03a6 0x2ac05a85570dbe 0x1b6438a8741073a 0x177411984a10e9e) (w 0x19243b6865b0a9a 0x17742ab425d9176 0x6c12e86fe8663 0x155e14181a684bb)) (q (w 0x147a2adc1870b49 0x1e1c3c7858d0bf6 0xdec07084cd0a9a 0x1d3c26783e0899b) (w 0x11c0b3451f8de6 0x1edc39482390b62 0xa9428f846f0a9a 0x1b6438a86f303ea))))))))) (q (q (q (q (q (q (q (q (w 0x59e12e86ff0e9e 0x6f212ec0390035 0x250a28fc133003a 0x15960b3801b0912) (w 0x186c115837305d1 0x127c3b68789008a 0x1d3c36c822b8f16 0x169c535856509a2)) (q (w 0x155437f81670036 0x19c22b41678e82 0x1c5222bc4890a02 0x54127416782ce) (w 0xbcc4d58b910a62 0xcbc1c88369123a 0x6aa00ac14315de 0x1a1c27080ab00aa))) (q (q (w 0x5402ac6df01c2 0x1bfc15287410286 0x2bfc0358866802b 0x1ad2127c13b0fce) (w 0xac17983cd0a62 0xe444fa8369123a 0x1da44b9824f00aa 0x5412a89330baa)) (q (w 0x6c19786ff054a 0x5600d803902ce 0x17c4055826f0ac5 0x29ac043811b0d6a) (w 0x1bcc3a087e503ea 0xcbc4e380150dfe 0x563ae81670036 0x541dc896f10cd)))) (q (q (q (w 0x562ba801b02ce 0x9540a18af30dbd 0x3842a687b70ade 0x158a02ac0150d4e) (w 0x15342b786b5015e 0x20ea02ac0550dfe 0x1bfc38a87590092 0x48c36f854d0b62)) (q (w 0x123c26089170f86 0x1d04043822a81c3 0x46e3a786d90de6 0x38453586ff0e2a) (w 0x1d7400a848f0c7e 0x15600d80550a62 0x2bfa044c00b0111 0xcc42fe40e187de))) (q (q (w 0x384216831906be 0x4ec05582db0a1e 0x2220b3c55d15c2 0x124237883b03b2) (w 0xa9405a81670dbe 0x1c543a08759073a 0x123c250874f0db2 0xf642a685b10466)) (q (w 0x15600a801b00aa 0x38c0ce82e905fd 0xe741158373016a 0x1d3c36c87150e82) (w 0x1e1c2b6876d0c36 0x1bfc02a8a6b0113 0x76c02d84cc80ab 0x1ca40a6825702d6))))) (q (q (q (q (w 0xb7415289330e3a 0x1bfc379874103ea 0x1d6438a874f0db2 0x15400a876d0baa) (w 0x180c13040558eba 0x1b7c38e81d103e6 0x24cc12a814d0286 0x175430482a50d7a)) (q (w 0x1274535876d0f0e 0x1d6437f801b0466 0x1e410c405b802a 0x1bcc31c81230486) (w 0xa840b5828082cf 0x2d4003825905aa 0xf142e9895b1182 0x15a42b7816714d6))) (q (q (w 0x19b42a681f50ada 0x1d6402d86f30f0e 0x6c3a786d90dfe 0x15602a8015091e) (w 0x152c19f84f108c9 0x16e332862308ea 0x1a1c4f0837b0855 0x13cc2d441678e2a)) (q (w 0x79436f88430092 0x29ac1d982a502ce 0x8cc3a086ff0e9e 0x22437f41d98e2a) (w 0x6c00a805503b2 0x11f428440898eba 0x50c4da83b90416 0x12ac1ee827c8287)))) (q (q (q (w 0x275c1b4802b09da 0xc6431d839106d6 0xc4412588bb0d0e 0x11fc0a186df1086) (w 0x1bfc36c874f0036 0x250c3ae80150eb2 0x22602a801b0112 0x2bc15183f10c31)) (q (w 0x2baa0a1c76d0baa 0xecc0b382a501fe 0x50c35a876d0baa 0x59c08d8a6a82cf) (w 0x1d0437f80550036 0x46e38a80890de6 0x1e2421a80ab0745 0xfec45480790cce))) (q (q (w 0x6c0b3c9590766 0x152419f81fe83b3 0x196c15287610d96 0xaa42b341e58eda) (w 0x112413681ff83fe 0x2dd41ff83fd03ca 0x1824055825904ae 0x1e2413d861b0cb6)) (q (w 0x866043876d0f0e 0x1b643a781d914d6 0x1bcc00a87590dfe 0x1d04044811b0036) (w 0x20c074401580aa 0x1563ea8a6a8037 0x2263c584550f11 0x191200ac5530029)))))) (q (q (q (q (q (w 0x46e2278451081e 0x1e7a00ac01504b9 0x46e4ac811b0812 0xa0eccba30e49) (w 0x1b7a12ec2fb00da 0x2e422541c5838a 0x1bfc399871504df 0xc6c535427b8e82)) (q (w 0x1b643a780790456 0x149c0ba422b8e2a 0x192c12681ed0a26 0x9f62a6856f0cda) (w 0x5d428683790a8d 0x1ca40b28b128503 0xa0410881f3141a 0x6b44b6822b04fa))) (q (q (w 0x15bc32d84cf091a 0xdcc36c874f0a9a 0x954152861b0e2a 0x1db42ea8933029a) (w 0x221c110422b8d7a 0x98429381f3132a 0x2d140e880ab0a8a 0x1af40a6822b0dbe)) (q (w 0x1d3c36c87151266 0x1db432d861b0baa 0x11c4cb42218466 0xf8412b872908de) (w 0x1bcc49986bd03ea 0x1db42ea874f0db2 0x9ec37f82210e2a 0x11e3a08015099e)))) (q (q (q (w 0x1ccc32c80b90659 0x1b2c21a89308443 0x88419784e309da 0x5424686ff054a) (w 0x2c0c023c0470e82 0x135a023c0470e7a 0x9b2110c16b09e2 0x9842b38a6b00fe)) (q (w 0x15240f681f3145a 0x95436c874f0a26 0x1ec0d3422b8466 0x157c0ed8005050e) (w 0x6b4115852704c2 0x19b432586d90e9e 0x9e2002c233029a 0x1c7405a81f3024e))) (q (q (w 0x1d3c36f884313fe 0x1eda03dc7590db2 0x1635e82a5000a 0x2d42af855703b5) (w 0x14379856304ae 0x534110807b035a 0x187c32d856f0c76 0x1af43db856d0c12)) (q (w 0x1db4240854d1176 0x1b643aa87590f0e 0x11c37f82a50e9e 0x135a002c741002a) (w 0x12023c16b0326 0x1b7a002c75d0aa6 0x21c02a407b8396 0x3fc35a405580f2))))) (q (q (q (q (w 0x774560812082d7 0x1bcc1f887b68327 0x1edc0a683d6834f 0x8cc35e88d10b92) (w 0x1ccc15280b9034e 0x2e6002874f0dfe 0x11320e5c2b30f39 0x77621d88b307f6)) (q (w 0xd7c19c801f064d 0x2ac20f41f38b56 0x7ce04281f28443 0x1c5426a82e301c6) (w 0x1d5436c87870bf6 0x1d8419f82e88457 0x10d40ce86cb0cce 0xcbc0d584310056))) (q (q (w 0x2ac20e84cf0456 0x1d3c3c3856d016a 0x250a115c7410db2 0x884535822b0916) (w 0x88422987668443 0x151a057c0af0d6a 0x2ba110c497092a 0x1bfc05c8005002a)) (q (w 0x62411081f8815f 0x23440a6865b0426 0x1af43b687b70b92 0x8cc37f82a5015e) (w 0x23c3ea40af800a 0x1edc4c383f10156 0x154c3a041f9854a 0x6ac3ac875d0432)))) (q (q (q (w 0x256c1a1802b0e2a 0x1b643aa86f3010e 0x8843c3856d083a 0x7e4535876d0cb6) (w 0x1bfc15287b71572 0x1405c8015015e 0x1bfc15281a70156 0x88c0904005815e)) (q (w 0x2ac01581aa815f 0x69e2a780048173 0x7e62d883e70315 0x1bf437882a5078d) (w 0x9bc389422b89b6 0x6a130c72f0dfa 0x69c130401b808a 0x294a130c1a70e7a))) (q (q (w 0x69c01c426d84ca 0x153c01c41a784c2 0xfe174803e84c3 0xf82137c2691521) (w 0x42c09842798e8e 0xb9439741318292 0xfdc1d382f48293 0x4c4121427b87ea)) (q (w 0x1e3a098c1f5146e 0x9f622c878b07a6 0x12844ac840b0b99 0x9ee20a827a8503) (w 0x1292143c411175d 0xe82154c4930922 0xb5628b8513077e 0x24ea16ec1dd0e55))))))) (q (q (q (q (q (q (w 0x6ac38942f58632 0x1543c5846f0056 0x105434843278156 0x199c21a877111aa) (w 0x29ac44783b307f6 0x1e242e9807900fa 0x1e1c2b68327168a 0x44608884f8864f)) (q (w 0x7ae1cb843503d5 0xbaa01fc19d007d 0x6760438083045a 0x90c120821303f5) (w 0x7ee00b812b0086 0x740c481871679 0x20c07185bd0c56 0x3940fd80e88427))) (q (q (w 0x14720fdc58d0b86 0xfec1a2432d87aa 0xca41a5879e8663 0xed43b743399496) (w 0x1cbc05186b2867f 0x15bc3c386150dfa 0x28e3b6865b0a9a 0xd0e1fd89590ea9)) (q (w 0x12621a2c8fd14d5 0x27e21a5c6770cea 0x2ac57d43438686 0x1bfc470873286bf) (w 0x4d609a86de86d3 0x1b7a0bdc17b0dbd 0x6b402c417f82fe 0x71e0e386de80b3)))) (q (q (q (w 0x1b7a0f1c1e30dbd 0x4ec36f41cd839a 0x13602686de8277 0x1b7a0e1c1c30dbd) (w 0x70436f405380a6 0x4de09b86de8383 0x1b7a0f0c1e10dbd 0x139c36f41bf837e)) (q (w 0xe7642a86de86f3 0x195a1d0c8570dbd 0x6b409f43a7835a 0xece40586de827f) (w 0x1b7a1e6c7fb0dbd 0x6b444243d39352 0xe1e0d6838687ab 0x1b7a1ebc1ad0df1))) (q (q (w 0x262436f43dd9376 0x10264b686de87df 0x1b7a205c7a30dbd 0x247c36f440f8ffa) (w 0x17e02f86de883f 0x1b7a215c80f0dbd 0x28d436f42a7854e 0x112e42886de885b)) (q (w 0x1b7a227ca610dbd 0x6b449f44519252 0x11560d68afc88a7 0x1b7a22cc1ad15dd) (w 0x6b432a44659626 0x80e10186de88fb 0x20ba249c9eb0dbd 0x212436f4495835a))))) (q (q (q (q (w 0x127e4db86de8933 0x1b7a255c9a30dbd 0xef436f44c1931a 0x13363f686de877b) (w 0x1b7a268c7e70dbd 0x6b45534245848a 0x135e5b186de89ab 0x1b7a270c84d0dbd)) (q (w 0x21fc36f44e7945e 0x13e60d68b7889e7 0x1b7a280c8a70dbd 0x1dcc36f4215842a) (w 0x14360d6874c8a13 0x1b7a287caf50dbd 0x1ddc36f4547970e 0x15764c786de8aaf))) (q (q (w 0x1b7a2b1c9a50dbd 0x273c36f45659416 0x15de5cf86de8ae7 0x1b7a0b9c1730dbd) (w 0x218436f457d912e 0x92612486de8aff 0x1b7a0abc1570dbd 0xfcc36f41a98352)) (q (w 0x37e06f86de87e7 0x1b7a0efc1df0dbd 0x6436f44d389a6 0x162e0d687048033) (w 0x1b7a2c8c8090dbd 0x187436f459791ae 0x167e4d786de8b3b 0x1b7a0acc1590dbd)))) (q (q (q (w 0x6b425e41818302 0x12f627d86de835b 0x1b7a27dc8250dbd 0x56c36f40338066) (w 0x6160c286de82b7 0x1b7a201c4030dbd 0x9bc36f41938326 0x93e12786de84df)) (q (w 0x29aa0d0c1a10dbd 0x1436445a5965e 0x16a600286cc8b4f 0x13360b281cf0999) (w 0x29aa2d5c0bd081d 0x133c1fd83e10b6e 0x16b62d486ff0e9e 0x199c0eb837f047d))) (q (q (w 0x1a1c2d686bd0f1e 0x210412c825701f2 0x1bfc3a786d91562 0x2aaa11fc5a90e82) (w 0xf840f2837f81e6 0x7963a78741099e 0x27d419784ff09c5 0xffc0f244e380a6)) (q (w 0xb7a0f2c74107fa 0x95c0f284ff917a 0x16a411f8ab11082 0x2b2a0f2c6ff0e82) (w 0x1db42ea82a501f2 0x7943b685d515d6 0x7962d486ff054a 0x175430c80f70d69)))))) (q (q (q (q (q (w 0x8fe11985150eda 0x1436686ff03ca 0x125c248851283cb 0x19b432583e10923) (w 0xf8637e81f5099e 0x116424bc22b0d91 0x1b2228ac48d0466 0xf8428a85ad834e)) (q (w 0x12dc58284f88a2b 0xf8428a86fd054a 0x1e2a28ac1e50aa2 0x8dc36483f10172) (w 0x8840a6825702ea 0x133c15286bd1266 0x15bc3b6865b0baa 0x136c1f840b98a9a))) (q (q (w 0x1db42ea8933054a 0x2e637e80b90d92 0x6c04481111515 0xfc405a87530e26) (w 0x43c336862d0b1a 0x95c0ba8237046a 0x1af40a6854d0ade 0x196c11085d51266)) (q (w 0x133c36482a50eda 0x22637e85150172 0x219c218802b03d5 0x1cba05cc32f0356) (w 0x1b24193811192ce 0x1454044873d0dfa 0x22601781e50aa2 0x226044854f03c9)))) (q (q (q (w 0x227c0a6c0b7058d 0xc64276857082eb 0x7ae0b284eb09ca 0xd0211bc0cb0355) (w 0xa8414f81470216 0x170c3db891b0b96 0x19b432584910a9a 0xa6423a414783ea)) (q (w 0xa7e4d9890c8533 0x20f403480f10386 0xeb4090859104fe 0x1024227806112de) (w 0xeb4011427f8912 0x9fe244827f0aaa 0x186c32d82990581 0x9840f242998baa))) (q (q (w 0xb1e065840e8543 0x13e2193c233092d 0x180415286b301ea 0x7d42a6856f0e5e) (w 0x2cfa193c3270dfa 0xc9c1f0434185b6 0xa860f2854f0542 0xb62193c3b10a55)) (q (w 0x1144193869306f2 0x444193c489098a 0x79424485b30dfa 0x69c04482a1138a) (w 0x7942a8802f138a 0x16b2044c1e50a9e 0x8cc11541e58022 0x10da0f2c6c903ca))))) (q (q (q (q (w 0x10a2060c0ab0182 0x14c207842f00f2 0xc1c01a422b8112 0x1e540ed81c905fe) (w 0x9642af8567077e 0x145c28983e304ae 0x1204499804706e6 0x1b5c3a986bd0e26)) (q (w 0x17ec3b6861b0baa 0x124445d863b0f0e 0x8ac13c866d0c96 0x794060854d0b86) (w 0x1cf437e808903ea 0x14c0c2850e806b 0x11e0f280890466 0x1cbc051846d16a1))) (q (q (w 0xd4023827903ca 0xd639e86fd0112 0xf1a023c0770ea5 0x2242a6856f0076) (w 0xcd401a403b83ea 0x1de0448756806b 0x4ac58782bd0b95 0x1dc3a981f50e3a)) (q (w 0x15342e185b10dfa 0x7d43074035806a 0x2d4003813080ef 0xf14043895b0ba6) (w 0x1b3415182de800f 0x51c00a803b1082 0x1a2434f40158942 0x29ac00386c88147)))) (q (q (q (w 0x163424785ad0146 0x96c044854d0b86 0xd437e84a1028e 0xd437e80150aa2) (w 0x1dc3ab4007805e 0x1e00380890dfa 0x256201ac3c10a51 0x8641a24077882e)) (q (w 0xfc436b875709b6 0x1c15289330442 0x196c2ea848b0dfa 0x1e52051c0890eda) (w 0x75c183837d0782 0x1a1445e8b590a92 0x3cc07c86b315da 0x95c35e82a50cb6))) (q (q (w 0x1db42ea893304b2 0x1bf436484b70d3e 0xff40ff40a38146 0x136a05ac2e907fe) (w 0x1edc00383f10432 0xa943b6865b0442 0x2243ab86d70dfa 0x30401786c88183)) (q (w 0x28c34f807714d6 0x1de37e84b70eba 0x2abc3298b510e5d 0x1e3a049c0f90126) (w 0x29ac05a88bd0b06 0x69c1b986c90126 0x1d5c34f80770e26 0x95c12c82210dae)))))))) (q (q (q (q (q (q (w 0x12dc3db861b0cb6 0xa9404480070eda 0x1aca003c73d0dfa 0x1c37e81430202) (w 0x24e25b869e80ef 0x1de37e86c900ee 0x1c37e80fb0125 0x14c217400780ee)) (q (w 0x24e17982d880ef 0x20ea051c553000d 0x1c744cb82350082 0x95c2a685b10f3a) (w 0x5a40e887a48083 0x1bfc152803a8183 0x1c2a78005800a 0x246c15785388077))) (q (q (w 0x18b43b685d5057e 0x96454641318cda 0x1c2a786fe8287 0xabc0e98560828f) (w 0x175415f891b047a 0x5a62a685c30eda 0x616003854f0b51 0x112447e80b514d5)) (q (w 0xd422e85490e66 0x1a1c0eb85930c9e 0x95c12c80f909fe 0x24cc36c874115d6) (w 0x1d6415282210d7a 0x196c2ea803b0916 0x6140a380890eda 0xee05180070a9e)))) (q (q (q (w 0x1522051c54f000d 0x2d63b6865b06fe 0x1a1c32781d70b25 0x13fc05a80f9006a) (w 0x1b64575825704b2 0x88435e89330e82 0x1db432d85d5054a 0xec37f80150b52)) (q (w 0x1bfc11f85a8802b 0xc641254015802a 0xe44027848506d6 0x1044cb87150b2a) (w 0x1af449981ef1596 0x143a786d9054a 0xec25086ff02da 0x17543ac854d0ade))) (q (q (w 0x5404480070eda 0x1bc4002c0a30b52 0x560028986800f 0x270201ac0970849) (w 0x9b4090817b1456 0xac3da872e8077 0xee246803a8083 0x156418c84270e5d)) (q (w 0x1bf4020803b14d6 0x9bc45d86c9100e 0x1c45a848d0b66 0x9940c981088077) (w 0x16ac20f826b0113 0xec0298007012e 0x2d2c39e403b916a 0xfec282832906d6))))) (q (q (q (q (w 0x28e00388b51576 0x1cf439784db03b9 0xcc430240a38146 0x2ac02083b51576) (w 0x1e2c073873d00f2 0x15342c680a30056 0x1cba051c0070dfa 0xc6421380b58022)) (q (w 0x1bf43c386150ab2 0x1cba051c0a314d6 0x28c01587b50072 0x2342051c6c90dfa) (w 0x2ac353879d099a 0x14c04e85b50b56 0x61604b82c6828f 0xec37e8147054d))) (q (q (w 0xee00380a3030a 0x2a42a6858d171d 0x26e45358559065e 0x28e00388b50076) (w 0x51e003803b0692 0x1cf453589410e5d 0x250c0a386c90dfa 0xec00380a30916)) (q (w 0x1b2402086fc8147 0x222020c0a30022 0x25c054841f0b56 0x314153408980a6) (w 0x10400a81850112 0xd6a01dc8b50076 0x10ac03d819b04ca 0x14fa020c13b04de)))) (q (q (q (w 0x256431c87210136 0x2e4412740898276 0x204c0d0865c8147 0x4840bd81c7039e) (w 0x28c364802b0276 0x99437e808914d6 0x1041ad825504d6 0x22d401d800704de)) (q (w 0x12d429d835a8113 0x4ec04480a3891e 0x22645a803b000e 0x22402980410029) (w 0xa02020c8b50076 0x1532044c92b05a2 0x134412a80790b3a 0x104364820b09ce))) (q (q (w 0x1dc01d80070276 0x104003813b064e 0x154401dc8b50076 0x15442d340418b4e) (w 0x196c1b4881480ef 0x1e1c3b6856f0c2a 0xec07b81850a9a 0xec2a880070082)) (q (w 0x21f40aa80ae8153 0x154420f89cd00da 0x25c20780fb0152 0x1e01d80070082) (w 0xd201dca071361 0x7ac142403580a6 0x16a42a780068083 0x2be27180068153)))))) (q (q (q (q (w 0xa4223839100bd 0x94c009887d0212 0x107c0358817017a 0xfac17882d9081e) (w 0x102009c053012e 0x1a9c40e8733073e 0x25c20780ab017a 0x2a405786ff14d6)) (q (w 0x140a014c015091a 0xbc403682d7105a 0xa41f58013083e 0x25c2078053000e) (w 0x1c2a980150152 0x107c05e850a8027 0x4c0c2803b0b6a 0x153c0548053002a))) (q (q (w 0xd2401d4013800e 0x88c09a84988053 0x103c20f806d139a 0xa2020c053012e) (w 0x14c0038041030a 0x4e00a80130152 0x4c00a80350b51 0xf52003c0070a9e)) (q (w 0x4e04e85b51716 0x2cc491819108e5 0xa8c4ab8619087a 0x17543c3861f0b02) (w 0x1437940298eda 0x10601486b4806b 0x1d3c36c8733017a 0x8dc3a0805f8006)))) (q (w 0x154c2d480350dfe 0x75454d406b8eba 0x1c02f86871722 0xac37f80350a9a) (w 0x2a62d4806b009e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,9150621008333282426977),(2,1523767),(3,13893058606),(4,23576673127328011293679626),(7,8892371075658583056529),(8,16107921615),(9,569517404586303694162692104239),(10,1523894),(12,118210050646062),(13,1288072927828500487),(16,247603725368623709387250311174),(17,1058472921126355058),(18,8892389092256384262289),(20,3689785713937504026653),(23,1966239),(25,1040432129907769390),(26,16644522166),(28,1966299),(29,8634112174271495790734),(31,3189163110394501667810622568855292361517940746),(32,74959156650671301370273826),(35,1080992568865349731),(37,156546838469059099109592730127791410069514),(38,87420906364974),(40,113809185431598),(41,113810124955694),(42,8080367521303252688919),(44,113259362508847),(45,588025710492306436655877579657330016190498),(47,74961887300266249977339963),(48,1058472920454783090),(53,9150643532930099921038),(56,16107921566),(57,16107970615),(58,8117414168678488031372),(59,131956496351390),(61,96768164479022),(68,1121523315238363278),(73,1040448076048335047),(80,481935193209544730),(81,75264266387669292573155374),(82,8670956116774760267930),(84,9150643532930099920993),(86,6936868843000473018281953585455155),(90,16107823194),(92,581898014790398284340425842719),(96,11142315362309238022189),(105,104581233990618068095221819),(106,131956025860184),(107,842273747042017394),(108,127008291610783),(110,16107061274),(111,571994192503022838055887429655),(112,968389931717550246),(114,157232243359766),(115,157232243359758),(116,157232243326990),(117,69823362131476081516896302),(118,120410684514446),(119,113808983597131),(136,1080983761296154655),(137,14905419600110310195234),(140,1288079526508879883),(141,8523409192380924551282),(142,9187523502030688821363),(143,1080981570527158298),(144,12081004712),(147,31133529438104465258635274),(151,32342455257719094366240774),(152,255045874854092768226268463138),(153,10847144912192706764806),(155,127004935774254),(157,127005875298350),(158,15089589791725851959306),(159,69520134538887692943245359),(161,59485042147181790077332196881682710562),(164,1585399024860274776),(165,108816532097999145540321350),(166,17614299410440978063892817466552999963),(168,1612345298024603689),(169,218255339896838),(171,1117006519592108078),(172,1085494515131858990),(173,833264898251276334),(174,15100796956),(175,12349530278),(176,131955825270898),(177,72846340961464289342849070),(179,69823546725036846612226079),(180,2312442300355638171857165956202530),(181,136349710688284),(184,86446866914381592246206495),(185,1117021912754765870),(186,144296340892044281988711944241994879197211),(187,10994736881380184383498),(188,102815948431406),(191,129205167022126),(192,68613440102104832433602606),(193,102816619053134),(194,986402130129838126),(195,222653386407942),(197,130869909538296972991258638),(198,7342497225312352008643822783381510),(199,106394327572168925619912856),(202,224852409663494),(203,11031603344631304355874),(204,128452353101016640017219596),(206,193140409412957761349448032266),(207,842273747243212914),(209,30226244885683268952866822),(210,1072090532096617398152890515498),(212,716157013214765102),(213,1058466322848104590),(214,927842139223859247),(218,1837523629186318408),(223,97318256042030),(224,97318255845422),(225,94019452526638),(226,792727002435403815),(227,96768433111086),(228,213857293385734),(229,393261),(230,93469629595694),(236,70730425570698803507068954),(238,968327252305764378),(239,8892366574258851520558),(240,97318121644078),(241,132503030800430),(243,103916131229846),(244,940868888227695156322321924168),(249,3724368744993824620565539639631365104503808014),(251,15791237168294584082458),(252,15975330754186642186254),(253,1072090532207288853196399960086),(257,6936818037214422122542),(258,12148170866),(260,846779546632380530),(261,12282388594),(262,12550824050),(263,14942272545964605792262),(265,2150190451166623591223145204506647),(266,1058448727440736302),(267,8523287577596651708530),(269,16711598134),(270,136351656902704),(271,19109802627395240610011181250073182242),(274,103916131229862),(275,616563963000163936112596926579),(278,179772432924678),(279,517972787999858726),(290,131953946189870),(291,842273745968218226),(292,136351992373294),(293,58830449360938),(296,8597025012095827361942),(302,614087780763925260846740193377),(304,2040027),(310,136903627563189),(311,136901479964718),(312,136351858475160),(313,1823983689890258959),(317,8523382168583398432918),(318,69823103471688896651452438),(319,9150643533476633919534),(321,14351814606019314769930),(323,8302012232489628852247),(325,846816880043695580120248672326),(328,131951596347447),(332,560801958003275437147592005030416589643810),(335,71032915316054894205812850),(339,70730646931632093517832238),(340,196819494412326),(341,27202970916779489044283398),(342,940869492616817987341735567432),(344,15052993577442018426905),(354,74962034874231483970510935),(356,2332724718724998253256490438705158),(357,3652689537967054733318),(358,124836680667673518697365535),(359,30226429398166602210934808),(362,111838108831314865575084082),(366,69521278376587316397596698),(370,193520556793944),(373,12027664488512367419398),(374,12027736546106405347334),(375,102815746965618),(378,914293953456300074),(381,1035946125889749142),(382,136354609979506),(383,15054128486197920202831),(384,1085462629361762350),(388,26391433527334),(389,986402131404865678),(390,74961665925842512922214550),(391,75264487744112170787610739),(392,450385803542257681),(393,8634058129426230091926),(394,450413291332935706),(395,1040455773166624969),(397,1035948325248549047),(399,127007620407462),(401,12765628834200420605963),(402,1080990919330308294),(405,57494912166266088324436146942078345242),(406,995412629731557490),(409,1053962723422486682),(410,1966305),(411,1035946125620879474),(412,8523382168583600185458),(413,53331616178190),(414,554663031952743786334015184918),(415,120411020517529),(416,109407246106646),(417,9150593980686123450457),(419,121510599155912),(421,554661822731960949298407678039),(422,1058448727105191982),(423,69521499696976107013398550),(427,3959808017),(428,15100739608),(429,127005942538286),(430,10402127894),(431,698121170335785047),(432,752164366870962246),(434,29058629680),(439,2031856),(441,193520556695629),(442,72544183234975834456121423),(448,3210102802481504575514),(449,12766263914866007425050),(450,1080963971965771799),(451,1040455772025569327),(453,157240296464398),(454,8892344068353730928655),(455,8265136760400725508246),(457,1053962723153625202),(458,1008923428546789520),(460,2028466291749516060052333485178886),(461,120960977658043),(462,103915459821614),(464,93469830922286),(465,990912328974418034),(466,3689565013364829315086),(467,128657021952047),(468,118211795902578),(469,517973337956999210),(473,1085494517078237230),(475,14430134386),(476,14698569842),(478,8670987630975223283758),(481,15100985398),(485,8782565635006407006921443971874822),(486,1062978718233223214),(488,1515580),(489,1035927981263011886),(490,1035928531555762223),(491,8523413693780991590447),(494,1040428282355720238),(498,2028481147634597968354645616287754),(499,166029410197518),(500,1540278906820018198),(502,1040449725315358862),(503,8670987648019868377134),(505,1085496714423746606),(512,21476286524),(513,1040432131384459310),(514,14563418204),(515,100954161428939081547038734),(517,1058448727910498350),(518,614085967375047190423897047127),(519,932332544376094766),(521,136903292002418),(522,119311441690777),(524,1117015867454570701),(528,1558296054712647754),(529,3394610782210705539086),(534,8523364137141049483310),(540,75264155662188648540119154),(543,199018785882147),(544,1121499123700424818),(546,118761685950623),(547,132503030603822),(549,8375664084310824402990),(550,7969961764346052993050),(551,1085494518957285422),(553,8486344547652093231151),(554,1035946124346056751),(555,1058472920723677298),(556,8670987648569691291695),(558,63778184716348),(559,106394622638975222121504855),(560,517972787932028935),(561,58830448975883),(562,1085468126920122414),(563,3959881757),(564,12617998487),(565,132503030833198),(567,43433863667734),(568,963870386419859479),(570,193520556802128),(571,193520556769360),(572,927828394320977935),(573,842268248410013742),(574,1035930730914562095),(577,194620672491619),(579,194621209395299),(580,129208120270962),(581,15705358563),(582,15436898419),(583,15705333875),(584,203417369485362),(585,1121523315976249390),(586,1053945129088532527),(589,12987516754064487088144),(590,1040451924875927735),(591,8597218666330316947502),(593,1080977169930641423),(595,16375799922),(597,1058449279075696686),(598,1121523314097201198),(601,569518308734706944349917405206),(604,8892389116447921987698),(606,72846414752957380297039918),(607,224307419086888),(608,1058448728715903022),(613,287),(617,596757828733772546724601143342),(618,1053962723153895471),(619,1085494515199189038),(623,1080983763846627357),(624,1058448728581586990),(627,1040432681274720302),(628,3209985700643714883598),(633,72844680538322124657705006),(634,1085496717511073962),(637,581897712522198550910600110126),(638,131957301805228),(640,132503232192558),(644,1040455770146414638),(646,131951059468335),(648,1666451723256750181),(652,130307833036989),(653,123323420558933361697587225),(654,134154512908402),(655,50184320121860138040179832348880232454),(656,124258908258418),(662,103366643671154),(663,842273746773524594),(664,121510733349021),(665,819698566112337951),(667,1058472920119394418),(674,7139655797812611033232186573864985),(675,8523413693231168675886),(678,432),(683,1085458779393343534),(684,1035945575932575886),(685,164379270135814),(686,1058448727104962606),(689,1040432129639333934),(690,1080993118353317934),(691,15089887040847405711394),(692,3449143),(693,3481903),(694,3514655),(697,8670811982342277775406),(698,2031841),(699,1040434330541932590),(700,3318043),(701,282277532887434866873424109578),(702,69823841746828046554710062),(703,9150620991289979781166),(707,86743637538542289527496718),(709,71032915266509249379713071),(710,3547423),(711,14499591230488700059682),(714,3187043),(715,72846451511323793389076526),(716,12617998506),(717,3186983),(719,1058466321506164782),(720,3186987),(722,12766110732555360362522),(724,16644522142),(726,1080987069697179806),(727,103366957998188231465033759),(728,3547439),(729,1080993118353580239),(734,463901001343385614),(736,1040449725315334286),(737,3547447),(738,8634112177563386011744),(739,1121496924475826326),(743,120960977199218),(745,1288077325875011610),(748,409871001766641678),(750,3547457),(751,30790016974870),(753,3318099),(755,1040445322906222615),(762,34457595853725325345546271),(763,3383631),(764,101167351980146),(765,3514703),(771,3449175),(772,3514711),(776,72544220164525770350887084),(777,534855082268526168386226962446),(778,3514715),(783,3514721),(784,481935743771099215),(786,122414291183444772698447894),(789,463901001410535438),(790,3449191),(791,3481959),(792,123155772080189),(796,1040455773166624934),(797,3416427),(798,3481963),(801,124259109585010),(805,3449203),(812,136354072371293),(819,6510313560),(820,103366643867802),(822,420),(823,424),(825,175925820252177),(831,981863890114289680),(842,1008885487811043375),(843,8264961083726608728111),(846,1117012564824776731),(851,12483526717),(853,12550840477),(854,8523382168583801094294),(856,126454307012669),(862,483376),(867,7018293144695921463842028973703194),(878,1085496717980688557),(883,69519064483545852848431127),(890,120410080764018),(891,1035915336006549520),(893,100954161410918086504693774),(896,65889777844154731103076358),(899,15975704552955713871886),(903,8855495625550381531290),(907,8043744286519219970071),(909,1080950781651574799),(918,134153036587122),(923,409870999954382877),(930,15100788766),(933,132505379938511),(941,3154452505),(944,6510313552),(946,4026982425),(948,3383583),(950,413),(956,2941215),(957,2332729673507765141262236760924182),(960,129205167038621),(961,3383599),(963,428),(964,2080587798),(965,2080555022),(968,13283268078368901627942),(971,517972787932479526),(972,6899906535768945041562),(974,491568),(979,846779546565165170),(981,1734183115005848895502),(983,1121520564580032626),(985,120960977617055),(987,491576),(988,11142315338119512449038),(989,136355885252793),(992,1771099121151404851214),(998,86748065148960638346387478),(1004,10588822941716789379103),(1005,23878351220449002249248790),(1010,8892389116448727556303),(1012,104576031436796394391986205),(1013,3416445),(1016,124259243876466),(1024,134704403030131),(1027,3416411),(1032,393245),(1034,1277980),(1035,14430150809),(1036,102816686727318),(1037,102816686727321),(1038,123159933321309),(1039,129206173802669),(1040,103366643654770),(1041,121508719919276),(1043,102815008759950),(1045,102816753819802),(1048,120410080772283),(1056,136349642858551),(1061,13208332681418425950255),(1063,120410953302203),(1065,120960977617083),(1070,927841588997636144),(1073,8080516178031825715357),(1074,136350113423450),(1075,1058466323049865370),(1076,7416487435123968778406),(1077,131951059410991),(1080,103366643630194),(1081,103916399558813),(1083,120410617782426),(1085,1080977166776803345),(1086,136351858401432),(1089,1080990366620311591),(1092,9150602976892477169778),(1093,842273747041992818),(1094,842274846687944858),(1095,986407080079573106),(1098,124257364795506),(1100,134702725243050),(1102,1842027227269890082),(1103,53332421525578),(1104,1099007517198532722),(1105,21475295261),(1106,986391685037965471),(1108,1040449725517127830),(1109,1558298803491651610),(1110,1017916332539568242),(1111,71032952232058840738758770),(1112,1085494518957400233),(1113,6510305368),(1116,3691380761),(1117,416),(1118,6510280733),(1121,53332219985949),(1122,30239791308823),(1123,1080977170870165519),(1125,126037084249176273226006554),(1126,14161477815),(1127,8523382166934332252302),(1129,118209782366374),(1133,9150666051479267893455),(1137,842274297670320242),(1138,12987624840459705253985),(1142,1098993770350174322),(1147,534850550051423518200377278608),(1148,1666430276203339874),(1150,124259512541298),(1151,63779392733266),(1152,1558295504352436253),(1153,6567554351181762887706),(1155,1058466321506164850),(1156,14905419605058649391138),(1157,124259512311922),(1160,1378133375638200343),(1161,1085496717980950733),(1162,8523364149783822516369),(1164,136355885252797),(1165,458800),(1166,129207382008015),(1168,120960977428594),(1170,981897974974750798),(1174,1085496717980852429),(1177,21475319864),(1180,9150580471538589622386),(1181,517972787932512298),(1182,102816619479190),(1186,69518990660566599514447894),(1187,252227419736555537),(1188,846779546565034098),(1189,15167873138),(1191,13097638680886774136866),(1192,1666395090622799925),(1194,1117012017016111272),(1196,127008090284239),(1197,1288077325875011598),(1199,1121511768352768114),(1202,1058460275534569670),(1209,10552596076484711604255),(1210,127008023109787),(1212,13208386729564038815782),(1213,1040449725315407986),(1215,3758481425),(1217,1288072927291629590),(1218,16174727222),(1219,1490998),(1221,8375664083211111284851),(1224,819742553087066140),(1226,208928684867637),(1227,14315123789751940145186),(1230,14905419600110645796898),(1231,102816485294234),(1232,16175071328),(1237,124807925784691),(1240,1053962173465280654),(1248,96768432914478),(1249,16174530590),(1250,1294366),(1251,1085494517682487497),(1256,103915862761628),(1258,846779544954421390),(1260,1835104),(1266,100615985512590),(1271,2957639),(1272,119861063303371),(1273,1080990368231252039),(1274,1058466322915647630),(1276,1117015867252736089),(1277,3394610782210705539094),(1281,13283268113553609736232),(1282,8634062633025789968498),(1286,136351522848936),(1291,124806650757288),(1295,136354476015709),(1304,1288072926217814033),(1310,8265123242997524987979),(1311,1117019163639275559),(1312,2914801762269296582678),(1320,118210050850999),(1322,1585320401255915597),(1327,747805852612901954708832616486),(1333,1753174),(1335,120409074098346),(1338,136350112382992),(1342,1711431636585504828),(1346,111829881547431942942285874),(1349,15054155509445018583078),(1355,842272098311438490),(1357,15975704609030874193934),(1359,175925551767569),(1362,113260167282749),(1365,136349911621725),(1367,1080987069696835665),(1369,1450044),(1372,136351656902713),(1380,136349105922095),(1381,1441288229864570927),(1383,1080983759416959003),(1384,1080983767805583387),(1387,127005942538409),(1388,1121496924475957398),(1389,175937967849528),(1390,11806979151805337927736),(1391,8782991532627495134653923331399694),(1394,1117021362930966571),(1396,131953476337832),(1398,131951865110621),(1404,1080987070233772121),(1405,517964540790104090),(1407,116010759012502),(1411,118210050842790),(1416,203417369329699),(1418,136354541535248),(1421,856725236946700783730016108570),(1422,109412029908202684592807978),(1423,1085481322938507406),(1424,1117021358166696035),(1428,1116992773347270679),(1430,1288055334031802385),(1431,12765664863547799822362),(1432,47832447049742),(1436,11843201539279130247199),(1439,47834259308566),(1440,47832447049754),(1442,43433863667738),(1444,282280554353321082217820389410),(1446,1548344),(1448,6510305360),(1452,6510215197),(1460,12322780866295170981919),(1461,842273747780182166),(1463,16174923854),(1466,8080367511959618904086),(1469,175937967849520),(1480,129207314800791),(1481,391858252256043039),(1484,1085496716369961130),(1485,1085494518957351078),(1495,1013393482733314071),(1496,136354476015704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a040ea80971535 0xac02780a90aa6 0xd43ae854d00d6 0x1ee2035c0070b52) (w 0x2794015804f1592 0x17c3ac841d10ca 0x692054c54d0b62 0x136449d82a509e2)) (q (w 0x5b400985590632 0x153439d87390e6a 0x142a988bb0c76 0x1ac37f80a90eba) (w 0x4e00385a9006a 0x2b9434381d50371 0x4c015804f006b 0x1ac2d4854d0b62))) (q (q (w 0x12c457f4013800e 0x271c06580a510ce 0x1c22c832f012e 0x1d2035c5a90026) (w 0x21f413a802703ce 0x2594053838f0212 0x2334036874b0272 0x22a41e4891515fe)) (q (w 0x4c17b8959013a 0x7da013c06b0b52 0x3cc069869d0c2a 0xa9410f83430122) (w 0x1b643a08659073e 0x9c53586ff0e66 0x133c250835100d6 0x4c00a875d0b52)))) (q (q (q (w 0x9c25c8012804f 0xd2009c75d002a 0x1534015804f0b62 0x1c20e886513ca) (w 0x9e00a85a90026 0x3d401a802b13c9 0x153435a85b1017a 0x1d3c36c87330052)) (q (w 0x4c00380270dfe 0x4e3a080150b52 0x9e1dc89390b9d 0x4e2a785750025) (w 0x4400381110d91 0x38c3bd40078dfa 0x4c00340298096 0xedc2094007805e))) (q (q (w 0x1e0098006806b 0xc6a009c02f0b5a 0x1dc009406b800e 0x1d62a78013805e) (w 0x7442a240778b52 0x146a052c6bd1266 0x25c0d440a786e6 0x1bfa054c0770196)) (q (w 0x54054874100be 0x117c3a0405f80ee 0x2a6003876d0c36 0x5403580f314d6) (w 0x1d0412e8a6a815f 0x2bc07980070152 0x29d2048c0150122 0x34423b871506f6))))) (q (q (q (q (w 0x1d041a5876d0c36 0x1c0358a6b13f2 0x1d02035c091002a 0x246003861b11ca) (w 0x17c03580a98eda 0x1d6c052405f80ee 0x1d3c36c87150d42 0x1e1c30f80f90dfe)) (q (w 0x1ae003876d0baa 0x1ac37f86730d0d 0x17c3b685d50e82 0x2ae4233405f80ee) (w 0x3d409d86a50dc6 0x1dc02680f90aae 0xbe2002c013000a 0x141c1ca831f061a))) (q (q (w 0x130c13388b109ba 0x48428084650766 0xd6c04b840315fe 0x1dc009800707e6) (w 0x100c4aa404d8276 0x27421680e107ea 0x123c45884bb0a8e 0x1400a813b009a)) (q (w 0x4c02f8077000e 0x27e445e8740800b 0x3e407a881501b2 0x1a1a003c07700be) (w 0x1400386ff06ae 0x1b640208732800b 0x1dc07a86ff0e9e 0x1db40488741000a)))) (q (q (q (w 0x154c0094005800a 0x1aa2002c075000a 0x52003c70b117a 0x9e03b8005004e) (w 0x1dc01380f50151 0x1dc00285f8804f 0x9c35387b704aa 0x1d40098553002a)) (q (w 0x1bd2009c277000b 0x1200ac005065e 0x15740024027848a 0x13649d87588083) (w 0x17e00288310632 0x1414d806f0665 0x1d60fe800480d7 0x1203bc2010009))) (q (q (w 0x5f40024091856e 0x2a60bf8004814b 0x12057c20d0009 0x31c00240b3819e) (w 0x3160668004817b 0x12063c28f0009 0x32400240bf817e 0x30e06180048193)) (q (w 0x12065c2930009 0xa5400240cd852e 0x34e14d8004819f 0x2ea070c01302ed) (w 0x5e400240bb8026 0x446144800481f7 0x1209ac2b90009 0x206c0024147851a)))))) (q (q (q (q (q (w 0x5b6415800482ab 0x120bbc52f0009 0xe9c00241799132 0x4fe09f800482f7) (w 0x120bec3cd0009 0xbbc002417f90a6 0x64e2cc80048323 0x120cdc70f0009)) (q (w 0x209c00241a18f5e 0x69e1f78004834b 0x24420d4c72d0009 0x102c00241db8026) (w 0x7ae23d800483cb 0x120f7c93d0009 0x1e6400241f59112 0x7f6234800483ef))) (q (q (w 0x120ffc7a70009 0x20c4002420191c6 0x8660098a5e841b 0x1210fc8ed0009) (w 0x112c0024221915a 0x8ae35580048447 0x1211ac9070009 0x248400242379216)) (q (w 0x9160098700847f 0x15ea127c0130555 0x94002425d8026 0x9ae2298004804b) (w 0x1213ac4550009 0x11f4002427794a2 0xa06334800484f3 0x12142c8210009)))) (q (q (q (w 0x2a5c00242038406 0xa3624a80048513 0x12147cb070009 0x206400242939116) (w 0xa5e2558004852b 0x1214dc4c10009 0x218c00242a1877a 0xa9622080048547)) (q (w 0x12155c8730009 0x135400242b79292 0xaf61cd80048573 0x120c1c1830009) (w 0x13cc00242c789c2 0xb7e446800485b3 0x12174c9d50009 0x1b740024247848e))) (q (q (w 0xbc65b5800485df 0x12179c8a50009 0x1fc40024217842e 0x67e0cf8004861b) (w 0x1210ac2150009 0x262c002425184a2 0xc9e53780048637 0x12194c5650009)) (q (w 0x225400243318ae6 0xd162bb80048687 0x120b9c1730009 0x15f400242fd85fa) (w 0xd2e2bf80048693 0x121abc99f0009 0x55c00242498492 0x77e0ef800482af))))) (q (q (q (q (w 0x121b4c8710009 0x3ac00240198032 0xde62cf800481d7 0x12103c2070009) (w 0x35c00241818302 0xdee427800481af 0xf2a1a6c34d0009 0x4c2fa437f8026)) (q (w 0x5c60b88004871f 0x121cac7810009 0x584002439b89f6 0x636009818c82c3) (w 0x12104c2090009 0x4c10940058a5a 0xe9e0098b488427 0x5a20fdc01303f5))) (q (q (w 0xe8409040138026 0x7ae1ab81eb02d3 0x256c121802b0389 0x1bc42e1858d010e) (w 0x1bb418a86a4838b 0x2cc06942438d9e 0xe2426484bc8743 0xed415e88770a62)) (q (w 0x1d6417a85588713 0x4841c482490eaa 0x2a40b281df0122 0xe26124807a85eb) (w 0x45c0a0879d039e 0x33c14e82f50512 0x16bc38a41418072 0x29ac37986cd0eaa)))) (q (q (q (w 0xe5c3c38609076a 0x50605481410666 0x205435b86c30629 0x2cc0a042f58ba6) (w 0x5041dc85208283 0x1d520a0c0a90916 0x504088816500be 0x2c843aa405f8152)) (q (w 0x50402f80ae8223 0x1bc411817e80bf 0xe84059829706ae 0x50602f803903be) (w 0x21dc24f83630979 0x140409081690866 0x1ac1ab80d300de 0xe4059816983be))) (q (q (w 0x134a02fc14100be 0x98402f4141888e 0x163417a824280bf 0xb7c13b417f8a9a) (w 0x153c1c44243851e 0x1e45ba89d884c3 0x29ac0aa829513f2 0x3ec121826105be)) (q (w 0x17c01c854f064e 0x17c140829d1566 0xa741e888cc80bf 0x5561bc83330502) (w 0x32a02fc0b300bd 0x2c7438940cb815e 0x90e3ab87530e5e 0x1cba130c3850f15))))))) (q (q (q (q (q (q (w 0x26c416d8b3f073e 0x1634043895b0056 0x18cc0a5428f8a9a 0xa56141819d0297) (w 0x26c40e482db0295 0xa543c5802b08c2 0x1d5c5a888b3060e 0x1d243a986f1008e)) (q (w 0x18bc1a880b70dae 0x1cbc24683290cde 0x1bc20a5c72f03ba 0xca40a58a6b051e) (w 0x52e02f86c9091a 0x1634073802b07a5 0x2ac36480a90a9a 0xa3e0a580a90322))) (q (q (w 0x16344ad802b0075 0xc3453586f10a9a 0x52c14786c90916 0x6c0c6414b80be) (w 0x2dc02387130eae 0x1634246832903ba 0xa3e337863d0a9a 0x10841f483530011)) (q (w 0xe7c043895b016e 0x4341478a6b0656 0x2d4421d887b0486 0x182430a863d0e5e) (w 0x1e1c33786f10b1a 0x123436483290a9a 0x17c0a581610013 0x29ac2658170816f)))) (q (q (q (w 0x2de37880b70487 0x1882147c4b30e11 0x6c52a843b0732 0x1b5c3a487130eae) (w 0xd3c00b83ff051e 0x29ac2e9808712b6 0x1db42c6861b02c2 0x1b2405b86f10a9a)) (q (w 0x1cf402f814b0012 0x2de24681a68013 0x1ccc0b980ab03b9 0x17c36686f30486) (w 0x52e004854f0e82 0x92a121c2b51029 0x1d640b28b5101de 0x1ccc12481570222))) (q (q (w 0x6d2077c05f0296 0xc642b3889f0776 0xdc40f4836b09e2 0x26541be8a9f060e) (w 0x1a1c3ac88b316a2 0x1b6412487330cb2 0x1db42ee865b0e9e 0x240ef81410a9a)) (q (w 0x1bcc077805f0296 0x244d080090a9e 0xeec1bb81a281df 0x6c08c8a550c42) (w 0x1c543ac88b316a2 0x1ccc3a786d90cb2 0x1db430d854d0b1a 0x3bc02f86cd0de6))))) (q (q (q (q (w 0x242a787410296 0x2a40ab81a68013 0x165a00dc05f091a 0x87c11487bb13e2) (w 0x1554032806d049a 0x82c14981ff06a2 0x17c054801b0306 0xb6c1b0401b8012)) (q (w 0x31c4d8803b11a6 0xc12487550eb2 0x17c00d874102ae 0x30c1a5403b8012) (w 0x2c743f481650d6a 0x1d5439987150eb2 0x18f43c386150d9a 0xec00d805f0cde))) (q (q (w 0x11417385d881df 0x28f43858119031a 0x1ce4392873b0b8a 0x163431e80ef0d82) (w 0x6c01d854d0cde 0x6c245834300be 0x9940af401b8012 0x9bc07d81c30242)) (q (w 0x6c2a780268077 0x36c19840098012 0xa6c14b806f0f66 0x1d5200dc0c50542) (w 0x15540b48165009a 0x314029830b0632 0x116004848d0036 0x114199824901d9)))) (q (q (q (w 0x24246801b018a 0x2dc02982148037 0x13621e8afa808b 0x6400d8045054d) (w 0xc7444f405f8012 0x1c54399839f0eb2 0x2de00c804514d6 0xb8c542839f0159)) (q (w 0x1ce4392873b0e16 0x181c32580b70dd6 0x114535805f0cda 0x6e00480190036) (w 0x6c00480c90081 0x122c00d82fc8083 0x6140aa401b8082 0x10600d8009018a))) (q (q (w 0x1043a080c90005 0xba00dc01b0012 0x26004801b0a9e 0x6e01582610d91) (w 0x154c37880730011 0x174c1e140418012 0x2a943b28690808b 0x154c013804080bf)) (q (w 0x100403d40098012 0x1bcc1cf8b928083 0x102039ca6b0e66 0x29ac2a6801b0bba) (w 0xaf2020c29d02c2 0x256418b837b068e 0x163402d87cc815b 0x21c274895b04b2)))))) (q (q (q (q (q (w 0x2de59c82be80b7 0x75c2a581990cc1 0x964010811309e2 0xc40168187016e) (w 0x1d64555868700b6 0x1b343a786d90e82 0x20541c481230386 0x8ac108814102ca)) (q (w 0x2a4247844f0242 0x2e6a010c29d01f6 0x1bca016c009037e 0x154c010ca6b0042) (w 0x2a424780ad005a 0x26c2016c0090eba 0x2a417b86390386 0xe7c05883808063))) (q (q (w 0x26c416d87330d6a 0x1bcc01086cd0382 0x3ec22781210456 0x2a4247803114d6) (w 0x24067802d0aa6 0x113c09080770eba 0x123c07d875d0012 0xd5459f40218152)) (q (w 0x1c540438b590f16 0x1bcc40a86cd0e82 0x123c22781210122 0x154c53580fb0152) (w 0x241998397076a 0x8605480210eba 0x1d0439980b10629 0xb640a874f0db2)))) (q (q (q (w 0x84048805b8aa6 0x113c09080cf0d9a 0x243ae80a9091e 0x2c4050402181f6) (w 0x1bbc37286e90d4a 0x1dc09040ad8d72 0x243ae848f089e 0x86054802101f6)) (q (w 0x1b32035c15700d5 0xd5c090813500b6 0x1d7403584d7019a 0x860b980210012) (w 0x9240ac8181020d 0x3ec05481410aa6 0x1d74004802105fa 0x84054839300b7))) (q (q (w 0x8c41db851c80d7 0x141c02e8162816f 0xb5c40b851904e2 0x15c1db851d1232) (w 0x4840ac84c303c6 0x3ec3ae8009016e 0x1760548021019e 0x141a016c02d0d99)) (q (w 0xb4418f80b78a32 0x130c0f183b305f2 0xb40488121026e 0x154c067806b00ba) (w 0x3ec054875d0012 0x64401080af00b6 0x110c57d40218042 0x2d04378402d8d7e))))) (q (q (q (q (w 0x30c0598815005a 0x123c00488db14d6 0x16e01080ab0152 0x1e2202ec0b30041) (w 0x137c364873d050e 0x20541fa83fb130e 0x2ac03280c300da 0x1b1a035c05d0042)) (q (w 0x1740358a6b0656 0x16c3c3856d0c2a 0x16e05480210156 0x37c352804d0dd5) (w 0x1365358789010e 0x16144038b2f0e65 0x29ac40e86f30ba6 0xc406185530d9a))) (q (q (w 0x123c01080ab0012 0xc602e805b0152 0x20741fa840503b1 0x154c03280c300da) (w 0x16c05480210156 0x29aa02dc03100ba 0x174018805b058a 0x2ac06e40318152)) (q (w 0x232a02dc0310042 0x174c2c28733056a 0x207453586f30d9a 0xa140598975102a) (w 0x51c055805b0aa6 0x240188021018e 0x840a3828480d7 0x9242ab40cf8062)))) (q (q (q (w 0x1b41fc84b1020e 0x8406780651296 0x24018805b0aa6 0x20740bf81d88063) (w 0x1740188a6b019e 0x2ac035805b0aa6 0xfe2018c0a90042 0x55a02dc06500da)) (q (w 0x111c02b406b8062 0x16c4d581cd038e 0x9241634057834e 0x1ccc40e8b2e819f) (w 0x185c14e836481bb 0x73c2a980dd0326 0x30c02b8a6b019e 0x84035805d0156))) (q (q (w 0x270202bc0310eba 0x1ad2067c0310492 0x1d6439987150142 0x15c035805d0186) (w 0x147202bc0210156 0x484102817900da 0x1d7426b80cf08d6 0x8401880570012)) (q (w 0xb4c48c84a68043 0x5b4090821705f2 0xd441008177056e 0x82c46980fb0306) (w 0x9c01040318276 0x94411281fc804f 0x123c45884b50242 0x9c09d80a901f6)))))))) (q (q (q (q (q (q (q (w 0x2e6a02bc0090042 0xb6423584e70446 0x9c09d8057038e 0xc2013c0090042) (w 0xd6c0fa83490ac6 0x2401080270416 0xfec058844c8043 0x1b2439e84df0e5e)) (q (w 0x9c567804c804f 0x2054038881d0d92 0x48403b85510456 0x84054848f0926) (w 0x29aa013c0fb0012 0x19c03786ad0036 0x9c00480d303d6 0x48409a80cc8037))) (q (q (w 0x13617b84ad0063 0xfec14583650c15 0x13f416b88010a82 0xb6c1b381cf02fa) (w 0x88c25684c707ba 0xa5c1ca829d0556 0x153202bc329069a 0xaac066405d838a)) (q (w 0x29ac02b848f0a12 0x9c0048021009a 0x1f640b8404d8036 0xe7c058842280af) (w 0x15e36480570dd2 0x22a40e38a6b0246 0x19c01589d1103a 0x154440a81ed00de)))) (q (q (q (w 0x8414d834d052e 0x13400d80270012 0x256417b832480d7 0x172038c48f0012) (w 0x33436481ed13a2 0x9c0388a6b01a6 0x9c1ab804d00d6 0xe541cd8120809b)) (q (w 0x123c284803080bb 0x6c013800900ba 0x15c5354031809a 0x71c09189ab07f2) (w 0x205401589d1103a 0x7b403780670aa2 0xca414d834d052e 0xc400d80270042))) (q (q (w 0xac56880e6809b 0x1e1c2b68121073a 0xc406680578d92 0x9c004848f0a12) (w 0x9c1ab801b009a 0x11401686a28037 0x2bec08f86be804f 0x15b40138a6b103a)) (q (w 0x2cc4ba8a6b0f0e 0x6c05580090186 0x1a8c2218b1a804f 0x26ac02d402d8d7e) (w 0x15b4073802b03ca 0x1c5a018c0ab0f0e 0x1e2401888070b4a 0xca405586c91176))))) (q (q (q (q (w 0x1cba018c551103a 0x154440e81d903ba 0xb42e98a6b0156 0x2b43c3856d0c2a) (w 0x2cc06180310156 0x6e010801b004e 0x9e02881e100f5 0x4dc00d804106d1)) (q (w 0xb600480fb0242 0x21c4928a310cfd 0x1e1c37887610ada 0xc655786c90e7a) (w 0xb600d802d0321 0x15440138285020d 0x8400d8137028e 0x78443440278012))) (q (q (w 0xfd453582f90062 0x6a4059895f0a6a 0x51c2a8806500da 0x4dc01084ad018e) (w 0x48400d80270012 0x32a013c02d01f6 0x15c0c940318576 0x30c01881150166)) (q (w 0x9e00d8027005a 0x1b2439e8acf02fd 0x154401a83b914d6 0x45c0c088150826) (w 0x6c01080270342 0x6c0108027054a 0x274200dc0210a9e 0x28c14d829703ee)))) (q (q (q (w 0xec149826f038e 0x4ec0af826502b6 0x8600d80090042 0x6c01080650689) (w 0x1a4207401b8012 0x9e017801a8043 0x3ac07d82490601 0x6c004854f0032)) (q (w 0x2dc002402d804e 0x14c17c82d1063e 0x56426181e30766 0x6407d8121026e) (w 0x24016854f04fe 0x642018c0270036 0xb400d80310192 0x1d0407c845e8063))) (q (q (w 0x187c14e87b71572 0x8c428e80210f0e 0x80c0488553040a 0xc400c8a6b022e) (w 0x9c00d802d0a9e 0xca00cc01b0192 0x2400d8019005a 0x8f437385de8013)) (q (w 0x39a00cc66d0ad2 0x86200dc78b0426 0x83c0894021832e 0x95c11e40278e56) (w 0xacc10c402d83e2 0x9cc2d1899d0f3a 0x6c021803d02a6 0x1d2436486d7099e)))))) (q (q (q (q (q (w 0x4c2018c66f0ad6 0x11c3ab80c10286 0x18bc2b4802d0062 0x19bc336856d0ad6) (w 0x1bc43a988830f0e 0xce00486d70e92 0x1e1c2b683e70035 0x72a00dc66f0ad6)) (q (w 0x12a413982cb133a 0x5141c8836d05b6 0x283438a8687005a 0xf401b874f0db2) (w 0x6c01580430092 0xbbc26780090256 0x19bc3178033091a 0x1b343aa866d0ad2))) (q (q (w 0x65454540358de6 0x16f4041814f02de 0x4ac252878b0c56 0x1c5201dc66f0c5e) (w 0xb6c0158049163e 0xc44425803b0d0e 0x1d3c36c81110eb2 0x1d5401dc66f0c5e)) (q (w 0x1bcc020c6cd0012 0x126a01ac033006a 0xdb41b8838d0722 0xac00481ab008b) (w 0x53c0ca84be809b 0x8bc0dd800d060a 0x153c01a40518f2e 0x5941ab40358066)))) (q (q (q (w 0x15b4095803080a7 0xd410887530f0e 0x672018c6f10012 0x4ac1844057860a) (w 0x19bc2b581b880b7 0x3940d5802680bb 0x231401582b30e22 0x14cc2b68129024a)) (q (w 0x1e1c184805d0f3a 0x1b5401a82110012 0xb52013c6c50e86 0x256c073823b041e) (w 0x178c09481b30f16 0x19b432587870ada 0x19413981bc80cb 0x1654241866f0ad6))) (q (q (w 0x24013899d132e 0x1b5426780350422 0xd402986c50e86 0x742ad80e0804f) (w 0x14e2a78032803b 0x964159874f0041 0x16c086891b0f3a 0x133c337856b0256)) (q (w 0x13438a40218012 0x74416584a905b6 0xdc029802103a6 0x6c0218049007a) (w 0x133c01980350422 0x18bc3c3861f0256 0x8600480270cde 0x8601080530d99))))) (q (q (q (q (w 0x8601080530de5 0x84019854f0081 0x1d52010c033130a 0xdc34340278a9e) (w 0x1ccc08283828067 0x27d41b583190d42 0xac2a780330722 0x1e1c30a84cf0036)) (q (w 0x2dbc004878900fa 0x2ac0048b45004e 0x1baa00dc9c30042 0x1ba418c88ab0aa6) (w 0x39c01589f506d6 0x19ec2b686150722 0x2d1418887870dca 0x6c36786ed0d72))) (q (q (w 0xc401080ab0012 0x9e015805c8037 0x11c42580570949 0x4ac337862f0dae) (w 0x2cc16e87388063 0x2cb4341869b020a 0x1f43c3856d0012 0xea01ac0ab0f12)) (q (w 0x174c53580350a9e 0x6c05587870ada 0xd401880210012 0x39c2e9803d14d6) (w 0x840558b450f12 0x2400d87870ada 0x1c4a00dc987138a 0x174c03c8a6b0b82)))) (q (q (q (w 0x1634024802b0f12 0x40c39e40218a9a 0xc63978ad10ef6 0x1d3c097899d036d) (w 0xb6120802d04b2 0x16343c485d30bcd 0x12438a40358a9a 0x1060d982408077)) (q (w 0x6ea029c3d70011 0x2cc45354057918a 0x1062e1804080b7 0x196420854d043a) (w 0x2542033c46f0011 0x83c313899d0906 0x39c3a4872f00d3 0x192c04186d700ae))) (q (q (w 0x19b43c585b10b1a 0x133c25080390a9a 0x1ae364801b0012 0x6ec0de81890039) (w 0x6f411d8516803b 0x21dc23f8165072e 0x15342d8891309ea 0x1a82038c66d0c96)) (q (w 0x1e4004807104f6 0x1d3c034873280e3 0x15c1f380ab00e2 0x15b42d8864b01ce) (w 0x1534336807d0106 0x1284004878b0f0e 0x6c2a7805b099e 0x153c035406980d6))))))) (q (q (q (q (q (q (w 0x231a035c0690d9a 0x1c6004806b0a9e 0x1ae03580090076 0x1ae03580710d99) (w 0x1c64cb82571145 0xc8418e8283049e 0x105c1fb82db16d2 0x15c3a487570d3e)) (q (w 0x20c03e807907ce 0x29ac07385dd0bf6 0x1e2c3c3856d12b6 0x24035854d0b62) (w 0x1d7400488c70e26 0x1774451816a80ef 0x4bc0de407b8a9a 0x1ec12b82390123))) (q (q (w 0x1d643a786a10d0e 0x74c0ea808300fa 0x15342d8878b00ae 0xfec30940578012) (w 0x287c3a0831d0cce 0x153c02b407b8e66 0x2403b854f0076 0x270c364803b80d6)) (q (w 0x8ec00e403b8076 0x22a423f83970a2e 0x39c36b8a6b00a6 0x192c03c80870106) (w 0x19b43c5856d0b62 0x7600487870a9a 0x27ec210814d08e9 0x7202bc43b07fa)))) (q (q (q (w 0x14c02d401d899e 0x19200ec01d091e 0xec004808907da 0x1c6a02dc02b0036) (w 0x6ac02d8a6b0062 0x8405580e30dae 0xac1a884a10012 0xc600d803b003a)) (q (w 0x1cbc1c3839f0681 0x8453580e30072 0x74018848f00a6 0x7600d803b0012) (w 0x860898083041d 0xf6c1768b110459 0x192c19e80730606 0x2042018ca6b0cda))) (q (q (w 0x1b4c12281c900e2 0x144453583e9073e 0x1340d5805b05b6 0x177432580ab01c6) (w 0x19b401a86090c3e 0xec00e87870a9a 0x10c01e802b0036 0x1360048069006e)) (q (w 0x93c01681b31021 0x1d6421f841d030e 0x18ec055830b0632 0x22ec01a85b10b86) (w 0x10c01e802b0a9a 0xf5c53580870f16 0xb62a78009091e 0x29ac04383510061))))) (q (q (q (q (w 0xca018c043007a 0xb40188065020a 0x742a784a10f16 0x123c1eb8a6b010e) (w 0x2400d803b009a 0x6c4e186c90037 0x1b40cd401b930e 0xfdc1fa80a50962)) (q (w 0x9b456c853d0242 0x81c04d81ef04ee 0xb61348ad6803b 0x7600d801d0aa9) (w 0xcec0a4811907c9 0x1c4c39e872f0f16 0x192c36b8511118e 0x1e1c336856d0c3e))) (q (q (w 0x2401c801d14d6 0x1534383846e803b 0x29409040318092 0x94c069816d0272) (w 0xcd400e4033849a 0x227428d401d8d92 0x2413a801a806b 0x7c01f403b803a)) (q (w 0x1d4c37d833b01ce 0x231c389873d0e3e 0x15b42fd86d70e92 0xec00e80090f0e) (w 0x1c4c56f871e803b 0x1e1c2a6856d118e 0x1b2400e803b0012 0xfec113869e803b)))) (q (q (q (w 0x1cf43a482ff0562 0x7c04a869e803f 0xdcc3a482ff0562 0x29f4397401f8e7a) (w 0x22742b380390a4e 0x1d243118665003e 0x74c0e8873d0dae 0x4cc0de40398012)) (q (w 0xa8c05d81650002 0x83a01dc233083a 0xec3978407001a 0x15e42cd861b0bee) (w 0x22744ce8997003e 0x2b6c07480e7055e 0x16c42c688a3057e 0x1b5c3a480390bba))) (q (q (w 0x74c01684a10e26 0x12bc1fb400d8012 0xe620b811d012a 0x36006825504ed) (w 0x97c0af80390d3d 0xb04161889d04aa 0x188c00f82cd0baa 0x1d24004800d03f2)) (q (w 0xdd2006c7130dae 0x7e389871f0572 0x187c231813d0a35 0xcec3c58b450d3e) (w 0x34023830f0f0e 0x1c4c36b87490012 0x7c3ae87570e7a 0x74004801b118e)))))) (q (q (q (q (q (w 0x16341c58a9a801b 0x1b2419a800c803b 0x1eda00fc54f001b 0x187c1b98545006a) (w 0x227415f40358f0e 0x29c0e881d30a8a 0xee2ea861b0073 0x265c2cd81330121)) (q (w 0x27bc175403f83a6 0x1e5c4bc8791060a 0x13624080430366 0x49c129852711f1) (w 0x1e423180510246 0x74c026878b01ce 0x1e1c2b6848103a2 0x192c316854d0b62))) (q (q (w 0x18d4501404d8cda 0x9540a8858f02be 0x1e7448d82b3055e 0xb3a029c66d0c5a) (w 0x1d84333852506ee 0x9423f8aab0a26 0x1a840078a0d05de 0x1d04343833b0076)) (q (w 0x192c24881d50eda 0x15342d883e70cda 0x2ac01981ed00ea 0x11bc5a2803100f2) (w 0x2da2019c04907b2 0x2aac18c866707be 0x283405280251732 0x1a1c350800f05e2)))) (q (q (q (w 0x1e43c385fb0e82 0xcc535846f00fe 0x147a007c03103aa 0x26744cb81870b36) (w 0x22012c3e703a6 0xae403d400f801e 0x11bc03c80090eb2 0xc6004800f0092)) (q (w 0xc439182b90589 0x6c006801f001e 0x3840de400f8012 0x942d080010016) (w 0x3a000c1d1132e 0x1c52005c00d0aa6 0x22005c00b003e 0xb8c0f9400d84ea))) (q (q (w 0x3c0068722801f 0x2402484cf083a 0x40c0018740801f 0x3c39987370d6a) (w 0x17ec3a783110d0e 0x2ac2d883e70f0e 0x1242378b450eaa 0x3e38a80090a9a)) (q (w 0x16e428981db0f6d 0x49c0c38527055e 0x118c0e88051025a 0x1d643aa81110316) (w 0xf9c336864b0e9e 0x2d142a685b10092 0x2c007871508de 0x2e00d8009003e))))) (q (q (q (q (w 0xeac12a85430f6d 0x1e4409181af02be 0x18b4293858f0c6a 0x14c0e981d10cda) (w 0x2c00f86cc801f 0x7e05981aa8017 0x2bb405282a30e5d 0xabc4ca8ae908ba)) (q (w 0x1cf400082110a4e 0x1e2c073801d0e92 0x1e1c2b684cf0466 0x1b5c3b6865b0bba) (w 0x1cba000c54d0b62 0x29ac012c73d0052 0xac01e8089003e 0xd44250802d0002))) (q (q (w 0x1d2400486d70aa2 0x23457c40018a9e 0x1cbc459827504f2 0x1cf4000848d0b66) (w 0x2c2a8854f0012 0x21438f40018036 0x26541fd803f12b2 0x16c42ee843b1166)) (q (w 0x1d24250865b0a9a 0x1cf405a878b0eda 0x8cc00e87570aa2 0x76004854d0dae) (w 0xe7c08189010d65 0x1a1438f872f004a 0xac01e80890022 0x1b5c3a48311003a)))) (q (q (q (w 0x1e1c30a83510012 0x2c000854f0942 0x3c47c40118036 0x1d5c3a9804707aa) (w 0x19b4325878b00f2 0xb2200ec7490dae 0x1e5c1d582e109de 0x6cc0d8804d11fe)) (q (w 0x1d4c0238053001e 0x7401e80430eae 0xd4400486d70e92 0x6c00580110a9e) (w 0x81c14640018002 0x46059800f8012 0x1cca00ec00106dd 0xfec00fc74105ca))) (q (q (w 0x1e1c30f89590fca 0x2cc16f40258aa6 0x81c052824d04a6 0x5d2014c973064e) (w 0xe7c57d83fd060e 0x1ccc32c801f0ec2 0xb63c3861f0e82 0x9453580290a22)) (q (w 0x1e1c336856d0c96 0x962a984cf06a2 0x12741fd8553003d 0x7e3c3861f12b2) (w 0x214071803f0749 0x287c3bd804b132a 0x15342d885dd0e82 0xc8c36c876d0cb6))))))))) (q (q (q (q (q (q (q (w 0x1ccc3c38615073e 0x1a1c48086b50206 0x1c8c3998311073e 0x128400486d90eb2) (w 0x192c28887870c2a 0x8cc00f80110cda 0x400d802506a2 0xf5200fc00b003a)) (q (w 0x96103800912e6 0x192c288802d0e45 0x3401285530cda 0x15b400e8351099e) (w 0x2c000801f0f0e 0x7c006400b8036 0xd7c001400d8036 0x1c8c3a08a1f0e66))) (q (q (w 0x2c00680110aa6 0x400d801d003e 0x44e186c90003 0xba40b280268003) (w 0x6ea005c29d019a 0x2c3ce400d8946 0x461488ada8017 0x69200dc02f0001)) (q (w 0x6a00ec0f900b2 0x228c35a401f8a9e 0x187c55c88e501ea 0x962a685dd0f0e) (w 0x92013c0f50c61 0x228c357402981b2 0x2ae42a685dd0052 0x116c1e784448053)))) (q (q (q (w 0x9601282bd1226 0x264012817b05f5 0x16407a8029091a 0x18c43db4025803a) (w 0x3c402c80f5004a 0x9600e8ab90132 0x1ecc14e806f05e5 0x199c2ee8435057e)) (q (w 0x944fc8ab90a9a 0x400e801f0036 0x27e4535840d0012 0x7400f801b004a) (w 0x7c3a080090002 0x6b40f38288803b 0x241038281012e 0x23da00ec01d0002))) (q (q (w 0x153c20c811702da 0x42422d82bb05a2 0xebc031881f01b6 0x2474106804f076a) (w 0x6ac4338b91065e 0x7f455c8b4c804b 0x13c34340298116 0xa400580f103aa)) (q (w 0x740008009003e 0x7e04b80008017 0x22c402e80030d29 0x59405281210636) (w 0x13c01281e701a6 0x3c414082070056 0x4004854f003e 0x2c00e800f0036))))) (q (q (q (q (w 0xdea001c0010192 0x20440ae400b865e 0xc2a980fd10d6 0xc32000c0090002) (w 0x2ac12340038912 0x244c180e700f2 0x2402480010306 0x132c007c0010306)) (q (w 0x1a4412d86e48037 0x27140338712803b 0x960008160803f 0x1bb437580390d1d) (w 0xb60fd854c8053 0xc648d81d10025 0x122429b82211199 0x35a019c0010416))) (q (q (w 0x48c15d81bd02ca 0x8041048117022a 0xe60048001027e 0x19c372801d071d) (w 0x21742998008803b 0xa403e86a0807b 0x187c2ee85b107ce 0x1243c3854d08de)) (q (w 0x400481610a9e 0x4c0d9878a8053 0x1b4434886e500fa 0x153c55c80290e1a) (w 0x401e81d102c2 0x400e40298012 0xa453584710012 0x1db401d88b8803b)))) (q (q (q (w 0x1ae436186b70053 0x7434586bb0d82 0x2ebc237401d8012 0x19f4081805e807b) (w 0x2ebc12d803d128e 0x741ac80090786 0xd200ec01d0e8a 0x1b043ad803b0396)) (q (w 0x3c35b86c30d16 0x243c3876d0ada 0xd600e80010306 0x58200ec01b0039) (w 0xd201dc0010aa6 0x7600e86cd0aa2 0x40628097048d 0x42448236806b))) (q (q (w 0xb4426388ae807b 0x68405286110242 0xfe244829f0912 0x1a7c3a486d70051) (w 0x2438986f10e7a 0x11e0628b748053 0xe9a025c6f70d61 0x4ac11e810f0552)) (q (w 0x1d6c3b281d10096 0x2412d88b912fe 0x18b42a685c30002 0x153c014404b8cda) (w 0x13600080608053 0x1a6c159812b0025 0x12c3db86990d1a 0x261c004804d0027)))))) (q (q (q (q (q (w 0x314502404b8002 0x239407a8242809b 0x1a5a027c76d0c36 0x1edc026804f004e) (w 0xa455c804b0002 0x177a013c009003a 0xa7417981ed1652 0xa455c8a6b0f6e)) (q (w 0x2ec44c3801d004e 0x9e014802713f2 0x9c2a9875d0aa2 0x9c01a801c804f) (w 0x24064828c8053 0x176c30f818e8097 0x93405f825515b6 0x94000820b048e))) (q (q (w 0x25c00e80270052 0x9aa014c027003a 0x1360008009013a 0xad446189030e49) (w 0x2fc12a881d102a 0x25c123824d0156 0x153c01a804d13f2 0xd6000820b0066)) (q (w 0xd4000820b0095 0xa60138029003a 0x175443587830019 0x48c12a8adb01fa) (w 0x25c0bb80f7049a 0x7400080090416 0xa2006c029004e 0x1d02006c00d0aa6)))) (q (q (q (w 0x76000854f02ce 0x9e000838f0011 0xe3a014c4890b65 0x1a7c004800104b6) (w 0x9453586c90de2 0x400683510306 0x84c0ee40358a9e 0x46c00e80248097)) (q (w 0x1bca00ec001001a 0x2ae400e8a6b004e 0x341a88183006a 0xac022401d8002) (w 0xea42a9841a804f 0x1e2c03c88a90626 0x25fc30d8161004e 0x162c4ac82f70eda))) (q (q (w 0x41a881830012 0xe1c3218092804f 0xd440c18009015e 0xe3c37940458002) (w 0x2400e802714d6 0xd440c180351572 0x764e28001001a 0x153448d80410f15)) (q (w 0xd440c186f30012 0x1a341d340278002 0x2403e80190d32 0x74c01386f30002) (w 0x2448d87b703a2 0x60c01a801d1572 0x1b34000800d06a2 0x35439e4019806a))))) (q (q (q (q (w 0x20439e804715f2 0x153c2a88af90d3e 0x644c3897b14d6 0x400683510306) (w 0x1edc14e8004803b 0xd440c18ab90002 0x3400c801d0002 0x3d4148850c800b)) (q (w 0x261c3b685d50022 0x2400083510306 0x462a7800d0032 0x1d3c36c8a3f0061) (w 0x4a00ec0010012 0x6400280111572 0x2400083510306 0xad44c84005801a))) (q (q (w 0x144bf87b70cf6 0x60c00480111572 0x64000800d06a2 0x11bc0fd8710800b) (w 0x3600480010a9a 0x46000802d0011 0x212a009c00108ad 0x27cc3a9895b0ef2)) (q (w 0x253a00cc6c9118e 0x1f6c243818904ae 0x256c2c387ab1482 0x220c3a48019010e) (w 0x1b2446386d70e26 0x3200cc0090002 0x29aa006ca6b010e 0xf401286f10032)))) (q (q (q (w 0xd7405c4019899e 0x4439c4027810e 0x29ac3788087004e 0x64000800b0052) (w 0x419b400b8d92 0x343794019800a 0x2c2a7803d0032 0x54005854f0d9a)) (q (w 0x2e00082350002 0xa62001c0010005 0xffc1fe82731212 0x9f43c5825904ae) (w 0x4004876d071e 0x2282006c43b010e 0x15c15683970a46 0xb9423a83ff07fa))) (q (q (w 0x1da440387eb0c36 0x6621d84cf0b0a 0x174c38d80ff15a1 0x1cbc3a4801912b6) (w 0x27140028009010e 0xc01f835114d6 0x2c39e86f10002 0x21c00887528033)) (q (w 0x9453586f1004f 0x7a00cc6c90032 0x12c008401f810e 0x1d5436c87410e66) (w 0x643ae402d8012 0x1404685c68033 0x642aa80010416 0x1c52018c54f0033))))))) (q (q (q (q (q (w 0x29ac043803588de 0x1bcc01880090006 0x24b402240038062 0x6400084890006) (w 0x1bcc267802c8007 0x2e01880030016 0xb604380110ea9 0x2c01eca6b0de6)) (q (w 0xc436680310006 0x29427b8adc8007 0x98c1108a17033e 0x175401c825504ce) (w 0x1242c487690ad6 0x60c0028009001e 0xc00c80010066 0xe00c854f0d9a))) (q (q (w 0x7c378400b8aa2 0x4c53585530052 0xcfa007c0030002 0x2c52009c0050822) (w 0x251409587c103aa 0x21c080810508f2 0xf0c0048005013e 0x3c0098a6b002a)) (q (w 0x3e00580030002 0xdc0ea8a3f0f81 0xec00140138d0e 0x21c0828012802b) (w 0x14004801514d6 0x400780230016 0x1d1400183c30006 0x6c364400b8006)))) (q (q (q (w 0xe001800b0aa6 0x2f400084390745 0xdfc0d98b7a8017 0x15343c585d50086) (w 0x9453580870eda 0x3e2a780090002 0x6cc2f7889d0f39 0x1d2436b837f05da)) (q (w 0x5c12e8043167e 0x1e2c1ff83fd04b2 0x2dd41c787890a9a 0x128420e800108de) (w 0x1cf400480bd01a2 0x29ac00080bd00aa 0x2e2a7800f0016 0x29aa007c00111f9))) (q (q (w 0x2c245800f004e 0x2e10d80030a9e 0xacc08986250e5d 0x1b5c1bf81b30f3a) (w 0x95c2b680430e92 0x1e1c2a6878b04b2 0x945358087071e 0x153c00580090002)) (q (w 0x2e2a786c90436 0x3e04783b71151 0x2f41fd8b45000d 0x1e402a888f0156) (w 0x240058001006a 0x256419c8414800f 0x1e0028001000e 0x8fa009c0350011))))) (q (q (q (q (w 0x233c05783b9065a 0xdc00980010d0e 0x29ac043878b0056 0x1bcc0058009000e) (w 0x12403d40078016 0xd403c87590e2a 0xc003800b0012 0x3e0008005001e)) (q (w 0x1ccc085874f0019 0x21c000854d06fe 0x24043878b0086 0x29ac04380350e82) (w 0x1c0058009001e 0xf2003c00b0de6 0xc245800111fa 0x82000c00b000e))) (q (q (w 0x3040ee899504b2 0x1ccc50f801d0022 0x1d5436c87410eb2 0x15ac3b685d50e9e) (w 0xb453580090cde 0xc00088bb0fd6 0x2c379800b000e 0x271400d800b0d9a)) (q (w 0x42ba85510003 0x2b2a001c02f0003 0x1db42ea80f9056a 0x3cc40a80050012) (w 0x4001854f000a 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h56 h59 h60 h61 h62 h67 h69 h73 h80 h95 h96 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2564744 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u73 Z1267 73),Z2230,Z3704⟩,⟨Z522,(R (R Z1469 u31 31) u61 61),Z2499,Z3909⟩,⟨(R u80 Z816 80),(R u34 Z1800 34),(R u128 Z2900 128),Z4083⟩,⟨(R (R Z1070 u69 69) u81 81),Z2039,Z3456,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z249,(R u18 Z1308 18),(R Z2297 u61 61),Z3763⟩,⟨Z568,(R u32 Z1502 32),Z2594,(R Z3938 u60 60)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1868,(R (R Z2964 u123 123) u125 125),Z4121⟩,⟨(R u82 Z1109 82),(R Z2086 u9 9),Z3517,(R u82 Z1109 82)⟩⟩,⟨⟨Z316,(R (R Z1366 u31 31) u59 59),(R u62 Z2337 62),Z3816⟩,⟨Z648,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2679,Z3972⟩,⟨(R (R Z967 u67 67) u81 81),(R u34 Z1918 34),(R Z3121 u123 123),(R Z4139 u60 60)⟩,⟨Z1158,(R u34 Z2131 34),Z3578,Z1158⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z1418 u60 60),(R u63 Z2390 63),Z3877⟩,⟨Z724,Z1754,Z2745,(R Z4032 u60 60)⟩,⟨(R u82 Z1011 82),Z1985,Z3324,(R u82 Z1011 82)⟩,⟨Z1214,Z2185,Z3632,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1274,Z2250,Z3722⟩,⟨(R Z536 u9 9),Z1478,Z2525,Z3918⟩,⟨(R (R u80 Z829 80) u96 96),(R u34 Z1811 34),Z2912,Z4104⟩,⟨(R u18 Z1077 18),Z2043,Z3464,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u82 Z1325 82),Z2307,Z3774⟩,⟨Z615,(R u62 Z1509 62),(R (R Z2620 u55 55) u59 59),Z3949⟩,⟨Z934,Z1880,(R Z2989 u60 60),Z4126⟩,⟨(R u82 Z1120 82),Z2093,Z3536,(R u82 Z1120 82)⟩⟩,⟨⟨Z320,(R Z1388 u95 95),(R u62 Z2343 62),Z3835⟩,⟨(R u73 Z656 73),(R u34 (R u1 Z1668 1) 34),Z2692,(R Z3977 u56 56)⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4145 u56 56)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2145 98),Z3591,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1429,(R u63 Z2398 63),Z3881⟩,⟨(R (R Z749 u16 16) u31 31),Z1766,(R (R Z2750 u119 119) u125 125),Z4040⟩,⟨Z1027,(R (R Z2005 u111 111) u119 119),Z3333,Z1027⟩,⟨Z1227,(R Z2196 u59 59),Z3641,Z1227⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1288,Z2256,Z3735⟩,⟨Z544,(R Z1494 u95 95),(R u34 (R u18 Z2551 18) 34),Z3928⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),(R (R Z2933 u59 59) u61 61),Z4108⟩,⟨(R u18 Z1088 18),Z2047,Z3489,(R u18 Z1088 18)⟩⟩,⟨⟨Z305,(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3792⟩,⟨Z622,(R u32 Z1514 32),Z2636,Z3955⟩,⟨Z940,(R (R Z1900 u69 69) u97 97),(R Z3016 u126 126),Z4130⟩,⟨Z1132,(R u73 Z2100 73),Z3543,Z1132⟩⟩,⟨⟨Z336,(R (R Z1392 u95 95) u123 123),Z2357,Z3848⟩,⟨Z671,(R u98 Z1735 98),Z2707,Z3993⟩,⟨(R u18 Z985 18),Z1958,(R u128 (R u127 Z3296 127) 128),(R Z4150 u60 60)⟩,⟨(R u32 Z1184 32),(R u98 Z2157 98),Z3596,(R u32 Z1184 32)⟩⟩,⟨⟨(R u73 Z455 73),(R Z1443 u96 96),Z2435,Z3885⟩,⟨(R (R Z776 u95 95) u111 111),Z1777,(R u62 Z2762 62),(R Z4046 u56 56)⟩,⟨Z1043,Z2011,Z3341,Z1043⟩,⟨Z1239,(R (R Z2217 u111 111) u123 123),Z3661,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u18 Z1299 18),Z2270,Z3756⟩,⟨(R u73 Z551 73),(R Z1498 u125 125),(R u98 (R u82 Z2577 82) 98),Z3932⟩,⟨(R u82 Z909 82),Z1852,Z2946,Z4115⟩,⟨Z1100,Z2065,Z3496,Z1100⟩⟩,⟨⟨Z309,Z1349,Z2331,Z3801⟩,⟨Z634,Z1534,(R (R Z2645 u119 119) u123 123),Z3964⟩,⟨Z952,(R u34 Z1906 34),(R u128 Z3114 128),Z4135⟩,⟨(R (R Z1153 u31 31) u55 55),(R u73 Z2109 73),Z3560,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u32 Z1399 32),(R Z2376 u126 126),Z3868⟩,⟨(R u80 Z709 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),(R Z4013 u60 60)⟩,⟨(R u82 Z1000 82),(R Z1979 u55 55),Z3318,(R Z4160 u60 60)⟩,⟨(R u32 Z1199 32),Z2170,Z3617,(R u32 Z1199 32)⟩⟩,⟨⟨Z512,Z1452,(R (R Z2461 u16 16) u64 64),Z3897⟩,⟨(R u80 Z808 80),(R (R Z1794 u67 67) u97 97),Z2789,Z4055⟩,⟨Z1051,Z2018,Z3447,Z1051⟩,⟨(R Z1259 u9 9),(R (R Z2222 u111 111) u123 123),Z3684,(R Z1259 u9 9)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1268,Z2236,Z3706⟩,⟨Z529,(R (R Z1470 u31 31) u61 61),Z2511,Z3912⟩,⟨(R u80 Z818 80),(R u34 Z1801 34),(R u128 Z2902 128),(R Z4095 u56 56)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2040,Z3460,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z261,(R u82 Z1316 82),(R Z2299 u61 61),Z3764⟩,⟨(R u80 Z604 80),(R u32 Z1503 32),(R (R Z2615 u55 55) u59 59),Z3940⟩,⟨Z917,Z1872,Z2965,(R Z4122 u60 60)⟩,⟨(R u82 Z1113 82),(R Z2088 u9 9),Z3521,(R u82 Z1113 82)⟩⟩,⟨⟨Z317,(R (R Z1367 u31 31) u59 59),(R u62 Z2339 62),Z3823⟩,⟨(R u73 Z650 73),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z2680,Z3973⟩,⟨(R (R Z969 u67 67) u81 81),(R u34 Z1924 34),(R u62 Z3195 62),Z4141⟩,⟨Z1167,(R u34 Z2132 34),Z3579,Z1167⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1423,(R u63 Z2392 63),Z3878⟩,⟨Z735,Z1763,(R (R Z2747 u119 119) u125 125),Z4034⟩,⟨Z1021,Z1988,Z3325,Z1021⟩,⟨Z1215,(R Z2191 u59 59),Z3633,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u73 Z1277 73),Z2252,Z3724⟩,⟨(R u73 Z539 73),Z1479,(R (R Z2537 u81 81) u97 97),Z3919⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1826 98),Z2920,Z4105⟩,⟨(R u18 Z1081 18),Z2044,Z3465,(R u18 Z1081 18)⟩⟩,⟨⟨Z300,(R u82 Z1328 82),(R (R Z2323 u111 111) u125 125),Z3786⟩,⟨Z618,(R u62 Z1510 62),Z2623,Z3950⟩,⟨Z935,Z1881,Z2994,Z4127⟩,⟨Z1126,(R u73 Z2094 73),Z3538,Z1126⟩⟩,⟨⟨Z323,(R (R Z1389 u95 95) u123 123),Z2344,Z3837⟩,⟨(R u73 Z657 73),(R u34 (R u1 Z1669 1) 34),Z2696,Z3978⟩,⟨(R u18 Z974 18),(R u98 Z1942 98),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4146 u56 56)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2148 98),Z3593,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1430,(R u63 Z2399 63),Z3882⟩,⟨(R u80 Z751 80),Z1768,(R (R Z2752 u119 119) u125 125),Z4041⟩,⟨Z1032,(R (R Z2008 u111 111) u119 119),Z3335,Z1032⟩,⟨(R Z1234 u96 96),Z2198,Z3642,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u18 Z1290 18),Z2257,Z3738⟩,⟨Z545,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3929⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),(R Z4110 u56 56)⟩,⟨(R u18 Z1089 18),Z2057,Z3491,(R u18 Z1089 18)⟩⟩,⟨⟨Z306,Z1341,(R (R Z2328 u111 111) u125 125),Z3793⟩,⟨Z628,(R u62 (R u32 Z1515 32) 62),(R (R Z2641 u119 119) u123 123),(R Z3957 u56 56)⟩,⟨Z941,(R (R Z1901 u69 69) u97 97),(R Z3017 u126 126),(R Z4131 u60 60)⟩,⟨Z1135,Z2102,Z3546,Z1135⟩⟩,⟨⟨Z346,(R (R Z1393 u95 95) u123 123),Z2359,Z3854⟩,⟨(R Z694 u16 16),(R u98 Z1736 98),Z2710,Z3997⟩,⟨(R u82 Z997 82),Z1962,(R u128 (R u127 Z3298 127) 128),(R Z4154 u56 56)⟩,⟨(R u32 Z1187 32),(R u98 Z2158 98),Z3613,(R u32 Z1187 32)⟩⟩,⟨⟨(R u73 Z486 73),(R Z1445 u96 96),(R (R Z2458 u16 16) u64 64),Z3886⟩,⟨(R u80 Z804 80),Z1778,(R Z2776 u56 56),(R Z4048 u60 60)⟩,⟨Z1044,Z2013,Z3385,Z1044⟩,⟨Z1242,(R Z2218 u111 111),Z3665,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u18 Z1302 18),Z2275,Z3758⟩,⟨(R u73 Z554 73),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3934⟩,⟨(R u82 Z910 82),Z1854,(R (R Z2959 u123 123) u125 125),Z4116⟩,⟨(R u82 Z1103 82),Z2067,Z3498,(R u82 Z1103 82)⟩⟩,⟨⟨Z310,Z1355,(R u62 Z2332 62),Z3803⟩,⟨(R Z643 u9 9),(R (R Z1552 u96 96) u126 126),(R (R Z2646 u119 119) u123 123),Z3969⟩,⟨Z961,(R u34 Z1910 34),(R u128 Z3115 128),Z4136⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 Z2119 34),Z3572,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z353,(R u32 Z1400 32),(R Z2381 u126 126),Z3873⟩,⟨(R u80 Z713 80),Z1746,(R (R Z2726 u55 55) u61 61),Z4024⟩,⟨(R u82 Z1007 82),(R Z1982 u55 55),Z3319,(R Z4162 u56 56)⟩,⟨(R Z1205 u56 56),Z2172,Z3618,(R Z1205 u56 56)⟩⟩,⟨⟨Z517,Z1453,(R u128 (R u80 Z2477 80) 128),Z3901⟩,⟨(R u80 Z810 80),(R (R Z1795 u67 67) u97 97),(R Z2804 u126 126),Z4056⟩,⟨Z1053,Z2020,Z3449,Z1053⟩,⟨(R Z1260 u9 9),Z2223,Z3686,(R Z1260 u9 9)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u73 Z1271 73),Z2241,Z3716⟩,⟨Z530,(R (R Z1471 u31 31) u61 61),Z2512,(R Z3914 u56 56)⟩,⟨(R u80 Z821 80),(R u34 Z1802 34),(R u128 Z2903 128),(R Z4099 u60 60)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2041,Z3462,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z287,(R u82 Z1319 82),(R Z2300 u61 61),Z3765⟩,⟨Z607,(R u62 (R u32 Z1504 32) 62),(R (R Z2616 u55 55) u59 59),Z3944⟩,⟨Z922,Z1875,(R u62 Z2971 62),Z4124⟩,⟨(R u82 Z1115 82),(R Z2089 u9 9),Z3524,(R u82 Z1115 82)⟩⟩,⟨⟨Z318,Z1370,(R u62 Z2341 62),Z3830⟩,⟨(R u73 Z651 73),(R u34 (R u1 Z1663 1) 34),Z2681,Z3975⟩,⟨Z970,(R u98 Z1932 98),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4142⟩,⟨(R Z1176 u95 95),(R u34 Z2134 34),Z3582,(R Z1176 u95 95)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1424,(R u63 Z2394 63),Z3879⟩,⟨(R (R Z747 u16 16) u31 31),Z1764,(R (R Z2748 u119 119) u125 125),Z4038⟩,⟨Z1023,Z1991,Z3327,Z1023⟩,⟨Z1218,(R Z2193 u59 59),Z3635,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u73 Z1280 73),Z2253,Z3726⟩,⟨(R u73 Z541 73),Z1481,(R (R Z2538 u81 81) u97 97),Z3920⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),Z2921,Z4106⟩,⟨(R u18 Z1083 18),Z2045,Z3467,(R u18 Z1083 18)⟩⟩,⟨⟨Z302,(R u82 Z1329 82),(R Z2324 u111 111),Z3787⟩,⟨Z620,(R u32 Z1512 32),Z2624,Z3951⟩,⟨Z936,Z1886,Z2995,Z4128⟩,⟨Z1129,Z2096,Z3540,Z1129⟩⟩,⟨⟨Z334,(R (R Z1390 u95 95) u123 123),(R u62 Z2345 62),Z3841⟩,⟨Z660,(R u34 Z1719 34),Z2699,(R Z3979 u60 60)⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4147⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2151 98),Z3594,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1436,(R u63 Z2401 63),Z3883⟩,⟨(R u80 Z752 80),Z1769,Z2753,Z4042⟩,⟨Z1038,(R (R Z2009 u111 111) u119 119),Z3337,Z1038⟩,⟨Z1235,Z2205,Z3644,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u18 Z1293 18),Z2258,Z3739⟩,⟨Z548,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3930⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),(R (R Z2935 u59 59) u61 61),(R Z4112 u60 60)⟩,⟨(R u18 Z1094 18),Z2059,Z3493,(R u18 Z1094 18)⟩⟩,⟨⟨Z307,Z1343,Z2329,Z3794⟩,⟨Z632,(R u62 (R u32 Z1516 32) 62),(R (R Z2642 u119 119) u123 123),(R Z3959 u60 60)⟩,⟨Z948,(R (R Z1903 u69 69) u97 97),(R u128 Z3109 128),Z4133⟩,⟨Z1141,(R u73 Z2103 73),Z3553,Z1141⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1394,Z2362,Z3861⟩,⟨(R Z695 u16 16),(R u98 Z1737 98),(R (R Z2721 u55 55) u61 61),Z4005⟩,⟨(R u82 Z998 82),Z1965,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R Z4156 u60 60)⟩,⟨(R u32 Z1190 32),(R u98 Z2160 98),Z3614,(R u32 Z1190 32)⟩⟩,⟨⟨(R u73 Z491 73),(R Z1446 u96 96),(R (R Z2459 u16 16) u64 64),Z3895⟩,⟨(R u80 Z805 80),Z1780,Z2782,Z4053⟩,⟨Z1046,Z2015,Z3424,Z1046⟩,⟨Z1248,(R (R Z2219 u111 111) u123 123),Z3670,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u18 Z1303 18),Z2276,Z3759⟩,⟨Z557,Z1500,(R u98 (R u82 Z2586 82) 98),Z3935⟩,⟨(R u82 Z912 82),Z1866,(R (R Z2960 u123 123) u125 125),Z4119⟩,⟨(R u82 Z1107 82),Z2070,Z3500,(R u82 Z1107 82)⟩⟩,⟨⟨Z314,(R (R Z1363 u31 31) u59 59),Z2333,Z3806⟩,⟨(R u73 Z645 73),(R u32 Z1617 32),Z2647,Z3970⟩,⟨(R (R Z964 u67 67) u81 81),(R u34 Z1916 34),(R u128 Z3116 128),(R Z4137 u56 56)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 Z2122 34),Z3574,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z386,(R u32 Z1406 32),(R u63 Z2385 63),Z3874⟩,⟨Z716,Z1751,Z2733,Z4025⟩,⟨(R u82 Z1009 82),(R Z1983 u55 55),Z3321,(R (R Z4163 u56 56) u60 60)⟩,⟨Z1211,Z2174,Z3619,Z1211⟩⟩,⟨⟨Z518,Z1455,(R u128 (R u80 Z2480 80) 128),Z3906⟩,⟨(R u80 Z812 80),(R (R Z1796 u67 67) u97 97),(R Z2805 u126 126),(R Z4061 u56 56)⟩,⟨Z1058,Z2026,Z3451,Z1058⟩,⟨Z1262,Z2224,Z3688,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u73 Z1273 73),(R Z2247 u60 60),Z3719⟩,⟨Z531,(R (R Z1473 u31 31) u61 61),Z2513,(R Z3916 u60 60)⟩,⟨(R (R u80 Z827 80) u96 96),(R u34 Z1810 34),(R Z2908 u119 119),Z4103⟩,⟨Z1076,Z2042,Z3463,Z1076⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1323 82),(R Z2302 u61 61),Z3773⟩,⟨(R u80 Z610 80),(R u62 Z1507 62),(R (R Z2619 u55 55) u59 59),Z3945⟩,⟨Z924,Z1877,(R u62 Z2972 62),Z4125⟩,⟨(R u82 Z1119 82),Z2091,Z3531,(R u82 Z1119 82)⟩⟩,⟨⟨Z319,Z1375,Z2342,Z3833⟩,⟨Z654,(R u34 (R u1 Z1666 1) 34),Z2682,Z3976⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4143⟩,⟨(R (R Z1177 u95 95) u119 119),(R u34 Z2137 34),Z3589,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1428,(R u63 Z2396 63),Z3880⟩,⟨(R (R Z748 u16 16) u31 31),Z1765,(R Z2749 u119 119),Z4039⟩,⟨Z1025,Z1997,Z3328,Z1025⟩,⟨Z1224,(R Z2195 u59 59),Z3639,Z1224⟩⟩⟩,⟨⟨⟨Z184,(R Z1283 u81 81),Z2254,Z3733⟩,⟨(R u73 Z542 73),Z1490,(R (R Z2539 u81 81) u97 97),Z3923⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2922,Z4107⟩,⟨(R u18 Z1087 18),Z2046,Z3488,(R u18 Z1087 18)⟩⟩,⟨⟨Z303,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3789⟩,⟨Z621,(R u62 (R u32 Z1513 32) 62),Z2630,Z3952⟩,⟨Z937,Z1892,Z3001,(R Z4129 u56 56)⟩,⟨Z1130,(R u73 Z2097 73),Z3542,Z1130⟩⟩,⟨⟨Z335,(R Z1391 u123 123),Z2356,Z3847⟩,⟨(R u73 Z663 73),(R u34 (R Z1729 u2 2) 34),Z2700,Z3983⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),(R u128 (R u127 Z3295 127) 128),(R Z4149 u60 60)⟩,⟨Z1182,(R u98 Z2154 98),Z3595,Z1182⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1440,(R u63 Z2402 63),Z3884⟩,⟨(R u80 Z755 80),Z1770,(R u62 Z2761 62),Z4045⟩,⟨Z1039,(R (R Z2010 u111 111) u119 119),Z3339,Z1039⟩,⟨Z1236,Z2211,Z3651,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u18 Z1297 18),Z2259,Z3741⟩,⟨(R u73 Z550 73),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3931⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z4114⟩,⟨(R u18 Z1095 18),Z2064,Z3495,(R u18 Z1095 18)⟩⟩,⟨⟨Z308,Z1344,Z2330,Z3800⟩,⟨Z633,Z1532,(R Z2643 u119 119),Z3961⟩,⟨Z950,Z1905,(R u128 Z3110 128),Z4134⟩,⟨(R (R Z1151 u31 31) u55 55),(R u73 Z2106 73),Z3559,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R u32 Z1395 32),Z2364,Z3866⟩,⟨(R u80 Z700 80),(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),(R Z4009 u56 56)⟩,⟨(R u82 Z999 82),Z1971,Z3317,(R Z4158 u56 56)⟩,⟨(R u32 Z1196 32),(R u98 Z2161 98),Z3615,(R u32 Z1196 32)⟩⟩,⟨⟨(R Z511 u66 66),Z1447,(R (R Z2460 u16 16) u64 64),Z3896⟩,⟨(R u80 Z807 80),Z1789,Z2783,Z4054⟩,⟨Z1048,Z2016,Z3445,Z1048⟩,⟨(R Z1256 u9 9),(R (R Z2221 u111 111) u123 123),Z3680,(R Z1256 u9 9)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u18 Z1306 18),Z2283,Z3762⟩,⟨Z565,(R u32 Z1501 32),(R u98 (R u82 Z2587 82) 98),(R Z3936 u56 56)⟩,⟨(R u82 Z914 82),Z1867,(R (R Z2961 u123 123) u125 125),(R Z4120 u56 56)⟩,⟨(R u82 Z1108 82),Z2076,Z3505,(R u82 Z1108 82)⟩⟩,⟨⟨Z315,(R (R Z1364 u31 31) u59 59),(R u62 Z2335 62),Z3813⟩,⟨Z647,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R Z2673 u56 56) u60 60),Z3971⟩,⟨(R (R Z966 u67 67) u81 81),(R u34 Z1917 34),Z3117,Z4138⟩,⟨Z1156,(R u34 Z2125 34),Z3575,Z1156⟩⟩,⟨⟨Z402,(R u32 Z1411 32),(R u63 Z2388 63),Z3875⟩,⟨Z722,Z1753,Z2736,(R Z4030 u56 56)⟩,⟨(R u82 Z1010 82),(R Z1984 u55 55),Z3323,(R Z4165 u60 60)⟩,⟨Z1212,Z2179,Z3620,Z1212⟩⟩,⟨⟨Z519,Z1464,Z2488,Z3908⟩,⟨(R u80 Z814 80),Z1799,(R u128 Z2899 128),(R Z4063 u60 60)⟩,⟨Z1064,Z2029,Z3452,Z1064⟩,⟨(R u73 Z1264 73),Z2228,Z3697,(R u73 Z1264 73)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
