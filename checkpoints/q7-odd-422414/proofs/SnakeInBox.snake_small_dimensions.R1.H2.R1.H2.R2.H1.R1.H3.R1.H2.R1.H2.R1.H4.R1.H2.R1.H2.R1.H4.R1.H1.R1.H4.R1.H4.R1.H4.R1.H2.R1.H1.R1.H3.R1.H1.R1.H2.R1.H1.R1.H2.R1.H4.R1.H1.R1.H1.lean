import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2564808 : Store4 := (node (node (node (node (node (lf 90119) (lf 26941189349415) (lf 1777753) (lf 3342663)) (node (lf 10537345173) (lf 170427993604118) (lf 53332555800609) (lf 3416479)) (node (lf 121506840682651) (lf 47834057990151) (lf 15906726093) (lf 10604027934)) (node (lf 56628003282983) (lf 6510207053) (lf 3277079) (lf 133054732320846))) (node (node (lf 5033287691) (lf 3288719405) (lf 119311374549144) (lf 3539287)) (node (lf 10671562903) (lf 1414163272302936090) (lf 893029) (lf 9664225296)) (node (lf 10551960966121102983182) (lf 860233) (lf 133605898215603) (lf 16241279011)) (node (lf 3288670247) (lf 14430150867) (lf 3244321) (lf 15435874400))) (node (node (lf 25840603750407) (lf 63225878454323) (lf 1810525) (lf 3342691)) (node (lf 119309428007049) (lf 4094124077) (lf 127558852591782) (lf 10201096216)) (node (lf 2214846489) (lf 99740291233316286277107722) (lf 206715971502168) (lf 117659958689846)) (node (lf 58827026571307) (lf 6241820693) (lf 3162419) (lf 58827026571307))) (node (node (lf 792721505079378060) (lf 4094074931) (lf 121510666338508) (lf 3285391)) (node (lf 10404369013426366930954) (lf 614467) (lf 1630362445917274154) (lf 117658213859356)) (node (lf 88521223381137) (lf 7315628109) (lf 3227907) (lf 128655343566906)) (node (lf 7315234859) (lf 52232775720983) (lf 3350935) (lf 7315234859)))) (node (node (node (lf 1543626759) (lf 1360113478899417126) (lf 6510288983) (lf 3342667)) (node (lf 117108525703317) (lf 828762948696850582) (lf 1859683) (lf 3383707)) (node (lf 121508719730829) (lf 118211393167559) (lf 1067481769849749676) (lf 133051511095326)) (node (lf 56628003266567) (lf 6510157841) (lf 3244315) (lf 15369683030))) (node (node (lf 9887797121270329483274) (lf 3288670225) (lf 12765570287955625001034) (lf 3490139)) (node (lf 118208171548823) (lf 102816351084699) (lf 1941733) (lf 9664462864)) (node (lf 88521357615247) (lf 14564270279) (lf 133605831098546) (lf 113261375242286)) (node (lf 12416524455) (lf 133605361377491) (lf 3260709) (lf 15436914790))) (node (node (lf 81605370651179753903570950) (lf 11289920815357093109794) (lf 53332555816989) (lf 3457383)) (node (lf 7969822186296669536392) (lf 499757) (lf 7047274537) (lf 10201333784)) (node (lf 2214830105) (lf 129207314800843) (lf 7852630109) (lf 15369420854)) (node (lf 58827026554891) (lf 16443416787) (lf 3359031) (lf 58827026554891))) (node (node (lf 1466517) (lf 12416622771) (lf 6510338139) (lf 3424627)) (node (lf 12550643867) (lf 696397) (lf 130307900334251) (lf 126454307012636)) (node (lf 417827) (lf 15906480269) (lf 3326211) (lf 14630469699)) (node (lf 7315365933) (lf 12617996333166656897046) (lf 3473729) (lf 7315365933)))) (node (node (node (lf 4764917767) (lf 97318524510375) (lf 6510288981) (lf 3342673)) (node (lf 30238650343447) (lf 101717107875993) (lf 106994141370980030466244642) (lf 3506559)) (node (lf 8117414155484147122316) (lf 117661570236615) (lf 15839592624) (lf 548899)) (node (lf 100617059377319) (lf 63227757764691) (lf 3490077) (lf 14630518874))) (node (node (lf 112161730035853) (lf 97318524493969) (lf 121510733439179) (lf 3408225)) (node (lf 14429905047) (lf 846779546229620890) (lf 1612345848116297798) (lf 128652524994576)) (node (lf 87971601793174) (lf 15638012041) (lf 7852679221) (lf 11677769774)) (node (lf 11879653513) (lf 1089990970954121427) (lf 3211559) (lf 16242221170))) (node (node (lf 113811198828687) (lf 12550840499) (lf 6510321749) (lf 3342697)) (node (lf 32437673631771) (lf 103916332548268) (lf 1049465172316979368) (lf 128653061865496)) (node (lf 2214797329) (lf 128657491869899) (lf 208914994790492) (lf 12482797626)) (node (lf 129204361732267) (lf 14564368533) (lf 3506487) (lf 129204361732267))) (node (node (lf 1728663) (lf 12416622741) (lf 6376087639) (lf 3424633)) (node (lf 14698143899) (lf 1876169) (lf 129758144512170) (lf 95668115193886)) (node (lf 1482921) (lf 5302214671) (lf 3482023) (lf 16241279043)) (node (lf 11611234445) (lf 119311441649815) (lf 3178821) (lf 11611234445)))) (node (node (node (lf 109962438312073) (lf 96768768688270) (lf 6510288921) (lf 3342675)) (node (lf 47830836371463) (lf 33539064422427) (lf 133056612303075) (lf 86871082516496)) (node (lf 18144022454287) (lf 598087) (lf 1666395641519816786) (lf 786467)) (node (lf 100067236446375) (lf 12470512451469814947906) (lf 3440927) (lf 128657491050586))) (node (node (lf 43432789811215) (lf 11879653521) (lf 990912328639266970) (lf 3539297)) (node (lf 10330573015638421454856) (lf 4094124077) (lf 128108608413863) (lf 10200834072)) (node (lf 1318945) (lf 58829979639883) (lf 958517) (lf 133052584837166)) (node (lf 15637749897) (lf 5704933397) (lf 3440943) (lf 15637749897))) (node (node (lf 2214731791) (lf 133603213631667) (lf 6510321693) (lf 3457387)) (node (lf 50029859659787) (lf 21475328032) (lf 59930564976683) (lf 100066027552796)) (node (lf 87046200935750735069642768) (lf 7315497035) (lf 3129438) (lf 12483035194)) (node (lf 128654538801323) (lf 1761367) (lf 3440955) (lf 128654538801323))) (node (node (lf 945853788618670228) (lf 1499191) (lf 6376054815) (lf 3187075)) (node (lf 33537319477275) (lf 1630279) (lf 1941613) (lf 113260301500446)) (node (lf 1876149) (lf 13893189830) (lf 3178765) (lf 13825253454)) (node (lf 12684992653) (lf 118761685926038) (lf 3293509) (lf 12684992653))))) (node (node (node (node (lf 1161964990027087878) (lf 26941189349391) (lf 53332287348821) (lf 3162443)) (node (lf 14295441557) (lf 1396146124410372118) (lf 6510321697) (lf 3441021)) (node (lf 121508719730843) (lf 56630151012359) (lf 15906726061) (lf 15369224222)) (node (lf 56628540153895) (lf 6510207049) (lf 3375385) (lf 119861129461846))) (node (node (lf 2885902347) (lf 3288719401) (lf 119311240331416) (lf 3359067)) (node (lf 12282175639) (lf 1414162721943142426) (lf 958565) (lf 113259361976336)) (node (lf 10551960966121102950414) (lf 598025) (lf 134156727894226) (lf 100067235512366)) (node (lf 3288670217) (lf 133605361361107) (lf 3178789) (lf 15704342624))) (node (node (lf 43432789794823) (lf 63225878470707) (lf 53332555817045) (lf 3359079)) (node (lf 6789122479188201341064) (lf 4094124061) (lf 127008761233574) (lf 113259898847256)) (node (lf 53328528793625) (lf 120410416455883) (lf 25233883240) (lf 119858981978166)) (node (lf 58827831877675) (lf 7852433429) (lf 3277107) (lf 58827831877675))) (node (node (lf 792721505079378056) (lf 7852171315) (lf 121510666338460) (lf 3482023)) (node (lf 10671595675) (lf 680003) (lf 13355929156955920744490) (lf 119857237147676)) (node (lf 88521156264080) (lf 14832738507) (lf 3260675) (lf 133053390143546)) (node (lf 4094042157) (lf 52232641470487) (lf 3375425) (lf 4094042157)))) (node (node (node (lf 2617368583) (lf 1360113478899417102) (lf 53332287348761) (lf 3457359)) (node (lf 954862087519273109) (lf 101167352037526) (lf 63229100089443) (lf 3408255)) (node (lf 6936696433977169445004) (lf 127007486189767) (lf 1941737) (lf 11677319203)) (node (lf 56628540137479) (lf 1513262256455483408) (lf 3277083) (lf 126458199326806))) (node (node (lf 95118293082253) (lf 11215841098488869093392) (lf 12765570287955625000986) (lf 3244381)) (node (lf 118209782161559) (lf 103366643826858) (lf 2007269) (lf 9664503824)) (node (lf 88521357582479) (lf 15638012103) (lf 2007157) (lf 117659421818926)) (node (lf 11342766217) (lf 14698602707) (lf 3309861) (lf 15704342629))) (node (node (lf 96217938927759) (lf 102816619602099) (lf 6241869909) (lf 3506535)) (node (lf 7969822190145161576584) (lf 499741) (lf 13282128667113555558440) (lf 10201374744)) (node (lf 2214830097) (lf 119860593524939) (lf 7852630077) (lf 126456051843126)) (node (lf 90067113590792198824411146) (lf 14295916693) (lf 3408183) (lf 90067113590792198824411146))) (node (node (lf 1728661) (lf 12685058227) (lf 6510338135) (lf 3252619)) (node (lf 14698127515) (lf 11953940565911115726914) (lf 130307900137643) (lf 128653330300956)) (node (lf 811043) (lf 1062970472097464460) (lf 3350935) (lf 786499)) (node (lf 7315234829) (lf 12617996333166656798742) (lf 3506497) (lf 7315234829)))) (node (node (node (lf 92919001391241) (lf 97318524510351) (lf 53332287332377) (lf 3162451)) (node (lf 47830836387863) (lf 101716906541208) (lf 133606435250403) (lf 3539327)) (node (lf 8117414157133615890572) (lf 126457663258823) (lf 1990771) (lf 13825064995)) (node (lf 127005338443943) (lf 63228026200147) (lf 3522845) (lf 14630559834))) (node (node (lf 1171471) (lf 11879702697) (lf 121510733373595) (lf 3440993)) (node (lf 118209782210711) (lf 102816283967642) (lf 1612345848116297766) (lf 133050571571216)) (node (lf 87971601793166) (lf 1663051) (lf 7852679253) (lf 15369355310)) (node (lf 15637815465) (lf 1744981) (lf 3162411) (lf 128658296356966))) (node (node (lf 113260302041231) (lf 133603213615283) (lf 53332555767837) (lf 3359083)) (node (lf 50029859676187) (lf 103915929829532) (lf 1925227) (lf 133051108442136)) (node (lf 53328528744465) (lf 1679437) (lf 208914994790460) (lf 113262180548666)) (node (lf 129205167038635) (lf 16443482325) (lf 3522871) (lf 129205167038635))) (node (node (lf 1466523) (lf 16443187381) (lf 6376087631) (lf 3449251)) (node (lf 120409073901723) (lf 1745101) (lf 1062978719843958954) (lf 100066161770526)) (node (lf 1876137) (lf 43435743043599) (lf 3514795) (lf 117661569302606)) (node (lf 15906218155) (lf 118211661586583) (lf 3195205) (lf 15906218155)))) (node (node (node (lf 1006739467) (lf 96768768655502) (lf 119311441764505) (lf 3359063)) (node (lf 47832447049751) (lf 32439015923739) (lf 1876069) (lf 95667175669776)) (node (lf 18144022421519) (lf 5973286983) (lf 1666395641519816754) (lf 1876003)) (node (lf 126455515512999) (lf 12470512453668838203458) (lf 3473695) (lf 133055537627226))) (node (node (lf 25840603750411) (lf 1466419) (lf 120960977617050) (lf 3162467)) (node (lf 119307817394325) (lf 4094124061) (lf 127008828350631) (lf 95667712540696)) (node (lf 18144022470681) (lf 50033081278475) (lf 134706483601589) (lf 102266795671606)) (node (lf 8560118009301034123400) (lf 6241853525) (lf 3457327) (lf 8560118009301034123400))) (node (node (lf 79724190736521) (lf 16308953267) (lf 105180088500219139439820828) (lf 3539307)) (node (lf 50031738740763) (lf 175925887369248) (lf 58830516477995) (lf 102265050841116)) (node (lf 88521357631641) (lf 761933) (lf 3162371) (lf 12483076154)) (node (lf 128655344107691) (lf 52232775721043) (lf 3473723) (lf 128655344107691))) (node (node (lf 46732801187861) (lf 30239992635415) (lf 6375989279) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 47834058006599) (lf 7315742797) (lf 117658348077086)) (node (lf 125356406571176) (lf 113813011087502) (lf 3211535) (lf 15369617486)) (node (lf 15906349229) (lf 972895731106496662) (lf 3342661) (lf 15906349229))))) (node (node (node (node (lf 1006706695) (lf 26941189316623) (lf 5973401685) (lf 3244363)) (node (lf 12147990677) (lf 101167352135846) (lf 6510288929) (lf 3539325)) (node (lf 103914654638229) (lf 56630687883271) (lf 130307900154029) (lf 126454441230366)) (node (lf 30239724199943) (lf 6510206993) (lf 3490073) (lf 14362083414))) (node (node (lf 5033385995) (lf 3288719377) (lf 1794139) (lf 3391835)) (node (lf 14429659287) (lf 103916399648939) (lf 1876195) (lf 117657408552976)) (node (lf 10551960965571011592206) (lf 7047159881) (lf 134156727894194) (lf 102266258800686)) (node (lf 7046832169) (lf 14698586323) (lf 3195173) (lf 16241279072))) (node (node (lf 43433863536647) (lf 11289668611578937106466) (lf 53332555817037) (lf 3408231)) (node (lf 7969714099905612644488) (lf 4094074909) (lf 1908841) (lf 117657945423896)) (node (lf 2214846481) (lf 129206509478091) (lf 25233883224) (lf 12214599734)) (node (lf 32438747488267) (lf 14564368595) (lf 3309875) (lf 32438747488267))) (node (node (lf 792721505079361672) (lf 4094074901) (lf 121510666272924) (lf 3359091)) (node (lf 102815008792731) (lf 811075) (lf 1630361895557480490) (lf 10469769244)) (node (lf 319523) (lf 15906480331) (lf 3285391) (lf 13825065027)) (node (lf 3288702989) (lf 47834326425623) (lf 3408193) (lf 3288702989)))) (node (node (node (lf 4764852231) (lf 1360113478899384334) (lf 5973401673) (lf 3490127)) (node (lf 1237015) (lf 100617260679318) (lf 106993846205060452603936802) (lf 3441023)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 1941681) (lf 12214255651)) (node (lf 88859811084653856798556166) (lf 1728595) (lf 3293467) (lf 128657222615126))) (node (node (lf 112710479126669) (lf 97318524526737) (lf 12765570287955624935450) (lf 3318163)) (node (lf 12282224791) (lf 103366643826842) (lf 1892455) (lf 15369109520)) (node (lf 87421577519247) (lf 13490512009) (lf 958579) (lf 119858445107246)) (node (lf 15637749927) (lf 16309215443) (lf 3326245) (lf 15705350250))) (node (node (lf 113810124972175) (lf 12282405043) (lf 6241869901) (lf 3211625)) (node (lf 1269787) (lf 103916399665309) (lf 15638257865) (lf 15369175064)) (node (lf 53328528777233) (lf 128656686547147) (lf 7852499005) (lf 128655075131446)) (node (lf 90068884532266470469812234) (lf 14832836821) (lf 3424567) (lf 90068884532266470469812234))) (node (node (lf 1269911) (lf 16443154611) (lf 6510338127) (lf 3375481)) (node (lf 120409073885339) (lf 1679561) (lf 129207851638955) (lf 133051376877596)) (node (lf 10773348927599370633250) (lf 1695823) (lf 3416479) (lf 1876035)) (node (lf 11879686315) (lf 12617996332616565440534) (lf 3522881) (lf 11879686315)))) (node (node (node (lf 110511187435657) (lf 96218744414351) (lf 6510288969) (lf 3277139)) (node (lf 47832447000599) (lf 1531963) (lf 128658297356515) (lf 83572547584016)) (node (lf 1302559) (lf 126458200129735) (lf 64329148555315) (lf 14362001443)) (node (lf 127005875314855) (lf 63228026216531) (lf 3359007) (lf 15369715802))) (node (node (lf 25839664226315) (lf 11879702673) (lf 120410684874907) (lf 3490145)) (node (lf 1253401) (lf 1548349) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 87971601760398) (lf 50033081294923) (lf 7852679221) (lf 126455514972206)) (node (lf 12416524425) (lf 5973385299) (lf 3309867) (lf 133056342933606))) (node (node (lf 113261375783055) (lf 16308936883) (lf 6510321741) (lf 3391851)) (node (lf 50031738724379) (lf 4094042145) (lf 59930565173323) (lf 86871887822876)) (node (lf 6509830169) (lf 630859) (lf 208914994659388) (lf 117660227125306)) (node (lf 129205167055019) (lf 16443416725) (lf 3359035) (lf 129205167055019))) (node (node (lf 1728667) (lf 12685058197) (lf 6376087583) (lf 3506553)) (node (lf 14698373275) (lf 1876181) (lf 129758144315562) (lf 102265185058846)) (node (lf 1482925) (lf 12322848423038629232654) (lf 3547567) (lf 119860592590926)) (node (lf 12685025453) (lf 118761685926086) (lf 3227973) (lf 12685025453)))) (node (node (node (lf 1812062219) (lf 96218677297294) (lf 119311441666201) (lf 3424599)) (node (lf 47832446984199) (lf 1414163272303001642) (lf 827491) (lf 100065222246416)) (node (lf 17044242358287) (lf 7047028807) (lf 1666395641519685682) (lf 15435874339)) (node (lf 126456052383911) (lf 120410953392339) (lf 3490079) (lf 827488))) (node (node (lf 43432789794827) (lf 32439284441139) (lf 120960977551514) (lf 3228003)) (node (lf 119309428007061) (lf 499771) (lf 127558852821190) (lf 100065759117336)) (node (lf 2214846493) (lf 58829979607051) (lf 134705476960436) (lf 12214362166)) (node (lf 1400875) (lf 7852466261) (lf 3522863) (lf 1400875))) (node (node (lf 97316511015049) (lf 16308986035) (lf 121510733455517) (lf 3244397)) (node (lf 50031738707979) (lf 21475229728) (lf 1630362445917470794) (lf 10469531676)) (node (lf 88521357631633) (lf 893005) (lf 3187075) (lf 15369453626)) (node (lf 1417261) (lf 48934106587207) (lf 3506491) (lf 1417261))) (node (node (lf 1243039680132481045) (lf 170427993702438) (lf 53332690051161) (lf 3375485)) (node (lf 85837127663781805736280076) (lf 56630687899719) (lf 7315742765) (lf 119857371365406)) (node (lf 1368103) (lf 13893189774) (lf 3178773) (lf 126457662455886)) (node (lf 8707709976289488486540) (lf 118761685827734) (lf 3162439) (lf 8707709976289488486540))))) (node (node (node (node (lf 2617319431) (lf 25841409253391) (lf 53332287348809) (lf 3293515)) (node (lf 99516339658901) (lf 101167352135830) (lf 12986944728738600517664) (lf 3359103)) (node (lf 121508719763613) (lf 98531217785703672605851654) (lf 15906480301) (lf 128653464518686)) (node (lf 56628540203047) (lf 6510190609) (lf 3522841) (lf 14362124374))) (node (node (lf 5033517067) (lf 3288702993) (lf 51133398278219) (lf 3440987)) (node (lf 100615985504407) (lf 103916399583387) (lf 1908965) (lf 119856431841296)) (node (lf 88521357615255) (lf 7047028745) (lf 134156727763122) (lf 11677491246)) (node (lf 11879653543) (lf 16309199059) (lf 3227941) (lf 15435874405))) (node (node (lf 43433863667727) (lf 11289920813158069854242) (lf 6510321755) (lf 3424615)) (node (lf 7969822190145161576596) (lf 499765) (lf 7047274569) (lf 119856968712216)) (node (lf 6509830175) (lf 129207314784459) (lf 25233784920) (lf 12214640694)) (node (lf 58827831894059) (lf 14832804051) (lf 3326259) (lf 58827831894059))) (node (node (lf 1269909) (lf 7852236853) (lf 121510263619740) (lf 3391859)) (node (lf 120407194837147) (lf 598083) (lf 130307900334283) (lf 15369207836)) (node (lf 352291) (lf 15906611405) (lf 3293443) (lf 14362001475)) (node (lf 7315267629) (lf 12617996333166656897094) (lf 3440961) (lf 7315267629)))) (node (node (node (lf 2617434119) (lf 1360112928808026126) (lf 5973401625) (lf 3211601)) (node (lf 17044108140551) (lf 101717107974297) (lf 106994141352965631956762658) (lf 3473791)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 1908913) (lf 12482723875)) (node (lf 88859811120682653817520134) (lf 50033618231379) (lf 3391773) (lf 133055269191766))) (node (node (lf 112711552868493) (lf 11879702701) (lf 12765570287405265141786) (lf 3375457)) (node (lf 14429708439) (lf 103366643761306) (lf 57731273482279) (lf 126453501706256)) (node (lf 720663361889681550) (lf 15638143177) (lf 7852679253) (lf 11677728814)) (node (lf 12416589993) (lf 16309248211) (lf 3162407) (lf 16241279077))) (node (node (lf 113811198713999) (lf 133602945179827) (lf 6241869853) (lf 3228009)) (node (lf 17044376608779) (lf 103916399599773) (lf 15638257833) (lf 126454038577176)) (node (lf 6509830173) (lf 128657491853515) (lf 7315628093) (lf 133053121708086)) (node (lf 102816082665643) (lf 16443449557) (lf 3473719) (lf 102816082665643))) (node (node (lf 1466519) (lf 12685090997) (lf 6510338079) (lf 3408249)) (node (lf 12550660251) (lf 1745097) (lf 129758144512202) (lf 10603487262)) (node (lf 1417385) (lf 5302214727) (lf 3449251) (lf 15704342595)) (node (lf 12684992683) (lf 119311441748167) (lf 3547567) (lf 12684992683)))) (node (node (node (lf 109962438246537) (lf 96768768688294) (lf 53332287234073) (lf 3293523)) (node (lf 30238650327047) (lf 33539064487963) (lf 133056343867619) (lf 85771570872336)) (node (lf 18144022454295) (lf 1646665) (lf 64329148424243) (lf 14630469667)) (node (lf 127005875364007) (lf 12470404365078758056002) (lf 3408159) (lf 126458467762266))) (node (node (lf 25839664226311) (lf 11879686289) (lf 120960977617098) (lf 3514795)) (node (lf 10330573015638421454868) (lf 4094124085) (lf 1612345298024710182) (lf 86871619387416)) (node (lf 87421510402190) (lf 58829979623499) (lf 958549) (lf 128654538260526)) (node (lf 15637881001) (lf 6241820755) (lf 3359023) (lf 133056611369066))) (node (node (lf 1187857) (lf 12550856883) (lf 53332555702301) (lf 3441003)) (node (lf 32437673615371) (lf 21475328048) (lf 59930565173291) (lf 95667980976156)) (node (lf 6509830161) (lf 6241755211) (lf 208914457788476) (lf 119859250413626)) (node (lf 102266259734699) (lf 9003002018649834406036) (lf 3391803) (lf 102266259734699))) (node (node (lf 1728691) (lf 16443220149) (lf 6376054863) (lf 3539321)) (node (lf 1286173) (lf 125358554317000) (lf 129207784521898) (lf 10603749406)) (node (lf 1876141) (lf 113813078204559) (lf 3383707) (lf 13825212494)) (node (lf 15906250925) (lf 972895731106496662) (lf 3260741) (lf 15906250925)))) (node (node (node (lf 2885804043) (lf 1450033) (lf 119311374647496) (lf 3490135)) (node (lf 10256632915856673923078) (lf 1414163272303001626) (lf 860261) (lf 102264245534736)) (node (lf 10551960966121102983190) (lf 729161) (lf 1666395090623021106) (lf 15704342563)) (node (lf 1384489) (lf 133605092925651) (lf 3522847) (lf 1876064))) (node (node (lf 43433863536651) (lf 63225610018867) (lf 120410617757850) (lf 3309923)) (node (lf 119309428072601) (lf 4094124085) (lf 127558852821158) (lf 102264782405656)) (node (lf 53328528793629) (lf 99740291179273090748661770) (lf 7852597337) (lf 113261912113206)) (node (lf 32438747504683) (lf 7852499029) (lf 3211569) (lf 32438747504683))) (node (node (lf 792713258540826760) (lf 1482805) (lf 121510733389981) (lf 3309933)) (node (lf 10404368998033204142090) (lf 581699) (lf 1630362445917470762) (lf 113260167282716)) (node (lf 88521357598865) (lf 630797) (lf 3195139) (lf 126456320278586)) (node (lf 3288703019) (lf 48934106587159) (lf 3522875) (lf 3288703019))) (node (node (lf 1243039680132513813) (lf 170427993702422) (lf 6510321753) (lf 3391869)) (node (lf 85837127663781805736230924) (lf 56630687948871) (lf 13429720636300764741676) (lf 10603986974)) (node (lf 30239724216359) (lf 13893157006) (lf 3277077) (lf 128656685744206)) (node (lf 1433647) (lf 118211594469526) (lf 3211591) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190a3dcc3a907e9 0x1a242ca46438d12 0x16e23ddc5e30b2b 0x1a242f145b98ce6) (w 0x1efe06d811e8f7b 0x17b23e0c06d0559 0x15cc2f545ed8aea 0xab23e1c59d05ba)) (q (w 0x19cc33847c5819a 0x1d623e4c5e70f8f 0x124c25e47cb81b6 0x1f3e20e82f68f9b) (w 0x18ca3e8c6890b6d 0x15623e9c6710ce6 0x16742b987d58d22 0x15623ecc1230faf))) (q (q (w 0x19b43edc5770d0e 0x1f7e344866c8fbb 0x1a1a3f0c6890c5d 0x1f8e2ac862f0d12) (w 0x16aa2eac6890ba9 0xbac0b685f90c5a 0x1f9e3ee85448fcb 0x1fa62a287c905b9)) (q (w 0x12dc3f5c5710c91 0x1fbe3de85b68fdb 0x10da3efc7df0b91 0x1f742a147f18692) (w 0x1fd617c83788fe7 0x10da3fbc30f06f1 0x1cc21d47f98752 0x14a425d828c8ff7)))) (q (q (q (w 0x15cc33a47fd84b6 0x20061a2837c8fff 0x872401c5750b3d 0x61c104480583aa) (w 0x202612c8286900f 0x4ca405c2590555 0xab2406c13500da 0xdfa407c25d01de)) (q (w 0x204617c869f009a 0x204e234846b0f05 0x1e4240ac0f10875 0x204e409878508e2) (w 0x51c40bc0db0241 0x13040db82849033 0x11bc37e481b832a 0x11d437f481d88d2))) (q (q (w 0x82a40fc81d0f22 0x5143544821838e 0x19e42e04823828e 0x5b412385a30b83) (w 0x209e0598136904b 0x20a619584b909a1 0x14f2415c2bd05ad 0xad43e2482d84e6)) (q (w 0x166c16c81210f8b 0x16ec2bb85710bc6 0x24409145b78b6e 0x17542f1482f8286) (w 0x1b7c1a486ea9063 0x19ac2fa48338dc6 0x116e22d82eb0c56 0x18c22fac197097d))))) (q (q (q (q (w 0x4c2315c67f0d02 0x20d6378872b0152 0x1cfa41bc0510265 0x19f241cc72300a2) (w 0x18dc31a483b8aee 0x182a41fc5eb107b 0x18dc306460b8cc6 0x21062b785cc8c1b)) (q (w 0x210e33f86810bc9 0x11c437e484585b6 0x21263448622908f 0x15cc2ee484b8c5e) (w 0x213e34085d6909b 0x1d5a426c84d0c51 0x19f2428c0e901d6 0x1a342ac48539092))) (q (q (w 0x1f3e20d87ce90ab 0x215e39680510ee9 0x83442cc5710b75 0x11dc3c245e98bd2) (w 0x144397485b88da 0x144395485d8eee 0x217642e846b0ee6 0x217e395846b0e5d)) (q (w 0x218637c84790ee5 0x218423d84770df5 0x1e7c234879490c3 0x219634485c890c7) (w 0x1512433c7df0501 0x1f242a247ff8ffe 0x21ae43285e290d3 0x8ec14f486d8502)))) (q (q (q (w 0x21c6339861c90df 0x19b4439c6890c35 0x21de420859890eb 0x15642dd86630d1d) (w 0x16f243cc20d0b77 0x1ffc30f45bd8aea 0x21ee0cb828c8fff 0x21f63a284090e81)) (q (w 0x167243fc6810cfd 0x15942e145738ae6 0x5ea2b2c5a90492 0x17c4175459d8f12) (w 0x5b42b585ac8b53 0xabc03982aa8ad7 0x4c23c4c1cf0b5b 0x220e07788818142))) (q (q (w 0x221623c846b0dfd 0x1294443c4ab0a49 0x222e41f82da9113 0x22363ac846b0ea9) (w 0x13d2447c3ab07f1 0x14409b489183aa 0x225633685449127 0x4c244bc49309e1)) (q (w 0x1a04312489981e2 0x227624985289137 0xdfa44fc30f06fd 0x182c2cd48a18612) (w 0x64c26784c09147 0x16e62dc85cc914b 0x1e0a423c8470df5 0x211e423847908ea)))))) (q (q (q (q (q (w 0x156416d87bd0d0d 0x1b5a453c2cb0f7b 0x1f0c09148a98596 0x1e1423786fa8f87) (w 0x11bc3824885910a 0x122c38348ab8f42 0x1e8a457c709115b 0x11bc3d288b18916)) (q (w 0x11bc3cf48b3915e 0x12ac29148b58e06 0x141c28848b7894a 0x22e61d083f88a0f) (w 0x18dc34848bb8836 0x28c12b82868d23 0x22fe204872a917b 0x2306372844f0f21))) (q (q (w 0x230e0f781fb09e9 0xa82329c6890ca5 0xb72462c2c3038e 0x17a416e48c7844a) (w 0x19cc33445e9844a 0x1992464c5d90cd3 0x56c09848cb8d12 0x1a9a467c0a9119b)) (q (w 0x215c02681870bd2 0xcc23684690eea 0x234642182d890af 0x235616588d38aaa) (w 0x61c2f448d788b2 0x235e0a788d691b3 0x4c241dc83b0cc9 0x175433648db81c6)))) (q (q (q (w 0x15542b7868291bb 0x12a428448df8ce2 0x9a413782ac8a13 0x238e43f866e91c3) (w 0xa7a472c5e305b1 0x17a2473c2d91062 0xacc3aa48e982ae 0x23b62dc820e91d7)) (q (w 0x23be3bb84730f21 0x168c478c6790ab5 0x724479c16d0006 0x13142a148f58382) (w 0x23e6297854491ef 0x1d4c37a804d0d3d 0x23f620c854491f7 0x199a47fc2b50559))) (q (q (w 0xf8413f49018d02 0x15b433685cb0a8a 0xf8633286670aee 0xf6c13f87df0a89) (w 0xf6e1f0851d07c6 0xb6a1f0c1c7041d 0xaf41f1c20b0fde 0x156c001456d844a)) (q (w 0x14b428e455b8aba 0xa043ef85468abb 0x199e0f681da8ccb 0xa823efc3c708cd) (w 0x20c616c87ef9062 0x14b423688d70dbd 0x1e9423687809207 0x1d14236873e920b))))) (q (q (q (q (w 0x11a42368774920f 0xbe41fb48ef91de 0x242e12182a29213 0x15522bac5750bbd) (w 0x12da2efc4590586 0x129424b490d830e 0x243e2ea867c892f 0x15c42e74911853e)) (q (w 0xb0c48885548ae3 0x90c07188c10dca 0x33440f80ef0eb2 0x24461a4837c8b9f) (w 0x1dca1edc52d07b5 0xd24489c77708d6 0x1be248ac85b1026 0x1bfa48bc46d08de))) (q (q (w 0x245e48b877708f6 0x239a48cc81f0692 0x1b2248dc2430576 0x1bca48ec6b708de) (w 0x10fa48fc74508de 0x216c489492181e2 0x3d41d5843e9227 0x249603881309247)) (q (w 0x21ae16c886b04fd 0xfde3e780a507ed 0x249e397846f0de1 0x1c1a494c0f50875) (w 0x1962495c7a308de 0x13942ed86598cc6 0x1e943ac81c71216 0x7bc0fa82188cc7)))) (q (q (q (w 0x24be0d38218925b 0x12dc13e85710c91 0x1926121829e8ae3 0xa7232ac6810ca9) (w 0x173413e49318aea 0x11a43ac456f8ade 0x3c407785cd8eae 0x1e8423487969267)) (q (w 0x1e8c2348798926b 0x184e33c8612926f 0x19e430149398be2 0x24ee1a4843e8c07) (w 0x12f249ec17d0501 0xc241fe493f8616 0x250e13982929283 0x191a4a2c3a9087d))) (q (q (w 0x6a414349478ce6 0xf3417b49498336 0x2536028837c9297 0x4da4a7c3631029) (w 0x1b421d495181e2 0x2556296889492a7 0x12fa4abc16f0525 0x6a40cd49598332)) (q (w 0x25764a4828c92b7 0x2586098895f80e6 0x19f42ab4963815a 0x23c42f845778aee) (w 0x23ca2f8c2eb0006 0x9dc29e48f1847a 0x259e244852492cb 0xaca4b4c2590519))))))) (q (q (q (q (q (q (w 0x11dc395496b84b2 0x129424a496d8e52 0x1ca4236872e892b 0x222e445848692df) (w 0x118e23182f308c9 0x148a4b8c3a907f1 0xe8c21d897387a6 0x25de1a4837892eb)) (q (w 0x14f22b2c56502d9 0x25e629383f9079e 0x25ee21f83630875 0xa1a4bec2590a51) (w 0x1a042cb424d849a 0x260629687e692ff 0x1a2a3f1c7e3090d 0x156421489839136))) (q (q (w 0x261e2348447130b 0x262619a833b0be1 0x262e13f88770245 0xb624c6c2cb05b1) (w 0x15dc311486990d2 0xcb400c45778852 0x25fc3124623836a 0x263e1c785f092ff)) (q (w 0x20324c8c0d1023d 0xc3c1ff499382ba 0x265e223842c932b 0x121a497c92f0439) (w 0x4d2425c42b1096 0x284026899982be 0x267612c85249337 0x4da4cfc2c705b1)))) (q (q (q (w 0x268e07889a1815e 0x12fa1bdc03306f5 0x121a4d2c195099e 0x111c3f149a78832) (w 0x26ae0a186ba9353 0x1a462ac86910c3d 0x1f5c3df49ad87d6 0x26be31884868faf)) (q (w 0x1f8a4d8c68b0ab1 0x1a0434549b388b2 0x26de2ac89b58cfe 0x14ac22389b98aa2) (w 0x17ee2fd82ea9377 0x19fc340866f0a89 0x26f629584470aa2 0xfe24dfc447090d))) (q (q (w 0x51c4d449c18162 0x271603783f89387 0x11a44dd49c78a4e 0x17224e4c72f09f2) (w 0x172613f84870fc2 0x55416c88430aad 0x111c12e8725057a 0x149c20d86bb09f2)) (q (w 0x1a3c2ac47e19392 0x149c3f089c48d1f 0x1f86397872d1392 0x1c924e4c62b0aa1) (w 0xc541bc49cb857a 0x26a23f0c7e1139b 0x1aec23989cf82aa 0xfd4200841b0e5e))))) (q (q (q (q (w 0x274e09c813093a3 0x26b24eac6370c3d 0x3344cb49ad8136 0x2741c181311312) (w 0x187c31483eb011a 0x1f544d486370272 0x1c9c39189ad0de2 0xbfc23987310e16)) (q (w 0x15644da85568c3f 0x187c12c8725057a 0x26f41d98527088e 0x1cac45f84f908e6) (w 0x1ca418989d10e5e 0x187e39a872d0fc2 0x156415185750d25 0xf4c03985268547))) (q (q (w 0x187e30f843f086e 0x139c29184f91379 0x1cba3f0c72d0e5e 0x27143fd87e1117e) (w 0x148c29483cf07a6 0x263230fc61f09ce 0x121c36b86390bda 0x1f86098813902b6)) (q (w 0x174a3fdc1310de1 0x9fc34985d38bde 0x274604a89b58ab2 0xa7a4ebc6811361) (w 0x19cc31349d98586 0xa0c39149db8ce2 0x133c25f817d032a 0x1a042e5850302f6)))) (q (q (q (w 0x1ccc22385510cfe 0xfe4397808d09f2 0x8ec1e7853b0a56 0x187c24985230a52) (w 0x1cbc45f89bc93bb 0x148c27c872d13ba 0x25d24dec61f0926 0x14a44de89dd80e6)) (q (w 0xfd230fc61f0926 0x13437849bd8626 0x2c414349df8d36 0x9b6136853c93c3) (w 0xbda4f1c19b0509 0x1ccc30f89e58a02 0x3e408786d68c3f 0x3e609c82b5019a))) (q (q (w 0x189c4df85570856 0x1a24339862f0cfa 0xbfc1f3861b0c3a 0x1cac45f89cd0e52) (w 0x111c1cf83cb078e 0x13e4399850105ee 0x11a439a861f071a 0xe9c17b43cb8e5e)) (q (w 0xf2c30f873306ca 0x26fe04d811e8797 0xf2c39683a313c9 0x151a1e5c7330c3e) (w 0x1c414347dd8fba 0x14140eb84f693cb 0x279e17b83650a0b 0x12f24f4c0770a49)))))) (q (q (q (q (q (w 0x275c2eb49eb8622 0xab24ebc2a10baf 0x149429e89ed84ee 0x187c4f3807500ee) (w 0xe9c1e587330926 0xccc4e643cb8c3e 0x2944d586f08c3f 0xd144e649ab815e)) (q (w 0x33421649e785ee 0x10b24f7c9890262 0x2ac21149f181b6 0xbaa4f9c3f507fe) (w 0x9b429449f58bf2 0x55c4ef426d8a46 0x29435d49df828e 0x27de200841907f2))) (q (q (w 0x1e436b808512f1 0x334069808d04ba 0x206409081230e4a 0x1f82042c4690e66) (w 0x134428849f981de 0x27e40eb816f03da 0x1bc405783f90846 0x18e42f7859f010a)) (q (w 0xcc4ef89f7090e 0xd1427a89cd06fa 0x11a439982f70796 0x1b5a042c72f088e) (w 0x53c41a86f101c6 0x167e1ec8139028e 0x26f420084230fc6 0x3c4f748358e5e)))) (q (q (q (w 0x12dc1c1838f011a 0x187432383e707d6 0x1a0433986f10c4a 0x1a2c3468139028e) (w 0x1c2c39385590fc6 0x22fc17f84690e62 0x1ca441a872b0c4b 0x1cbc2348447010a)) (q (w 0x1ccc13684890e6a 0x75c0ba8978810b 0x25ec07a807300da 0xbdc1a383cb09ea) (w 0x1a2e042872d0e66 0xe6c41ac93905d5 0xf9c26383b91273 0x164c30d84b101f6))) (q (q (w 0x18dc2f786890c96 0xbfc31a86390c5e 0x25b445f8729090e 0x53c345872b139a) (w 0x117c36b872f0596 0x25ec21b80cd0882 0xd4c28987310e4e 0x1cb41a384ef0912)) (q (w 0xf2c39982f7010a 0x9fc39140858e6a 0x164e31b86288773 0x186e15482a30e49) (w 0x1892314c09b04fd 0x1cac39a872f088e 0x18d605681308c4b 0x1aec05080e30fc1))))) (q (q (q (q (w 0x2540aa85c88c97 0x119412d87230c96 0x1196397823b0e56 0x172636b814f1351) (w 0x224325c9cf0d75 0x1bc423283d70b92 0x1cbc22388bf1386 0x149c212808505e6)) (q (w 0xf5e1a584ee8113 0x1a04262866f0a81 0x155411c867f0a22 0x13fc0ee81e902f6) (w 0x1a6c2fc862d0cbe 0xe0c1c0838505d6 0x1ccc39887270e52 0x1552232c44709a6))) (q (q (w 0x1a0c243899701f2 0x3e622386330c4e 0x172633986710a89 0x187c07c45f981f2) (w 0x22fc4dd84650b92 0x14ec1ea83d30e5e 0xecc1e580890a56 0x55c4d44089810a)) (q (w 0x270c378899b0d36 0x1894394872f0842 0x175c14f44218802 0x148c244842088cb) (w 0x2260428089079e 0x271c20087cf0c95 0x1cbc04282f30e66 0x277c1be44218112)))) (q (q (q (w 0x18cc07c84870666 0x27dc2a286710ce6 0xf3c1ea83d3137a 0x1cbc22384210a56) (w 0xb62044c089010a 0xd244e640f98f92 0xe0449c44218e52 0x191c1f384b1098e)) (q (w 0xbfc34686730c3a 0x144c39887270ab2 0x22fc21085c98766 0x21429184890e5e) (w 0x1cac044872d0e6a 0x1cd42e480848843 0x6f430d45c98112 0x122429484f10476))) (q (q (w 0x1ca439788bf0b92 0xf4c21d87f1019a 0x1cb404283cb0842 0x26f2210c72b0112) (w 0x272c16c45c98fe2 0x1a2436b85e301da 0x15643f1868708b2 0x1f3c21d86bb02aa)) (q (w 0x1ccc4de8401079a 0xf344e345d785e6 0x108439785d70fe2 0x175e04280890e5a) (w 0x175c1e783d30b91 0x214044872d0842 0x1cb41a48920810b 0x25bc397892708d2)))))))) (q (q (q (q (q (q (q (w 0x260c2154085810a 0x7bc0eb40898ab2 0x27742944421854a 0x175e179834b0b93) (w 0x148c29588bf0bf1 0xc3c1fa45f988d2 0xd2439685f90c37 0xf3c1ea83d30bae)) (q (w 0x124c27783330a46 0x9b439780850796 0x21604284930e66 0x20a22ebc1ab0031) (w 0x12ac41645f9894e 0x14f6255853c8c3b 0x2592268c4a709a1 0x127c265461f87a6))) (q (q (w 0xd0617083408997 0x73219fc2e1067d 0x5a412441cd82ce 0x91e0b482468493) (w 0x13fa122c1690489 0xb8c1cd44ff8942 0xe5e17183968737 0x72a1ccc2e30731)) (q (w 0x5940c741cb82ce 0x6360b2818c831f 0x123a183c2df060d 0x5ac246448f82d6) (w 0x12460b58490891b 0x2212312c46f105d 0x29445d462790ba 0x192e23a87be8c8f)))) (q (q (q (w 0x2062337c469132d 0x5a4412467188de 0x19fe42b881c8ce7 0x2622341c16711e9) (w 0x11a44d4468785c2 0x1a2e171898e8d13 0xa346c4691095 0x15a400145678ace)) (q (w 0x157e2af80028ad3 0xa2b0c5610005 0x168c0b640038ac6 0x168e2d2816c8ac7) (w 0x5b22d2c5a702d9 0x17cc175416d8b56 0xbae2fb82ea8b4f 0x163a2acc6930ab1))) (q (q (w 0x18dc2c2458f8d02 0x164631b85908b0b 0x18ea2c3c5ef0b0d 0x19e42fe45ab8cf2) (w 0x16be33c85ae8bdf 0x157a2d9c6790b65 0x19ec2d1455f8cf6 0x169e33d85a68b47)) (q (w 0x193a2f9c66b0c79 0x19ac2b045f78cd6 0x169633585a48ac3 0xbaa001c6610005) (w 0x18b42c642eb8cc2 0x17f631686068b1b 0x159a303c62d0c2d 0x18b44fa45678c5a))))) (q (q (q (q (w 0x171e2f085c68c2f 0x123a2b4c5e10ad1 0xb94246448f85ca 0x12461728490891b) (w 0x1232247c49d091d 0x1274248448d893a 0x126625284988923 0x187a2f0c1ad0bf1)) (q (w 0x216c31345f98956 0x189e23c89be8c3f 0xa32316c4791359 0x4741ba463792b6) (w 0x21c4305842f07da 0x26c442a868f1136 0x18f606a89d88c77 0x1722327c0730a51))) (q (q (w 0xaec16c45c98746 0x131c26487e48cc3 0x19e6038895c8cd7 0xab433dc1ef03b1) (w 0x1a4e03a86818566 0x17123dfc7db0bc5 0x21d41f447c98ace 0xd0c4e647e18a8a)) (q (w 0x20761e389729033 0x209629283c90a51 0x20a61ba88a30241 0xde2416c1210de1) (w 0x2642b4482f869e 0xb242b5484b8246 0x216e199837c90af 0x217618082fb0be1)))) (q (q (q (w 0xb7243ac6930a4d 0x1fdc39448a38f7e 0x149a45dc3330672 0x23409748f5871a) (w 0x259611d89669273 0x1c92487c90f0541 0xb6436b82bd01da 0xe3421d4967931a)) (q (w 0xeb41ff496d819a 0x1f542b9811e92df 0x191643f864492e7 0x1bc24bcc9b70aa9) (w 0x17b416c4983815e 0x214e429842a9313 0xb623f0c0950fc1 0x214c2aa498f8f7e))) (q (q (w 0x1542429c2c301aa 0x21fc214851909aa 0xb2c422855489ab 0xfa2422c52d089e) (w 0x237c2a24997812a 0x266e17d868691bf 0x26a627f86170cbd 0x193426549ad83d2)) (q (w 0xe9421d464d8b46 0x1f6c2f189669377 0x254e4a983f892cf 0xfe24dfc0170191) (w 0x113c42949c3815e 0x271e046813490a7 0xc1a4e7c2bd10d1 0xfe2300c5690c02)))))) (q (q (q (q (q (w 0x1dc33c49d9871a 0x33411d82ac8cf3 0x27be0a7888a93bb 0x26124fac8350731) (w 0xdbc21449858672 0x26c4438889b07ce 0x5f425f49f990aa 0x27f605483f893f7)) (q (w 0x10a24ffc38d0851 0x124c1c684ef0666 0x55416c4a01810a 0x167e2cf86ba9407) (w 0xff4502c07107e9 0x282632e84fe940f 0x15442aa83811359 0x21fc39387310a5a))) (q (q (w 0x282e20884151362 0x283618684cd0979 0x3641ba80430ad1 0x27f41fa86f105f2) (w 0xe042fd870b0e4e 0xce44c2842d071a 0x104420c86bb1416 0x1cc420088bf082a)) (q (w 0x1f542c9860d0e4e 0x283e29685449417 0x282e42a87c71416 0x167a508c0ab0331) (w 0x111c505459f82aa 0x26141c089f49417 0x2832509c7270e62 0xe644c34a158926)))) (q (q (q (w 0x18fc24884b106de 0xe0417586170c2a 0x251c43f85510a7e 0xf2a50bc8551362) (w 0x181c31f4a19942a 0xa1a50dc48f0732 0xe642144a1d851e 0x286450b8734943f)) (q (w 0x1ce4393873109f2 0x10242088a130e6e 0x87c16e4a17882a 0xdbc25884c50a22) (w 0x226c50087351433 0x26c44c385ed128e 0x2141c6855910aa 0xd4c30b863f0922))) (q (q (w 0x1ccc042839f05ee 0x1cdc39c87270e62 0x105420484111426 0x286450f4a01942e) (w 0x226c1c082eb0c2a 0x21544d885ed128e 0xf5c39a84890ab2 0x285c50082ed142a)) (q (w 0x1c9c3988a130e6e 0x105439c842506da 0x22fc2cf84110812 0x167c3f14a019416) (w 0x9b250bca011427 0x741ba4a198926 0x3c343855b085a 0x18fc24883eb096e))))) (q (q (q (q (w 0x18341c086170b52 0x1f5443889471136 0x27e41c788551362 0x286439a8a1f85fe) (w 0x134c1e582ef062e 0x1c2c39387310e66 0x27e41c68a0b0e72 0x28865008a170e56)) (q (w 0xc041f5800906e9 0xe0c1c0868b1447 0x183421684e10046 0x1f54438889b0caa) (w 0x1cdc19c88551362 0x1c2c39884f91442 0x280450b872b13f2 0x287c24987349443))) (q (q (w 0x214176831707ae 0x1c2c393873109a6 0xe3439c842506da 0xbfc2474a1f93f2) (w 0x74011837509ca 0x16a431f8a230ab6 0x10b41c183810c2e 0x21c444d86550c1a)) (q (w 0xce442a89b10faa 0xe3c5108a1f0e6e 0x1cc450b872b13f2 0x2804505870b0e4e) (w 0x280624984ee93f3 0xf9a4fcc44713f1 0x13343e64a0b8736 0x153416c43cb8796)))) (q (q (q (w 0x15642f684830fce 0x20d45054a17917e 0x21418b82ea943f 0xf9c505838d0c2a) (w 0x288639c87270e62 0x1ccc17b83a30109 0x289e1cb8518944b 0x28a6280834709dd)) (q (w 0xea4515c0eb0875 0x28b622c86d70882 0x1cb451689810e71 0x137250bca1713f2) (w 0x285a1abc36106ae 0xd1c5124a1788fe 0x1f341e584cd1402 0xbe429b8a208797))) (q (q (w 0x1cac39683cb0a8a 0xb5a1e5c7350e72 0x13f40b68547034a 0x282c1b784dd0a96) (w 0x16a431f8613091e 0x1f9c29c85370c2e 0x1c9c39883cb0e6e 0x260439589f90e16)) (q (w 0x1f1c43885590bda 0xe0c4d8865510aa 0x14dc50f43cb8702 0x1cc41e582ff0fce) (w 0x260439589f90e4e 0xe041c1885510e2 0xf2c50b8a128797 0x284e31584868797))))))) (q (q (q (q (q (q (w 0x20fc2434a1f8aaa 0xab44e54a2185b2 0xe3428e823b12ce 0x2154334852d13ee) (w 0x21fc2aa8485056a 0x1ce4296872d1362 0x272e41a8a2692cf 0x285c4b383a913ed)) (q (w 0xf2c4fc872d117e 0x6ee00981ba8797 0x259e261832b097d 0x14f24f7c2bb13dd) (w 0xd8c1eb49f784ee 0xaca4fcc4931402 0x20403c4a1784ba 0x28b603a843c944b))) (q (q (w 0x154a517c073050d 0xaf43de4a31857a 0x28d604c86869467 0xf9a51bc2ff07cd) (w 0x1dc3494a39871a 0x28f615a85549477 0xfe251cc8731471 0xf2c3974a3f875a)) (q (w 0x290604689d88797 0x17ea521c2590509 0x117417b4a4588aa 0x14042774a4788be) (w 0x141628284ee9493 0xb62525ca2d086d 0xaf416d4a4d857a 0x6362d8818c949f)))) (q (q (q (w 0x14622d8c03100bd 0xa32528c8550cd2 0x4c0654a5384ae 0x295615e888a8197) (w 0x4c251bc395146d 0x1a4451b4a57819a 0xd9c1b284368d23 0x296612c82ac946f)) (q (w 0x278a4f4c9e90a45 0xd141bc49e384b2 0x1fd619987f494b7 0x2976026815d0265) (w 0x21241f387f50851 0x3343fd47f590e6 0xfa4215808d022e 0x1fee09c89d50b26))) (q (q (w 0x4d252fc30f0979 0x1bc434d804d1356 0x26ae09c814302a6 0x1f8a530c3c50fe1) (w 0x1fda3fdc7d50ff6 0xe543fd4a638686 0x334078882c8ff7 0xcc1f3838d087e)) (q (w 0x20b61bc837d05f2 0xbda532c1f303ad 0x168c2df4a678c8e 0x180c19f422b8456) (w 0x102c4cb433f8b52 0x16fe1878a068b47 0xcfa301c06f0559 0x264c34d4997804a))))) (q (q (q (q (w 0x51c0ab86d70de2 0x212a34dc9df029e 0x10f2425c121019e 0x8fc28d4993948e) (w 0x48c4c14a698a6a 0x10a41c683ff011a 0x18e431788031092 0x1f3c35d89ab090e)) (q (w 0xdfc19983450066 0x1ca4399830f0fee 0xc1a4c1c4010796 0x26ae1f483e70022) (w 0xf2c39489830b7d 0x29ae1848a069307 0xde2530c3cd14c1 0xd243fb4a6d8616))) (q (q (w 0x29c6296854294df 0x299c524c3451491 0x100420c8a6b0d76 0x167c4c184970fc6) (w 0xf2c39487330e5a 0x1ca453789838e5e 0x248c0eb4a6b8796 0xd2427784f703e6)) (q (w 0x1ca44c18a6b092e 0x28b43f849838796 0x18ac2aa4a2d8692 0x277c4548a1e8c57) (w 0xc2c5168a470a5a 0x1cb41a4837906fa 0x1ca439c87330ff6 0x2552454c72b0796)))) (q (q (q (w 0xbe407a843f1472 0x1cac39c837903ae 0xd2427784f703e6 0x22a424b87fb0e5a) (w 0x1ca44c1872b117e 0x1fee39c872f0796 0x10641fe8a110d75 0x2c44ca48a98802)) (q (w 0xd0c17b8199073a 0x1ccc2df87f7065e 0x20c03c4983835a 0x277e29685548107) (w 0xbcc4f9884913fd 0xcbc1a7819912aa 0x1cdc2df87f71176 0x130c52f81ad1152))) (q (q (w 0x260c396872f061e 0x22ee1878a5f0986 0xf2c394869b0fc5 0x1f4e3e9848693e7) (w 0x22ec4f9c8bf13e5 0x126439783cb0e52 0xfe245dc7390ff6 0x14641c689ff814a)) (q (w 0x100420c86bb0a5a 0x284642a86691302 0x1f6c50888bf12a9 0x1cdc45d87350916) (w 0x1fee39c872f0ff6 0x22ee26481830965 0x1fd2508c09b0245 0xc2404247f5872a)))))) (q (q (q (q (q (w 0x28e6019837e810b 0x1302535c3631295 0xeb44e04a73898a 0xeb404283f49383) (w 0xebc07a843e810b 0x29de1d689fe94eb 0x1fda51ec52b1479 0xbcc20f4a79869e)) (q (w 0x6840c6441f85da 0x29ee27c8510831b 0x29f620087e30e5d 0x1ca453e869b0e5d) (w 0xc24417469b8796 0x8ec1dc4a7d85da 0xfe4294808d0156 0x121c20c86bb075a))) (q (q (w 0x18bc42a8841092a 0x1ca42df80850fb6 0x1552042c59f0796 0x133449f43b9857a) (w 0x1a6c04289f28b3f 0x912042c7fb0e5e 0x6f4272469b8b86 0xab451e85268ff7)) (q (w 0x297c4c184c2927f 0x133c4544983861e 0x22a61878a5f0986 0x111c39684411459) (w 0xf2c394872f010a 0x289c190883493e7 0x19b4480852d0a82 0x1cd424587db1362)))) (q (q (q (w 0x114439387311306 0x214223872d08aa 0x1ca439587370e5e 0x10544e548358796) (w 0x122c4d889010a5a 0x1cac41a88a90e6a 0x115422887270e62 0x1ca43978085088e)) (q (w 0x26ea395c7370796 0xcc17b8121019a 0x1ccc25e837f099a 0xf9c1c68a2a8e67) (w 0x20b41a1873305f2 0x1cb422c86d70882 0x16541e58729088e 0x214296889510e6))) (q (q (w 0x27cc24c872b0e5e 0xc842d447338e72 0xf9400f84b10ab6 0x3344b981210132) (w 0x152428c838d0876 0x20b419984e509ba 0x275432a8901128e 0x1f544d888550ae6)) (q (w 0x1cc439987350916 0x1144220870b0e4e 0x214223872d08aa 0x1cdc1e587290e5e) (w 0x1ce44f984990e56 0x126439583d9117e 0x1c2e39c872f13e6 0x8ec34989cf0e49))))) (q (q (q (q (w 0x14b444a88cb0a3a 0x10f41a4843b071a 0x1ca4396844101ce 0x1ce438586f10796) (w 0x21422384590dae 0x1cbc042847f0e5e 0x1a4e1d78a2a8797 0x1cb422c86d70796)) (q (w 0x214220872f088e 0x1d403689948797 0x21424183ca8de3 0xe541f440858e5e) (w 0x1c2e1ca83e68797 0xab2392c52d10d1 0x1ca6074872784ba 0xa82395c9db0a85))) (q (q (w 0x171c2fd4731909a 0x2444c54733848a 0x1cde29688de8e6b 0x1af2416c04d0269) (w 0x51c0aa86f30142 0x10ec22087e2906b 0x1af420586890e86 0x1c405780a10e82)) (q (w 0x20d4096804d120e 0xad4157873a909b 0x22a62238a54912b 0xe54123826311a5) (w 0x27f417587410b86 0x10ac1aa838d076a 0x1754424829f085a 0xc7c20087470e7a)))) (q (q (q (w 0x236a123c0d511ca 0x51c36c86f3106a 0x225241ac139029e 0x1d1244ac2db149e) (w 0x6f410548bf870a 0x22562f685bd112a 0x156246fc3af087d 0x8940198895912a)) (q (w 0x260e3a2883508d6 0x1b6439d82bb0f79 0x20d44c180e301de 0x260e112874508d6) (w 0x1a224c5c5ed05ad 0x1d1443e89bb906a 0x272e1ec80f10e86 0x5744e7c9b30db1))) (q (q (w 0x20d4426813113b7 0x11dc1ec874510fa 0x1a744e5804d0e7e 0x22fc41c484d9306) (w 0x20e6391804b0d3a 0xab439d484d909a 0x22524c1c2b5057a 0xcc344874301e2)) (q (w 0x38c36c49cb844a 0x27ce09c814d0262 0xeac1ff8377087d 0x11a43a180f1144f) (w 0x15c02a89f31396 0x21343a080af03fe 0x4c407189ce9397 0x134483883513b6))))))))) (q (q (q (q (q (q (q (q (w 0x1d0405789cb0d3a 0x89444a4907909a 0x11a409c80330d3a 0x1d409883ab0e86) (w 0x1d04057840107f2 0x1af244ac907109a 0x4c444a815f0832 0x241c20083f900ea)) (q (w 0x1d144268741015e 0x225605486bc909b 0x20e2483c1d50565 0x106444a4839909a) (w 0x124c27b484d90fa 0xa840de8218912b 0x26224e7c7231397 0x1b6439d82bb0272))) (q (q (w 0x20e4036813502ba 0x18e44d349898d3a 0x11a422780ef1312 0x1d1409c80f10e86) (w 0x57436c815f0d7a 0x1a7441c806d026a 0x11a407887429313 0x8942ba89ce934f)) (q (w 0x121c4f78639043e 0x113c15d82470576 0x1b640b187430e76 0x20e407180f101de) (w 0x269c4c48057019a 0x91e3a28839101a 0x91c071814b0db1 0x2bc3a042479312)))) (q (q (q (w 0x20543a1498988d6 0x1c43a28441088e 0x269e41c8247026e 0x24fc29583b90e75) (w 0x260a1dcc2470a4e 0x262409b493f848e 0x260e3a28839048e 0x21fc39b83b90e9d)) (q (w 0x269c49f84870c62 0x4dc038806f109a 0x20e412381330272 0x1f8a123c9830e8a) (w 0x142428843b98832 0x1cde20c8a208c63 0x24fe11082230ac5 0x159a3f7c7ef149d))) (q (q (w 0xadc16c498381b2 0x884111816c9313 0xabc13582b2934f 0x276e2968518939f) (w 0x1a321bdc33306f5 0xf1429149ef8892 0x296c17b49f3879e 0x28f615e89de9443)) (q (w 0x27ca52ac1d5055d 0x8bc10c4a7f8926 0x3c405081369503 0x24bc0ce821c9507) (w 0x86c333821c950b 0x18ae296862a8ccf 0xdfa543c193097d 0x22fc34e4a8980a2))))) (q (q (q (q (w 0x13c41b2834a917f 0x672546c4f71517 0x64c10b4a8f835a 0x34c23a81209523) (w 0x6f41b384f49527 0xa843f8891905ee 0x149c2ea8495079e 0xb643d285e30a52)) (q (w 0x1cc06688b51236 0xffc18483f90de2 0x221448b83ab00da 0x1b9415d86ff027a) (w 0x207c07a875901d6 0x6f4487491b923e 0x125429584f50aaa 0x61c3338926921f))) (q (q (w 0xbe41bb857102fa 0x245c442806d07fe 0x24ac245881f086a 0x15c612182951232) (w 0x10cc2b889290de9 0x15c6237881f086a 0x12542b8864f0e11 0x207c21a8919095a)) (q (w 0x1bc4382443588de 0x11bc48b8885086a 0x245c3fb8884886b 0x193e15a82da8ae3) (w 0x207a54ac06d087d 0x10fc40f4a97886e 0x87c26285109533 0x1fac459820b0962)))) (q (q (q (w 0x12542ed852910b2 0x22ac26981c7118a 0x175433e85de8bb7 0x6f429382a10a56) (w 0x14142efc4f5092e 0xbdc1b385db1256 0x1b541618437079a 0x1cc07583f90dea)) (q (w 0x2a64066806d01ea 0xc24019804f124e 0xeac1bc837d05f2 0x1fdc37f881f116a) (w 0x235a282c885122e 0x231638485db8a5a 0x1cc07585290daa 0xc3c24a83ab0dfe))) (q (q (w 0x1414442837f1232 0x1b5246bc917103e 0x1bfc21d8a470bb6 0xd0c17b89750e12) (w 0x235c1878919092a 0x14141d5837f0612 0x22d440f8885122e 0x235e1e6843a8bb7)) (q (w 0x2a6e1a18a9985ee 0x66429381710a79 0x2a7625e84c10932 0x14b454fc66d11f9) (w 0x14a4140870910ca 0x2a744558495030e 0x1bfc54d82ef065e 0x23402789271232)))))) (q (q (q (q (q (w 0x24741fa806f00da 0x247c45a834307ee 0x176c1bb83ff0162 0x207c28288850756) (w 0x2c444243f7922e 0xffc21a891f0a0b 0xb2c36a4435910a 0xaf415686f48bb7)) (q (w 0x14a43848725056a 0x54c2008495086a 0x22141fa87cf123a 0x1bfc1fb8699116a) (w 0x22141ff806f06f2 0xde254dc4ad122e 0x207c48b8a9b0686 0xb0c39287089537))) (q (q (w 0x3d403986f50a52 0x1b540a684ad092a 0x245c54d8309148e 0x1bfc45a881f110a) (w 0x2a5c21f83f70d32 0xfe20a6c81f0802 0x207c0a68a95952a 0x14b446a414d910a)) (q (w 0x291c40e86d50e12 0x54c25684950882 0xd0c17b8647123a 0x207c0a688b50612) (w 0x1a6448b88851536 0x23120a9c6ff07ee 0x3ac03986d5104a 0x125437f81530876)))) (q (q (q (w 0xc241a182f7095a 0x2a6c40f814d116a 0x146a0a6c917110a 0x13e426f41538486) (w 0x22141d5814c87ef 0xeac442414d903e 0x177c27748c5903e 0xf3416182f7146e)) (q (w 0x3d403983f90dea 0xc2452386d500da 0x1fc421f80cd12ee 0x22d40a68919118a) (w 0x1bfc40f8917110a 0xde448b414d895a 0x126450682f68bbf 0x1c1445a89190686))) (q (q (w 0xe741d48917029a 0x247a462c81f110a 0x234282854110ce 0x100446289950a5a) (w 0x130c262817d140e 0xc3c3848499097a 0x2464442814d0e0a 0x14ac54f48c5922e)) (q (w 0x1bc140852710ca 0xbdc19784c102fa 0x141448e83cd123e 0x10d43e7843b011a) (w 0x23141d487b9132a 0x1bfc40f88b50686 0x245c0a68705061e 0x5343828571110a))))) (q (q (q (q (w 0x13140be8664829b 0x149a21ac4bd0986 0x10d424c857180de 0x10040468977079e) (w 0xc3c30d8505123e 0x245c4428995103e 0x15140be8866886b 0x14ac17b832f0982)) (q (w 0x2344a285270686 0x1bc4282891f0802 0xc3c30d843500de 0x22144ca88b5103e) (w 0x298c17b4665922e 0x199424c84bd065e 0xc3c30d8977086a 0x207c48b8885116a))) (q (q (w 0x6f410b8926886b 0x194c14084e5030e 0x151c33b866d0ba6 0xcbc26881ad0366) (w 0x6ce20088ab098a 0x18c2332c86512a9 0xab415981ef0426 0x61c12189270eb2)) (q (w 0x1bc332828104fe 0x22cc0d9837f00da 0x24ac21a88ab0f4a 0xccc046840112ee) (w 0xd0c1ff8505123e 0xfd440f89170bbe 0x6ce0a6846f110a 0x12540d9806f0a51)))) (q (q (q (w 0x245c442897707fe 0x243a0d9c435103e 0x1d6429485270586 0x291c37280f500e6) (w 0x28dc21b80cd0882 0x11bc45a834312f6 0x6cc1848435029a 0x84e40f8885122e)) (q (w 0x25142efc06d07f1 0xbdc40f891914c2 0x245c0d983090426 0x2092332c8b5110a) (w 0x1254433c9f3138a 0x22d410982f70cca 0x245c0d98309086a 0x235c1fc4213910a))) (q (q (w 0x249a332c06f00e6 0x1d640688663150a 0x11bc45588b31256 0x198e159891f029a) (w 0x86c156821f0c9d 0x1d64068890a8c9f 0x5f40c389270c9e 0x17b42ba8947096e)) (q (w 0x6f4272865b0cae 0x247c19983770cc6 0x1b4282813b087e 0xf3422e83f90dca) (w 0x53423787a505f2 0x22ac10988b31256 0x1994323891d086a 0x221440f89170366))))))) (q (q (q (q (q (q (w 0x12dc32189548277 0x1004282c28d02fa 0x10ec036891b07f2 0xbe440f86650276) (w 0x22cc0a6846f0f4a 0x6cc21a88ab0426 0xb0c372413b910a 0x190e220845d0aaa)) (q (w 0x4ec48c8a611529 0x4ee48b8885103e 0x22cc3d282f90a09 0x22ac10984971452) (w 0x100448d8073086a 0xd0c21f806d07f2 0x6cc184813b05ee 0x245c0a6846f116a))) (q (q (w 0x137a09dc885103e 0xeac09d414d8402 0x248209dc885103e 0x187c02888ef0756) (w 0x2a620d9c13b03fe 0xfe41ff8329129e 0x187c1d580f1015e 0x4ec02888ef03fe)) (q (w 0x1fba0d9c1b30f3e 0x87410f81bd0576 0x244a109c1390436 0x4ec0d988ef1346) (w 0x141613582d2886b 0x41c327c23502c5 0x5f410d80710876 0x178c15688650502)))) (q (q (q (w 0x4e443582d90476 0x3cc09b80a1011a 0x195e09d81b30eb2 0x4dc32b80ad048d) (w 0x4ec3ac81b301e6 0x196e057813a8caf 0x196e32d8933026d 0x4ec0d986571026)) (q (w 0x4ec0d9865a8caf 0x198e30181368cb7 0xad432d881301e6 0x1d640d9813b0cae) (w 0x196e43682dc8caf 0x195c09d89330265 0x5bc0ed46578366 0x19963338a85033a))) (q (q (w 0x1fbe0d9837f0869 0x4ec40a852d0c85 0x90c14185cb10fe 0x12ec17b89750f4a) (w 0x5f433287ef0616 0x1e7c48a83430cce 0x1d1403880af011a 0x195c14a806d015a)) (q (w 0x25340d9813b086a 0x4ec4a884350276 0xbcc21145cb8366 0x2fc1be834f0c87) (w 0x1cc03a828707f2 0xdfc18783090cca 0x204c32b8295086a 0x4ec09a81370b96))))) (q (q (q (q (w 0x2fc32747ef8366 0x2a1414383f90c9f 0x1bc4071807300ea 0x4dc2e58813086a) (w 0x6cc09d8219026a 0x175c02f8162903f 0xdf41a287cf0062 0x7441ff83f90612)) (q (w 0x207c07180750422 0x204c3f78135026e 0x1e7c0d984350b96 0x84c37244358276) (w 0x4d4066843501c6 0x195c0d9813b026e 0x10d627e85528367 0x172c40980af0365))) (q (q (w 0x268c09d41b38276 0x226232bc8ef0b97 0x23bc09d87ef815e 0xca4189481f9226) (w 0xeac436c3ff07f2 0x22ae29487a4910b 0x1dca459c3a90a51 0x6cc235846d0b96)) (q (w 0x291c21d45cb91de 0x1dec47789051206 0xffc1fc832908da 0x172c094812b0756) (w 0x11ac23687730276 0x172e40f88ef0366 0x25ec45ac3291531 0xfe2462c3ff07f2)))) (q (q (q (w 0x25ec05783ff116a 0x23bc2e583a90ef6 0x6cc235846d0ee6 0x3c409d45cb8276) (w 0x25ec54c48b591de 0x172e45a85ca91af 0x4da481c1970515 0x242e0288905815a)) (q (w 0x1d52487c13b0b96 0x245e15a82bd055a 0x15543c6851509c9 0x11040de81d50666) (w 0x21fc49482b3087e 0x178c2f287550ca6 0x245c43582d90486 0x1d0404681330272))) (q (q (w 0x4dc038806f121e 0x1e3c09d85cb00a2 0x234a28ac1b308d6 0x10ec2958441122e) (w 0x1bc03885150a4e 0x4e409b81b308d6 0x4ec2e580510266 0x4ec2e580511346)) (q (w 0xa1a28ac13b01e2 0x1cc54282190c9e 0x4d403a83f90de2 0x1454235878301c6) (w 0x14409b81b308d2 0x16c2327c13b0b96 0xa4c0b182f302ea 0x64405f86230846)))))) (q (q (q (q (q (w 0x13ac28845b1850e 0x8442d88665151e 0x33409a82130c9e 0x1bc403980ef0eae) (w 0xffc18480e30dc6 0x14409b807507f2 0x14543c1813b0b96 0x25340d9846b08d2)) (q (w 0x1e0c057813b0b96 0x11a428a813b08d6 0x1bc409841b38366 0x204c477813b015e) (w 0x130c0d681988423 0x1d40974199897a 0x1b1c02680a913fa 0x84e0ab81550d4e))) (q (q (w 0x12f633f80af0269 0x84c35383f11059 0x1b1a109c4bd02ae 0xfc605484bd02aa) (w 0xfc4098807507fd 0x204c477813b0426 0x84e10889350f22 0x6cc09d80b312c1)) (q (w 0x1d0a1f8c2111026 0x1e8a109c3f10426 0xa343a243f1838e 0x1f44106817d030e) (w 0x52c15d82db0bc6 0x1cc35486e5044a 0xcc026893301c6 0x24d405781350262)))) (q (q (q (w 0x204c477813b0422 0x6cc10984690e5e 0xd241f887588423 0x82c0de843f0566) (w 0x54416e85e30fa2 0x28403780710d92 0x89401982110262 0x1cbc09d804d0d52)) (q (w 0xe9417b42138366 0x10f421f830b06ce 0x1e8c1a4897709ea 0xfc63cf81bd038e) (w 0x84e09d82130265 0x84c09d80f10421 0x12f605781308427 0x4ec1098913116a))) (q (q (w 0x13dc53284ee8427 0x16c605786c48a2b 0x23aa2e5c30f0985 0x1f4410581bd038e) (w 0xd2416e878d0bc6 0x187c352843f044a 0x11ac0aa80af00e2 0x1bc02680330426)) (q (w 0x4ec40f8211025a 0x4b405085b0825b 0x4b609d821308d6 0x4b409d88990421) (w 0x71c15d8830825b 0x4ec06680f3111a 0x4b407881328427 0x662096c2110276))))) (q (q (q (q (w 0xd2427b4211861e 0x6240c088f28b63 0x12dc32285548303 0x14a429384890a56) (w 0x1e9429685ce8c3f 0xbe422782c30c3e 0x4b409d812707fe 0x6cc39781870f22)) (q (w 0x257449a86e50e8a 0x4b409d81270366 0xa7c2b785d88b9f 0xb0c30f879b0486) (w 0x1cb40c380cd08b2 0x1b8c3a181b308d2 0xffc17c85cf08d2 0x1cc03a893512ba))) (q (q (w 0x3c4378893301c6 0x4b409d81270366 0x15be121851c824f 0x173e19984f909e9) (w 0x49e09d81271341 0x82228ec9010a39 0x11a435345d98b7a 0x11a4396461f8d52)) (q (w 0x90c13e46238e5e 0x129c52f87a88c8b 0x6cc311464f894a 0xfbe1f7837e8c47) (w 0x1996172849d11e5 0x11b63bd846d0f3d 0x19fe197832b07f9 0x2212093c1270cad)))) (q (q (q (w 0x49c096813b0256 0xc3446b465791de 0xeac397c3ff07f2 0x23bc2368657103f) (w 0x4ec093812b0252 0xeb424c446d825a 0xcc09c88d88caf 0x13430f8623025a)) (q (w 0x20b609d812708da 0x4b40958129144d 0x20c609d812708da 0x20b2435c40107f9) (w 0xddc28a482d9062 0x96c03b849707fe 0x20b441c895d04ae 0x4b409581b3126a))) (q (q (w 0x49c418813b08da 0xf1433f8a209133 0xc3c4ca85bf0982 0x4b409d812b1132) (w 0x20c4093886308da 0x265432b84c28cff 0x71c2b64657861e 0x20e44ae82570b9a)) (q (w 0x24dc32b8935105a 0x20c4311861f0cfe 0x4ac01981390366 0x49c236804d025a) (w 0x108c1fc45cd8276 0x19fe1128a4e8caf 0x5f401981390bd1 0x187c311812d0b9a)))))))) (q (q (q (q (q (q (q (w 0x4ec093846d009a 0x4a4095846d144e 0x49e096813b024e 0x4ae09381b310bd) (w 0x49c489891506f9 0x17360de83e288db 0x49c09d80f11025 0x187e23687a28bd3)) (q (w 0x154a311c06f0509 0x1734159482d91c6 0x3cc33d82b28b9b 0x4ec03781368cf7) (w 0x20e60c387a09063 0x291c112830b0cb6 0x4b409c81630d52 0x4ac09388131226))) (q (q (w 0x149c3d2465b8f3e 0x119c16583d30e4a 0xdfc32d815d0dca 0x1b2420780710876) (w 0x4dc046812d0272 0xdf441883430276 0x244c23587451026 0x2a0c09d465b824e)) (q (w 0x196a418c1271026 0x4ec09b8831015a 0xd241f884948cb7 0x285c21f8523111a) (w 0x14ac29687a5075e 0x1f1c1058545037a 0xb742f185e70fa2 0x4b409c86c9081e)))) (q (q (q (w 0x1aa411280331026 0x11ac09d865b009a 0xfc609581271226 0x95c3d283db0e89) (w 0x6f41598a170476 0x56c37282cb07c6 0x1aa4112803307e2 0x11ac09d865b009a)) (q (w 0x4e409581271226 0xd9c3ef43db825a 0x245427a843d087e 0xf6c44681c70f46) (w 0x1b9416583e3037a 0x1aa411283f102b6 0x4ec32d8033009a 0x11ac095812d0272))) (q (q (w 0xf6e09389131026 0x4ac09681390425 0x49c40980e70dca 0xf6c094861f0276) (w 0x4a6096813b08d6 0x1e3c109c0710a4d 0x234c392806f0a56 0x1b14370841908b2)) (q (w 0x1340af815d026e 0x8f42b143db8272 0x1d041f1c55b02fe 0xa74270890509fa) (w 0x175432983330412 0xdc2f1837d0fa2 0x15b433f8033006a 0x71c1ed86a5044a))))) (q (q (q (q (w 0x1d9c38a8139057a 0x19ec15640358f0e 0x178c432827f0476 0x2414046874105ba) (w 0x285a01bc139026e 0x1f4424c820b037a 0x5f43c585e30986 0x1d0447488d905ba)) (q (w 0x245c2e64209844a 0xcc1bb820904ae 0x8261128139006e 0x1b821f8ca3b087d) (w 0xf6e0ae83db0596 0x82c019846d006d 0x6f416e85e30fa2 0xad415e8755055e))) (q (q (w 0x1a9411281390366 0x204c3c285e907b6 0x244c094813b025a 0xfc201bc12b024e) (w 0x245453a42098412 0x1a9409581b30412 0x204c3c285e907b6 0x4a409d812d1226)) (q (w 0x245446f41b3824e 0x6cc44680350f1a 0x204c489812d0276 0x49c09487850256) (w 0x11f443440358bd2 0xd43c7852d13be 0xdc16d85e510fe 0x17a41ed86a5044a)))) (q (q (q (w 0x4e409d81290f0a 0x49c489812b025a 0x8f415f829c806b 0x49e2958868806f) (w 0x13da094c0ef026d 0x1f62095c4f106ca 0x20e43a2412d808e 0x6ce45f873e8277)) (q (w 0x1b92104c09b07d1 0xb403242bf8596 0xfc622c848687b7 0x1562236c50309e1) (w 0x15b615e847d9262 0x72e0e585670b69 0x1a7a2e6c0f30565 0x187e3a985e9870a))) (q (q (w 0x196e381878902f5 0x150a33dc70302f5 0x209430e467f905a 0x20ec4ef46a58a4a) (w 0x4a605081288fa3 0x1f7e4fe80bf0269 0x10fa3e9c7d30a89 0x259c188481380ee)) (q (w 0xa340398634905b 0xcc419684c09063 0x20ee24984c29073 0xaaa42fc493097d) (w 0x6a410b486384de 0xbe4261488d835e 0x1d641c287529133 0x24b415748b58d3e)))))) (q (q (q (q (q (w 0x9a443148bf839e 0x235e077875890c7 0x5ea3efc0a70fbd 0x106435a48d98eba) (w 0x238e20c86c691bf 0x23a63ac84490db5 0x23ae2b58641091d 0x21b2477c0e30979)) (q (w 0x3bc25e4905875a 0xa3410a82b2897b 0xbe41ba490f84ae 0x10fc4bd834c9227) (w 0x245e07982ae922b 0x1a9a48cc055026d 0x1b8a48dc775070a 0x1dd248ec44708b2))) (q (q (w 0x14b43c0491f870a 0x24ae245874a924f 0x24c619d83350d15 0x18a499c4c5097d) (w 0x75454649358026 0x25360ea84f6926f 0x1e4247ac52b11e9 0x24524a7c6a7123e)) (q (w 0x24744604925924a 0x8cc117867a9183 0x25560e8846c92a3 0x25860b781db1119) (w 0x1bf24d1c0150189 0xce421649f38672 0x2886076843a941b 0x22a2503c313140d)))) (q (q (q (w 0x71c26f48a9806a 0x28de22386fc944f 0x293e19783290f99 0x265a532c1930a29) (w 0x10a42158405081a 0x19f4439884907ce 0x44436a844f0aa2 0xebc03a86fd108e)) (q (w 0xe3437d87010dee 0x27a4295853d04ee 0xd9c1b4826d00d6 0xd4c1a28a0109f2) (w 0x124c269870305e6 0x299425f427786da 0x7cc12e867b099e 0xda62498a0109ee))) (q (q (w 0x131431e88dd0a81 0x7c408889590daa 0x8ec0eb842102de 0x133c28841118dea) (w 0x4444aa89510cf6 0x5f413e411189d6 0x1a1425f85d30843 0x13e433d8551099e)) (q (w 0x102408884f108da 0x1bcc11d86ff088e 0xda412e825b00e6 0x14ac29d83d50dfa) (w 0x20941d385230fe2 0x1bec13b82f7103a 0x124c381830f0616 0x11cc3f9411185f2))))) (q (q (q (q (w 0x148c29581110df2 0x1cbc37e42778926 0x259c262831104ee 0x19ec0eb8193097e) (w 0x9de08884930e06 0x1cbc1a582f304d9 0x7444ac832b0622 0x1cc037827702de)) (q (w 0x1c0c03b825504b6 0x9de12e81110926 0xc4417683af07ad 0x13ac13b8529075a) (w 0xd2a13bc1110926 0x1c0c177826d075e 0x124c13b812b0222 0x1bc397831087ab))) (q (q (w 0x209408883a300e6 0x9dc09583d505ee 0x4ac1a584930e06 0x9de088849304ee) (w 0xe7c291853b06d1 0xeb41368493104a 0xc4413b84930e06 0xa1c37942778222)) (q (w 0x32435b840f0fc2 0xe3403b807100d6 0x27a4295826d0c3a 0xc3419686fb10c2) (w 0x1c0c13b82ef0652 0xd2a088c1110926 0x133417b427785e6 0x19ec4f4853b0a02)))) (q (q (q (w 0x6b438181f306d3 0x4443e684930986 0x10a422386fe83e7 0xeb437e88470e56) (w 0x14ec136838d075e 0x124c38189e90a56 0xccc08887cd098a 0x14f20f9c1f31402)) (q (w 0x1dc29281f30792 0x96c0cc43a38926 0xf241d185288793 0x6b40f9867b03a2) (w 0x4443e684930986 0xe8e0ff819883e7 0x6b4381846d06d1 0x13c408887cd0986))) (q (q (w 0x228a088c49303e6 0x1fb434741ad82aa 0x103c35e41f38916 0x102420786c886d3) (w 0x1e1420c86c48793 0x13ae20c86b687ab 0xf5231ec0ad1061 0x125429443d58792)) (q (w 0x1f8608887088e57 0xd3e176834f06f9 0x1fb6220843b1181 0x1bfa3f9c32d002d) (w 0x1a66411869902ae 0x27c2411c0470e7d 0x11e4104483188ea 0xf2e23883ca8413))))))) (q (q (q (q (q (q (w 0x205a423c1d11501 0x11e4508481788ea 0x237623787d490c3 0x9b2332c16b0cc9) (w 0xb8c4fa426d916e 0xcfe170833e916f 0x72a348c4730d21 0x3c449241cb82ce)) (q (w 0x11de23b8a22924b 0x60240cc2ed1031 0x127c335418182ca 0x18ee23d863a8cd7) (w 0x1c2a2d1c46b0b45 0x11cc4c2470b88e2 0x1cde0aa873692a3 0x1492238c4710fe9))) (q (q (w 0x1ffa3fac8250a7a 0x10ea3ffc70b0a5a 0x122c25949858882 0x12e625c8a8e932f) (w 0x27c634b83850dbd 0x27d6019817d0435 0xff2508c26b050d 0x38c31a4a238626)) (q (w 0x2a0612d828c94cb 0xd3c18a4a83815a 0x18d2544ca89069f 0x4c2546c0ad145e) (w 0x75c2784a95814e 0x20b641684c2952f 0x2b444980ad145d 0x2a66296878e945f)))) (q (q (q (w 0x85a54dc33909c9 0xd942844a9d83a2 0x17e027805e953f 0x1a92550c0ab050d) (w 0x65424a4aa384b2 0x2a9612c8a430fea 0x1ec228cc3950a31 0x5ea553c17b0a5a)) (q (w 0x92c0bd4aa9894a 0xda61b487409557 0x204e07a88130559 0x148a556c1d50b59) (w 0x33c2b44aaf8752 0x2ace11a82189563 0x2912014c02901fd 0xca44a54a458ad6))) (q (q (w 0xa324a5c3f907fe 0xab255ac19700da 0x65c1424ab784ae 0x26161c689849573) (w 0xa1c14581951555 0x26de4db89de9577 0x23d621588f50aa9 0x1f543ed85930cfa)) (q (w 0x18ae3158486957b 0x1c1a55fc2ff0df1 0x240a088c7090222 0x22345544ac18166) (w 0x27b44ce4ac390c6 0x1f54306837493db 0x2b1e3bd817a958b 0x2b263be81870e7d))))) (q (q (q (q (w 0x2b2e0be81bd042d 0x2b3604d80910d89 0xd43ac83b90d7d 0x1e941dc86d2959f) (w 0x24c3a043b9806a 0x1b3a3a0cacd0d7a 0x5ea566c1870122 0x1ea40bd4ad18f3e)) (q (w 0x17662ec855895a7 0x17c2462c3a91189 0xcbc3dc4ad586b6 0xf4c2b8432b8656) (w 0x25ec462832b05ee 0x20a2195c3a90876 0x26c140457188f6 0x12cc29589649053))) (q (q (w 0x21044a3854304fa 0x13b44be49658f8e 0x3d453a83af0566 0x149c1e7861c95af) (w 0x143628684f095b3 0x1dda109c06f0425 0xb42304adb808e 0x15ba56ec10f0216)) (q (w 0x964293456f872a 0x271603b89c495bf 0x13fa0bac17512ad 0xe1c30b465f8cbe) (w 0x114430b495782da 0x215e163885695c3 0x4c2571c4af0a85 0x22da572c0e50c06)))) (q (q (q (w 0x1c44be4ae78a6e 0x2b9437048099012 0x4e40a3814f0df6 0x1d5416b82dd056a) (w 0x11442fd497d9056 0x188c4814ae588aa 0x2a8c4044623832e 0x2b8622a8ae09013)) (q (w 0x23aa574c17f04f9 0x2a1a475c52d0a72 0x9441564a87899e 0x38c4404aeb81d2) (w 0x2bbe1d7892895db 0x2bc60cb804f0ccd 0x4ca579c5e31055 0x3a43704af58096))) (q (q (w 0x2bde15a82cb055a 0x156257cc65909bd 0x2bf62f68afb806a 0xd43ed85e312f9) (w 0x2bb4370497d8f0a 0x4e40a3814f0df6 0x280c36282d90f0a 0xaf457ec78515fa)) (q (w 0x97457b4aff8eaa 0x29ea57bcafd15fe 0x19b42a588f791ee 0x5b257fc0350fb6) (w 0x26e45708543034a 0x1f6c57f84150cda 0x2bf416382c90fce 0x25f410f8af71532)))))) (q (q (q (w 0xd438a87870ece 0x2b452947158f0a 0x218c149497d832e 0x95c1594863911a) (w 0x2bf606b855a95ef 0x263a504c5a51411 0x20aa580c46f028e 0xd1427a4b03843e)) (q (w 0x14448845018a02 0x21fc44d88f4960b 0x2c1e04b855a91eb 0xf0c004831f0be1) (w 0x121c2aa835f0036 0x3f407d8121023e 0x16442b9883d0cfa 0x116414f85dd0baa))) (q (q (w 0x6e23782c301a2 0x22ea07dc0330431 0x6141f1435f8922 0x11f21f1c1bf038a) (w 0xcc49c446f838e 0x17562d5848c88fb 0x146a2eec1470df5 0x18fc0b6848d0a62)) (w 0x10401d85668a63 0x1273 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741068806),(13,2028481140682241370808809882378269),(20,386605299826214757733571640212996262854666),(26,95),(27,1414162722278776874),(47,7637744776267170939016),(65,7859258829188887683222),(66,11677712430),(68,423388948615282714),(101,65288783422205408773849233),(124,25300533280),(125,96768768688143),(136,1040418382992457758),(147,134696080474144),(148,102815008759950),(149,129207784546474),(150,3468343696068628963350),(157,1035927976296177703),(166,109411771653782901061181479),(169,13651113095330338922551),(182,14905419600110310195234),(186,12416557208),(192,255045873673483133110347685898),(198,14462706747891402465286),(199,10847144912192706764806),(204,1040455772025569454),(214,53332622573593),(217,113261912653878),(221,70124486732194071539032209),(229,19949416053143706691256326),(230,10994736881380184383498),(249,4243233078744483151910),(260,12617969311018801094687),(264,8523413693780991590574),(265,16376553623),(277,247603725700719154157431570448),(290,1378133375436881971),(291,12215115830),(292,1378164162030895155),(294,101167352160406),(310,133605831114962),(315,119861063303371),(337,423370803921633306),(351,10469769277),(373,14794739153262386675778),(387,12027736546106405347334),(405,8966167083895043580058),(415,262473514573395310948597170186),(416,12175328519691929477130),(423,70730646931632093518160014),(427,1630361895557636173),(431,108211921663782136047919145),(436,963870386016690230),(445,113812741644303),(459,1522266157846528083),(460,1522279351986061395),(461,1522279352254496851),(465,1040455772025569327),(476,1089954680358535200),(484,10201276503),(485,12618090910408166268950),(490,14362542169),(491,8707921672962785788108),(493,7563957791726800871560),(496,11142315338119445266446),(497,2028404386284037923464322595741730),(503,977399330801049742),(504,12986944728738331623453),(507,1630433364417462314),(527,14564376781),(528,170435509936178),(538,1711431637256339501),(557,2028478672963555933725056765018140),(561,14832844956),(562,423371354281492506),(566,129207784284330),(567,3948026603128125538351),(568,124829228345221518832894039),(571,103375480398456633684475911),(574,720663361888641039),(582,194620672491619),(583,194621209362531),(584,194621209395299),(586,15705358563),(587,16242229475),(588,16242262243),(604,128106460790951),(606,118210050654367),(613,1621353597059530792),(616,128108541313192),(618,69293514628531661270652851772896010322),(629,711652310518538270),(639,1639370194860736556),(640,129206509478058),(642,103915862720668),(643,127557107581101),(644,130307833036972),(646,129207784317098),(650,1058470170803519662),(652,13651113095330339184727),(654,1878064824006098994),(664,67133518563449852033142546417290903586),(670,16443408564),(684,3539038),(685,1751936541212622854),(686,203417369329714),(687,1769950939722104838),(688,1787965338231586822),(689,14315123789751604543522),(690,282280554242613596177798856738),(691,1823994135250550790),(692,1842008533760032774),(693,15089887040847405711394),(694,51681006338090),(695,111829918476942290041921591),(696,23879015370781403396653070),(697,3514655),(698,3547451),(699,32644465531862044113453116),(706,3514649),(707,3547417),(710,3318043),(711,3416349),(712,3514653),(713,3514715),(714,3383583),(718,963869287847886934),(719,127008761307337),(721,12618009843415447429145),(722,14647165183078376472610),(723,14499591248083033849922),(724,14315123807345938333762),(725,3187043),(726,12617998506),(727,3186983),(728,1058470171944542378),(729,3186987),(731,91583030719784140222488590),(732,2548015),(733,2482270),(734,3547439),(735,127008090284239),(736,3186995),(739,3350835),(740,133605831172309),(741,1040455773166624934),(742,986391134678106271),(743,129204025663563),(745,3547447),(746,213862125977699),(747,109962371203209),(748,423364756406353958),(749,86871888076830),(750,963857188186144801),(751,118761685926043),(752,15637995687),(756,837748702038319162),(758,3547457),(759,3187015),(760,247613398103517356855681695750),(761,3252579),(762,1044962122311065775),(763,3252585),(764,16443482301),(765,15052993570294320398402),(766,3318091),(768,252563344724350999822212349958),(769,103366643630231),(771,3318099),(773,3481935),(774,3514703),(777,3187027),(779,14942313105852063088706),(781,1040450275608510671),(782,16443408569),(783,927843787484176442),(785,127005942538415),(786,10551974489564368805902),(787,10551929453568162258970),(788,1396163716932059167),(789,34760196405659836839591968),(790,396364600662482975),(792,1053969869845168300),(794,100616052662426),(795,8486335540454718029974),(797,27506272499040244306853919),(798,100616455323807),(801,119310770569368),(802,1396179110363324454),(803,14430150809),(804,11585073225236054728730),(805,10551947470165694996502),(806,259998239548003133278107533346),(807,125908511481958),(809,3383659),(810,3416427),(811,7933054830278253674646),(812,3481963),(813,56826413414915290053197854),(815,1819514179955556396),(816,175925820129309),(817,846779544954421390),(818,3652689537967054733318),(819,1053944579131490446),(820,3449203),(821,259998541189180248672323338274),(823,1558298803491651610),(824,10551974509357457203214),(825,34458075451054643992690728),(828,126457998663854),(829,810742502202261534),(831,63778923020348),(832,1053945129088696474),(833,264949393987766175309473579014),(835,247615514018881117783834509318),(836,53332421574688),(837,2028466291749516060052333485178886),(838,29319845736440270149648410),(839,3473502),(840,4243215057748501389391),(841,133605428519069),(844,10604380193),(845,1801471740409708595),(850,133605830893746),(888,127008023109787),(901,12618090910408166268998),(906,1753174),(914,63227824668704),(915,133603280773274),(916,133603280773277),(917,1094503367748239538),(919,69823878784448976383066262),(920,1562782060006162458),(921,2028448957264014187374941544284211),(922,28411786127989469291421710),(923,436900847075950617),(928,963870386016215063),(964,103366643802285),(988,1094495120471548102),(989,2629919),(990,51681073430560),(991,2629726),(992,103366643826839),(993,3468204076233776087054),(994,102816283074587),(995,3449209),(996,1382641371768242182),(997,837722313356206107),(998,1094503917638443206),(999,1026940026482163865),(1000,203967125225532),(1001,4280081525947692154912),(1002,3506270),(1003,3468397745861227175958),(1004,423355959239426062),(1005,3383390),(1006,6980091992),(1007,64987511270063823201181838),(1008,1058472916629209118),(1009,436900847076180000),(1010,2028448957264014187371642338213922),(1011,7785398360),(1012,63777580384288),(1013,3481959),(1014,115459191160925),(1015,120410952958111),(1016,1058466873409683663),(1017,109412682432649),(1018,133605830852786),(1019,127008023109834),(1020,1094495670428688586),(1021,1630397080533745738),(1022,8966158066798841749654),(1023,517963990832963654),(1024,129206509478030),(1025,3547423),(1026,1058448728514674830),(1027,11142297321521979711530),(1028,133605830910135),(1029,1094478076094898346),(1030,10738720910),(1031,133603280773279),(1032,7637789803462384893968),(1033,120410080772283),(1034,120960977617055),(1035,10551947470165694996494),(1036,1035948325181448397),(1037,1040440377856114857),(1038,133605831188693),(1039,8523422703179806228630),(1040,11142315338119512449038),(1041,7600878243190485016591),(1042,133605831123122),(1043,968374535870169230),(1044,1396163716931960863),(1045,21475319856),(1046,1040455773099507878),(1047,1053962173465329862),(1048,12765561280205473407007),(1049,7490080713748104462364),(1050,100062068129825),(1051,932341340871843994),(1052,127007083249801),(1053,1094503917571063974),(1054,3514721),(1055,2892097),(1056,3449143),(1057,3121473),(1058,517963988148158493),(1059,129204361732238),(1060,3383643),(1061,67962582286409492337299852447543697422),(1062,6715330998190666883126),(1063,3416379),(1064,86322065391674),(1065,4280068013498871275549),(1066,3440734),(1067,1842027227269890082),(1068,3481903),(1069,13892698187),(1070,2028456387322359838346025126608906),(1071,1094503917638443174),(1072,10551929453568162258958),(1073,842274846889296024),(1074,3383607),(1075,1094498968695120082),(1076,63777580482592),(1077,118210788769881),(1078,1035946125889749142),(1079,1414228693312036890),(1080,3449175),(1081,3383639),(1082,9003105611335123484846),(1083,2547999),(1084,423364756406321166),(1085,1040432131183337622),(1086,117659958714422),(1087,3416445),(1088,87971601793177),(1089,102815075917977),(1090,1035948325248549014),(1091,133606032556210),(1092,16309330098),(1093,29319919527920163138961440),(1094,101716571013289),(1095,120411020517526),(1096,1062978718233223343),(1097,932341340804694166),(1098,1094503917571096746),(1099,1094504467595583658),(1100,127008760971335),(1101,3416411),(1102,1094503917571162290),(1103,127008023109774),(1104,118211393167502),(1105,6308626464),(1106,127006881996969),(1107,51680267993117),(1108,3579078226248215167008),(1109,1017928976452960352),(1110,8633787858466026315806),(1111,8929278060856559296542),(1112,1053905541636317280),(1113,1094498968963571890),(1114,113262181089338),(1115,34458075595187426402336840),(1116,118761685950614),(1117,1612345298024587305),(1118,102816686727321),(1119,842269349196808334),(1120,14631010397),(1121,129206173802669),(1122,8966144560948835467414),(1123,175925014822929),(1124,3039547),(1125,3383667),(1126,716158662750707862),(1127,968361341596418201),(1128,25568968736),(1129,63777848918048),(1130,63777848688669),(1131,87421577068602),(1132,837768498281513018),(1133,87971601817750),(1134,28723388447),(1135,702645111263797276),(1136,102816753819802),(1137,981868288160776281),(1138,27649343520),(1139,270248416590954522),(1140,837755298839748666),(1141,35364843809933331624427554),(1142,1400645325454360590),(1143,118208238706845),(1144,16616688732438838669006218255830958086),(1145,247607957051759260403119505414),(1146,1032515441575013017177448480794),(1147,206719998132333),(1148,206715904262229),(1149,6862832853051513225232),(1150,206715971444761),(1151,102816283836477),(1152,3416435),(1153,1040432681274695830),(1154,1094501167718318230),(1155,1058448728716075162),(1156,972895731106103367),(1157,932345739924988058),(1158,13208332681418425950255),(1159,6899906538516784529551),(1160,129207314800782),(1161,12323321309246175920142),(1162,1053962723422486682),(1163,986391685037899935),(1164,7600842272125008134288),(1165,981897978128900186),(1166,119857237205085),(1167,981897974974726161),(1168,120410617757855),(1169,120410953302203),(1170,1053962723153674399),(1171,133054732345422),(1172,120960977617083),(1173,8486321992267675230262),(1174,103915594293390),(1175,96218677321870),(1176,2028466291749516073564784185065478),(1177,127008760971369),(1178,6494015110253986848910),(1179,8670987648019868377263),(1180,14942159963120948469775),(1181,1058466323049865370),(1182,170435509936150),(1183,14315123789751940145186),(1184,972895730905194646),(1185,134702590918808),(1186,1094495120404332698),(1187,3449191),(1188,8486326530506415726742),(1189,8412710711340798935190),(1190,1058470170803527855),(1191,119860593033306),(1192,481935743771099215),(1193,990912329042026706),(1194,129207784300717),(1195,16617317549038692323230089747301154833),(1196,8560329705972183711912),(1197,126456253759655),(1198,1035928531555958934),(1199,1035928531287367830),(1200,1053944579802652841),(1201,1035928531287408799),(1202,15533252941954410799142),(1203,127008761258150),(1204,1094477526070509718),(1205,1094477526070542490),(1206,120960976576539),(1207,133605092802710),(1208,1094495120471548054),(1209,423355959239458838),(1210,1094498968963555482),(1211,129207314800838),(1212,63777983397948),(1213,120410617782426),(1214,1040434330542137503),(1215,2842911),(1216,7718289496),(1217,122407096840658888262115334),(1218,120406858768467),(1219,53332421525578),(1220,175925820301344),(1221,29058629680),(1222,21475098653),(1223,6308724768),(1224,86441664356061815668711446),(1225,8412701696994047139994),(1226,1040449725517127830),(1227,13208386729564038815782),(1228,716156463458951310),(1229,2028466291749552967052931537059846),(1230,1099011914909311159),(1231,21475270688),(1232,118208171557006),(1233,65289410570967669760229521),(1234,127008761110697),(1235,14905419600110645796898),(1236,269902968788159846498022473772),(1237,6937391252185562137352696987500616),(1238,269902968788159846498022473789),(1239,15348127970173423124512),(1240,3407966),(1241,436900846807285789),(1242,51680737902614),(1243,63228227584060),(1244,63778922938460),(1245,819708464603004982),(1246,8486475169637500305608),(1247,534850550051423518200377278608),(1248,133605160050871),(1249,118761685926047),(1250,14497276083),(1251,87971601694743),(1252,194071587815516),(1253,94907170881870340119027738),(1254,1035945575932575944),(1255,102816485294234),(1256,423386197420032025),(1257,87421510402081),(1258,3514711),(1259,423371354281426970),(1260,118761685434451),(1261,203417369460818),(1262,103366642786331),(1263,208914927550524),(1264,118209849516210),(1265,73450729886136926427529384),(1266,116010826260658),(1267,71032878431571747421151432),(1268,16376553698),(1269,8560329705974331457736),(1270,73450582312183786861117594),(1271,29319808829438021958082586),(1272,927827294809759772),(1273,8043492043707663343646),(1274,96768767614991),(1275,16443408573),(1276,73450951463264434129682638),(1277,127558852821031),(1278,972895731106177177),(1279,118761685926041),(1280,1094504467595583690),(1281,175928370495513),(1282,118761685827735),(1283,1035946675981107400),(1284,269902968788123804504984715298),(1285,6937420966373282454330931436748870),(1286,104576031423286146071388186),(1287,25233875032),(1288,851281496925184150),(1289,14056855885013754511392),(1290,1094503917571203273),(1291,133603213525146),(1292,8966176092744169717970),(1293,4206317070399367184467),(1294,824258249557745814),(1295,35062427860563494133268512),(1296,990912328639144093),(1297,8486475169637231820950),(1298,7748434238013682426006),(1299,13355929156955920621615),(1300,129207784661197),(1301,120960977617053),(1302,129207382008015),(1303,932346290217803935),(1304,208914994790459),(1305,51681006321696),(1306,16617195862012337906097615701350277143),(1307,981871586695684126),(1308,13893156879),(1309,128657021952174),(1310,208914927550523),(1311,133605160050838),(1312,118761684885527),(1313,1094477526137757862),(1314,16617317571325240029249762260622311458),(1315,1026942225773822109),(1316,129207784562893),(1317,14765744330),(1318,21475319840),(1319,1094503917571219657),(1320,522480785271013458),(1321,102816619479190),(1322,1058449279075868826),(1323,87971601760283),(1324,1094478076094898330),(1325,129206509478086),(1326,932332544577454225),(1327,1044962122311327951),(1328,1058466323519676623),(1329,1040451924875927757),(1330,100616052662429),(1331,1026938926232305817),(1332,1666395090622799925),(1333,1026942225639629000),(1334,127007486197961),(1335,1058472920723677391),(1336,25233875048),(1337,127006881923177),(1338,133605361270971),(1339,133605160050841),(1340,8634116677871190270156),(1341,15570698349),(1342,1053962174002225353),(1343,1094503917571219669),(1344,133602945056918),(1345,133602945056927),(1346,1035927981598785678),(1347,127008761045161),(1348,579425459663930110099156361358),(1349,8670987648019868508330),(1350,101167351988383),(1351,128108541165735),(1352,1040428282691272873),(1353,10551947455322220896270),(1354,824246703410593945),(1355,8707921672960638042284),(1356,133055269216342),(1357,13355924648408021327914),(1358,1058442681200779430),(1359,130307833028780),(1360,968375087236792473),(1361,1094498966815842487),(1362,73450877460089516103991465),(1363,1089970077414260853),(1364,124806650757288),(1365,8412557571359201657000),(1366,129205234262191),(1367,1099011914909573335),(1368,123615100178952994481725446),(1369,96218677125262),(1370,1040432131183337627),(1371,103366643867802),(1372,1040432681274720431),(1373,69823878640316744065187990),(1374,73448811005867911578877978),(1375,7600770183740147687454),(1376,8523364137141049614495),(1377,8375664084311025746090),(1378,423381800648753166),(1379,927840490828922958),(1380,8486430115490425069607),(1381,96768767647783),(1382,69518842685763405895426071),(1383,837753099749113888),(1384,98967590600800),(1385,1035926881885814886),(1386,247616118481759394950677610502),(1387,8966176086144348250290),(1388,1094494020557021362),(1389,927794302950825999),(1390,539805937133561809179447034001),(1391,1099011913835569335),(1392,14942313113000029519938),(1393,1693417238478741543),(1394,15052993577442286829634),(1395,35365286531783956445626440),(1396,1396146124410445865),(1397,103366643851421),(1398,87971601817753),(1399,133605428519099),(1400,70730683775565250262589585),(1401,27649335344),(1402,788217906391629969),(1403,102816619511962),(1404,1914089222441812010),(1405,432),(1406,117570471193471488694116358),(1407,11812053053),(1408,6510051359),(1409,21476286523),(1410,1058466322848276639),(1411,117570471175457090184601610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564808,get4 s2564808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d2584c7410df5 0xa1a585c44701b6 0x21bc58546a58d4a 0x74427a486f81b6) (w 0x7b40fb84f49617 0x2c36015806083ef 0x1392587c48b0a3d 0x2c4624589b10caa)) (q (w 0x2c4e135826f0509 0x1bb258ac047102d 0x1f241244b178a5a 0xb642a685449633) (w 0x260c0b64b1b8cda 0x2c7e2048486963b 0x16262b0858901c1 0xfb2590c567134d))) (q (q (w 0x212591c2df05c6 0xcc0be82050436 0x5a458c4b25843e 0x2c9e11482dc9633) (w 0x1b7a594c4470aa9 0xbfc4864b2b8596 0x32600980c8965b 0x2cbe01e80430b11)) (q (w 0x2c7c598c45913e1 0x2cce1988016963f 0x247a59ac0390fb1 0x25e248fc487088e) (w 0x8b410c4979888e 0x1bca59cc1cf166f 0x1c5c2c448239046 0x1d0404a86b69677)))) (q (q (q (w 0x11c0914b3d87b2 0x8c40c8821a967f 0x164c1ef842a9683 0x21e60c388789687) (w 0x5ea5a2c5ff060d 0x25ca5a3c2370472 0x2d0e3f187d51686 0x1a9a5a4c7b102f5)) (q (w 0xdc43374b4b888e 0x115c22985fa86e3 0x115e48983fa88a7 0xb8c3b489510edd) (w 0x83c2dc827c9227 0x2d3616589b68b73 0x2d3e022803f0ab5 0x11925a1c0db1685))) (q (q (w 0x80c40b4b518476 0x1f5451989d70ae6 0x15025a9c0db057a 0x1d0a5aac4a3093e) (w 0x26b25abc7830136 0x26b62a8855506ba 0x10b2586c2371619 0x11144d8889b06aa)) (q (w 0x2d6e42b8ae496b3 0x1cea5aec2b503f9 0x87c0324b5f81b6 0x32e14880ca96c3) (w 0x2d8e147824f1541 0xa0a5b2c38315c9 0x140c0fe48ed91da 0x11920fec02b03a6))))) (q (q (q (q (w 0x55c34b4b678486 0x10242a34b69829e 0x2db617f84b696d7 0x2dbe16782cd0cf5) (w 0x1f925b8c14f0dbd 0x2dce3c987170ed2 0x2dd610f803300c1 0x4320cdc1ab0335)) (q (w 0x17c25bbc2d103f2 0xcf42174b798722 0x7b40bd433d81b2 0x2dee0c3899683db) (w 0x2df63a980470de9 0x1ada5bfc6130731 0x1b0a5c0c14702aa 0x106434a4b838832))) (q (q (w 0x2e162438b83070a 0x1b7a5c3c4190d7d 0x111c5c24b8988b2 0x2e3654c85549717) (w 0x2e2c5a588e3123d 0x12ec1ff491f970a 0x2e3e46087e29717 0x11c5be80db0ee9)) (q (w 0x108a5bec123023e 0x2e461fc83ff0652 0x932474c8e90ead 0x116446f424d8146) (w 0x2e5607886349727 0x2baa195c4a70655 0x56c5764aeb859a 0x2cf613c8b3c972f)))) (q (q (q (w 0x1f0219ec4750679 0x92c4f6447580de 0x27b612e8ad68f83 0x28420fec23703f9) (w 0x12844d44a1184de 0x23ae0b588ea9353 0x282243ac25d10e9 0x5a41f14a098942)) (q (w 0x2b5e3b48b3a87c7 0x23c200dc13f0035 0x11ec096413f82d2 0x11ee0b88aa4825b) (w 0x212a478c4731589 0x11ac58f447988f2 0x212e234886e88d7 0x7f2437c4930a45))) (q (q (w 0x11cc50641fd859e 0x23ae25188ea88e7 0x26ca234c46912f1 0x3544f74979829e) (w 0x226c48084d493df 0xe44120866a89ab 0x294428d84fb09fa 0x1964296848b144e)) (q (w 0xe4642a86690d1e 0x26da506cabf0e09 0x1d62513c7a51182 0x1a6a3aac7550812) (w 0x26cc36d469b8006 0x237c3724aa58eb2 0x276620089d8957f 0x2b162ce840915a1)))))) (q (q (q (q (q (w 0x278258fc1cf02f5 0x2c44474b3b84b6 0x2e660aa86be911f 0x25a25cdc7c10fe9) (w 0x18d24a4c2591292 0xd3c1bf496982ba 0x95c058895c869f 0x22f44ad8a52973b)) (q (w 0x57c44148bd8146 0x2666025899892b7 0x284e2238a131651 0x2e7e16c82bd0ec5) (w 0x3225d0c0770519 0xad458040c98522 0x2040b080c29747 0x10241fc8714974b))) (q (q (w 0x192c4714ba78802 0x23405586b7170e 0x238e0ea8af68c97 0x2ea60a781470da9) (w 0x1c125d5c1470df1 0x3a45d44bad828e 0x272e2ba89ca975f 0xa4a5d8c2b5156d)) (q (w 0x1e40c88271017a 0xeb459d89c1051a 0x231a05ec0b104b6 0x5ac28f42718f7e) (w 0xd74399451f82d2 0x2a6416389b90a36 0x19f442a8669171a 0x1e3c3c387670fb6)))) (q (q (q (w 0x1b8c4608b4c8e67 0x111c2458732918f 0x10543c5878f0f1a 0x1cce34484090822) (w 0x26b23c5c395161d 0x2ec416c4b0f888e 0x12545cd47bf8f7e 0x2cee12c82b303aa)) (q (w 0x192a5a6cb010df9 0xa8c387464b8166 0x1a225c6c16702d2 0x269c16e4b9b8812) (w 0x261c19b8bb18c2e 0xcde3ed85e3133e 0x267c4c383551761 0x105420887db0bc6))) (q (q (w 0x192c33c8ba69763 0x1a2420484190e2a 0x192e3df87d50ae6 0x14425d9cb9b0e29) (w 0x1d8446c822f0a06 0x1d8c5c381f3051e 0x2c3a46cc2f90ebe 0x2932587c7db0cfa)) (q (w 0x2ede3ed8bb58bc6 0x5f40c885e111b2 0xff403b8ba113c2 0x2c43448401174e) (w 0x178632587bf1766 0x192c2f080bd1765 0x154c0f3866a817b 0xaf4519899f0a82))))) (q (q (q (q (w 0x19b42f184510a5a 0x1f8c1ad87db0cfa 0x8cc0c882168bc3 0x2f45db87568c97) (w 0x131453d40bd8f7e 0x1c5246cc5410aa6 0x29ee2008409111e 0x1d8a4f2c07713c9)) (q (w 0x29ec3df8981176e 0xebc21d47bf817a 0x1f8a3dfc0bd0f7e 0x1efc22080bd14f6) (w 0x1e6c42888c6817b 0x2e3a399c2950e66 0x231e05e87bf81d2 0x2f413c85df0e65))) (q (q (w 0x2f403a88c70802 0x1e6c2f087568e67 0x1a243b487170f2e 0x1d45d347338e66) (w 0x2f439988c780da 0x1f6c5da8aa48e67 0x2e3e07a8aa581d6 0x2e3a5d9c2bd1601)) (q (w 0x1cce05e873314f6 0x13dc1ff83770431 0x24dc03680750a1a 0x2c3a286cb9d03aa) (w 0x1e0c54c87670f0e 0x1efc2048411082a 0x125c39984d30a1a 0x143605e80f5017a)))) (q (q (q (w 0x1e5c3cd85e110a1 0x1f8c46086890ed2 0x2f428680cd171a 0x2a922f0c0bd118e) (w 0x2f428685e114f6 0x1cc03a85288a1b 0x1b45d387e68bc3 0x1cc03a85270a56)) (q (w 0x1a5205ec50d017a 0x1772286c15702aa 0x4e420483d5152a 0x1e0e2968a508e67) (w 0x1c1438488af072a 0x18d42ee81470dfa 0x18d22eec0bd0272 0x32c0bd46358272))) (q (q (w 0xb341d882f5078a 0x7f412b8ab700f2 0x11a2065c0810146 0x1c2437a852d057a) (w 0x32c17ac1470dfa 0x1a645c081390bba 0x32e05e86351752 0x18d40658b9d05e9)) (q (w 0x2b44af40cb817a 0x2ebc17a45dd8196 0x32e05e80cb0bba 0x10ba2eec8bd1701) (w 0xde4001833301ba 0x1bd404f86f90b02 0xbfc0a386fd0dde 0xfa416f82f9060a))))))) (q (q (q (q (q (q (w 0xeb438a840907ce 0x28c0408079071a 0x26c4438889b04b6 0x2eb405a85dd10aa) (w 0x9e431a8b811752 0x258a04fc0cb017a 0x66c06140cb8272 0x1b403386370512)) (q (w 0x27c0658b8100e6 0x2e5204fc0bd0272 0x66e2ee80cb8272 0x13e44d481dd152d) (w 0x154c383845108aa 0xaf42638391136e 0x1bbc37b852d0a82 0x2143ed867d0cda))) (q (q (w 0x10e2144c4090dea 0x1f3c220886d0686 0x1c544db83ab111e 0x1c2437a8289057a) (w 0x28c0cd81470e06 0x32c5d68b81092e 0x28920cdc0bd013e 0x66c1d7825b0146)) (q (w 0x27c0658ba91702 0x32c5d480eb017a 0x2a6a04fc0bd013e 0x2074230419b8916) (w 0x1c2445787828513 0x95c03c838d028e 0x2040518bad11c6 0xbd4182cba91702)))) (q (q (q (w 0xbd605e809f0c6a 0x118417684d10a21 0xb4401581fb021a 0xe9c0c8828f15ba) (w 0x96c03c828d050e 0x28c04082f51676 0x2e0434c8ba9046a 0x27c05e81390c6a)) (q (w 0x4d40258b6885a3 0xbd609c806d01c6 0x14dc33783550cd5 0x1f9c3ee889b0a72) (w 0x13c55943919362 0x19ec0ee83908873 0x51c37e86f70dde 0xa341438191051e))) (q (q (w 0x1cc0368075174e 0x33417a8b81175a 0xb4604f80bd05a2 0xc1217ac1470e05) (w 0x27c16880cb1676 0xaf446c4305817a 0x19f433682350a5a 0x51c37a87090fb6)) (q (w 0x32c182809f0d32 0x1cca04fc0bd05a2 0xb4404f8401111e 0x96c03c409f817a) (w 0x28c040809f075e 0xb440658ba91702 0x32c5d480eb017a 0x212a04fc0bd05a2))))) (q (q (q (q (w 0x221205ec84f057a 0x2c44b740cb8162 0xc161d5892885a3 0xe461fc80750261) (w 0x19222c0c8d10aa5 0xebc13645dd9192 0x2cf458445c98b92 0x18de1d6826c8c6b)) (q (w 0xd8c53c4649892a 0x207431b47338fee 0x52c34a4637892a 0x1efe09c87ee8f07) (w 0x26f23f7c0a91331 0x54434b484b875a 0x2bc51f48858292 0x1e0e3c186b4915f))) (q (q (w 0x234a45ec6770a89 0x22143c148c78a56 0x221601a898e8f07 0x1bf437c89510e0d) (w 0xd406d842a9193 0x2366023887891a3 0x1dda4afc2bd1109 0x51c3d1496f9756)) (q (w 0x29ee0a386fc931f 0x1ad254cc98f0e0d 0x5543684aa58282 0x2e6405488da9613) (w 0x2d4455e4b0f8272 0xd45194abd806a 0xbb417784609467 0x1b240a886a89677)))) (q (q (q (w 0x25fc239450d8a1a 0x61c2dd820e967b 0x13ec45b4b51806a 0x29ec3c84b8d8706) (w 0x124c1b38288971f 0x36c55e428993f2 0x14dc5c6855693f3 0x26c4464846910fe)) (q (w 0xd438387010a26 0xaf41ec86ff171b 0x27e4220895f12de 0x23425d5c441057a) (w 0x20aa398c0db0e62 0x155c1c189a903ce 0x11a42f6887f0a6e 0x1bdc37c85591362))) (q (q (w 0xd415e87310dfe 0xd8c27a81bd03cf 0xf1c230835306ce 0x134c14489bd071a) (w 0x22bc59d84411756 0x1e445d986fc8ab3 0x2af22acc8af0ab2 0x97c29e4731857a)) (q (w 0xb0c06a8abc91a3 0x2ed60c182809757 0x2e32552c13d1549 0x2ca25c6c6ff057a) (w 0x3343984bb78cfa 0x2ee60ad80a90262 0x1ddc5dc8b010df1 0x36c5c64bbb857a)))))) (q (q (q (q (q (w 0x2eec1ec8bb90e62 0x108c14484630882 0x1cc62ac8b3b079a 0x1e4415e8b971699) (w 0x2cec23184230e62 0x2af2398c559079a 0x2a415e844114ae 0x2f44d74a5782b6)) (q (w 0x1ddc52b86f912de 0x108a05ec0350882 0x1bfa4d7c3cd14ae 0x22dc0f349f993f2) (w 0x11a425185370706 0xf6415e851313f2 0x26bc26984f5037a 0xd4c2008441017a))) (q (q (w 0xf34211836306ce 0x2e5c53d87e2817b 0x108c32480bd0f22 0x2cec23184010882) (w 0x1cc42ac83cd08c2 0x129c4ac40bd806a 0x1e8a0f3c4a502e6 0x4f437f45599612)) (q (w 0x86a324cba90dca 0x2940624731846a 0x53c37149af8102 0x1adc0a486d493f3) (w 0x61c34e4a57954a 0x94c58f4aa58d5e 0x22d639388b484a7 0x22d40b08727159d)))) (q (q (q (w 0x41c09c80bd0882 0x16ea080c4630202 0xe0445b45bb806a 0x1a244a88411082a) (w 0x144c22083d9116b 0x1d843ac8abd8eb6 0x1bd43f7869e9613 0x2c245cc814702ae)) (q (w 0x1fbe05e87530eb2 0xe34305808d08ad 0xe44a8868f166a 0x1e8c37f86a90672) (w 0x255a01cc0350eee 0xb241148411082a 0x2c044518689058e 0x1d9438986f90d46))) (q (q (w 0x22d222bc0350ef2 0x115c1c286b10d56 0x14e458e847288af 0x89c114889b012e) (w 0x26c459a84010fce 0x1aa43a280391146 0x1c643bb87a30dfe 0xf6422b879d0ed6)) (q (w 0x94c1564039806a 0x110401c4253855e 0x4043f784bd0a26 0x115e058828c8073) (w 0x1fbc01c8259032e 0x1aae20888b68073 0x149a358c7011192 0x22d654882a5075a))))) (q (q (q (q (w 0x22d45b78b0115a1 0xb3c16682b50bf2 0x22de11a80e90e4e 0x4043f784bd0072) (w 0xbd4568403988c6 0xb3c2fc88b502f6 0x8d40748727059a 0x1fbc25e80390d32)) (q (w 0x253a01cc4630202 0xe43ab84bd116e 0xe60808463017a 0x40601a8b3d0241) (w 0x1d643a98abd0ec1 0x97434045f9817a 0x2c8245ac0e50fdf 0x178c04b80d9133e))) (q (q (w 0x228c3ed812d0202 0x1e8c37f8745008e 0x1e743b587190eee 0x2dfc49f48b7806a) (w 0x104420a82c7066e 0x1be43f18b011146 0x1de43b287130efe 0x21445b851307b2)) (q (w 0x1ac43f14337806a 0x1ac601a83810706 0x25441ba838d1211 0x2ec2484c0350672) (w 0x242438f87ab0d56 0xc7c1c0860b011a 0x1a3c09689130802 0x11c28983d90fc6)))) (q (q (q (w 0xac0ec4909806a 0xcdc48486b09227 0x21445b851307b2 0x118c01c85f9116a) (w 0x296219bc0350882 0x76415946b181d2 0x9643588103059e 0xe4231833703b3)) (q (w 0x267c5b943378bf2 0x104420a83810bc6 0x1f8c3ed82230442 0x1e4439680351146) (w 0xe422083370eea 0x51c58786f4866f 0xf3446845f98eb2 0x6141fa85271632))) (q (q (w 0x26d414082f90476 0x11c08b80d906ea 0xe3423988b50dfe 0x254444d88410c16) (w 0xce44d888550d1e 0x1dac3bb87a30e8a 0x2142fc85130882 0x22d44b743f5806a)) (q (w 0x118c01c88b4916f 0x24264ff8b8091a3 0x1f3c3f3835315cd 0xe341c189090802) (w 0x51c383870112a2 0x234401a8b8107b2 0x144c22081e707ea 0xcdc05e85f9116e)))))))) (q (q (q (q (q (q (q (w 0x17e40ec84630072 0x2f42318039066e 0x1e4445a8a7a83b3 0xe419b81d90eae) (w 0xe631b8463017a 0x1e843a288d90dfd 0x39446741d9806a 0xcde0de82b083cf)) (q (w 0x2c3c3f18401115d 0x2f43ac84630882 0xd7c42b4353806a 0x10442d485fb0b56) (w 0x51c58087e30702 0x251c1c183530dea 0x144c220873b10aa 0x1d6c3a9870f09a6))) (q (q (w 0xa243af87590ea2 0xd4e01a80bd0072 0xd4c04fc035013d 0x2f401c82890eb2) (w 0xf1c1e689bc86a7 0xb6415a85ac86bf 0x1ca40818a1687eb 0x40e01c81d508c6)) (q (w 0x17e61b383631121 0x762081c10306a5 0x228c5648187175a 0x1314288821f0bb2) (w 0x1d120ecc0350fba 0x108c0f381d91376 0x7661af884b0802 0x83c2dc823b0b6d)))) (q (q (q (w 0x13d40de81d88b6f 0xd7c230836706c6 0x21459d835308c6 0xd401c82890206) (w 0x61c566870483b3 0xe41448b9c8b73 0xf1c1e98ade8c6f 0x40c31b81d8878f)) (q (w 0x108c511410386a6 0x7661af81e7015e 0x1bf453d80470b6d 0x1cb40de818703b2) (w 0xd9c1b185f909ea 0x1e443cb835f08c2 0xe42318b3b0512 0x1d0c05e87570eea))) (q (q (w 0x18da0ecc0350206 0x7641e384610bf2 0x40c01c80bd0eae 0x2f60a786ea8073) (w 0x1972081cb710eed 0xd404441d98be6 0xa2601a87d28113 0x65c146823b11cd)) (q (w 0x47e01a811e86a7 0xf9a091c0350245 0xd42434367806a 0x48601a8120878f) (w 0x10b2092c0350249 0xd421543e7806a 0x10a601a84288857 0xfb21f5c03507d5))))) (q (q (q (q (w 0xd41f443ed806a 0x10b601a842e87d3 0x1f621bac03506e9 0xd43e1442f806a) (w 0x118e01a88a688c3 0x1f8a243c0350aed 0xd444544f5806a 0x16de01a89808aef)) (q (w 0x26d22f9c0351321 0xd44e845f9806a 0x197601a87da8c6f 0x1f9a396c03510a5) (w 0xd442a47c3806a 0x1f6601a89b08fa7 0x1a3a3eac0350fa9 0xd4151468f806a))) (q (q (w 0x1f6e01a8a0a8547 0x1cda3f1c03512e5 0xd40424737806a 0x1f9e01a89aa810b) (w 0x7ca2b6c0350ad9 0xd452841f3806a 0x6b601a81ac9097 0x26da429c0351371)) (q (w 0xd42324855806a 0x222e01a88a288cb 0x1ef2237c03508dd 0xd447a47bd806a) (w 0x228e01a8b109123 0x2d0a2ecc0350bb1 0xd443c48a7806a 0x22be01a897890f3)))) (q (q (q (w 0x2d6245ac0351649 0xd44eb48b7806a 0x236601a8b2291a3 0x2d4a473c0351709) (w 0xd439a48f5806a 0x242601a8b668e6b 0xfc24a7c035144d 0xd448f43f1806a)) (q (w 0x1f7601a87dc923f 0x26ca4abc03516f9 0xd426a4973806a 0x18ae01a862a89ab) (w 0x284a138c03504e1 0xd450f4979806a 0x1f5e01a87d69303 0x1f5201ac035167d))) (q (q (w 0x27541f549918b26 0x1d0431a86f29357 0x1d0610d80848c6b 0x17ea4d8ca8f042d) (w 0x21220bc413082e 0x74424c49b38c46 0x26d61168217105a 0x14424dbc0d10241)) (q (w 0xedc2f849b989d2 0xf061e085f09377 0x6ea4dec3ab1329 0x6ee0ca84cf0522) (w 0x2746072815d0261 0xb5a4ebc5ed05b9 0x7142b3816d056e 0x82c0bf8185037e)))))) (q (q (q (q (q (w 0x282e2f685bd041a 0x1c240a788db0dd9 0x1b4c0508139028e 0x236e0a381550e12) (w 0x1f52509c3790f01 0x288e0928a1f8ae6 0x4d24c5c98b15f5 0x21fc3ec4a2780da)) (q (w 0x29ee2e9882894a3 0x25da46dc8db0f49 0x226c21649778652 0x3d40388914951f) (w 0x2b360ea8a84957b 0x12fa573c1970985 0xccc216450f8a1e 0x2c3e1ca80889613))) (q (q (w 0x10b2588c9d50e15 0x17742b74b1d872a 0x25fe4bf842c8bbb 0xa82423c84702f5) (w 0x205a0f0c1e903c2 0x10aa0f4c0db12fe 0xe541f6497f872a 0x1d6433086e4963f)) (q (w 0x5460a882709643 0x2eaa591c1d507e9 0x74459b4b25889e 0x2cd64ea83ec83a3) (w 0xdd259bc09b0fc5 0xf96306812507ca 0x17c228ec51d0fb1 0x226c226844b067a)))) (q (q (q (w 0x1f644a8830105f6 0x212a2f8c3390c76 0x139259dc4a3093a 0x17c259ec16702d6) (w 0xe5431d8b3b05be 0xce43ec8655167a 0x18ee02381248be3 0xf1a59dcb230109)) (q (w 0x6bc0324b3f888e 0x2d3632c868e9687 0x15925a9c19d042d 0x6943264b5984c2) (w 0x108611d84208c9b 0x2d9e16782cd02f5 0x155a5b8c3390859 0x101c2fd4a5194a2))) (q (q (w 0x1bc48344038806 0x52c15d87bc96fb 0x1cb6296872c96ff 0xbfc4d5c9ab0fa9) (w 0x78c13288f2970b 0xb7405b81a3000a 0x29420d1c1230172 0x14b44294265857a)) (q (w 0x2946345836691e7 0x12462488189096d 0xb625c6c2b51109 0x27543ea41a38346) (w 0x13925d8c3671757 0x2d5c37e4b4d969a 0x22aa5abc70b07d6 0x1e4454d85f10912))))) (q (q (q (q (w 0x86c0278777157a 0x1c543a2882902fa 0x50436480a3014a 0x1e8c03886ff0d32) (w 0x174c15981bd0d02 0x87c16c868f0cb2 0x1b415682b505ae 0x22ae57d85ed00de)) (q (w 0x22ac0508af50a19 0xad434082d90272 0x17b4037806d055a 0x2e3415648ab95f6) (w 0x504037806d1773 0x28c05686c90dfe 0x154c1b08a089777 0x1e942968855047e))) (q (q (w 0x61c11087a1113a 0x22ac2698907010a 0x1f6443f80710e32 0x174c14081a10bf2) (w 0xb5c5dd8745011a 0xab457d85ed056a 0x1d64455c06f00da 0x2ef6296851a9777)) (q (w 0x2a42151c2430545 0xed41cd4a918466 0x1e3a1dac3eb07da 0x2c1c3a74bbf913e) (w 0x2bf44c4893e9783 0x10bc1078121001e 0x19742f181c71042 0x262657d88030b7a)))) (q (q (q (w 0x268a5dfc09b177d 0x24423049a382c2 0x8640d3880488c3 0x50439a41a783aa) (w 0x2f16074810a9787 0xdd25e3c1390269 0x92c1434bc9808e 0x8bc0bd4bcb851e)) (q (w 0x92c3258217179b 0x1b240a086fe979f 0x22c43d04bd19702 0xb6c4218b289163) (w 0x13d44c283e89087 0x2c7a4c2c7d310e2 0x28dc37f4b1f85fe 0xbd617a879e9653))) (q (q (w 0x13c25e9c30f0e29 0x287c40b4bd583aa 0x229e22388a6902f 0x2f5e0d488e102f5) (w 0x20da5ecc09507d5 0x294a513c051144e 0x3d43e04bdb832a 0x9325eec2590fea)) (q (w 0x2f7e07a8a5904de 0x2f7c554829108f5 0x124c4b58a5903de 0x2f743bb809f01ea) (w 0x1b7c16786b097bb 0x2f7e14888af1552 0x2f86053896f09e9 0x9643fa8bdf050e))))))) (q (q (q (q (q (q (w 0x2f8e3bb87730812 0x111c5f18be11795 0x1dcc2048bdd0eea 0xe341b34bdd8eee) (w 0x206c4398adf05f2 0x21a456385e30a56 0xad416782cd1406 0x55412c809f0d62)) (q (w 0x2f7436188af0dbe 0x206e3bb87730812 0x111c3ba83a91441 0x1ac415a87370882) (w 0x1ac620c88af0dbe 0xa345ef84bb10d5 0x2d8c55080ab0fea 0x206c04f86b10d86))) (q (q (w 0x1c52358c2590eee 0x1cde20089c10812 0x2ea456f852b0511 0x3a40778075123a) (w 0x2e04093481b81ea 0x21ec48580a30426 0x49e52c82b504b2 0x1a04435c4931011)) (q (w 0xb42093c259024e 0x206c09342d1861e 0x2b7a093c09f0e6e 0x1d44608649118e) (w 0xb3c15a805101ea 0x5ec3c4892d120e 0x25245e584950352 0x2224352828d050e)))) (q (q (q (w 0x49c36480a304b2 0x192446088d48e6f 0x235c07a852b0dca 0x124c340887501d2) (w 0x1cdc051887b0d4a 0x96414a81270d92 0x5d41398ad08e6f 0xa1c4a48adf032a)) (q (w 0x9640368075051a 0x21ac45589488f13 0x21a23c4c7890fde 0x1bfc29582b50282) (w 0xf54056821308ea 0x2d412c82d110f6 0x12540ea88629037 0x206c45586a5050e))) (q (q (w 0x1cdc05a82590f12 0x1a3a093c6b1024e 0x2aa444346a58fd6 0x9644b581ef17ae) (w 0xa3452c826f0352 0xf1a0f7c259050e 0x2e2c24a46b18812 0x11b239bc8b30752)) (q (w 0xa3c126446d83a6 0x1e260718968849b 0x11820ddc2390375 0x4544ab41418282) (w 0x118609c84bc8473 0x19321afc2ef06bd 0x144544464d893e 0x218e17189ba9037))))) (q (q (q (q (w 0x2de2435c3d916ad 0x7ec284488785c6 0x22ae0db84c08a13 0xa22463c0e71199) (w 0x88432648cd8812 0xb6441f86b091ab 0x20a2485c6ff107f 0xb0421a492d916a)) (q (w 0x10d629587c28583 0x1aa24a4c3950ab9 0x2cc427a4957844a 0x1b1c048874292d3) (w 0x27065bb810e9377 0x1be43ba80db0ea5 0x2a2606d8b709407 0x2cc61d6825d0a51))) (q (q (w 0x2e925abc83d0fa9 0x1f3c4d74b63814a 0x4e45c08013135f 0x2b6e56d86fe96e3) (w 0x1b6a5bbc0a500f1 0x1dd25bcc2bd0596 0x19ac3264b8b888e 0x2f361198bcc9753)) (q (w 0x2d425eec2ff06cd 0x2543674bdf8066 0x2f865ee83e90e96 0x2da4372814b0d51) (w 0x254e1d489528297 0x3fa5b2cb65078d 0x15fc2b5807d03ca 0x19ea03ec2eb0bf6)))) (q (q (q (w 0x30a07fc22d0462 0x1bc03482a5111a 0xdd44168a0c80d3 0x1f545a6860d0912) (w 0x1bec37c8033042a 0x3fc49a41e5837a 0x2af44f981e4845b 0x2d8c116804f0df2)) (q (w 0x1c1c1598013174a 0x18c20f2c0e9120e 0x241c0f281b707b6 0x4c0b780e900d2) (w 0x1a609c80ff0c92 0x204c37e83951191 0xb45b8834d0df6 0x204087810b0882))) (q (q (w 0x13c5d787290e12 0x4e432486ff0e06 0x4c0348063155a 0x137a034c13901fe) (w 0xd8422d40ff91d6 0x8b62e98afa83cb 0x1a65e8817100d1 0x2f12118c21f1315)) (q (w 0x2bac32d434d8102 0x1a6034864916de 0x96c1d682d10e55 0x196e12e890687b7) (w 0xf92395c99108e5 0x71c46843e58ae6 0x23261ad8428911b 0x290a49acb5f0e85)))))) (q (q (q (q (q (w 0x1b62455c1951156 0xf94547499190c2 0x11c19c87d90faa 0x27ce20786b687cb) (w 0x7c60fc81f11015 0x13d44f884491235 0x246e04a8b8483f3 0x27c61aa835d09b9)) (q (w 0x1782506c25b1569 0x106c1fc4a8f8926 0xe7c4334aad873e 0x2ad632e8af290cf) (w 0x2bce35a814f0d91 0x2b420a4c1490dc9 0x1d7a0fdc26f03f6 0x1d325afc7610916))) (q (q (w 0x71c403492b9256 0x29844bb82f696e3 0x298619183c092ef 0xdd25d2c0a11331) (w 0x16d40e64baf8c1a 0x2f8e50f81208b6b 0xf8e23283e311a1 0x15ba0dcc1b91665)) (q (w 0x293c17b456f8a5a 0xb2c3744a7f94fe 0x1ebc28c87869667 0x1466251849d0f26) (w 0x2aaa3c3c9490d4d 0x129c145828d036e 0xa2e10f85d8836f 0x87c5ae4949837a)))) (q (q (q (w 0x21a2555c2dd05b2 0x3d457b4b5d87aa 0x2f6e5ed849695ef 0x1c45f2c06d1275) (w 0x55454a8af297cf 0x29525f4c1390c92 0x1fb2282c9070a0a 0x221248ec91d0752)) (q (w 0x84c51f4beb96f2 0xad41578b78947f 0x2fbe077864897db 0xb642f2825d1121) (w 0x1f0a448c0cd17de 0x19225f7c6e50812 0x1b825f8c1390262 0x149429583ad17de))) (q (q (w 0x2de44bc4bef80ee 0x1b843728bf10812 0x1bc12a853d10ce 0x148c294852b04ba) (w 0x17842e486e317de 0x6ac04f819c8a7b 0x2fc448e84f4833b 0x1f0c295852700e6)) (q (w 0x24761d683f90802 0x2941098abf0869 0x2cb221ac6e5123a 0x3345f846a58d4a) (w 0x2de40e38a4d0542 0x14ac10988750db6 0x1f643e185e3109e 0x102437586d70cba))))) (q (q (q (q (w 0xa8621a86e10dca 0x6e411987f30981 0x124c15087310436 0x1ff44c847f38a7a) (w 0x1441c68b690daa 0xbe41888367009e 0x131429584c10426 0x1b9420487dd0f86)) (q (w 0x1f542b989d50542 0x14f424984350dc2 0x21e2260c7f30066 0x26e410b47f3844a) (w 0x125437487f30dae 0x2a0c36c853d0982 0x6c40dc86970066 0x1a9436b41b9802e))) (q (q (w 0x6e4026804b0dbe 0x10d4370853d0912 0x2a0c36c84c10dd2 0x2afc48d86de8373) (w 0x1a960af837f0d6a 0x9c40d8821b0dad 0x4e43528697002e 0x1ba437081b9101a)) (q (w 0x1b6421a84c1062a 0x24b443040179506 0x17b440185d305ba 0x151420486e48363) (w 0x6d400c41b98dc2 0x6c436c82850146 0x14ac32481b90cee 0x10d4370806f0426)))) (q (q (q (w 0x19da00cc0170daa 0x1b8432481b90362 0x19240d841b58daa 0x279c36f41b98daa) (w 0x6e431083ed05fe 0x1b9c293838d074e 0x1b8436a809b092a 0x10d437481b50a56)) (q (w 0x1fb435841b58a7a 0x174441e86e517e2 0x8ec03980770c52 0x6454086d9036a) (w 0x10d437080170daa 0xad444840178982 0x6612e85ad0566 0x1b5c28881870515))) (q (q (w 0x640de81d509d2 0x119c57786e31182 0x1ba419882ef05da 0x27c36c853d092a) (w 0x6600b88390dca 0x2545b480150d69 0x22a20dacb85110a 0x144410f805d0296)) (q (w 0xde41bf883309ce 0x1b6c5bc81b50dbe 0x102404f86d90032 0x1ba4198832d0dca) (w 0x20e429e849509a6 0x5e21a86e1002e 0x26644498bf103f1 0x149c35a8075075e))))))))) (q (q (q (q (q (q (q (q (w 0x84c11d86d5012a 0x14ac13e88290502 0x5f43e987c31082 0x1b6421a86e10812) (w 0x5c372819d032e 0x1b940ce84930542 0x1c5200bc53d002e 0x100420488df14ee)) (q (w 0xeb43fe83fe8033 0x1b8429588cc80bb 0x2c410987ed17d2 0x96c43d8a0d00e2) (w 0x2faa0cec6e5013e 0x2b403686490d02 0x27c249819d04b6 0x2faa0dac53d0dca))) (q (q (w 0x149c43a807517e2 0x6740da87c30a56 0x27c12d80190926 0x3120cec6e50a7a) (w 0x19c03a80c315b2 0x5545f886b500e6 0x5e37280170272 0x11044608aef16f1)) (q (w 0x149c295828910d2 0x19e372801900ea 0x13b40de84e30dd5 0x194c21b82ab0666) (w 0x1104460854f056a 0x151414488690cda 0x14ac372853d0912 0x188410440c38a4e)))) (q (q (q (w 0x230434641b58362 0x1b820dcc6e50dc6 0x3cc1d486d5036a 0x3340ce86d90372) (w 0x5c033419d871a 0x221447f8bea80cf 0x1fb2033c067002e 0x14f4033852100e6)) (q (w 0x19c2908ba709ea 0x5e372853d002e 0x17b458d406780de 0x30a0dac62110e6) (w 0xad45bc82ad033a 0xfa437040c380ce 0x23446081b50752 0x14ac293838d002e))) (q (q (w 0xf1c03380c310d2 0x30c16c85eb107a 0x28435a40678dca 0x5c372864902aa) (w 0x5c00c8066802f 0xab45bc40178dca 0x2c5c46088d3056a 0x271400b83ab00ea)) (q (w 0x237c38a80a5174e 0x6637284010812 0x1b945bc848110a9 0x19e00c80170dda) (w 0x103c38a846114ad 0x1922061c0190d6a 0x30c00c81391106 0x2f4c1bf401980ce))))) (q (q (q (q (w 0x5c2db86ec80cf 0x293c53540178032 0xc3c1bc85bf0e66 0x14444f40198072) (w 0x14cc246884a8187 0xce42b386870c7e 0x65c416419d8676 0x5ac54d871e836b)) (q (w 0x1cac3bb41b982ce 0x10241f841f98f46 0xefc1908ba88413 0x1f0c3ee826703c6) (w 0xf1c1ad88851116 0x5543b8872116ae 0xe045d442858832 0x99c0f183bf0642))) (q (q (w 0xee444587c30fba 0x5543b88721110a 0x1b4a145c6d30832 0x88c4454285850a) (w 0xa1614287a48543 0x222a18ac4090f1d 0x28843b1432d91b6 0xec23c89890dda)) (q (w 0x185430c87b70006 0x1c843cd839b1222 0x236c39c87af0ee2 0x2641db8447071a) (w 0x27542b983eb06ce 0xf1c220837f05f2 0x236c3ea883d0f4a 0xe6e22387a48663)))) (q (q (q (w 0xe6c3cd834314cd 0xf1c198878f0612 0x20f446d87a50f62 0xa141bf837d0faa) (w 0x1ec41848a668663 0x1e941a18315050a 0x2d2218ac37f06fa 0x2c34031801315d6)) (q (w 0x1d8c06986ed02c2 0x1e6c1cd883107ce 0xcb410f8331062a 0x164c142837d0666) (w 0x2e345e240638faa 0x58404080c500b6 0x19c454987630dda 0x1f542b987a5050a))) (q (q (w 0x18c019842f011a 0x291c086431591b6 0x20406289a300b6 0x2f0449f405b82c2) (w 0x1c8415a82c5156e 0x2c0439c87af0ee2 0x1bb406789b70ec6 0x1ec418a879b00b6)) (q (w 0x2bec4eb82850f4a 0x484066842f011a 0x15cc46d80630066 0x10041f8405b8faa) (w 0x43a062c8db0f4a 0x58404083159746 0xf1c22080c50dda 0x484066805b0802)))))) (q (q (q (q (q (w 0x1e9414280630066 0x1f5441e857311b6 0xc54040828480b7 0x1ce40238121019a) (w 0x1e0414281610ae6 0x1e941e3844100b6 0x18e46d87d5107a 0x17ea062cb8d021d)) (q (w 0xe0442b8add0766 0x291c4428383056a 0x100404089a3018a 0xa143d8816100c6) (w 0x88c096808d0f4a 0x1c8457d877113ae 0x11c09080cd0f5e 0x236c39c805b0f02))) (q (q (w 0xa2031c7d50ae6 0x269c2bc807b058a 0x159c2ad85fb08a6 0xc6400883811562) (w 0xa606782211792 0xb2c2aa83bd00f9 0x13d41c18381133e 0xa4199843d0882)) (q (w 0x18c37680d30f36 0x275c0908223019a 0x16c3c08047025a 0x15cc306887f0bc6) (w 0x1f6432e8afb0b22 0x1ebc3b887210faa 0x236c3d280b50e72 0x150a014c057050a)))) (q (q (q (w 0x9c439c405b8c9a 0xa601486b311b6 0x1bb4072815b1101 0xa1415e82cb0ec6) (w 0x236c44280290e12 0xad446d88848053 0x1d8a031c06d0c06 0x48c384407b92be)) (q (w 0x1f2203ec08d0142 0x1e041308249007a 0xcc45a8bbf04fa 0x1c843f18121012e) (w 0x2bec2e988030ee2 0x2d62078bd88143 0x2212062c26910f5 0x2c8c5cf40cf90ae))) (q (q (w 0x1932142c8db0052 0xdbc50942c58642 0x1f9218ac33305f2 0x78c18f841104ce) (w 0x1f1c16c87dd0a86 0xc7e32e85e30fa6 0x263452683390b11 0x1c8414280970f6e)) (q (w 0xcc601288db0ee2 0x27c03d819714a5 0x10bc03e83310e9e 0x1c2414583750242) (w 0xa4027804b0f02 0x182c32e85e311b6 0xcc3ea85730d1e 0x185c20884f480fb))))) (q (q (q (q (w 0xe241c3816d15c2 0x178c4cf8b27044e 0x65c04f43318cba 0x277405087b4870f) (w 0x8ac38481a5096a 0xad40f1808d13a2 0xb6414086ed0ec6 0x1d3c13e898d149a)) (q (w 0x1f410d817d070e 0x1f4c4a3884103fe 0x178c4cf8029043e 0xcb419886b30cba) (w 0x1c843b887af11b6 0x48400f81ca80fb 0x25c2a589dd09c2 0x1c242a1827d0502))) (q (q (w 0x8ac4e881a50342 0x1d8c15a81e300c6 0x263452682d90dda 0x1dc439082850f6e) (w 0x1f1c01481ff0f5e 0x1a3c32c87d31082 0x236c4cf87d50ae6 0x7e359865d0bc6)) (q (w 0xa2c0518a5300f5 0xe1c10d804f0f02 0x1f418a801f0e9e 0x1dc439083310d66) (w 0x87c46d80290f5e 0x12e41bf401f865a 0x7c3d240298436 0x18e1658884803f)))) (q (q (q (w 0x17e203dc1f51585 0x1f63f18885052e 0xaaa050c6190769 0x65c10b8ab900f6) (w 0x76c051817480f7 0x7d606d812483b7 0x149a142c40f1355 0xb0c42a428b9286)) (q (w 0xcb620087dc862b 0xa721c3c44110a9 0x174c2ba86451596 0x20ec00f43898486) (w 0xece2428b848737 0x16a21dac48307cd 0x24c21dcc443088a 0x2d3c1ba83390922))) (q (q (w 0xe0c1c085a90b56 0xe3c1ca868f0fd6 0x2341d9438f85fe 0x1b245c0804b026a) (w 0xe3a1d9c1390a1a 0xecc35d87d50c1a 0x1b2436586c10d72 0xe3c47786c4871f)) (q (w 0x1b2409c8b8115e6 0x2e044778af2871f 0x23421d9c1390d92 0x71406e8a0b05aa) (w 0x97444e40dd807e 0x3745cc80e50fde 0x1b2c36086b903fe 0x38c57a40dd9702))))))) (q (q (q (q (q (q (w 0xe0434580dd0d76 0x1b2c35c82fb0602 0x7c1c68b810272 0x741f340dd872a) (w 0xbee19d83750906 0xe04242847714a1 0x14ac42943bd8706 0x1b44500886f09f2)) (q (w 0xef41998339084e 0x27542c980dd05f6 0x1af457d87d50c1a 0x1b2457986cb0d72) (w 0xe3c367838d0a1a 0xecc3628395003e 0x275424283e881bb 0x4c4362808d0faa))) (q (q (w 0x38c5c0813911de 0x2bcc53280dd1702 0x37609c86c91702 0x37436180e314b9) (w 0x14343648b8115e6 0x1b1c0738a5c81bb 0x1b245c08af301ba 0x80414e42fb8a1a)) (q (w 0x9921c7c2430c8a 0x2e1436743b389f2 0xf242db801f113a 0x1bc0468071124a) (w 0x37436380e70262 0x2e0457981390d8a 0x23bc17d86c30d92 0x1b2409c8b8115e6)))) (q (q (q (w 0xbee459801e81bb 0x90c151896d0a39 0xefe53f8952877b 0xa721e4c529003d) (w 0x11c0fa43eb827e 0x25442a4884a83eb 0xce4347865909ba 0x10d6025813687e3)) (q (w 0x7a21bca17003d 0x27dc3934443920a 0x9742f08525104a 0x11865d383c688a7) (w 0x1d4a23bc04717c5 0x11e623b877511ea 0x992240c09501b9 0x20ac37a44918906))) (q (q (w 0x5a40b288ec8973 0x14b442544c182ce 0xa7a271c39509c3 0x10b2274c0db057a) (w 0x21ba19dc0d90676 0x2a7228eca190a76 0x225c00f4521845e 0xea61d4801e8a53)) (q (w 0x7a127c24f003d 0x149400f425584aa 0x148e291801e8a4b 0x7a293c527003d) (w 0x97400f44938926 0x1266289849884bb 0x7a1cfc39f003d 0x144c1d843a7874e))))) (q (q (q (q (w 0xebe1d7801e8763 0x7a1d6c3ad003d 0x96c00f425984b2 0x14ce407801e84b7) (w 0x125a29dc945003d 0x25d400f44978a26 0x9b6136801e8a7b 0x7a2a4ca19003d)) (q (w 0x1f3400f454f942a 0x164640e801e8af3 0x7a2d5c825003d 0x1ee400f46039402) (w 0x18564f4801e8c17 0x7a30bc9e3003d 0x1a4c00f465394ea 0x19de393801e8ce3))) (q (q (w 0x7a349caa3003d 0x2abc00f46a58fea 0x1ad62898aa68d67 0x7a35dc99d003d) (w 0x290c00f46c59016 0x11ee23d801e8d8f 0x7a368cadf003d 0x25c400f46d38f82)) (q (w 0xcae195801e8daf 0x7a370c8c5003d 0x84c00f46e393da 0x1bb644a801e8427) (w 0x253a384caef003d 0x21bc00f471f8a26 0x17862f0801e8e43 0x7a01cc039003d)))) (q (q (q (w 0x1fe400f47278e52 0x94e129801e8e53 0x7a395c965003d 0x1fbc00f4733964a) (w 0x1d3e28989268e73 0x26d23b1c96b003d 0x227400f47718a26 0x1e3e42f801e8f03)) (q (w 0x7a3cdca59003d 0x7bc00f4127824e 0x1cde39b801e83df 0x7a3d2c889003d) (w 0x22ac00f42d185a2 0xf6e1ed801e8f5f 0x7a3d8cb31003d 0x6400f41f183e2))) (q (q (w 0x1ed6547801e8033 0x7a02ec05d003d 0x144c28c47b794fe 0x144e2898bda8a33) (w 0x7a3dcca3f003d 0x219c00f465b8cb6 0x1f26556801e8f83 0x7a3e6ca0d003d)) (q (w 0x172400f47e59012 0x1fbe541801e8b93 0x7a145c28b003d 0x114c00f43bf877e) (w 0x7e28e801e88a7 0x13428ec0e30295 0x1fce09c81350262 0x16b23fac3a91229)))))) (q (q (q (q (q (w 0x1fe625e8139171a 0x2bc4498a8710d9 0x9440bd849901de 0x1fe40ea87ad039e) (w 0x9d408282d28ffb 0x1ff4156880980f2 0x3bc05781cf097a 0x1dc5dc47f98ff2)) (q (w 0x12f409c87f90ffb 0x73c40447f981de 0x10dc12e8677075a 0x3bc05784bd0ff2) (w 0x41413a808a8ff3 0xfe403c80bb07a2 0x178c1fa408b855a 0x5f410a827d10ca))) (q (q (w 0x8ec12e8499097e 0x224c3fe886d0116 0x1fe426984bd0272 0x22e07780af026e) (w 0x3bc25e81390ff9 0x131419683f88177 0x22e057808b0176 0x2bc09b890f048d)) (q (w 0x207a045c0ef0116 0x4e447740bb81e2 0x87c4e58638820b 0x2be213ac577078e) (w 0x1e42196c68f0916 0x2e841fc43d18812 0x1d6447484f48aef 0x1ff612185f88ff3)))) (q (q (q (w 0x1bca404c0430249 0xbb4321480b848e 0xc5622c83148c87 0x14b44ef81e50aa5) (w 0x203620085b683cb 0x2c721e5cbab0795 0x364090880f8042 0x13d418c83b90ab6)) (q (w 0x164c2b983cb0132 0x14b42a0481d8faa 0x20960398526903f 0x149a418c8350e89) (w 0x20c452648338476 0x1cec418895e906b 0xa454f85109073 0x1d62014c04f06fa))) (q (q (w 0x1fe241dc6db029e 0x73c5a948538eaa 0x3e42a1485f82de 0x3740aa814881f3) (w 0x178403786e08293 0x17863a482fb85f6 0xcc41186670e45 0xd1c39f87370ae2)) (q (w 0xca41e782f70686 0xffc36b852705f2 0x3c403680730de6 0x10ec19980cd0e12) (w 0xea43a488310e52 0xf3e29588328653 0x18e42f688350e75 0x10044188745078e))))) (q (q (q (q (w 0x68a2b8c3290882 0x1af408f8123003a 0xd8c37087cf011a 0x1cf438687470866) (w 0x18e42c388030bda 0x20c43a48745078e 0x1bcc19484410802 0x10ce2b88653048e)) (q (w 0xea430d8be50929 0x15c621986d70bc2 0x19f41e384131359 0x1cf43a3865d0c5e) (w 0x134c19484411062 0x182c2498313062e 0x178405286bd0ae2 0x1b5c03785270a56))) (q (q (w 0xc4e3a283a90866 0x200c2f9884d0de5 0x20c42aa89810d0a 0x1d1436b808d0882) (w 0xc3452386d90586 0x10cc30585e1092a 0x202a161c3290e92 0x14ac293823b0036)) (q (w 0x1c343a3873b0586 0x291c36c83a90e7a 0x178424a830d0e8a 0xca43a484330c16) (w 0x1b5c1898abd0626 0x12c200dc5710866 0x1f9a161c32105fa 0xf141d84313872a)))) (q (q (q (w 0xbc425389ea8653 0x178c581838885e3 0xec615e865d15f6 0xbc21e2c7d10add) (w 0x8945bf42f1894a 0x143413886a88827 0x16b410a86628867 0x2cd43ea456f81de)) (q (w 0x178607789ce8ae3 0x1264028850f0435 0xad443288e48be7 0x5f412386630502) (w 0x23451381390be6 0x144077813716fa 0x126441645f392fa 0x273c5e6460b83aa))) (q (q (w 0x85c2f982f101de 0x5ea305c5f30c16 0x64c10a82f10bc2 0x2212178c5f30c16) (w 0x86415381330272 0x86615a8231056a 0x76624681d909fd 0x2012118c40d0c99)) (q (w 0x22644d544ff8ade 0x126438a812907aa 0x4e444544ff89fe 0x23427f45e1826a) (w 0x15bc10d821f0bc2 0x86604282f10432 0x150a178c35d0cd5 0x129430a435d8992)))))))) (q (q (q (q (q (q (q (w 0x8ec29244ff8956 0x11c4fd820c8adf 0x2bea2f0c4a7094a 0x2344e945f394f6) (w 0x1c0c46386cc8c17 0x9fc314808d012a 0x2b1445786e7045a 0x16743d2823b0f3e)) (q (w 0x5cc0bc81770d66 0x129425586bb0e92 0x10044478ac4845b 0x5dc0b981790b6e) (w 0x2bfc196459d845a 0x6f4164821f0c9a 0xfd416c899f1116 0x10542a1808b05ea))) (q (q (w 0x16dc3e385e3158a 0x5cc38d87d30cba 0x8b43cf817702f2 0x12a42528bd50f5a) (w 0x5cc0bc822d0d6a 0x252428842f582ee 0xbe40f987ad09e2 0x2b14140808d07fa)) (q (w 0x16dc0c388410802 0x2144ac8ad30fa6 0x12a425384a505ea 0x5cc116859d0e92) (w 0x222a116c17902ee 0x87c11a86ad02ae 0x12a425385110f3e 0x19342f0867a85eb)))) (q (q (q (w 0x1b9c2a1877b03ce 0xb1c3e386cd0c9e 0x2b1420a82cb0592 0x21543e985bd0832) (w 0x5cc38d8afb0b6e 0x1e7c223817702f2 0x150a0f3c0850f52 0xb2416387c705e2)) (q (w 0x215447987d30822 0x1c6c35a81e70b6e 0x8b43ca84470eda 0x5e40bb81730f3e) (w 0x9743d241e785ea 0x27c3a441e783ce 0x110425683bd045b 0xaf4234879510aa))) (q (q (w 0x90c11642f18f3e 0x13c43d6848b0a36 0x1f4c33482f1037a 0x12a425284ff0d6a) (w 0x5cc0f3875d0f3e 0x5ce256817902ee 0x90420884151489 0x88429285b710aa)) (q (w 0x11bc2ec823b0446 0x1c6c24d84ab094a 0x71c15e879f0eda 0x12a40428a970f5a) (w 0x5f40bb81e70eba 0x129c0b987a9097e 0xec427f4177894a 0x1ea40bb85f50e92))))) (q (q (q (q (w 0x1d7425384a502e6 0x204087417383ce 0x28e4217416182c2 0x5e60b982f682ef) (w 0x15220f3c1730f9d 0x5cc0bd422d82e6 0xbc60b98a4682f7 0x29aa17ac1730e5d)) (q (w 0x5cc4a542f782e6 0xef60b98aba8763 0x264a24dc1730dc1 0x5cc12944a582e6) (w 0x129e0b98b4684a7 0x2d9a254c173108d 0x5cc0f644ab82e6 0x13fe0b98bce83db))) (q (q (w 0x2f322a4c17317ad 0x5cc00c459d82e6 0x17860b987b68033 0xefa30ac17312ed) (w 0x5cc00f43bf82e6 0x2ee0b980ba803f 0xbea30dc173135d 0x254140417382e6)) (q (w 0x137c244852485f7 0x2dc53080b88c9f 0xb944ed467b86b6 0x71c5a646ad85c6) (w 0x1d4417282e1010a 0x6f407d83748d6b 0xb7c3ea8b4d0c1a 0x222a07dc2e505c2)))) (q (q (q (w 0x1f54306837500b2 0x8d435082e105be 0x271a02cc0fb043e 0x81c44582810272) (w 0xdd437b80330406 0x2d3430685d31792 0xb8416f87d515f6 0x1d9402c808505ca)) (q (w 0x3ee2df876680b3 0x1bdc1558ba30ed5 0xb841728b4d037a 0x1b364c3876a8d77) (w 0x1aec2e686e18ed2 0xb941708b4d037a 0x3ea2e6c25d05c6 0x19b42a284010812))) (q (q (w 0x1dac29686ad1196 0x27ba07dc5cd00b2 0x1b743b587690812 0x1b0409c815b01e2) (w 0x23404a8893026a 0x1ad4028875105c6 0x199a04ac05901f6 0x236431085d3127a)) (q (w 0x1ad42698051012a 0xb6204ac05901f6 0x1dac0a38627052e 0x17b440185d30c52) (w 0x1bdc04d88d90c42 0x25607d8751012a 0x298c01981e90ed1 0x79c3b5837f028e)))))) (q (q (q (q (q (w 0x16fc18782e305c2 0x19343e385468b9b 0x1a8411e82270b32 0x13c5e181410c4a) (w 0x12b417387110066 0x1b042df84010d6a 0x1d4404a87670b9a 0x1dac1bf805901f6)) (q (w 0x16404a8767061e 0x50406186f68283 0x3ec35a80950ece 0xe14350405980b2) (w 0x124c52485e0812b 0x5e41e983be8187 0x124c2a78a290d66 0x1e3c210852481f7))) (q (q (w 0x2dac2a284c50a56 0x188443985d30cda 0xb7c3b5840906ce 0x1643b7849305c6) (w 0x3ec37041418ece 0x1dbc17182e10282 0xb8c17284e100b2 0xb8c17284e080b3)) (q (w 0x1da405286d68283 0x100420c86c1130e 0x89e3b582e305c2 0x273c28884a70129) (w 0x9b427684e70eca 0x1174195853b1276 0x2561d48a2101da 0x55407388cf0d81)))) (q (q (q (w 0xaf458088850dee 0x261c3b480950ea2 0x22bc36e82e305c2 0x1da204ac76b044e) (w 0x25424a898702e6 0x89e3b582e305c2 0x1d9c136c4091761 0xb7c3b58141044e)) (q (w 0x9b202cc05905c6 0x842113c2e305be 0xebc49d426d8926 0x1bc3c042df8f6a) (w 0x180a172c89300e2 0x17406542e78766 0x25402ec3db0162 0x2c2a02cc0590e7a))) (q (q (w 0x192c55440958a06 0x1d9a04ac09509ee 0x1663b58059044e 0x1b32113c2330435) (w 0x1643b482e305c2 0xb860ae8af480b3 0x24ea171ca6d0949 0x234038811f019a)) (q (w 0x1660a080588657 0x5e20a0c0f511c5 0x4821dfc30b068a 0x89a1e9c03d01b2) (w 0xa3c0bd41938326 0x884111856a844f 0xe741af843a8843 0x129e21883b086bf))))) (q (q (q (q (w 0x69c45f89cf02f5 0xd2429d41a783aa 0x20e1d0808289cf 0x2e421d0c41909e9) (w 0xfa229dc3f9079a 0x1c9c15f454f90c6 0x272459f45cd856a 0xcbc52f45e1888e)) (q (w 0x2c44de432f8b7e 0x38c3c489188163 0x1f041164603815a 0x29ea310c493075a) (w 0x10bc57d888b040a 0x3430046a18136 0x1f8c2b88407003a 0x1641ca83cb085e))) (q (q (w 0x12c418d8540880f 0x14ac29244c7898e 0x7456a45258476 0x1a1c4788429085a) (w 0x1641ca840d080a 0x5ac5b6871c8c03 0x2c1c1dc468782ca 0x13d42b9838307a6)) (q (w 0x2172356c0590faa 0x8cc31846b380b2 0x3340d3463182de 0x1ad643086270066) (w 0x1aee13f8877023d 0x16b616781d30b59 0x840f585670cbd 0x3f42ab800906b2)))) (q (q (q (w 0x163c43f811f07ce 0x178c2f285951092 0x257207ec059089e 0x194426541eb83fe) (w 0x25ec1d8843a86b3 0x113e15e846e8763 0x163e3e988410c51 0x9ee0f9827b07d9)) (q (w 0xf822ddc5bb1041 0xcdc107465f8066 0x2bec44285bd056a 0x6c60d88afa866f) (w 0x1b0616c87bb10c1 0x1582341c0590d05 0x164001456180b2 0x159e02c85668007))) (q (q (w 0xbaa2b4c0590ad1 0x1642d442eb80b2 0x17ee02c85fa8b53 0x156a2d3c0590b4d) (w 0x1642af455b80b2 0x116e02c845a8abf 0x72a366c0591305 0x1640c041cb80b2)) (q (w 0x19ae02c866a8303 0x2b8236ec0591351 0x16457246e180b2 0x1bde02c89388dcf) (w 0x4fa381c059160d 0x16457e413f80b2 0x162602c85888e13 0x2c62388c0591359))))))) (q (q (q (q (q (q (w 0x164597471b80b2 0x105e02c84168e47 0xf02397c0591415 0x1640d143c180b2) (w 0x100e02c84028347 0xf8a39bc05916c9 0x1640ce43e380b2 0x1a6e02c869a833b)) (q (w 0xcc218fc059063d 0x1645ad433180b2 0xfae02c83ea8e7b 0x7921dcc0590771) (w 0x16440e41e580b2 0x16602c867a8e93 0x265233dc0e90ec5 0xf3c2fc4751875a))) (q (q (w 0x1f1444243cf8f86 0x1d9608a86488ebb 0x28ca3b3c0ef034d 0xa641054769844a) (w 0xe342b8429985b6 0x134626885068ed7 0x1932283c45911a5 0x222c1c1826703c6)) (q (w 0x51c3e187dd1602 0x1db61d4843a84cf 0x23e43b7c55b0b51 0x1e5611d80788ef7) (w 0x1342333c6670109 0x1fdc0eb816f03ee 0x75e1a282ed0a02 0x7de12c8475050d)))) (q (q (q (w 0x9662a2851704fd 0xd160cb804f0e61 0xa7614e8023053d 0xc8c00284450781) (w 0x20f405c80b7078e 0x1aec00e85d10b0a 0x2440a1873504fe 0x1406c80588647)) (q (w 0x2e408f8625078e 0x50c2c28573107a 0x145c34640058122 0xbac12480d9088a) (w 0x15f42bf85c10ab6 0xc9c00383c300fe 0x98c0a180b9016e 0xc843bd871a800f))) (q (q (w 0xf1c06c800b088a 0x165431c811f0c4a 0x98c00385830b0e 0x174447e85470502) (w 0x24419180050cea 0x158a002c4190286 0xca403c40078ab6 0x1e60a386f480b3)) (q (w 0x1fe2d3860f0715 0x2de17f8baf0fa9 0x240a05cc0af0175 0x2e1c14440bb818a) (w 0x22d43ae8120818b 0x50e3ea85731116 0x16a2191c5ef0b51 0xf4c38186ad0822))))) (q (q (q (q (w 0x8aa193c7d50ae6 0x9f415b82b90342 0x149a15cc2d91116 0x4fa134c27304d2) (w 0xa7c46881bf038a 0xa0209fcafb0aea 0x157c2ff41bf8276 0x9ce1868178838b)) (q (w 0xc363d185bb0eb1 0x1e82194c3ad1049 0x1e43ac43c1975a 0x8740d781ec80f3) (w 0x5430d41af8436 0x270200ac45f05e2 0x2ddc00a810f04d6 0x2f4409c80810756))) (q (q (w 0x192407586990c92 0x2de448440158f7e 0x2d8410641ed819a 0x5ec0178afb0b7a) (w 0x258c0be81950182 0x20c4126863d151a 0x21441d813903da 0x79c01980a91332)) (q (w 0x5240a5807513fa 0xdd419c80bc805f 0xffc17c87d50c1a 0x40c01784430f6a) (w 0x2a40a58033009a 0x544fc80750292 0x5240548139026a 0x2f60548bc6805f)))) (q (q (q (w 0x110c3da888d0f45 0x2f4026871f019a 0x5401786e50576 0x52c4cc80851076) (w 0x4e409881490152 0x16fa017c1490152 0x41401740bd8802 0x30615e8854805f)) (q (w 0x212081c0af1171 0x13c04241058872 0x14ac29687b883db 0x86c47b85528437) (w 0x21fc15e898b043e 0x1e432e866d0fb2 0xaf4446421b805e 0x75c06d821d9532))) (q (q (w 0x2e3c03c809f0dfe 0x107420d8179002a 0x75e017821b010a 0x12dc0de84890255) (w 0x296c01982f916a2 0x61c3e989471002 0x2dc45ba83e084d7 0x20c40c3826b1532)) (q (w 0x21457d85bd03ae 0xb41e080790272 0x1a6420e841b02f2 0x75e017821b0c92) (w 0x75c027823500c1 0x106c0bc802d0272 0x86c3248699083a 0x1860178bd1005e)))))) (q (q (w 0x2f420ebc9f70425 0x14b45184213805e 0xf5c1768a068437 0x19f410d84f9092e) (w 0x1e400a80610cba 0x19ac2a1426b805e 0xfc428d83930482 0x6e424584fb09fa)) (q (w 0x1f6448086551532 0x8dc54b43c38a5a 0x15042628511046a 0x1a6424b826b0802) (w 0x86c1e184f90a5a 0xf0432e866d0cfa 0x545c7806112de 0x135c02f00f2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220454363152390),(2,2028481148237990872430092874907673),(3,30225064149929771279663110),(10,120410953170977),(11,1277980),(12,1040453024588947570),(13,986406528108871734),(15,1058472920119418994),(20,70729798219254223424815249),(23,118209983537185),(26,10551893420373096783894),(27,1414162722278776874),(28,995415378846400626),(44,539807449250148082442568892531),(45,930965972154834869770718117922),(46,1053962723757842546),(47,7637744776267170939016),(48,1035946125688258593),(49,262173),(51,127007485706326),(52,6899870500373311791134),(60,102265185058849),(61,69823841746828046554751146),(62,265742616732360726),(63,3689781206490727120912),(65,7933059316282608001174),(66,1425454),(68,50583642456090),(69,118210050777247),(74,8670879542385613070506),(79,15436537953),(80,123323051687098434535866390),(88,1040451924875927735),(90,1540278906014588953),(91,463918595677175822),(92,127008291610783),(93,1040432131384664214),(94,127008023109721),(96,7718273083),(97,1058472920589394034),(98,56220658944749553590943776),(100,65288746528713412862705809),(101,1035948325248549047),(103,1842027225860554784),(110,10200817688),(124,63778654224416),(125,1058472920723677298),(126,53337423491610958769086355416348311567),(127,896303953507817708089764036648),(128,264946977058585738679398121486),(129,118761685950623),(130,113810863169582),(136,1040418382992457758),(143,1288047087694594070),(144,1288047087694594062),(145,1288047087694561294),(146,1288046537603203086),(147,102816619053134),(148,102815008759950),(149,129207784546474),(150,355810211233259542),(157,1035927976296177703),(159,247606143921333798935885725702),(160,1058466321506164911),(161,842270989470662687),(164,10470228001),(165,10470162465),(166,109411771653782901061181479),(168,3154321425),(169,13651113095330338922551),(176,8117414155484147163281),(182,14905419600110310195234),(185,124259512541298),(186,12416557208),(187,932353976664580118),(188,14228750536),(189,12081004712),(192,31133529438104465258635274),(198,14462706747891402465286),(199,10847144912192706764806),(201,127005338443918),(204,1040455772025569454),(205,109412029908202684592807978),(206,19109721492803252088469610600157429766),(209,435608955238972847603523157626364794945546),(211,1058448728514576526),(214,6509953049),(215,833264898855452814),(216,47832447057951),(217,113261912653878),(218,8523413693231168676015),(219,8597025012095827361942),(220,1630431714076123171),(221,1040432130579177617),(223,93700237342115579864408086),(226,179772432924678),(229,2140029502325308604422),(230,10994736881380184383498),(232,1058442131310518414),(235,116560917356658),(236,4021867645710920941612),(237,8633913997743868960919),(240,1414190210337841178),(242,7707600405823358069161214672863260),(243,119311441690777),(244,27506087995559712257204238),(245,1035928531555762223),(246,113809185431598),(247,842273745968218226),(248,842273747243212914),(249,517972787932479526),(250,86441553765684210439544854),(251,846779546632380530),(252,8634004020802041372698),(253,1067457027952148576),(254,1058448728380383377),(260,1585320400987095069),(264,8523413693780991590574),(265,118209983479841),(268,69823362131476081516896302),(269,208914927681595),(270,8633787827675942101018),(275,833266547921584281),(277,247603725700719154157431570448),(278,1058472920253874290),(280,259998239142242317651243532322),(284,708167596529302768272017711126),(290,1378133375436881971),(291,12215115830),(292,1378164162030895155),(294,12282405017),(295,100617462112370),(297,6936818041063652671602),(298,12148170866),(300,113650464543063183574097942),(301,12282388594),(302,12550824050),(306,7248511035),(307,3763572688584416968735),(308,115461137539186),(309,1035946124278390817),(310,71032915266509249380204658),(312,3154378769),(313,1040449725651321031),(314,3549773284930045095102916887576602),(315,119861063303371),(317,6936868843000473018281953585455155),(322,47833453633558),(324,522470889263661088),(325,7748465774756885626994),(332,792372901218956279758641651726),(334,1414163272303001611),(336,3154452512),(337,517946396431958042),(348,53175407625979608476266130199732813840),(351,10469769277),(352,1711431637256331309),(353,1612345298024849481),(354,3874275651231588646946),(360,1040449725315604594),(367,1058472920723611762),(368,788217356501598353),(369,8523382164185217736858),(370,71032915230462858631528562),(371,8671010157215737413691),(373,1805998431794724936),(376,121510733349021),(378,8523382168583801094294),(379,121510599155912),(381,1396163716931960857),(386,120960977658043),(387,12027736546106405347334),(390,8633913948806540812302),(393,6937391256114866212516770131591240),(394,63228428640285),(399,257521754895860113720438177824),(401,1472732059369308232),(403,136129065503719168921065051837188958052375),(404,134154848264306),(405,86446867058562757462065183),(406,517973337956999210),(407,1040455773166624969),(408,3689785690846082105361),(411,56523849801454338206597134),(413,12765556771658379026443),(414,12765628834200420605963),(415,262473514573395310948597170186),(416,12175328519691929477130),(418,1040445325658415249),(422,6936818032816577257612),(423,8634112174271495790734),(425,571983612963129055019895357466),(427,1630361895557636173),(428,1837526379173314600),(430,206715971493929),(431,8486488680436583743642),(435,1540279456911474758),(436,963870386016690230),(440,12765583798203945533455),(442,1504245711217672206),(445,113812741644303),(451,14832001084),(452,130872714015390714659561527),(455,777520040665260331767813251119),(456,972895727750733974),(459,1522266157846528083),(460,1522279351986061395),(461,1058472919313989746),(463,118211795902578),(464,53332488224793),(465,1040455772025569327),(467,14295916658),(468,120410953375858),(470,14430134386),(471,14698569842),(472,986406529988247702),(473,15905554491),(474,12765583798203610046490),(476,14315123814493904920648),(478,8523238036351483216022),(479,8671010162719537586375),(480,126454441230369),(482,34760011924705550203838519),(484,124258908258418),(485,517963990832963606),(487,945818599816618006),(488,119852807954519),(489,10551947481160811274251),(490,14362542169),(493,1053960524197716082),(496,11142315338119445266446),(497,30225359365397192252907546),(498,32342123373969347006685210),(499,1558296054712582170),(500,1540279456911474710),(501,52174227224088951577941800193437548550),(502,1540278906820018198),(503,977399330801049742),(506,175934411194400),(507,1630433364417462314),(513,15052993577442018517068),(515,19109721485375612037220243545558081558),(521,32438747373585),(523,15052993577442018426905),(527,14564376781),(528,15089887040847741313058),(532,1558296054712647754),(533,1558296054712647706),(534,1558295504352788506),(535,17594266599438),(537,83572548173871),(538,788217356300238993),(539,102815746965618),(540,113811198918801),(545,1035946125620854898),(551,58827831918639),(553,15168135282),(555,118209782366374),(557,247617025508246573941046968348),(560,12987453666283154538528),(561,3221487645),(562,32989308665882),(564,63778184716348),(565,106393072887286448926679072),(566,129207784399021),(567,481918149437308975),(568,124829228345221518832894039),(569,12765628834750780792858),(570,12617998487),(571,355810211233259546),(572,65894058065251029718655002),(573,8633918500793740501106),(574,720663361888641039),(576,684594975807381527),(579,3984911101120263831612),(582,194620672491619),(583,194621209362531),(584,59380137943073),(585,129208120270962),(586,15705358563),(587,15436898419),(588,15705333875),(589,986406526230118514),(594,986399382491603098),(595,8154447287109207810198),(596,1058444880223993998),(597,103916399558813),(604,1441254145943535646),(606,118210050654367),(608,247723820377620494),(611,13873563895874768879689),(613,1621353597059530792),(618,126034796857422979273547858),(624,7718322258),(625,63228496011351),(627,8670956121173276180594),(628,1414180314733232159),(629,711652310518538270),(634,53332488683552),(639,6899906540717217235110),(640,129206509478058),(642,8670811983992618975386),(643,522470887115718685),(644,130307833036989),(646,10201727009),(647,127008761061542),(649,8375664083211111284851),(650,1058470170803519662),(652,1666451723256750181),(654,87421577461793),(655,203417369329699),(656,129204361732262),(657,134155586912370),(658,124252666609715),(659,134154512908402),(660,1062978720179241074),(664,67133518563449852033142546417290903586),(665,103366643671154),(669,995413729242972310),(670,1017933926604423282),(676,842274846687944858),(679,465522895184273126349768142905643779571718),(684,128653061865505),(685,213857293385734),(686,203417369329714),(687,216056316641286),(688,218255339896838),(689,14315123789751604543522),(690,282280554242613596177798856738),(691,222653386407942),(692,224852409663494),(693,15089887040847405711394),(694,3959832618),(695,134155586125875),(696,47834259308566),(697,3514655),(698,3547451),(699,972895729294295190),(700,1058473471284658290),(704,63778922659872),(708,27202970916779489044283398),(710,3318043),(711,47832447205407),(712,124259646742642),(713,3514715),(714,3383583),(718,12081045679),(719,127008761307337),(721,12618009843415447429145),(722,14647165183078376472610),(724,1747451636638908488),(725,124259109585010),(726,129205167038621),(727,3186983),(728,1058470171944542378),(729,3186987),(730,14905446625006609326090),(731,942168),(732,69519064483545852848431127),(734,3547439),(735,127008090284239),(736,3186995),(739,3350835),(740,15168397426),(741,1040455773166624934),(742,102811988394045),(743,129204025663563),(745,3547447),(746,213862125977699),(747,109962371203209),(748,26391433527334),(749,86871888076830),(750,287236849089221411937397956634),(751,118761685926043),(752,4280131067192793563168),(756,837748702038319162),(758,3547457),(759,3187015),(760,4243233072146943696927),(761,47832447107103),(762,1044962122311065775),(763,3252585),(764,3691397142),(765,1837523629186318408),(766,3318091),(768,57491443542417545648572998807860822022),(769,927842140230508701),(771,3318099),(773,87421509443607),(774,3514703),(777,3187027),(778,1058466323519627468),(779,69520134538887693346340978),(781,7933018773990558343304),(782,16443408569),(783,927843787484176442),(784,129208120172658),(785,127005942538415),(787,10551929453568162258970),(788,1396163716932059167),(789,4243188036700492759072),(790,396364600662482975),(792,1053969869845160105),(794,963870386419859479),(795,47832447205401),(797,10551893420373029634070),(798,100616455323807),(801,14564303000),(802,1396179110363324454),(803,14430150809),(804,10604478497),(805,100617059385513),(806,31738066224962816346259490),(807,109416789487935323655462954),(809,120410080764018),(810,3416427),(811,7933054830278253674646),(812,3481963),(813,1058448728514576498),(814,413),(815,11142477494095115051046),(816,175925820129309),(817,846779544954421390),(818,3652689537967054733318),(819,1053944578527313966),(820,3449203),(821,31738103172507353634668578),(823,1558298803491651610),(824,120960977182834),(825,34458075451054643992690728),(827,103366643630194),(828,126457998663854),(829,842273747042017394),(831,63778923020348),(832,1053945129088696474),(833,32342455257719094366240774),(835,1612415116274950179),(836,53332421574688),(837,2028466291749516060052333485178886),(839,424),(840,4243215057748501389391),(841,1017916332539568242),(844,10604380193),(845,17531416866987304116371462),(848,391843407305375775),(850,124256894992498),(853,282280555681626286357427617864),(856,1585320401323089952),(857,247614305093061503704348508170),(858,708172733763010338040922243103),(864,3210003715041821712398),(866,846779546565165170),(867,842274297670320242),(870,14942272545964605792262),(872,1098993770350174322),(873,8338770595064497520754),(875,986407080079573106),(878,4021867635813772754988),(880,1824012831176761416),(881,1058466321506164850),(883,1837523630058872904),(886,1058472919582457970),(888,127008023109787),(891,1823983689890258959),(897,14351814606019314769930),(900,14351832620417824284678),(901,12618090910408166268998),(904,114852232985451414470426696),(906,1753174),(909,4206118886174890213382),(911,981870488392040508),(912,1099007517198532722),(913,222853085496281290389990891535),(914,63227824668704),(915,103366643654770),(916,990912328974811250),(917,15532671977602480005158),(918,517963990430081053),(919,1072086299343593208860675162126),(920,96218408689806),(921,62678270173213),(923,123323420558933362301591584),(924,1053945128820097138),(926,30226724577590380878692386),(928,96768164479022),(932,19109680920556404770813436536220287007),(935,113257550340174),(936,1040449725315334258),(938,117660227149882),(945,842273747041992818),(946,10469253151),(947,1058448728514617486),(948,32438747398161),(949,116004315774998),(950,990912328974418034),(951,30226244885683268952866822),(952,571992983282041853086264336499),(960,1058472920119394418),(961,85772108693537),(963,111833681743350910123655184),(964,100615985537169),(965,111829881547431942942285874),(967,1058473471284396146),(970,945840594210684979),(973,846779546565034098),(983,8523287577596651708530),(984,124259243876466),(986,129208119681138),(989,2629919),(990,4026925088),(993,950360),(995,3449209),(996,968391028141899890),(997,837722313356206107),(998,1040432130981847154),(1001,420),(1002,428),(1003,409860003831472150),(1004,416),(1005,846853145309220565352855535686),(1006,852056),(1007,64987511270063823201181838),(1008,1058472916629209118),(1009,17594266632214),(1010,124257364795506),(1011,846849518089030855946956030024),(1012,63777580384288),(1013,3481959),(1014,115459191160925),(1015,100616455315570),(1016,1058466873409683663),(1017,113810125013025),(1018,8634062633025789968498),(1019,127008023109834),(1020,8043618171435868438560),(1021,1630397080533745738),(1022,63225878470678),(1023,517963990832963654),(1024,129206509478030),(1025,3547423),(1027,11142297321521979711530),(1028,10551893411576601034759),(1030,1777779),(1031,104576326557677773400432651),(1032,7637789803462384893968),(1033,120410080772283),(1034,120960977617055),(1035,409860003831472142),(1036,1035948325181448397),(1037,70730646931632093517963423),(1039,206715904393304),(1041,7600878300365559554063),(1043,968374535870169230),(1044,1396163716931960863),(1045,21475319856),(1046,1040455773099507878),(1047,1053962173465329862),(1048,12214255649),(1051,932341340871843994),(1052,12483739702),(1053,102265050841121),(1054,3514721),(1055,436899747228778528),(1056,3449143),(1057,4280081524296276901920),(1058,517963988148158493),(1060,3383643),(1061,63779392733266),(1063,3416379),(1064,86322065391674),(1065,8043744288722672631840),(1066,7718273084),(1067,1842027227269890082),(1068,3481903),(1069,13892698187),(1071,8486344547104082747565),(1073,247616118444883924500302872582),(1076,63777580482592),(1077,846816880043695580120248672326),(1078,1035946125889749142),(1080,3449175),(1081,3383639),(1084,463901001410535438),(1085,1040432131183337622),(1086,117659958714422),(1087,3416445),(1089,102815075917977),(1090,491552),(1091,2332724718724998253256490438705158),(1093,393248),(1094,481918149437284378),(1097,932341340804694166),(1101,3416411),(1103,127008023109774),(1104,118211393167502),(1105,517972787932512298),(1106,127006881996969),(1107,3579078225698459222047),(1110,8633787858466026315806),(1111,6510280733),(1112,1053968764360220768),(1115,53332421484570),(1117,1612345298024587305),(1118,28991979608),(1119,842269349196808334),(1120,14631010397),(1121,129206173802669),(1123,986375740105891990),(1124,1558295504352813130),(1125,3383667),(1126,522470889263652896),(1127,968361341596418201),(1128,32989308600346),(1129,63777848918048),(1130,31738066224962816346284066),(1131,87421577068602),(1134,28723388447),(1136,102816753819802),(1137,1058448729051619482),(1139,106393072869272050417238048),(1141,526977238139502632),(1143,118208238706845),(1144,409871001766641678),(1145,7718404188),(1146,409860004838113311),(1149,6862832853051513225232),(1152,3416435),(1153,1040432681274695830),(1155,1058448728716075162),(1156,517946946456313882),(1157,5829585506290718998558),(1158,13208332681418425950255),(1160,129207314800782),(1161,8633859946850014077069),(1162,1053962723422486682),(1163,986391685037899935),(1167,106393515834328600525152288),(1168,120410617757855),(1169,120410953302203),(1170,1053962723153674399),(1172,120960977617083),(1173,8634112154473641828406),(1175,96218677321870),(1177,127008760971369),(1178,8043618185727237677083),(1179,8670987648019868377263),(1181,1058466323049865370),(1182,170435509936150),(1183,14315123789751940145186),(1184,972895730905194646),(1187,3449191),(1190,1058470170803527855),(1192,481935743771099215),(1194,129207784300717),(1195,79171280052271),(1196,8560329705972183711912),(1197,102815008759953),(1199,483360),(1200,1053944579802652841),(1201,1035928531287408799),(1203,127008761258150),(1204,7600761199081552543776),(1207,113260301500449),(1209,53332219789341),(1213,120410617782426),(1215,12765664863547799822362),(1218,66194370657973198062354454),(1219,53332421525578),(1221,491568),(1222,21475098653),(1223,128649974259743),(1226,1040449725517127830),(1227,13208386729564038815782),(1228,788217356233130129),(1229,2028466291749552967052931537059846),(1231,21475270688),(1232,118208171557006),(1233,65289410557456870878118033),(1234,127008761110697),(1235,14905419600110645796898),(1237,48384350666774),(1240,8597218666330316988586),(1241,127005942538286),(1244,1058473471016042667),(1245,8043600154838469697559),(1247,534850550051423518200377278608),(1248,66497783078335928956305556),(1249,118761685926047),(1254,1035945575932575944),(1255,102816485294234),(1257,87421510402081),(1258,3514711),(1259,29058531360),(1260,118207567044691),(1261,203417369460818),(1263,208914927550524),(1264,118209849516210),(1266,14161477815),(1272,199018786078797),(1273,711652309981650974),(1274,96768767614991),(1276,981870487184031777),(1279,118761685926041),(1281,8043708259925788049435),(1282,118761685827735),(1284,32947139636544433371283490),(1287,25233875032),(1288,103916131229846),(1293,4206317070399367184467),(1294,824258249557745814),(1295,287),(1297,17044175241230),(1298,7748434238013682426006),(1299,113811198836895),(1300,129207784661197),(1301,120960977617053),(1302,129207382008015),(1303,932346290217803935),(1305,3959816224),(1306,16617195862012337906097615701350277143),(1307,981871586695684126),(1308,13893156879),(1309,128657021952174),(1310,208914927550523),(1312,118761684885527),(1316,129207784562893),(1317,14765744330),(1318,21475319840),(1320,465522895143708307142464802077541291606022),(1321,102816619479190),(1322,1058449279075868826),(1327,1044962122311327951),(1329,1040451924875927757),(1330,100616052662429),(1332,1666395090622799925),(1334,127007486197961),(1335,1058472920723677391),(1336,25233875048),(1337,127006881923177),(1340,8634116677871190270156),(1342,1053962174002225353),(1346,1035927981598785678),(1347,127008761045161),(1348,104576031409769848825667615),(1349,8670987648019868508330),(1352,127005338452137),(1354,824246703410593945),(1356,128653464518689),(1360,968375087236792473),(1362,8486322008206566809616),(1364,124806650757288),(1365,11806979151805337927712),(1369,96218677125262),(1370,483376),(1371,103366643867802),(1372,1040432681274720431),(1375,85772108242972),(1376,8523364137141049614495),(1377,8375664084311025746090),(1379,927840490828922958),(1380,8486430115490425069607),(1382,8671005645374336917646),(1383,837753099749113888),(1384,98967590600800),(1385,1035926881885814886),(1387,65889777844154731103076358),(1389,927828391099752463),(1393,1693417238478741543),(1395,1040455772025577647),(1396,1396146124410445865),(1397,12550840477),(1398,87971601817753),(1400,70730683775565250262589585),(1402,788217906391629969),(1403,120409074098346),(1405,432),(1408,6510051359),(1410,1058466322848276639),(1412,1558357077607989274),(1414,779210707002597518),(1415,517964540790104090),(1416,15827824379233628250182),(1417,103916131229862),(1418,86441553765684210439553055),(1422,12765664862997775466522),(1423,103367400792108542871592982),(1424,1441254145809711136),(1425,1441281085925613600),(1428,119857371389982),(1429,113260167282749),(1430,108202661326189092844003375),(1433,126454307012669),(1435,391843406298734618),(1436,842269349196734606),(1437,1441281085924556832),(1438,199018785882147),(1439,1585320401255989280),(1440,824254950418817166),(1441,6826056503580221866120),(1442,14462706763836066160646),(1445,981863890114289680),(1446,58830449360938),(1448,463901001343385614),(1450,25233760344),(1452,282280554353321082217820389410),(1454,963853890926116896),(1455,8634112156672665083962),(1457,7932928700348474990728),(1460,85771571437601),(1461,206715166138455),(1463,6973711525362110013470),(1465,539769061058762446553242501160),(1468,12483526717),(1469,108203104088588605979025455),(1473,927825092632322126),(1474,463919145969901590),(1475,837753100084912186),(1476,927827291655610446),(1477,981897974974750798),(1478,1548320),(1479,119857371365409),(1481,702645111263830105),(1482,120408805474463),(1483,10671595673),(1485,53332421566496),(1486,1035946124346056878),(1488,116010759012502),(1490,96217938993297),(1497,6510043167),(1498,1396172513025007638),(1499,1855546824661360700),(1501,10134224954),(1502,203417369460786),(1508,12322780866295170981919),(1509,842273747780182166),(1512,10604445729),(1514,1062978719843836079),(1518,12618036865563303231567),(1519,644071375254183978),(1520,846820506821127387566534443087),(1523,129207314800791),(1525,12483526688),(1526,93468958605373)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ac1e1c0a50885 0xe2030c0610426 0x1e41b187f70182 0x191c017801502f2) (w 0x268a01cc44100c2 0xedc50d40c1883a 0x19541f3842d09ba 0x13e43ea87d90b26)) (q (w 0x2a641a8833906d6 0x2e3c06684ad0f6a 0x21fc10d421392de 0x2b6a135c4f90fb2) (w 0x1f544788593076a 0x21ec484883086a3 0xdac1998351010a 0x25bc17c821304d6))) (q (q (w 0xad403c8b8f07fe 0x33403a80730de2 0xe4016810d0226 0x4e41ec80c102f2) (w 0x191c052802f002a 0xbc34c808100c2 0x21200ac02f0c92 0x545e84039846a)) (q (w 0xb340854015805e 0xb3c1a6402f810e 0x2f4400a81390056 0x2d8a015c6990c92) (w 0xbc0bd80131686 0x2f4400a813901d2 0xbe01586990c92 0x5e40bd82510105)))) (q (q (q (w 0x29404089a30026 0xb40f3861b01d2 0x192434c802b005e 0x12f400a813917a2) (w 0x23ba009c139002a 0xfbc1ff401582ba 0x2bb4375402b87fa 0x4e454c8559029e)) (q (w 0x1865138084805f 0x20e3f18a410111 0x21e2b086050681 0x270a044c0cd1309) (w 0x340f940c18756 0x945a6400b8016 0x1b344d3410b8046 0x53e11780848227))) (q (q (w 0x2120aec1cf0109 0xaf439241cf917e 0x1f0c2a688848427 0x69c042426b89ea) (w 0xd4659186f4834f 0x2104438825907d1 0x1d2458842598f8e 0xd6c2a7436391ba)) (q (w 0x275418c800d003a 0x26ac3f1842f09ea 0x1c5c3c987910faa 0x17bc1dc400d8796) (w 0x275438583190626 0x13d2189c7d509ea 0x184c2d443198882 0xd6c22883830fb6))))) (q (q (q (q (w 0xdae3e984f510e2 0x1e421dac94d0109 0x1eec59143b98f96 0x1d5434443c78d6a) (w 0x102459f43d78eae 0x100c04c856887df 0xfc61898407116e 0x1d0a117c22f10bd)) (q (w 0x2d12201c74d0be2 0x594107441b8abe 0x14b42ee416782ce 0xd465268350883b) (w 0x24d41f8880f102d 0x1f542c987450e76 0xe543ec89010a3e 0x189c20383b887e3))) (q (q (w 0x146428f83f10136 0x1f543ec85731202 0x1cb21f8c715072a 0x6bc4814407872a) (w 0x76c12d887a835f 0x110e0758a2483b7 0x11161d7825b0146 0x9f225ec09b1071)) (q (w 0x2ec0d744d18476 0x23401981af832e 0x1f542b987e30242 0x1004055857689bb) (w 0xf5c2238689159e 0x13741dc819701b6 0xf5c526875687af 0xc9a1ebcafb0bda)))) (q (q (q (w 0xe043ad873b0706 0x16e164805a8a2f 0x14b44cf888b0706 0xee406d870f05b2) (w 0x19743368afb0bda 0x15cc1b881208a9f 0x29343ac45598faa 0x153c2acc5590ac3)) (q (w 0x17b43ec889b095a 0xe1415c454f95f6 0x1e443ab87430486 0xf5c2a787170f26) (w 0x7fc57d85d30bda 0x138c0f081d88573 0x2a2421683350436 0x2e3c03c839501b6))) (q (q (w 0x12b415c80130e2a 0x1f6443f889b109e 0x123427141d9822a 0xcec04c85690c82) (w 0x1e41ca81f51512 0x12b42a780130e2a 0x15cc08a87d91136 0x21402381670faa)) (q (w 0x7d657d85bd03b2 0x132c29782b701f1 0x156c32885fb127e 0x86e111800f0ad2) (w 0x159c1a080111791 0x83c14d85310bfa 0x88c110821b07c2 0x11dc11c829901ae)))))) (q (q (q (q (q (w 0x2e3c3ab83830702 0x59c0fa87930f22 0x16f40ec8085008e 0x24042b9860d0bda) (w 0x4543ec87d515f6 0xc420ecc36d095a 0x65c57389670c42 0x145c3ac41f58926)) (q (w 0x8e631087548437 0x20f41dc80db167e 0x226c2ac81d90faa 0xa6657d85ed0fb2) (w 0x1ac41c186ab12a1 0x111c59f875b0ec2 0xade1dc80db0702 0x1f8c26e8a4d0435))) (q (q (w 0x76414c81b9056e 0x1f5441e87d90caa 0x1a220dccafb0bda 0x2c541dc82b70472) (w 0x20f40dc808508ee 0x6e60ec87d50ae6 0xaf44c5818d0501 0xf41b887190abe)) (q (w 0x20c404d8a231012 0x226c57d85d301b6 0x1c543ea85730fb2 0x6f4468418d8026) (w 0x6340cb8217057a 0x1a6425681ff046a 0x1bb20c6c11501b6 0x23440de821b9516)))) (q (q (q (w 0xf9454c8493057a 0x1e406d818d010a 0x4540dc80130e2a 0x1d5a0c6c1d906da) (w 0x6360c687911766 0x89a0dcc08d06a5 0x65c0dd86230ee2 0xaf40dc87d683b3)) (q (w 0x7d40ed41b981b6 0x8d40cb8623042e 0x7d608a8b8e83b7 0x227c38a885b1639) (w 0x1f6440b889b0066 0x11e4042422781b6 0x63408a8a0309ba 0x13d405e87148473))) (q (q (w 0x89c3ac83ef088e 0x2f611c87d5107a 0x16fa113ca4d0ea5 0x89c1f88239901a) (w 0x12b405e8afb0bda 0x6e404240bd831a 0x257c3a941b991ea 0x13342bc4227831a)) (q (w 0x96c2d581790616 0x89a14cc4931492 0x2cfa15bc0bd05a2 0x18bc15cc7590eaa) (w 0x6e60dc82b70cba 0x13141bc83650a21 0xb742a381e7043e 0x142f687c70d7e))))) (q (q (q (q (w 0x2cfc45786390c66 0x1d64387875b0802 0x2944ca40058e76 0xccc01981e9071a) (w 0x29e43fb837f0c86 0x30c002830f0b7e 0x89c05e85bf061e 0x6942b240058372)) (q (w 0xb2416e862916d6 0x14e42f685d30f8e 0x233431c8633107e 0x1c543ac82b9088e) (w 0x2f439d870f0eb6 0x142c29440bd8372 0xe6c2bc837f042a 0x7c543817a8187))) (q (q (w 0x30c1858179074e 0x30e2498a4912aa 0x1f5a0f4c8a70e89 0x6e438a81e90136) (w 0x197a002c005017a 0x2f6261837f02fa 0x16002895f0ead 0x25fa0dcc11512dd)) (q (w 0x19b436e8849089a 0x14442628a710cfe 0x5ec0ee8503046e 0x103420280c7051e) (w 0x28c269852d0802 0xde44248b08818f 0x1ffc2a282f90cda 0xe5409c8081018e)))) (q (q (q (w 0x2f440dd80130e2a 0x223454c40c78a5a 0xd1404282bd018e 0x1a640fa807901b6) (w 0x6340dc8765022a 0x87404240c7800a 0x1e406d829903bb 0x45434c834503ea)) (q (w 0x63400281b9018e 0xee415e841c818f 0x4c38a811500f2 0x31c41881f5028e) (w 0x9544e041e9800a 0x2041df85910b56 0x30c0cc85150f6a 0x2c3401440c38926))) (q (q (w 0x7740ccc04f046a 0x192409c8bd10186 0x7a403c80db018e 0x45434c818d0372) (w 0x2932002c00503ea 0x16fc3aa40c38bda 0x16fc38a40c78802 0x2120c6c4010812)) (q (w 0x159c2e241af835e 0x87612d828c83d3 0x1cda113c0a310f5 0x16c16c4235882e) (w 0x12b4296899f05ba 0x116442a42378e1e 0x8da12ac6db16f2 0x17b43a987590706))))))) (q (q (q (q (q (q (w 0x30c32e866d15f6 0xb1c02d40c395f6 0x16dc442866d082a 0x222c296870f0cba) (w 0x8de256805b8eb2 0x83a14cc4ad04cd 0x99a15bc18f0046 0x1425680fb0eaa)) (q (w 0x257c3ac870f0186 0xd6c19187e684cf 0x151c358838d0642 0x21cc3e3883d0e42) (w 0x179c2f5852b0a6e 0x12b452688690bc6 0x3ec38a8409057a 0x1ddc3a98779000a))) (q (q (w 0x24ea061c0c304ce 0x65c43d8ba100e6 0x99e1788a2c81f7 0x1c5420483191495) (w 0x292a18cc34914de 0xc643ac82bd070e 0xc6606180050692 0x96207dcbe701f5)) (q (w 0xc6416f43238136 0x1c8a061c0050186 0x1ff216fc42f01ee 0x1ed429e43198136) (w 0xebc11643358926 0x110451e4335866a 0xfa420286b2868b 0x35c21d838d0ae2)))) (q (q (q (w 0x27542b9863b019a 0x90411840d78faa 0x7842db82d70a86 0xd8406b8117053e) (w 0xaf429688550aa6 0x19b433e8575068a 0x21432e8afb0bc6 0x1c5400284ad03b2)) (q (w 0x4c34c807917a2 0x25bc0a3879d0e32 0x20c206bc0c3022a 0x1c5406b82318632) (w 0x30c08a801300f2 0xd24536826681af 0x192400280d70483 0xb9a06bc1150186))) (q (q (w 0x110422e822d0862 0x1e400286710c92 0x35c06181150c92 0x35e3aa85b68187) (w 0x16a116c3f31741 0x19742f184ad149a 0x5f44998a7080b7 0x764042804707c2)) (q (w 0x16f432e866d0932 0x1c520ecc01315f6 0x4c08a80790462 0x2a644b781d90463) (w 0x16c5e880790d32 0x1cda02dc0c3022a 0xe041c185fb0822 0x257c06385b683b3))))) (q (q (q (q (w 0x102450740c780b6 0x1e52133c65d0cda 0xb40bc846f074a 0x43c086830b056a) (w 0x19f42de8345017a 0x28c042865d15f6 0x1e409c849915e2 0x3ac5e880811532)) (q (w 0x8c4075c6490d32 0x30c08a805b000a 0x298c0f3405b818e 0x96c113828a818f) (w 0x4363118961075e 0x1d64087cb791601 0x109442887f4844f 0x8c43aa82988463))) (q (q (w 0x1c3c002805b044e 0x257c06187590ea6 0x12241ab845a844f 0x101420686a50aaa) (w 0x19cc12f82630f86 0x88c110846f0476 0x21456d830d05aa 0x1e7438a827903b6)) (q (w 0x1954009865d0cfa 0x2a640a3813d0fb2 0x45411380790d32 0x1402d80c3084a) (w 0x8c604b812283b7 0x1c5203ec09b00f9 0x257c3ac428b8936 0x13f4295864e8533)))) (q (q (q (w 0x1c2214fc1c30582 0x8ac2b183e3030a 0xaf441581a1053e 0x51c3ce8719028a) (w 0x195432e867d0bc6 0x17e411e823b0fb2 0x1f4c42088290136 0x4c38a811500f2)) (q (w 0x89c0d0ca991062 0x16c061811503b6 0x1104338810e83b7 0x2c438a840909ea) (w 0x22604487e28163 0x76c14c80b10009 0x111432440b180b6 0x16c08a80b117a2))) (q (q (w 0x2341e740b1800a 0x6c1d48401132a 0x12f4044410f8b7e 0x16c08787150812) (w 0x89e05881db000a 0x1d14087807d0e29 0x2c40ed82270eb2 0x222002c00500b6)) (q (w 0x22604d807d8812 0x2c400281150341 0x1c52002c05b0186 0x7e43c8405b8362) (w 0x7641ae80ce8163 0x1c3c3af87530a5a 0x1974336862f0eb6 0x19742f18a4d000a)))))) (q (q (q (q (q (w 0x68632e85e30ac2 0x1a2420884150e21 0x76e32e867d088e 0x150c47984c90e79) (w 0x16dc27c841505b2 0x76c3ab834909de 0x1d6c387875f0a5a 0x19b42f184d3092e)) (q (w 0x1584002895f0cba 0x6860d0865d0bc6 0xb2420889f10cd5 0x267c16c85b70a86) (w 0x1f642f6866d0caa 0x2d7c57d852d0cba 0x7e638787610ebe 0x89e0e184fd09bd))) (q (q (w 0x140d08bb303f1 0x114433541a18532 0x21541db81e483f3 0x34606d80d1052e) (w 0xa2a06dc18304f9 0x5e211ec08d0136 0x93c50e428b9142 0x7445a0817a849f)) (q (w 0xe642b4861883a3 0xa7e04f8758852f 0xb9e00282c192be 0x18bc15cc2b90ead) (w 0x178c526830d8cba 0x62c38d43198cba 0x189c414862901b2 0x143af87570e76)))) (q (q (q (w 0x112c14b418b8342 0xf419c8473085a 0x15cc09080090b26 0x9fa14bc7e30faa) (w 0x158a13fcbb516b2 0x25c381871b01b6 0x20a06dc0d904fe 0x20e22386890802)) (q (w 0xb6416480db0eb2 0x1d7c3ab873b133e 0x1f4c420875b0e1e 0xb9c002865d0bc6) (w 0x19742f18a4d0342 0x29344cf818a86a7 0x15cc42083530e2a 0x19743ea87d30bc6))) (q (q (w 0x269c445418b85ce 0x19742f1899f0dee 0xb6e4d382da86a7 0xdd41aa8025010d) (w 0x12842a940258132 0xb7c23340878946 0xd7c3a9808d0e1e 0x1db44bd849509ce)) (q (w 0x141d481730936 0x3340d0818b084a 0xb245da8b5885bf 0x1f4c44285f91082) (w 0x68416f87150136 0x143af870f0eb6 0x1f8c16fc2e70e76 0x1ca422f86da86af))))) (q (q (q (q (w 0x79c3ac8347115e 0x24436b86bf0802 0x5cc24a8357011a 0x1cec0c581a1000a) (w 0x2cdc38a418b85ce 0xb9c39d82df0316 0x276459f418b92be 0x165444d862f0856)) (q (w 0x5e20d0c4470b2e 0x180216fc1e71282 0x1a4417f8b1f0132 0xb9e3ea859313aa) (w 0x1a641be804f0a29 0xd5e45884e2809f 0xccc173896f009e 0x125c3ea8593163a))) (q (q (w 0x1c6408a80050782 0x4c38a81470f3a 0x4545c783b90316 0x155a027c18b028e) (w 0x1a2a1aec3e70b9e 0x10c01e8b85081a 0x1c5421680b70236 0x103451a435f8026)) (q (w 0xd7c2138bdd0ae2 0x164c4ea844d0896 0x4c38a82ff0faa 0xd941ae80b086cb) (w 0x2e3c15e88d1037a 0x19f43ce8719022a 0x1ddc3ea85930cba 0xd6c1af4365828e)))) (q (q (q (w 0x1b721adc4730672 0x12242a984c703c2 0xe3429383c90a56 0x15d43e989470cda) (w 0x112c22684d315f6 0x164c46881bd06ba 0x78632e867d0faa 0x9c4e68317067d)) (q (w 0x112c0f0842d0666 0x4c269835d089a 0x1f542c9865d0cfa 0x78646881bd06da) (w 0x78418bc43903b9 0x13a4468823b037a 0x1e7434c8b8f057a 0xd9457d8575028e))) (q (q (w 0x1402781150782 0x62c0a383b90eb2 0x10141aa807e809f 0x1c545c280b7081a) (w 0x131c068407f8026 0x28b4458884b0a36 0x19f4336852d068a 0x1f4c33489470cba)) (q (w 0x45c08c807f12de 0x5140a383c10f3a 0x125429140d1822a 0x19f42aa852b1276) (w 0x10ec22082bd0cba 0x25bc06680d1075e 0x1e7408b811900fe 0x4540a281470782)))))))) (q (q (q (q (q (q (q (w 0xf4206888680ff 0x4945c2880907da 0x13cc54c40d185fe 0x46c05b833309b2) (w 0x154c1b084f901a2 0x1c5424b852d10aa 0x15cc32e867d0026 0x4541e087d513aa)) (q (w 0x15a405040d1837a 0x15cc0928809007a 0x136c161403d93aa 0x182430883410716) (w 0x2dc1aa80270ad2 0x34401e811b0132 0x514009871505fe 0xf043e989470faa))) (q (q (w 0x51c3ce8719022a 0xc5a013c2bd11a2 0x1a6442a8441145a 0x25bc15e88d1037a) (w 0x51c3ac807f004e 0x4540c58005084a 0x2acc0ee403d809e 0x110a050c6991222)) (q (w 0x2840198125011a 0x4543248bd1075e 0x6f4013896f007a 0xaf423288d10476) (w 0x51c08a875900fe 0x1f542b9804f084a 0x8c2002c0050316 0x11fc38840278086)))) (q (q (q (w 0xff41ce8272807b 0x29cc3ee404387f2 0x79c021404f82fa 0xbe01787a28087) (w 0x1fe24f849d0965 0xa2a050c0830f2d 0x27d414140d19002 0x4563e98841085e)) (q (w 0x16d208bc1870501 0x21e401181df0ace 0x46e04b811d16a2 0xc240f38a0505bd) (w 0x174c08b412582f2 0x1242af857a828b 0x62e29681da8093 0x7763a2887d09e9))) (q (q (w 0x1ac20efc3ab13fd 0x2e1c3fc41e19716 0x18fc2478b4c83cf 0xdac370836f05fe) (w 0x20f41c184090d62 0x1a241b542318faa 0x25a45c988e684e7 0x168c5f086c28507)) (q (w 0x22b429681528517 0x2120a9c6f50e0a 0x75404241918322 0x1560ff805483ab) (w 0x21210bc2170109 0x65c04242338466 0x12e0258084832f 0x21210ac2150109))))) (q (q (q (q (w 0x24bc042405180a2 0xb7e0ff8a3a8587 0x256218bc1ff0cf1 0x7fc30b433f83fe) (w 0xd1645280848683 0x8421aaca850109 0x24dc042421183fe 0xd7e4aa808486bb)) (q (w 0x2121b2c8930109 0x17c042436b945e 0xdbe40d808480bf 0x2121b8c5f50109) (w 0x2b0c04243759582 0xe1e543808486f3 0x2121c5cb410109 0x7fc5ce43999672))) (q (q (w 0xe760ff89628737 0x2121d3c64b0109 0x94c04243b991c6 0xefe0ff868084a7) (w 0x244a1e4c1ff0e71 0x12a404243cf83fe 0xf864d8808487af 0x2121f1caf50109)) (q (w 0x241c04243e594aa 0xfbe41b808487d3 0x2121f8c87b0109 0x2a4404243f397aa) (w 0x105e55c808487fb 0x21220ec4ff0109 0x1a404244279332 0x10c62ce808480d3)))) (q (q (q (w 0x21221cc7670109 0x2e9404241b5836a 0x111639880848887 0x212228c65b0109) (w 0x1414042445b8f9a 0x1ee03d808488bb 0x2121c4c3890109 0x14840424435886a)) (q (w 0x9d613a808488bf 0x212117c22f0109 0x22c04240298052 0x9b60ff826c8117) (w 0x212172c2e50109 0x5040424095812a 0x64e0c980848283 0x180a237cacd0109))) (q (q (w 0x18c404241ff83fe 0xb86170808488e7 0x2121a8c3510109 0xf1c04240bb8176) (w 0x11e65828084878f 0x21208ac1150109 0x3ec04241d183a2 0x436086808481f7)) (q (w 0x2120ccc1990109 0x4c38a408595e2 0xe261c488bc88ff 0x13a205c40b0b6d) (w 0xf1423f404f85f2 0xaf437e8b2911a6 0x120c1d98510878b 0x11fc10f8b6b098a)))))) (q (q (q (q (q (w 0x1974442898b0cda 0x1437a86ff057a 0x120e09c80608767 0x2da2246c40d0edd) (w 0x55406e844315da 0x1f2409244a18272 0x2340718364824b 0x2de43a0817d0502)) (q (w 0x2bec442821f0ba6 0x12a61d980511116 0x2de448880150571 0x23ec32e88850c5e) (w 0xdb400282710d3e 0xae61d984a912be 0x1a7c3ee80150ea9 0x76406782290992))) (q (q (w 0x1974442862f16f2 0x1d6c3af87531116 0x5435740cf8e1e 0xae44af80ce8453) (w 0x4ba067c2990766 0x4be066829b17be 0xa6e16482211315 0x132429c827d0aca)) (q (w 0x1f742db87c30ba6 0x1d6c3af818715f6 0x4bc09f42b98e1e 0x9f4140808d013a) (w 0x88c57d85d3030e 0x1c74162412f9316 0x127c29c8221025e 0x10243ee87c31316)))) (q (q (q (w 0x4e415c813f857a 0x33c250847f0812 0xebc51242b98766 0x1286576814a858b) (w 0xf8a254c1390886 0x12a4286814901c6 0xaf409784a98272 0xae43ac879d0f42)) (q (w 0xecc067813908fe 0xae6292827c819f 0x12ce251849d0a35 0x1a7c25ec0e305c1) (w 0x13363ac883b02ae 0x13c419984f9090d 0xc2c5448789ee 0x119414e809d01be))) (q (q (w 0xe57d85750bf2 0x37e3af8b2d0ea5 0xf1214ec4090625 0x109c28e43138a5a) (w 0x17e406e808d0c16 0x1334121847f0c6e 0x10040ef84ea878b 0x77e37f83130426)) (q (w 0x1c52109c4090425 0x77e37f821303be 0xe429682bd0711 0x77c23f86990812) (w 0x33c06186f50dfe 0x84e07188ce83bf 0xe143ab8a2d0ea5 0x84c0628441088e))))) (q (q (q (q (w 0x3163ac80150d3e 0x39c3a982e10bd1 0x11042238757145a 0x1d640628715119a) (w 0x2de428386da818b 0x257c3ac852d018a 0x110c0a440c583be 0x12a406242e18296)) (q (w 0x4c06b40c583be 0xb54103872e81af 0x274c06684650546 0x23432284b302ca) (w 0x1f4c2fc85d30cd2 0x20aa0b2c24315f6 0x17b42e98575071e 0x8dc06741df857a))) (q (q (w 0x1104469420792be 0xa8e13386fe846f 0x30c06b847f02ca 0x31610380c5019e) (w 0x86a06bc1df15f5 0x20b40388137042a 0x17240bd82e5003e 0xd7c1c386210f6a)) (q (w 0x188418c401f8926 0x59606780c5066a 0x2bec3e185d30571 0x5f4262878e83bf) (w 0x77e24981df0fba 0x77a0d4c1a902f5 0x150a103c47f0812 0x17dc2d284cb0a72)))) (q (q (q (w 0x88411181590b42 0x1ccc4c5866d044a 0x103c20682bd0cba 0x1c643ac84ad08fe) (w 0x81c3c881df0f3a 0x59406187e1003e 0x30e06780c5066a 0x1bd2062c40109e9)) (q (w 0x3c41b240cf800a 0x596266807882b3 0x77e121858f08fd 0x1432103c243089d) (w 0x12c10dc1390942 0x23449e86668573 0x4e406182b9026a 0xb960c2828085ab))) (q (q (w 0xb92027c04f0169 0x14433340b5813a 0xc2e185817885cb 0x55c486881101bd) (w 0x176206fc75f16be 0x2742b286830442 0x132413e828104c6 0x1d545b581870f86)) (q (w 0x1c3c3ad87590ebe 0x2bec2e9865d0cda 0x70411088068627 0x2e1c10982548633) (w 0x257c2db87590eaa 0x1f4c334800502a6 0x37c03c41538186 0x54c23f875902ca))))))) (q (q (q (q (q (q (w 0x37e06187d3128e 0x1a1c15e81df0005 0x1e2c07b819912de 0xf141e086490d32) (w 0xbc23f813904f2 0x1f4c334894702a6 0x81c06f82430186 0x30c0a9802f01be)) (q (w 0x2b3c2a687c28007 0xb645bc8b97170e 0x1bd43ac865d0bc6 0x88c2b240df800a) (w 0xb64445827d058e 0x2bec2e9865d0bc6 0x37e4af80de81ef 0x4c001831302c9))) (q (q (w 0x37c061802f08fe 0x8ac27e84908007 0x20ac0d287c30a72 0x1c0402b8b6b0812) (w 0x178c34c86ff0dde 0xbc23f865d0cda 0x30c57d85d305aa 0x15e001800501be)) (q (w 0xa04004801d0ab5 0x61c5a8888d127e 0x1c0415e8ab5006e 0x15d42e983c10dde) (w 0x4ba004c1c715f6 0x1e8200ec47f0272 0xaf4043801d027e 0x1400180570012)))) (q (q (q (w 0x11fc09c865d0cfa 0xe06f80c3005e 0x89c2b684890add 0x14ac29c822b0386) (w 0x10240d285b70a8a 0x1974336815716d6 0x1bfc23f87d90caa 0x1c1c37787010972)) (q (w 0x19742f18005019e 0xb52004c0df0186 0x2457d80df0ba6 0x1f740d285d88013) (w 0x13c17d401d82fe 0x1f544ea8afb0ba6 0x181c18e87da809f 0x15e11089a70c9a))) (q (q (w 0x832067c85706b1 0x33c0bf828108fa 0x39c02b898b0642 0x2bec2e985bd084a) (w 0x14e45b587d513aa 0x197433685450a6e 0x2944359804880af 0x724244809d13e2)) (q (w 0x7419f8281041a 0x262c067819f02fe 0x15c3ab832111aa 0x151426285390a6e) (w 0x1d540ab8b6b0b6e 0x1d6c03c87591076 0xc25682790e1e 0x16f432e866d000a))))) (q (q (q (q (w 0x1f544ea8afb0ba6 0x4c09c87d90caa 0x30c017800908fe 0x2d41f5404981be) (w 0x15ac320848f0216 0x88c446808702d2 0xaf42b680370442 0x1240e380d7156a)) (q (w 0x197433e8003095a 0x11fc57d85750ba6 0x37c061802f0012 0x2604f86fe8007) (w 0x6ba01bc003048d 0x2b40ac4049815a 0x1e6056813480af 0xa3c4d940878572))) (q (q (w 0x1a645e881ed03a2 0x1a6205ac139010e 0xc41880b5010a 0x2d60018838810b) (w 0x12203cc05100f1 0x27c05a404980a2 0x17a061c0050dfe 0x5d40b180310072)) (q (w 0x191c071828d0bae 0xd9403c836b00e6 0x2b4015830902f2 0x101c372403180a2) (w 0x38c04f805f8f22 0xc3438a80ad06ca 0x1ce05a80c308f2 0x1d417987df0cad)))) (q (q (q (w 0xac018836b0612 0x2b41b2805100e6 0x2faa018c0b50186 0x15c1a7882701c6) (w 0x30c02880b50062 0x1ce1ed834e8063 0x1fbc134819107ad 0x2b41b2836b00ea)) (q (w 0x15c039407980a2 0xc4061805100f2 0x2d407d8031816a 0xaf459488d280af) (w 0x1437a852d00ae 0x12601880b50092 0x131429682bd01f1 0x2d4024849906e2))) (q (q (w 0x14400286f50062 0xc40cb80490cce 0x1e43f04049816a 0x27cc59f86fe80af) (w 0x1bf412d83f10146 0x1bd452685eb107a 0x15c08682d10e2a 0xc405a8049000a)) (q (w 0x65c002805705ca 0xc605a80310092 0x12601884830185 0x4e402480610109) (w 0xdc06140318062 0x1fca024c95f053e 0x20c40618057815a 0x9aa024c0030092)))))) (q (q (q (q (q (w 0x1bfc030c049031a 0x11c45db4073800a 0x1bf451b852d057a 0x192437f8241031a) (w 0x1f84039847f0dea 0x2f203cc0050092 0x1bf424c870b05f2 0x275423f86f501d6)) (q (w 0x1c1c57d85bd0faa 0xc379803100f2 0x12437f818d00e6 0x28c1624049800a) (w 0x19cc11184b8810b 0x11a4132826309fa 0x12404286fd146e 0x15b4446823b019a))) (q (q (w 0x2f4432486ff057a 0x178c37a81c70e02 0xc403c87070cba 0x1400186f300e6) (w 0xc60ad8a64800b 0x20c2024c0610531 0xc002804900ae 0x1a5a024c0cb000b)) (q (w 0x38c0a440578cc2 0x277c37089a680c3 0xe0c519899f057a 0x1ce32e85e30cfa) (w 0x1e637f826708fd 0x10d2042c3810469 0x2f61d980f1015a 0x2f4061c09f0e3d)))) (q (q (q (w 0xecc01b84bd16f2 0x1400181b2806f 0x18bc2358b20817b 0x1c54002865d0bc6) (w 0x2f40538049118e 0xc45bc80c28197 0x2d72018c0bd0196 0x30e3ac82bd0a5a)) (q (w 0xc405e8049013e 0x18bc48f85608093 0x12432e80050bc6 0xc61d980370062) (w 0x1d1c3a280730e7d 0x14001873b0e1a 0x187a018c0310582 0x104c36f4037800a))) (q (q (w 0x65c12340498d46 0xc1d9804b088a 0x10fc27683a680e7 0x2ec5d081b51552) (w 0x117c05680b901e2 0x32e0cb83b3000a 0x30405fc0bf0525 0x2cc1ba80bb0c7a)) (q (w 0x32c24c89a5036a 0x1403980bd032e 0x9d2039c0310766 0x106415d844901aa) (w 0x1d143a186bd0db2 0x12f422281970e76 0xecc001804b0886 0x133c4dc89a48183))))) (q (q (q (q (w 0x2ec0bd8431074e 0x65c1d9845f015a 0x2ec05f863c8197 0x2cc1ba822d07f2) (w 0x12644d284c3036a 0x30405e81970196 0xc41d9800500e6 0x2ee0af8b9480e7)) (q (w 0x2e41ea89730185 0xc405d8789002e 0x2faa018c3b3016a 0xa0a05fc0a7118e) (w 0x197431780bf03fe 0xc41d980bd000a 0x1da435440bd80e6 0xc405e80bf8eb2))) (q (q (w 0x10041c8403180e6 0x79c3fc80b302be 0xc5400b40b390a6 0xc405a87890166) (w 0xaec38f40b38766 0x1e2405987590dca 0xc61d980b50062 0x1cc059c00503fd)) (q (w 0x15a05ac3b3016a 0x12432e85e3070a 0x1cc05a8005006e 0x1cc01880bf0062) (w 0xc5328830800b 0xeca018c1390766 0x1401bc03105c2 0x12405983b28093)))) (q (q (q (w 0x12600180051062 0x230402f8b0f13f1 0x3340a5847f0176 0x4e41d98149152a) (w 0x1441d80031062 0xc5c21f40058092 0x1ddc4b986de8093 0x17e43e868880af)) (q (w 0xba018c03101bd 0xe743da8b79111a 0x52441d8a95019a 0xecc09c80370062) (w 0xc06f8831000a 0x194a002c2950007 0x125c018c0030692 0xde0018349076a))) (q (q (w 0x2452039c4510005 0x2ce00182b300ee 0xa05ac24b0005 0xb3400140bb84a2) (w 0x2fe0e98002817b 0xa060c1d50005 0x3d400140c384ba 0x35607680028197)) (q (w 0xa06bc0f30005 0x39400140df8552 0x396077800281c7 0xa073c0e90005) (w 0xabc00140e98556 0x3b6158800281d7 0xa077c2ad0005 0x140e640f18566))))))))) (q (q (q (q (q (q (q (q (w 0x3d6002824881e7 0x38207cc0050489 0x57400140e1800a 0x43612b800281f7) (w 0xa097c2a50005 0xa9c0014135859e 0x54e4418002827f 0xa0abc2df0005)) (q (w 0x24a400141598682 0x57621b800282b7 0xa0afc0050395 0x294c0014165922e) (w 0x63600288d682eb 0xa094c1290005 0xd7400141918cee 0x6ce0e78002835f))) (q (q (w 0xa0dac8e10005 0x11d400141c38d26 0x72e3628002838f 0xa0e6c6c70005) (w 0x204c00141cf88f6 0x74e368800283a3 0xa0eac3bd0005 0xde400141df8da6)) (q (w 0x7fe575800283cf 0x2b5a103c6e30005 0x142c4420d800a 0x89e1cc80028427) (w 0xa0fec1fd0005 0xe6c001422b96de 0x8d655b8002845b 0xa121c3b90005)))) (q (q (q (w 0x1c9c001424592b6 0x92e1fa80028493 0xa128c2530005 0xf240014253877e) (w 0x95e3b1800284ab 0xa12ec3e50005 0x12ac001426387d2 0x99e0028bba84cb)) (q (w 0xa134c3f30005 0x2cec001426b8f36 0xa0e182800284eb 0xa093c1270005) (w 0x15240014293883a 0xa663318002852b 0x15920f7c1ef0005 0x11b4001429f800a))) (q (q (w 0xa9e5e58002854b 0xa034c0690005 0x1ec400142a98f5e 0x7c60f880028557) (w 0xa156c4390005 0x144c00141b7836e 0xac657b8002855f 0xa159c0050d35)) (q (w 0x1f9400142b988ba 0xaf622980028577 0xa03dc07b0005 0x8bc00142c1939e) (w 0x22e0458002845f 0xa10cc2190005 0x19ec00141418282 0xb364918002858b))))) (q (q (q (q (w 0xa167c46f0005 0x173400141a7834e 0xb562d6800285a3 0xa16fc3370005) (w 0x14cc00141f783ee 0xb961a6800285c3 0xa179c3c70005 0x1413f40038286)) (q (w 0x46e002811a8287 0x2d6206dc00501b5 0x1407b427f800a 0x6cc161817a800b) (w 0x32c07840f78582 0xb0e5c680ee8367 0x5a17dc92b13b5 0x32c161406380c6))) (q (q (w 0x110420484f4860b 0xc2638a807702b6 0x1d1437f809b0229 0x10c425387150612) (w 0x2ec0e8815b12f6 0x37c11d806f00ee 0x19206fc305025e 0x6ac1698109020e)) (q (w 0x10c40bd815b042e 0x974160805300ee 0x6cc0658053834e 0x19601b80df045e) (w 0x5ec4bd83e108e5 0xb0407880770862 0x19406f80cb045e 0x354029826280cb)))) (q (q (q (w 0x8bc06080370c92 0xa601c8028806f 0x25bc48a82ff0ed5 0x354034809b0052) (w 0xdc32486990782 0x8bc032847f1062 0xe65c68234806f 0x7b41c54053806e)) (q (w 0x14c324869904ca 0x1a92029c037046a 0x1382032c25b03be 0xf042458915071a) (w 0x14c0328039005e 0x32c01b8141092a 0x14e11d80ee806f 0x1960908033059d))) (q (q (w 0x200c090803306a9 0x1960d0806481bf 0x48c0668033034d 0x17b413a4109823e) (w 0x11540fc411595f6 0x21fc3e385510a86 0x17942f382c9058e 0x1e5c29682750b02)) (q (w 0xddc0d3411f8e2e 0xf9c1c680cd07f6 0x42404683330852 0x19f438a88031092) (w 0x154420084090d0a 0x47c29684470bc2 0x125c27884f709f2 0x4944dd411f8182)))))) (q (q (q (q (q (w 0x1c542ca8109011a 0x1d0c13a82f30bc6 0x192097c0c10a02 0x3040ae80cd00da) (w 0x1ac406f863880cb 0x4bc22380650e2a 0xdc08f815d019a 0x17b41a840658182)) (q (w 0x14b427c85510d0a 0x37e060849709e2 0xe3420085df0e29 0x20f42158b3f0d62) (w 0xd442f185eb1092 0x28dc06f815d019a 0xdc06080650dfa 0x1134225866a80cb))) (q (q (w 0x21fc3e385510a86 0x17942f382c9058e 0x14b427c82750b02 0x1c643d0849709e2) (w 0x1b2206fc0c10f22 0x4240468091024a 0xbcc2f187150b2a 0x30428080df04ea)) (q (w 0xdc03286ff0e8a 0x194082869880cb 0x125c0d740658182 0x2bec2f6824a81bf) (w 0x19240738072820b 0xdc03280df022a 0x1a9c198888a80cb 0x1182039c7170f26)))) (q (q (q (w 0x39c0778077088e 0xad40e3865d0c5e 0x42657d85ed05b2 0x42408ac2cb002d) (w 0x42657d85ed05b2 0x194117802900e6 0x14c28d4073806e 0xb4407388b10a5a)) (q (w 0x19a444282b5057e 0x1a6403280730fa6 0xa6032822f0052 0x122c0ec88bb10ad) (w 0x1e4c3cb879905b2 0x17b43a187750e2e 0x1fac32e862f15f6 0xdc08480738d1e))) (q (q (w 0x9f2084c0650052 0x215c2e3818301ea 0x1e5c16c81d9133e 0x17b43ba87170f26) (w 0x19743178afb0ba6 0x10241558714823f 0x47e08f84950d12 0x1a244c384090d55)) (q (w 0x1cfc19c83810706 0x47c3a3874d0e86 0x19401480370212 0xb1c06d82968213) (w 0x57c0cd81430136 0x222c01383d303c6 0x1a3c40185d30cb2 0x1ddc3d1888515f6))))) (q (q (q (q (w 0x1e843ce87190f22 0xdc08487450dfe 0xd6a013c0650052 0x121408c86870f3a) (w 0x18b405b85930fd6 0xbfc19c87d50d1e 0x2e3c34c896f00d2 0x11fc418802f0782)) (q (w 0xdc0328029004e 0x121c1ca8784804f 0xe9c0fd88c113c2 0x43407380e9056a) (w 0x9a406080270486 0x27c01b8791092e 0x9dc04a4029804e 0xa1c0e9826f0c3a))) (q (q (w 0x72c1b6806d00ea 0xa4093825b04ae 0xa601380370182 0xbac22684fb11e5) (w 0x131c1c980f90b86 0x14b44cf884b0a36 0x19b457d85ed04f2 0x19a434787eb0cba)) (q (w 0x1e443ce87a10fa6 0x11fa032c8b10f46 0x1e44458806509c6 0x9c01b8029013e) (w 0x1962048362806f 0xa424a80370575 0x41c15c4027804e 0x1dc03788150262)))) (q (q (q (w 0x35c1af826304ba 0x1ac412c86328053 0x91c21d84410812 0x1c541b2808d00e2) (w 0xde013808b01ae 0x11ac2048b970515 0x19a4317843505f6 0x19741c6807110e2)) (q (w 0x1c5401b89150fa6 0x125c045802901ae 0x6f44514037804e 0xad40e881650666) (w 0xdc3d087a3110a 0xde01384970052 0xdc09c83ef1249 0x9c24b80d70052))) (q (q (w 0x37c02882ac8053 0x22c014836f006f 0xce44c34071804e 0x78403983950316) (w 0x146432e862f0e2a 0x22c01b87d30cd2 0x1e2c1ca827a80e7 0x1e8c04ac77705fe)) (q (w 0x1cc3a287a10f22 0x1c43e988710cd2 0x22c01480370e2a 0x22c1b74071804e) (w 0x102c0a980dc80e7 0x1c404581390e2a 0x2543c840db804e 0x21c433480db0f42))))))) (q (q (q (q (q (q (w 0xbc41880730fa6 0x1c54014803700e2 0xb62014c0270116 0x178c0148191056a) (w 0x12a401380e50cba 0x35c01c4029804e 0xf2a01bc029004e 0xd9404680a707aa)) (q (w 0x27c3c88785031a 0xe6045836d024e 0x1a44258853f1095 0xaec24587eb072a) (w 0x1e4424a87a30d1e 0x1c63c287a105fe 0x1ddc038818d0485 0x22c01b8039013e))) (q (q (w 0x21a01bc029004e 0x9c01480370272 0xa61d78914804f 0x178c16c82b501d5) (w 0x263436a40378cba 0x1c607386488073 0x21f41ca809b0ae1 0x275438a886b07a2)) (q (w 0x15a40ec40738faa 0x2563148744810f 0xcbc16682f70505 0x116431540a78b7e) (w 0x36e36c887d0e8a 0xc3c2e5821506fd 0x3a6460885481bf 0x5ea084c4030e7d)))) (q (q (q (w 0x9c24c83870176 0x2ee06082c301f6 0x5ea08cc5f103e9 0x2ec324838703fe) (w 0x9c06080fb0932 0x47e360890a8177 0x19243f680db0e2a 0x117c1af84bb07fe)) (q (w 0x1bc15a817b05aa 0x974160803300ee 0x9c1fe81a704c6 0x2ec078412f8176) (w 0x110408f80da8283 0x29c21d81350e2a 0xad403b817b0066 0x2cc07582c101ee))) (q (q (w 0x3a203bc49907fa 0xb0415a817b026a 0x1de03b83fd01d6 0x1c3438a80650e89) (w 0x1dc0a040658e8e 0x1de09780bb004e 0x6640dc80b30231 0xbc324869900d2)) (q (w 0x4bc03b813908fe 0x142428840778176 0x7d419c8b4c814f 0x1a940dc80290912) (w 0x1a6405e80690332 0xb0c09c8649005e 0x6f406080c301de 0xa603b815d00ee))))) (q (q (q (q (w 0x25fc1e8402f8196 0x165c2cc82591136 0x1d0a034c6270136 0x1c54460806900ca) (w 0x1942ed890a80cb 0x37c38a80e71182 0x126401480cd004e 0x2c2032c02f0182)) (q (w 0x1d446083f9018a 0xa4066806d01ce 0x1a6032802f0182 0x1bfa036cb370211) (w 0x14b40368b29119a 0xbc03280690e2a 0x1c40608029019a 0x4fc124402f8052))) (q (q (w 0x18e031802f0052 0xbc03182490c91 0x1c40828029027e 0xbbc0eb40298052) (w 0x6d40bd82a90622 0xdb40e6821d04d6 0x96c22b80fb024e 0xbe03d845b032e)) (q (w 0x5ec0db8b13038d 0x3ec24c89a5097e 0x9c01481970182 0x105c0f3850e80c7) (w 0x18c10b8293029e 0x18e0138029032e 0x96c4d9802f0385 0xa6013802900c6)))) (q (q (q (w 0x12c113402f81ca 0x4e41f1814a8097 0x86407d803680c7 0x4d43c140378116) (w 0xdc09c815301d6 0x86407d802f0096 0xbe014808b004e 0xc4417680a705c1)) (q (w 0x133c119834500a2 0x22c07d817b0326 0xa4013802f003e 0x7c072815c803f) (w 0x94200fc02f0052 0xbc00f8171171a 0xbc12880bd00c6 0x39400f81710052))) (q (q (w 0x16e42fc401f8052 0x9e3e9884104fa 0xa6217811b0241 0xa2017c23f04f9) (w 0x21643ea857302ce 0x5ac1a940298d1e 0xbe425a84b7093e 0x1a3c3f5808d0056)) (q (w 0xa41408033030e 0x1f4c420818709a6 0x1c0c140402b803e 0x1c4c017888b127e) (w 0x11c3e988410ef2 0x20a438a40378076 0x1f4c42080370056 0x7c2698029030e)))))) (q (q (q (q (q (w 0x12e19280ce8057 0xb640cf85b70a86 0x1c743d38ad30a5a 0x19742f1866d0056) (w 0x1512015c497054a 0x19b416c85430096 0x14c13e404b8bc6 0x22143e982b51082)) (q (w 0x7c0158705030e 0x83c01180f28057 0x170407c851b15c6 0x275c110893f0b66) (w 0x1d1c38684d30242 0x19b43ea857315f6 0x19a434788590cba 0x178c4cf83530fa6))) (q (q (w 0x1d2c379852d0cba 0xac028c70d0e8e 0x127c0b6402b803e 0x122c5bd85671176) (w 0xa404b81c90382 0x2164217816716a2 0x61c017868f0fd6 0x150a031c7d31082)) (q (w 0x19b41a98065893e 0x5a4031852d0cba 0x61c3e9884104fa 0x222c111804a80c7) (w 0x1c743d380698a5a 0x1b600f865d00c6 0x2c27e8021000d 0x1e5a8832d169a)))) (q (q (q (w 0x1a0c005c0110501 0x22ec486802f000e 0x1c1438388ad030e 0x1fac03686ef0e02) (w 0x7c3e988410d1e 0x154c1b08862800f 0x86159826110aa 0x840c4801103e5)) (q (w 0x15cc21781210216 0x19a428d867d0faa 0x1a3c3f584c70fa6 0x2152010c65d0cda) (w 0x15a43a282610dce 0x84020803b0566 0x14b43a6851b098e 0x1d2c37982fb1256))) (q (q (w 0x19a4003870d0e8e 0x1a3c3e9866d0fd6 0xae00f802b0cba 0x11fc418809b022d) (w 0xf0400f87d31082 0xac03c802b00db 0x1a3c42c820a8057 0x88c32e804a80e3)) (q (w 0x1c7400f852d1116 0x28e401b40758f4e 0x88433284b705f2 0x10401d888b0446) (w 0x134c015825f0052 0x1d434787eb030e 0x2f40294077803e 0xac03b803904fa))))) (q (q (q (q (w 0x210432e85e3030e 0x14400f80750fa6 0x1e0038051803e 0xdf419987fb0581) (w 0x1a3c32c80331046 0x14b401040538e9a 0x1f4c334805305f6 0x1bcc3a587470e1a)) (q (w 0x144003874d1256 0x1b4003c02b003e 0x1e003847f0546 0x150c02581a505b9) (w 0x16543e385e30a5a 0x1e9c38e81210b32 0xb6a015c007019a 0x1ba459986f701fa))) (q (q (w 0xcc488879701ce 0x1c74269825f0056 0x7c23b877d0f4e 0x12a015c007019a) (w 0x4842ca80518a5a 0x67c06687a70e3a 0xccc33787a080a7 0x24441be88490f2e)) (q (w 0x67c029803300a2 0x1e9c3be802b15a6 0x11dc24b82a50e3a 0xae00380cd003e) (w 0x14e3bc871306a5 0x24340b5849d06a5 0xa4019837f05f2 0x7c34787eb09a6)))) (q (q (q (w 0x11dc015802900a6 0x134c00380cd003e 0x1bf459483e68053 0x13dc2d8802b8666) (w 0x14e24b8007019a 0xcc488802b06f9 0x7c02981bd16a2 0xae3828007019a)) (q (w 0x13dc1a580d50071 0x1c5a881bd0256 0xac32e85e3092e 0x7c38287d50b26) (w 0x159c4d340398052 0xe401f80451116 0x2104017802b0df2 0x61c3ea87d30b26))) (q (q (w 0xa437787010e0a 0x19bc3a24029803e 0x24441be87430666 0x15cc2c981210066) (w 0x1bcc23b87d50e7e 0x1c066801f0052 0x32c05087a08053 0x189c38a8063019a)) (q (w 0x7c06687d50ae6 0x22ec341402b800e 0x1f4c3348a6916a2 0x2104005868f0fd6) (w 0x61c0f987d30e02 0x1394101888a8017 0xcc1bf86f906e6 0x1a3c45686590016)))))))) (q (q (q (q (q (q (w 0x61c38381f305f2 0x7c014802b0e0a 0x1d1c38683528017 0x200c00586f30242) (w 0x7c00380cd15f6 0x200c31380668017 0x814445402995f6 0x814140402b806e)) (q (w 0x14201bc5d3005f 0x88c336852d00ca 0x19742de888b02ce 0xe6256801f15f6) (w 0x129421e8b2b046d 0xfe02182ed068e 0x1a2021c0390015 0x11632e87010dde))) (q (q (w 0xe2028c683041d 0xae00f800b0056 0x7c00584ad0089 0x2c44f802b8056) (w 0x147c0e240398066 0x1cc18d83dd060e 0x1c543e98669001a 0xe544c6820c801b)) (q (w 0xe417c871507da 0x17b408e8a391222 0x1f5457d802913aa 0xec019800b0056) (w 0xe600f80430082 0x118a021c07d0f45 0x10941098281040a 0xdf41998043167a)))) (q (q (q (w 0x1f6401485d30caa 0x10401d803315f6 0x84438a809b085e 0x32014c01f0932) (w 0xec38a809b06da 0x12b421780290082 0x126410887150136 0x7c005802b0072)) (q (w 0x2c256801f008a 0xa64cf8420801b 0x76457d85ed1116 0x1f5441e87470e1a) (w 0x3400f87450e7e 0x19b443e8a0e8057 0x203401585bf0cba 0x8d2005c00b001a))) (q (q (w 0xad436f800d81ce 0x65405f817a8057 0xa1c14680f1036a 0x1064cf81128073) (w 0x212010c0211095 0x178c31780298052 0x16bc0c780508087 0xbd2022c223127e)) (q (w 0xe411d855d071a 0x24fc2ea851a80a3 0x8ec259899f0a5a 0x23406681670072) (w 0x222c2f685bd0cd2 0x2bec3e9812d08ee 0x14e2698047095a 0x24fc2b385af056d))))) (q (q (q (q (w 0x18e0b38223134e 0x150a029c053003d 0x1974336838311aa 0x14b457d85ed133e) (w 0x83c26d851a80cf 0x4400780f91792 0x4649f80450b82 0x14b4033879d0f46)) (q (w 0x18342568279133e 0x1f4c33485ed0faa 0x2bec2de8167025a 0x7c029888b008e) (w 0x3cc10740538016 0x16cc000800f00cf 0x1a6110893f00c6 0x1b629a82c711a5))) (q (q (w 0x1d6223845901c1 0x19a43ea860d0021 0x2bec2de81670fa6 0x104401e4011808e) (w 0x21fc3e38545082a 0x48a01ec5970b32 0x2e0a03bc03d06a6 0x1f1c02885450156)) (q (w 0xb742f185e71196 0x134c03b407b8a5a 0x7c3bc87130a5a 0xfc5c1407780a6) (w 0x144465866d0a8a 0x2e24315403f8a5a 0x2b1c05f81fd17da 0x102436181bb054e)))) (q (q (q (w 0x1b0a028c08d0126 0x23c0ea817b0522 0x269c00b86cd03fa 0x2e2c3ba806d01a6) (w 0x1c5401c803f016a 0x1c4c3bc80cd00a2 0x7c11286a3011a 0x5c1a98120802f)) (q (w 0x1c4c3bc801f007a 0x1ea00bc4d30a5a 0x10243f4403d8196 0xf6296803d0ee6) (w 0x1dd4422802b1085 0x14b403b8017007a 0x10ba00bc00b00a6 0x135c479402b86a6))) (q (q (w 0x3c28d8075041e 0x47402280f90002 0x269c2c687d30cd2 0x482000c93f0b82) (w 0xac4d380010dee 0x200c4cf80019116 0x1dfc57d85ed0b7a 0x12b413c801f002e)) (q (w 0x14c29687130ef2 0x3e02987770016 0x1e9c4eb899f00d1 0x5e2de81670bda) (w 0x9201ec22d003d 0x2824479402585fe 0x15741cb82e9076e 0x24fc30385c101f2)))))) (q (q (q (q (w 0x275c1108223134e 0x17b44cf85bd02ce 0x9e40128065007f 0x197433687d50c1a) (w 0x11c0b387d30cd2 0x4b423b8afb0b7a 0x16cc03340258a5a 0x275c110893f0302)) (q (w 0xaca028c5bd02ce 0x127425984b10606 0x941e98051093e 0x11dc0b38017133e) (w 0x15cc13c8047025a 0x2bec2de85ed0faa 0x7c3e98669128e 0x12bc2a0401789a6))) (q (q (w 0x3e42ae851b07be 0x8c2e0803f041e 0x275c028893f01b2 0x16f43ea85730242) (w 0x1f4c334865d0cda 0xac57d85ed133e 0x1c4c3a783530047 0x134c00b877d0ef2)) (q (w 0x275a00bc01f04f2 0x2bec3d387b30022 0x122c0104011825a 0x2bec2de81670046) (w 0x62415940218a5a 0x1eac25989970216 0x44010849f093a 0x11dc0b3852d133e)))) (q (q (q (w 0x2bec2de85ed008e 0x463e98669128e 0x1c4c010c3530041 0x5c008877d0ef2) (w 0x2c13c801f001e 0x15ac0ec86fe801f 0x1c0437782210446 0x17b44cf888b0023)) (q (w 0x1be43ea8afb107a 0x94a007c00f003e 0xe200bc01f021a 0x5dc046810d0de2) (w 0x32c14a4023861e 0x43405f8287051a 0x222a012c32b0562 0x2641a9812100c6))) (q (w 0x16f43ea85730056 0xe657d85ed133e 0xfe0b4816b1779 0x1c5401285190072) (w 0x1f4c2b986690046 0x12b413c801f0faa 0x47 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,226009354806020591898042725362720732479223614295769119),(1,97859152379935),(2,282280554131910609888711295008),(3,1035927980457803891),(4,126456119410718),(5,100066162270240),(6,12617965725),(7,113260301803552),(8,871557543141602269149306028062),(9,1761313),(10,118208171581585),(11,15704973466),(12,1040453024588947570),(13,986406528108871734),(14,396347006932828201),(15,46),(16,284757342565084574890640801823),(17,71032915230467253724250143),(19,8486213926214093389871),(20,58492522433226794165311149378713681945),(21,3689560502618242146326),(23,11437229050620616556559),(24,129207314800754),(26,10551893420373096783894),(27,15975128092753166254095),(28,252569994369684630854934200351),(30,15436800183),(31,24831221795),(32,53171148297676898308571249285668233222),(33,8356600374031711222641873496834073),(34,411078879733990671016301320377988903190534),(36,8486488673287744471087),(37,124523639524354045868523552),(39,1040379898273128473),(40,8782545832803031232291902874304522),(42,113259362508847),(43,927827291051507744),(44,539807449250148082442568892531),(45,117651435421727),(46,1053962723757842546),(47,7896026172012290818080),(48,87421577527329),(56,26391433527310),(57,65894353195202839027695647),(60,86869136384030),(62,8080110801279542091798),(63,196819494412326),(65,7932536850888888934426),(67,871540014381422232622411628550),(68,8080110801281085603871),(74,11437801033614500446239),(79,15436537953),(80,569518312461003295929179299866),(91,463918595677175822),(92,127008291610783),(94,12685058205),(95,15772000427),(97,1466482),(99,8523382169683648700569),(100,65288746528713412862705809),(101,1794203),(103,31738066351074601834184738),(104,1058464124160827534),(106,14698127515),(107,14698143899),(110,10200817688),(114,1302683),(115,1286299),(117,12617859226),(118,103366039781530),(119,12617924762),(120,11946770586),(122,168232929886259),(127,896303953507817708089764036648),(128,264946977058585738679398121486),(129,118761685950623),(134,1499315),(135,8523382168583599997042),(136,1040418382992457758),(138,1278013),(141,262474420197709230964178378775),(144,1288047087694594062),(146,7933032308978427805810),(147,12281856078),(148,10671562894),(150,355810211233259542),(154,12684992669),(157,1035927976296177703),(162,1950115267191627798),(164,10470228001),(166,109411771653782901061181479),(168,3154321425),(169,10738720921),(171,15705202735),(172,8486331036854419079215),(176,8117414155484147163281),(179,166029410197518),(185,124259512541298),(186,12282282134),(188,14228750536),(189,12081004712),(197,4243228573495789838368),(206,19109721492803252088469610600157429766),(209,435608955238972847603523157626364794945546),(212,101716906573991),(214,6509953049),(216,47832447057951),(218,12416622746),(220,113254932422687),(221,1040432130579177617),(223,93700237342115579864408086),(225,124257230577778),(227,1540247),(230,101167352037490),(231,1053943480156758130),(232,14698496188),(237,4280122061643208941600),(238,963870381989871648),(242,7707600405823358069161214672863260),(244,168777316646918),(245,1035928531555762223),(247,100615649935474),(248,100616924930162),(250,119852807495711),(251,103366442541170),(254,129204227383441),(259,129207314604146),(260,1585320400987095069),(264,8523413693780991590447),(269,10671489057),(270,100616455241842),(276,8486470635247989735440),(277,851272699154243614),(280,2312459644211422063796644600954912),(282,12617965722),(284,127008023109747),(286,8080367521303252688919),(288,1058472920723611805),(290,10671562897),(291,12215115830),(294,12282405017),(295,824258247879999602),(297,128654807089199),(298,128653196148783),(301,12282388594),(306,12684951709),(307,1237088),(310,71032915266509249379713071),(312,3154378769),(313,282280555681621783307287576608),(319,34458075482579291158675490),(321,14765744343),(322,47833453633558),(324,522470889263661088),(330,101716369662106),(331,2312459641490933091725371234312218),(332,103364764582030),(333,385069),(334,284757040333823350210137014304),(335,34458075442046894512341026),(336,3154452512),(339,100617461899414),(343,1022417732069671027),(344,14698340522),(350,1851506),(351,10469769277),(354,100616723734642),(367,6567734470424289083406),(368,12617769074),(369,8523382164185217736858),(370,846764701413220492),(371,284757342565251230070105980959),(376,121510733349021),(389,1040448076048335047),(396,11142315362309238022189),(399,257521754895860113720438177824),(401,15532676472404940611615),(403,136129065503719168921065051837188958052375),(404,134154848264306),(405,86446867058562757462065183),(410,129208120205426),(413,12765556771658379026443),(414,12765628834200420605963),(425,3689560502618242146319),(427,8634112117638727163991),(435,1540279456911474758),(436,963870386016690230),(445,113812741644303),(463,118211795902578),(464,53332488224793),(465,1040455772025569327),(468,120410953375858),(470,14430134386),(472,986406529988247702),(480,126454441230369),(481,1035946125620879474),(485,517963990832963606),(487,8633846428353745231919),(490,14362542169),(507,1630433364417462314),(525,30830486416546750760304646),(527,14564376781),(532,1558296054712647754),(534,1558295504352788506),(535,17594266599438),(537,83572548173871),(571,355810211233259546),(575,704545),(576,684594975807381527),(582,247614909666674293456846798854),(585,129208120270962),(586,15705358563),(587,15436898419),(588,15705333875),(589,986406526230118514),(608,247723820377620494),(616,170436315242534),(618,126034796857422979273547858),(625,63228496011351),(634,53332488683552),(640,129206509478058),(652,1666451723256750181),(655,203417369329699),(669,995413729242972310),(696,47834259308566),(697,3514655),(713,3514715),(714,3383583),(719,127008761307337),(725,124259109585010),(731,942168),(734,3547439),(735,127008090284239),(745,3547447),(758,3547457),(760,4243233072146943696927),(761,47832447107103),(778,1058466323519627468),(782,16443408569),(784,129208120172658),(794,963870386419859479),(804,10604478497),(810,3416427),(814,413),(820,3449203),(836,53332421574688),(839,424),(844,10604380193),(848,391843407305375775),(850,124256894992498),(856,1585320401323089952),(857,247614305093061503704348508170),(875,986407080079573106),(880,1824012831176761416),(906,1753174),(917,15532671977602480005158),(936,1040449725315334258),(960,1058472920119394418),(963,111833681743350910123655184),(990,4026925088),(993,950360),(996,968391028141899890),(1001,420),(1002,428),(1004,416),(1006,852056),(1008,1058472916629209118),(1016,1058466873409683663),(1018,8634062633025789968498),(1025,3547423),(1036,1035948325181448397),(1039,206715904393304),(1041,7600878300365559554063),(1044,1396163716931960863),(1047,1053962173465329862),(1048,12214255649),(1054,3514721),(1056,3449143),(1068,3481903),(1078,1035946125889749142),(1086,117659958714422),(1090,491552),(1093,393248),(1112,1053968764360220768),(1120,14631010397),(1121,129206173802669),(1124,1558295504352813130),(1130,31738066224962816346284066),(1141,526977238139502632),(1160,129207314800782),(1167,106393515834328600525152288),(1168,120410617757855),(1181,1058466323049865370),(1187,3449191),(1195,79171280052271),(1207,113260301500449),(1209,53332219789341),(1221,491568),(1222,21475098653),(1223,128649974259743),(1226,1040449725517127830),(1229,2028466291749552967052931537059846),(1231,21475270688),(1232,118208171557006),(1233,65289410557456870878118033),(1234,127008761110697),(1235,14905419600110645796898),(1245,8043600154838469697559),(1247,534850550051423518200377278608),(1258,3514711),(1259,29058531360),(1266,14161477815),(1279,118761685926041),(1288,103916131229846),(1295,287),(1297,17044175241230),(1300,129207784661197),(1301,120960977617053),(1302,129207382008015),(1308,13893156879),(1316,129207784562893),(1327,1044962122311327951),(1335,1058472920723677391),(1336,25233875048),(1342,1053962174002225353),(1356,128653464518689),(1360,968375087236792473),(1362,8486322008206566809616),(1364,124806650757288),(1365,11806979151805337927712),(1375,85772108242972),(1380,8486430115490425069607),(1384,98967590600800),(1396,1396146124410445865),(1405,432),(1408,6510051359),(1428,119857371389982),(1433,126454307012669),(1445,981863890114289680),(1450,25233760344),(1465,539769061058762446553242501160),(1478,1548320),(1479,119857371365409),(1485,53332421566496),(1512,10604445729),(1523,129207314800791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564808 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x100432e866d103d 0x9652f84c50b7e 0x5a029c0230932 0x43c240638196) (w 0x1f542b980390f1a 0x2bec2f6899f0b7a 0x19a401f85190a5a 0x7c02980630fa6)) (q (w 0x2c01184ad04f2 0xcac0f54001801e 0x1e82011c10d003e 0x9e404f803f0042) (w 0x8c3e986690a32 0x401e87d50ae6 0x8600f800b001e 0x8e00580010079))) (q (q (w 0x22c43c884e30f09 0x840118063013e 0xa1a000c00b0002 0x32c5f38175052a) (w 0x8608682b1017e 0x29bc2008b290511 0x1bf2011c6ff0b7e 0x8c37d8b9b0042)) (q (w 0x2c000852d0dfe 0x2c0008009001e 0x1264012800e8043 0xa7437f40238042) (w 0x8c37d80630dfa 0x1c04007836d095a 0x2400080210016 0x792000c00b0002)))) (q (q (q (w 0x1014206817f019e 0x1e741918a711052 0x130409e8147095a 0x11c23f88310136) (w 0x174c336867d0372 0x109457d865d0fa6 0x2322004c01f0002 0x2e18086b31336)) (q (w 0x3642b88519080a 0xe541e585930cd2 0x7d43ea87d31446 0x6e402384c10012) (w 0x20c404d8013003e 0x20a2004c00108fe 0x288c2e980471592 0x11fc418809b15f6))) (q (q (w 0x1c066801f0002 0xeec21440098012 0xc6c180800b033a 0x1f542c983cb0ae2) (w 0x99411a400b872a 0x19245e880d50376 0x7f4153817a801f 0x17c4005898f011a)) (q (w 0x12b43248bd10376 0x7d40dc83950676 0x19a428c87d50b26 0x1a64007847f0fa6) (w 0x2bec2de81670026 0x400f81b9008e 0xccc024400b8012 0x25bc06a8047016e))))) (q (q (q (q (w 0x423f83c10c92 0x2600f800b0012 0xf044b782e7171d 0x11fc3e986690a32) (w 0x2bec2de81670026 0x2c0dc80470012 0xb8a004c001003e 0xe94515400b81aa)) (q (w 0x3e32482f102f2 0x164c511837b0859 0x15c417c80218faa 0x12642cf800e8047) (w 0x2400582410686 0x106a005c0010c92 0x8441480d9030a 0x19a417c831b0a3e))) (q (q (w 0x1f4c03983cb0ba6 0xe541b6801315f6 0x7c23f88310136 0x2c0fa8009095a) (w 0x9340bd40218002 0x965e8864903fa 0x15c41b380990919 0xb9201cc7d513aa)) (q (w 0xbe44178265005a 0x1354225844d0072 0x164c0b5849d067a 0x4e43ea87d909c6) (w 0x11fc1ca8bd10c92 0x6ec012898f0a5a 0x1a6400581f50042 0x2e0008bd10012)))) (q (q (q (w 0x3540fa83950045 0x20c4003809b019a 0x2c324800908fe 0x2044d140078002) (w 0x5c00786150146 0x2f4407380131032 0x1c324800b0d32 0x322004c0010012)) (q (w 0x28c0408ad100b2 0x7f411a810d017a 0x7d41ab809f01ce 0x2c003809f0012) (w 0x11fc009864917a2 0x403c80010d32 0x6f401980708003 0xad4003c0eb0532))) (q (q (w 0x55413340098f7a 0x4e4098815301ba 0x154094400b8002 0x394005400f848a) (w 0x13d44c68abe8017 0x20f448f80151182 0x8657d85ed0faa 0x82011c015057d)) (q (w 0x263437240258172 0x9657d85ed004a 0x28a423383cd0205 0x21b2010c0210506) (w 0x125c057802102ae 0x3c02a8015004a 0x8415f88848043 0x2bc09b8055002a)))))) (q (q (q (q (q (w 0x841ea85b68043 0x3e000801f001e 0x107c0b881b5137d 0x58c23382d305da) (w 0x1ac09888c3020e 0x74402683ab074a 0x24ec5f38349145a 0x2e340e340219222)) (q (w 0x8ec552827c804b 0xad400380ef044a 0x2bec2e985ed05b2 0x1d140c58742805b) (w 0x13411c802d0e8e 0x134c00f80af026e 0xe6000800f0042 0x134354818b0d4d))) (q (q (w 0x940048137044a 0xe43e986690a32 0x3c000801f0042 0x1344d0402189a6) (w 0x2bc1d840258002 0xe600f800102ae 0x1aa434a8b4b0741 0x9401c80a904e2)) (q (w 0x3c010801f0002 0x2a9426882de8073 0x2bec2e982250d3a 0xcc16c82b5000e) (w 0x17b40128039026e 0x400f821115f6 0x1e0108499001e 0x8400f806f04a5)))) (q (q (q (w 0xe61d1801e804b 0xddc01c802d048d 0x126400f81571242 0x9409b804d0042) (w 0x1e1a016c001001e 0x94c004823b044a 0x4dc02687d30cd2 0x1c38a8025005a)) (q (w 0x840078001003e 0x260568000800f 0x2694038809f12ad 0x6f405f817b055e) (w 0xcc0268a1101e2 0x2409b8235021a 0x3c00b8001003e 0x1e00080e5000e))) (q (q (w 0x4e4099804d0435 0x400580068013 0x1e24982bc8003 0x48404680cd03dd) (w 0x4093801f006a 0x4093801f008e 0x1af2007ca1f0017 0x5e3a387450052)) (q (w 0x1cfa010c14515f5 0x88400240258d42 0x70c4f240299116 0x412d84930f02) (w 0xd60de82c4805b 0x5bc0be82d3041e 0x5640e681f702e2 0x21a01cc01f0002))))) (q (q (q (q (w 0x25c06c86c90d96 0x126c00b89bb0122 0x16f4066808d02ce 0x11dc096883d0bda) (w 0x7c02387d515f6 0x81421740178002 0x1b0c39f8091000a 0x88400b87790e26)) (q (w 0x2f4400f80011116 0x7c0968024802f 0x2f4400b87150c6a 0x197402181ac802f) (w 0x1bfc38086ef004b 0x2f4400b86b70df2 0x9437f4017803e 0x2c37787010d6e))) (q (q (w 0x49c00f87d50ae6 0x5e5e880170002 0x952012c0010c41 0x400f814901c6) (w 0xfe0008334807b 0x2cca003c001000d 0x1fc13f40438452 0x10c0c3827d02d2)) (q (w 0x54415088850442 0x4c000801f035a 0x1f4c4a38afb0ba6 0x1d1409d80288087) (w 0x400f87190f3a 0xb240c380048093 0x221436586b90d9e 0x4c00f80250086)))) (q (q (q (w 0x122021c001048e 0x10e0098043004a 0x452026c0d70fe9 0x18bc009891f002a) (w 0x8c21940158cba 0x4442804d002a 0x7c00b80430026 0x1f0c2a686b08027)) (q (w 0x197431788850092 0x12040aa81be802b 0xf5438a801501ba 0x4c0038afb0ba6) (w 0x8e00b8247003e 0x1ae43618383019d 0x2d5402787dd0d92 0x543368223095a))) (q (q (w 0x7c32e88851116 0xf54011803d048e 0x4e00b80130e2a 0x94a00ac0cf1315) (w 0x412d801f01ca 0xb405681ea8047 0x8c000801f04b6 0x43a009c013002e)) (q (w 0x5e000836d024e 0x1ae4367811b0105 0x4a011c0910d92 0xc740674017802e) (w 0x1f741508285110a 0x1c343a386bd06d2 0x5c38a86350362 0x4c1b68127003e))))))) (q (q (q (q (q (q (w 0x108a00bc4ad0002 0x2344ca8a7d073e 0x16fc1878a39085e 0xdb4093801f04da) (w 0x16ac185403d8002 0x49c00f80c30746 0x68a021c00106da 0x178c2c188030076)) (q (w 0x1c343a386bd06d2 0x1a8432e8afb085e 0xf401dc7150c6a 0xdb4093801f002e) (w 0x53200bc0010026 0x1954002854b11d6 0x19743ec82210096 0x44444588850542))) (q (q (w 0x5c37787010de6 0xdb4093801f095a 0x10ba002c0010026 0x5e57d888b006e) (w 0x1d1c0154037803e 0x49c00f80370e1a 0xae000801306da 0x2341d4853b0fe1)) (q (w 0x48406c8050807b 0x2bec4428803058e 0x1c343a3874b06a6 0xac01e89bb0046) (w 0x49c002801f09a6 0x8e000801306da 0x1d0c015c4190d11 0x81414080490d7a)))) (q (q (q (w 0x174c00f888b085e 0x41b6812715f6 0x1b2c35c827e807b 0x400f8091004e) (w 0x1af40158048804f 0x88c01e89bb004e 0x5cc44588850442 0x1400f8023092a)) (q (w 0x4009836d024e 0xdb4093801f0076 0xa2011c0010026 0x400f87010dde) (w 0x1c140c380278de6 0x8c015c6f30053 0xdb4093801f000a 0x165e880010026))) (q (q (w 0x444282b505c1 0x2201dc0050047 0x4c002803b00c2 0x4b40a2877c800b) (w 0x7a004c01f15f6 0x26c00440138042 0x41e140098e2a 0xbfc1394021800a)) (q (w 0x1d1439f874b10fa 0x8438a80090e8e 0xac01f80098002 0x4018801f007e) (w 0x1d0a010c001040e 0x1dd2015c74500be 0x26c09687771736 0x8400f80250e2a))))) (q (q (q (q (w 0x14fc111831e804b 0x76c344888b0702 0x1d1c3a287430e7e 0x134c00f80250e1a) (w 0x292402140258042 0x960008493004a 0x9f424f816904fd 0x22018c1870e56)) (q (w 0xc1074009804a 0x3440de80330186 0x23409287c90a02 0x7c3478859006e) (w 0x142001c001000a 0x2bec29c80d906a6 0x1d0c3a581db0106 0xc38687470e8a))) (q (q (w 0x9401084d3003e 0x2e6c3cb40038012 0x2604d80130f42 0x9400187150056) (w 0x1f8401440038042 0x400f80030de6 0x2fc2818aaa8007 0xa3c0e18aa903e2)) (q (w 0x21642f180390522 0x2c023859b0b2a 0xb40938005003e 0xb72005c0030002) (w 0x178c31785390022 0x1bfc37e865d03b6 0xc093800b0e02 0x134c000801f0042)))) (q (q (q (w 0x141d689fe8007 0x4ec2f9400b8002 0x20c400f8147000e 0xa7a003c00308fe) (w 0x132429c827d0536 0x1f4c3ee87c31082 0x1bfc38281870812 0x1c37787010fc2)) (q (w 0x11fc000801f1062 0x28c00240078006 0xa1c12781a88023 0xb1405f8011043a) (w 0x1c002800104b6 0x1d42001c0030c92 0x140008007814a 0x100423b80568043))) (q (q (w 0x8f436b80cd01aa 0x7c0008017011a 0x9406385be804b 0x275a012c05b000a) (w 0x2644cf8353008a 0x2bec03e85e310b2 0x6c38a865d0d1e 0x1c343a387450e9a)) (q (w 0xc000801f004a 0xc9c5b9401b895a 0x1f742a184110946 0xe041c1899f11aa) (w 0x88432e866d0bc6 0x21640b3888b0446 0x1de402040258d1e 0x59c09080250eea)))))) (q (q (q (q (q (w 0x1a3c42c865d0bc6 0x1dd2012c88b012e 0x94023811d0106 0x1ddc0208296804b) (w 0x1e7438c87a30f22 0x5c04b888b004a 0x19743ea85e30ae6 0x6c00084ad003e)) (q (w 0x1400383d90006 0x582003c05b0002 0xe14080869d019a 0x1400f88230e7e) (w 0x400c8021088e 0xb2c36c81dd0e86 0x1d0c2238b01056a 0x6c00387450e9a))) (q (q (w 0x4c3d040078006 0x1b82009c09b0112 0xe344d3836705fa 0x1b644cf8a2b13ae) (w 0x25cc4ea85e30882 0x1f5432e8afb09ea 0x1d1c3a2874b10fa 0x5cc38a80130e1a)) (q (w 0xc00f84950002 0xbc2174013800e 0x1e5c02080a0802f 0x19742f187a70e3a) (w 0x4018801e8033 0x643d0401b9082 0x88c00b80970036 0x1c5444582d90442)))) (q (q (q (w 0x210432e85e30012 0x1c00f80130fa6 0x1004005887c800f 0x1c3a287430d12) (w 0x152c07f40078026 0x80411086550096 0x1f6432e817f030e 0x1bbc013888b110a)) (q (w 0x1c1c379801f0e02 0x172003c0070006 0x187419440098002 0x2ac55081ef0f92) (w 0x2e000825b000a 0x1b52007c00f000d 0x18bc1048231006a 0x109400486fb0cba))) (q (q (w 0x1c1c3808001024e 0x102400586fa8013 0x1bfc00486fd0d12 0x1e0018007001e) (w 0x7c07683cf05c9 0xfdc2884009800a 0x87c1008489099e 0x2f416b86a502f6)) (q (w 0x39c00482b5026a 0x254414823b0276 0x19542f18841028e 0x4e43ec865d0fa6) (w 0x1a6454c80010c92 0x11fc4188003003e 0x2740f44009800e 0x7414080f50392))))) (q (q (q (w 0x400f817f15d2 0x52005c7d31082 0x1f74380832111aa 0x10243e185390016) (w 0x20c400486ef0dfe 0x11fc0018a99003e 0xa7c13e400f800e 0x2c00781870632)) (q (w 0x1f0c42088590a72 0x1bfc20487d30d1e 0x20c400486ef0e02 0x1c54c847f0002) (w 0x872004c003003e 0x7c107817d0022 0x1a3c42c81bd0002 0x414881ce8017))) (q (q (w 0xe0018009000a 0x2c023822b0019 0x2409382c50006 0x400f80070c92) (w 0xe0a980048003 0xa002c0230001 0x80050272 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  intro h28 h31 h32 h40 h55 h59 h60 h61 h62 h67 h69 h73 h95 h96 h112 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u56 := (R u120 Z2859 120)
  have good : Claims4 f s2564808 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1130,Z2223,Z3651⟩,⟨(R u73 Z486 73),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2448,Z3875⟩,⟨Z701,Z1764,(R u120 Z2782 120),Z3973⟩,⟨Z924,(R u40 Z2013 40),Z3427,Z4111⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1184 32),(R (R Z2274 u112 112) u124 124),Z3724⟩,⟨(R u73 Z539 73),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3904⟩,⟨(R Z748 u31 31),(R u40 (R u34 Z1811 34) 40),Z2958,Z4011⟩,⟨(R u18 Z971 18),(R u73 Z2094 73),Z3471,(R Z4135 u112 112)⟩⟩,⟨⟨Z317,Z1242,Z2329,Z3774⟩,⟨Z611,(R u62 Z1509 62),(R (R Z2645 u119 119) u123 123),Z3926⟩,⟨(R u32 Z783 32),Z1877,(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4039⟩,⟨Z1027,(R u34 Z2135 34),Z3553,Z1027⟩⟩,⟨⟨(R Z403 u104 104),(R u18 Z1293 18),(R (R Z2376 u112 112) u126 126),Z3823⟩,⟨(R Z643 u9 9),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3950⟩,⟨Z814,(R u34 Z1922 34),Z3321,Z4060⟩,⟨(R u18 Z1083 18),Z2177,Z3613,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1151 u31 31) u55 55),(R u60 Z2229 60),Z3670⟩,⟨Z498,(R Z1391 u123 123),Z2488,Z3881⟩,⟨Z717,Z1777,(R Z2804 u126 126),Z3978⟩,⟨Z936,(R u40 Z2029 40),Z3445,Z4117⟩⟩,⟨⟨(R Z270 u2 2),(R u32 Z1199 32),(R Z2297 u61 61),Z3739⟩,⟨Z545,Z1490,(R u98 (R u82 Z2586 82) 98),(R Z3909 u112 112)⟩,⟨Z752,(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),Z4022⟩,⟨(R u82 Z998 82),Z2102,Z3493,Z4142⟩⟩,⟨⟨Z322,(R Z1260 u9 9),Z2333,Z3789⟩,⟨Z615,(R u62 (R u32 Z1515 32) 62),(R u60 Z2656 60),(R Z3931 u112 112)⟩,⟨(R u32 Z789 32),Z1892,(R u62 Z3194 62),Z4043⟩,⟨Z1039,(R u98 Z2151 98),Z3572,Z1039⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R u82 Z1316 82),(R u63 Z2385 63),Z3837⟩,⟨(R u73 Z650 73),(R u34 Z1723 34),Z2733,Z3955⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1950 98),Z3327,Z4083⟩,⟨(R u18 Z1094 18),(R Z2193 u59 59),Z3617,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1156,(R u60 Z2235 60),Z3696⟩,⟨Z518,Z1428,Z2513,Z3885⟩,⟨Z722,(R (R Z1794 u67 67) u97 97),(R u120 (R (R Z2908 u104 104) u119 119) 120),Z3989⟩,⟨Z948,Z2067,Z3456,(R Z4124 u112 112)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1214,Z2307,Z3759⟩,⟨(R u73 Z554 73),(R Z1498 u125 125),(R (R Z2615 u55 55) u59 59),Z3913⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1841 98),(R u60 Z2969 60),Z4026⟩,⟨(R u82 Z1008 82),(R Z2111 u97 97),Z3500,Z4148⟩⟩,⟨⟨Z346,(R u73 Z1267 73),(R u62 Z2341 62),Z3800⟩,⟨Z621,(R (R Z1548 u96 96) u126 126),(R Z2697 u124 124),Z3935⟩,⟨(R u32 Z794 32),(R (R Z1904 u69 69) u97 97),(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4051⟩,⟨Z1053,(R u98 Z2158 98),Z3578,Z1053⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u82 Z1328 82),(R u63 Z2394 63),Z3860⟩,⟨(R u73 Z657 73),(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3963⟩,⟨(R u82 Z907 82),(R u40 Z1962 40),Z3335,Z4097⟩,⟨(R u82 Z1108 82),Z2205,Z3632,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1179 u95 95) u119 119),(R u60 Z2242 60),Z3706⟩,⟨Z530,Z1455,(R (R Z2539 u81 81) u97 97),Z3897⟩,⟨Z726,(R u40 (R u34 Z1800 34) 40),(R (R Z2933 u59 59) u61 61),(R Z3999 u112 112)⟩,⟨(R (R Z964 u67 67) u81 81),(R Z2088 u9 9),Z3463,Z4128⟩⟩,⟨⟨Z309,(R u120 Z1227 120),(R Z2324 u111 111),Z3764⟩,⟨(R Z590 u28 28),(R u32 Z1502 32),Z2630,Z3920⟩,⟨Z777,Z1866,(R u62 (R u60 Z2978 60) 62),Z4031⟩,⟨(R u82 Z1012 82),(R u34 Z2126 34),Z3539,(R u82 Z1012 82)⟩⟩,⟨⟨(R u40 Z362 40),Z1274,(R u62 Z2345 62),Z3806⟩,⟨Z633,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2710,Z3944⟩,⟨Z799,(R u34 Z1911 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R Z4056 u112 112)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2170,Z3593,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨(R u73 Z455 73),Z1341,(R u63 Z2401 63),Z3866⟩,⟨Z674,Z1746,Z2753,Z3969⟩,⟨(R u82 Z914 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3372,Z4106⟩,⟨(R u82 Z1119 82),(R (R Z2219 u111 111) u123 123),Z3639,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1132,Z2224,Z3661⟩,⟨(R u73 Z489 73),(R (R Z1367 u31 31) u59 59),(R u40 Z2450 40),Z3876⟩,⟨Z707,Z1765,(R u120 Z2783 120),Z3974⟩,⟨Z926,(R u40 Z2016 40),Z3432,Z4114⟩⟩,⟨⟨(R u1 Z211 1),(R u32 Z1187 32),(R (R Z2275 u112 112) u124 124),Z3733⟩,⟨(R u73 Z541 73),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3906⟩,⟨(R Z749 u31 31),(R u40 (R u34 Z1812 34) 40),(R (R Z2959 u123 123) u125 125),Z4017⟩,⟨(R u18 Z982 18),Z2096,Z3488,(R Z4136 u112 112)⟩⟩,⟨⟨Z318,Z1248,Z2330,Z3784⟩,⟨Z612,(R u62 Z1510 62),(R (R Z2646 u119 119) u123 123),Z3928⟩,⟨Z784,Z1880,(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4040⟩,⟨Z1032,(R u34 Z2137 34),Z3559,Z1032⟩⟩,⟨⟨(R Z404 u104 104),(R u18 Z1297 18),(R (R Z2378 u112 112) u126 126),Z3830⟩,⟨(R u73 Z645 73),(R u34 (R u1 Z1668 1) 34),(R Z2725 u61 61),Z3951⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1936 98),Z3323,Z4062⟩,⟨(R u18 Z1087 18),Z2183,Z3614,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1153 u31 31) u55 55),Z2230,Z3684⟩,⟨(R Z511 u66 66),(R (R Z1392 u95 95) u123 123),Z2499,Z3882⟩,⟨Z718,Z1778,(R u128 (R u120 Z2896 120) 128),Z3981⟩,⟨Z937,(R (R u40 Z2037 40) u56 56),Z3446,Z4118⟩⟩,⟨⟨Z287,(R Z1205 u56 56),(R Z2299 u61 61),Z3745⟩,⟨Z548,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3910⟩,⟨Z755,(R u98 Z1828 98),Z2965,Z4023⟩,⟨(R u82 Z999 82),(R u73 Z2103 73),Z3495,Z4143⟩⟩,⟨⟨Z334,Z1262,(R u62 Z2335 62),Z3791⟩,⟨Z616,(R u62 (R u32 Z1516 32) 62),(R Z2670 u56 56),Z3932⟩,⟨(R u32 Z791 32),(R (R Z1900 u69 69) u97 97),(R u62 Z3195 62),Z4044⟩,⟨Z1044,(R u98 Z2152 98),Z3574,Z1044⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R u82 Z1319 82),(R u63 Z2388 63),Z3854⟩,⟨(R u73 Z651 73),(R u34 (R Z1729 u2 2) 34),Z2736,Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1955 u104 104),Z3328,(R Z4085 u112 112)⟩,⟨(R u18 Z1095 18),(R Z2195 u59 59),Z3618,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨Z184,Z1158,Z2236,Z3697⟩,⟨Z519,(R (R Z1446 u96 96) u124 124),Z2525,Z3886⟩,⟨Z723,(R (R Z1795 u67 67) u97 97),Z2912,Z3993⟩,⟨Z950,Z2070,Z3458,Z4125⟩⟩,⟨⟨Z300,(R u120 Z1215 120),Z2311,Z3760⟩,⟨Z557,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3915⟩,⟨(R (R Z774 u95 95) u111 111),Z1852,(R u62 Z2971 62),Z4027⟩,⟨(R u82 Z1009 82),Z2117,Z3517,Z4153⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1268,Z2342,Z3801⟩,⟨Z622,(R (R Z1552 u96 96) u126 126),Z2700,Z3937⟩,⟨Z795,Z1905,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4053⟩,⟨Z1058,(R u98 Z2160 98),Z3579,Z1058⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u82 Z1329 82),(R u63 Z2396 63),Z3861⟩,⟨Z660,(R u98 Z1739 98),(R Z2749 u119 119),Z3964⟩,⟨(R u82 Z909 82),Z1971,Z3337,Z4103⟩,⟨(R u82 Z1109 82),Z2211,Z3633,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z1180 u95 95) u119 119),Z2253,Z3716⟩,⟨Z531,Z1464,Z2541,Z3900⟩,⟨Z729,(R u34 Z1801 34),(R (R Z2934 u59 59) u61 61),Z4002⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2089 u9 9),Z3464,Z4130⟩⟩,⟨⟨Z314,Z1235,(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨Z604,(R u32 Z1503 32),Z2636,Z3922⟩,⟨Z778,Z1867,Z3001,Z4034⟩,⟨Z1021,(R u34 Z2128 34),Z3540,Z1021⟩⟩,⟨⟨Z380,(R u73 Z1277 73),Z2351,Z3809⟩,⟨Z634,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2719,Z3945⟩,⟨Z804,(R u40 (R u34 Z1916 34) 40),Z3317,Z4057⟩,⟨(R (R Z1074 u69 69) u81 81),Z2171,Z3594,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨Z478,Z1355,(R u63 Z2402 63),Z3868⟩,⟨Z694,Z1751,(R u62 Z2761 62),Z3970⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2007 u104 104) u119 119),Z3384,Z4107⟩,⟨(R u82 Z1120 82),(R Z2220 u123 123),Z3641,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1135,(R u60 Z2226 60),Z3665⟩,⟨(R u73 Z491 73),(R (R Z1389 u95 95) u123 123),(R u40 Z2453 40),Z3879⟩,⟨Z709,Z1766,Z2789,Z3975⟩,⟨Z934,(R u40 Z2020 40),Z3437,(R Z4115 u112 112)⟩⟩,⟨⟨(R u1 Z212 1),(R u32 Z1190 32),Z2276,Z3735⟩,⟨(R u73 Z542 73),Z1478,(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨(R Z750 u31 31),(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125),Z4018⟩,⟨(R u18 Z983 18),(R u73 Z2097 73),Z3489,(R Z4138 u112 112)⟩⟩,⟨⟨Z319,(R Z1256 u9 9),Z2331,Z3786⟩,⟨Z613,(R u32 Z1512 32),Z2647,Z3929⟩,⟨(R u32 Z785 32),Z1881,(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),(R Z4041 u112 112)⟩,⟨Z1037,(R u98 Z2145 98),Z3560,Z1037⟩⟩,⟨⟨(R Z405 u104 104),(R u18 Z1305 18),(R (R Z2379 u112 112) u126 126),Z3833⟩,⟨Z647,(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),(R Z3952 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),Z3324,Z4079⟩,⟨(R u18 Z1088 18),Z2185,Z3615,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1154 u31 31) u55 55),(R u60 Z2231 60),Z3686⟩,⟨Z512,(R (R Z1393 u95 95) u123 123),Z2511,Z3883⟩,⟨Z719,Z1780,(R u128 (R u120 Z2900 120) 128),Z3983⟩,⟨Z940,Z2064,Z3447,Z4119⟩⟩,⟨⟨Z288,Z1211,(R Z2300 u61 61),Z3756⟩,⟨(R u73 Z550 73),(R (R Z1496 u95 95) u125 125),Z2594,Z3911⟩,⟨Z761,(R u98 Z1829 98),(R u62 (R u60 Z2966 60) 62),Z4024⟩,⟨(R u82 Z1000 82),(R u73 Z2106 73),Z3496,Z4144⟩⟩,⟨⟨Z335,(R u73 Z1264 73),(R u62 Z2337 62),Z3794⟩,⟨Z618,Z1532,(R u120 Z2679 120),Z3933⟩,⟨Z792,(R (R Z1901 u69 69) u97 97),(R u62 Z3196 62),Z4045⟩,⟨Z1048,(R u98 Z2154 98),Z3575,Z1048⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u82 Z1323 82),(R u63 Z2390 63),Z3858⟩,⟨Z654,(R u98 Z1735 98),Z2745,Z3958⟩,⟨(R u18 (R Z900 u2 2) 18),Z1958,Z3331,Z4088⟩,⟨(R u82 Z1103 82),(R Z2196 u59 59),Z3619,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨Z185,Z1167,(R u60 Z2240 60),Z3703⟩,⟨Z522,Z1447,(R (R Z2537 u81 81) u97 97),Z3895⟩,⟨Z724,(R (R Z1796 u67 67) u97 97),Z2921,Z3995⟩,⟨Z952,Z2076,Z3460,Z4126⟩⟩,⟨⟨Z303,(R u120 Z1218 120),Z2320,Z3762⟩,⟨Z565,Z1500,(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨(R (R Z775 u95 95) u111 111),Z1854,(R u62 Z2972 62),Z4028⟩,⟨(R u82 Z1010 82),(R u34 Z2119 34),Z3524,Z4155⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u73 Z1271 73),(R u62 Z2343 62),Z3803⟩,⟨Z628,(R u32 Z1620 32),Z2706,Z3940⟩,⟨(R u32 Z796 32),(R u40 (R u34 Z1906 34) 40),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4054⟩,⟨Z1064,(R u98 Z2163 98),Z3589,Z1064⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u82 Z1331 82),(R u63 Z2398 63),Z3863⟩,⟨(R u73 Z663 73),(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),Z3965⟩,⟨(R u82 Z910 82),(R Z1984 u55 55),Z3339,Z4104⟩,⟨(R u82 Z1113 82),(R (R Z2217 u111 111) u123 123),Z3635,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z1181 u95 95) u119 119),Z2258,Z3719⟩,⟨Z532,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z735,(R u34 Z1802 34),(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨(R (R Z967 u67 67) u81 81),Z2091,Z3465,(R Z4133 u112 112)⟩⟩,⟨⟨Z315,Z1236,(R (R Z2326 u111 111) u125 125),Z3769⟩,⟨Z607,(R u62 (R u32 Z1504 32) 62),(R (R Z2641 u119 119) u123 123),Z3923⟩,⟨(R u32 Z780 32),Z1872,(R (R Z3017 u124 124) u126 126),Z4036⟩,⟨Z1023,(R u34 Z2131 34),Z3543,Z1023⟩⟩,⟨⟨Z385,(R u73 Z1280 73),Z2362,Z3813⟩,⟨Z638,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3947⟩,⟨Z805,(R u40 (R u34 Z1917 34) 40),Z3318,Z4058⟩,⟨Z1076,Z2172,Z3595,Z1076⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2436,Z3873⟩,⟨Z695,Z1754,(R u62 Z2762 62),Z3971⟩,⟨Z917,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3412,Z4108⟩,⟨Z1126,(R (R Z2221 u111 111) u123 123),Z3642,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z1141,Z2228,Z3668⟩,⟨Z497,(R (R Z1390 u95 95) u123 123),(R Z2458 u64 64),Z3880⟩,⟨Z713,Z1769,(R u120 Z2795 120),Z3976⟩,⟨Z935,(R u40 Z2026 40),Z3439,Z4116⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1196 32),Z2281,Z3737⟩,⟨Z544,Z1481,(R u98 (R u82 Z2583 82) 98),Z3908⟩,⟨Z751,(R u34 Z1815 34),(R (R Z2961 u123 123) u125 125),Z4020⟩,⟨(R u82 Z997 82),(R u73 Z2100 73),Z3491,Z4141⟩⟩,⟨⟨Z320,(R Z1259 u9 9),(R u62 Z2332 62),Z3787⟩,⟨Z614,(R u62 (R u32 Z1513 32) 62),(R u60 Z2655 60),Z3930⟩,⟨(R u32 Z787 32),Z1886,(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4042⟩,⟨Z1038,(R u98 Z2148 98),Z3561,Z1038⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R u18 Z1306 18),(R (R Z2381 u112 112) u126 126),Z3835⟩,⟨Z648,(R u34 Z1714 34),Z2732,Z3954⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),Z3325,Z4081⟩,⟨(R u18 Z1089 18),(R Z2191 u59 59),Z3616,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1155 u31 31) u55 55),(R u60 Z2233 60),Z3690⟩,⟨Z517,Z1423,Z2512,Z3884⟩,⟨Z720,Z1789,(R u128 (R u120 Z2903 120) 128),Z3985⟩,⟨Z941,Z2065,Z3452,Z4121⟩⟩,⟨⟨Z289,(R u120 Z1212 120),(R Z2302 u61 61),Z3758⟩,⟨(R u73 Z551 73),(R (R Z1497 u95 95) u125 125),Z2598,Z3912⟩,⟨(R Z772 u111 111),(R u98 Z1839 98),(R u60 Z2968 60),(R Z4025 u112 112)⟩,⟨(R u82 Z1007 82),(R u73 Z2109 73),Z3498,Z4147⟩⟩,⟨⟨Z336,Z1265,(R u62 Z2339 62),Z3795⟩,⟨Z620,Z1534,(R u120 Z2680 120),Z3934⟩,⟨(R u32 Z793 32),(R (R Z1903 u69 69) u97 97),(R u62 Z3197 62),Z4047⟩,⟨Z1051,(R u98 Z2157 98),Z3577,Z1051⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R u82 Z1325 82),(R u63 Z2392 63),Z3859⟩,⟨(R u73 Z656 73),(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3961⟩,⟨(R u82 Z906 82),(R u40 Z1959 40),Z3333,Z4093⟩,⟨(R u82 Z1107 82),Z2198,Z3620,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1177 u95 95) u119 119),Z2241,Z3704⟩,⟨Z529,Z1453,(R (R Z2538 u81 81) u97 97),Z3896⟩,⟨Z725,Z1799,Z2922,Z3997⟩,⟨Z961,(R Z2086 u9 9),Z3462,Z4127⟩⟩,⟨⟨Z306,(R u120 Z1224 120),(R (R Z2323 u111 111) u125 125),Z3763⟩,⟨(R Z588 u28 28),(R u32 Z1501 32),(R (R Z2620 u55 55) u59 59),Z3919⟩,⟨(R (R Z776 u95 95) u111 111),Z1860,(R u62 (R u60 Z2977 60) 62),Z4029⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),Z3536,Z4159⟩⟩,⟨⟨Z353,(R u73 Z1273 73),Z2344,Z3805⟩,⟨Z632,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2707,Z3943⟩,⟨(R u32 Z797 32),(R u34 Z1910 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4055⟩,⟨(R (R Z1070 u69 69) u81 81),Z2166,Z3591,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u82 Z1332 82),(R u63 Z2399 63),Z3864⟩,⟨Z671,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2752 u119 119) u125 125),Z3967⟩,⟨(R u82 Z912 82),Z1997,Z3341,(R Z4105 u112 112)⟩,⟨(R u82 Z1115 82),(R Z2218 u111 111),Z3637,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1182,(R (R Z2270 u112 112) u124 124),Z3722⟩,⟨(R Z533 u9 9),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨(R Z747 u31 31),(R u40 (R u34 Z1810 34) 40),(R (R Z2938 u59 59) u61 61),Z4007⟩,⟨Z970,Z2093,Z3467,(R Z4134 u112 112)⟩⟩,⟨⟨Z316,Z1239,(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨Z610,(R u62 Z1507 62),(R (R Z2642 u119 119) u123 123),Z3924⟩,⟨Z781,Z1875,(R u60 Z3085 60),Z4038⟩,⟨Z1025,(R u34 Z2134 34),Z3546,Z1025⟩⟩,⟨⟨(R Z402 u104 104),Z1288,Z2364,Z3816⟩,⟨(R Z640 u9 9),(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3949⟩,⟨Z808,(R u40 (R u34 Z1918 34) 40),Z3319,Z4059⟩,⟨(R u18 Z1077 18),Z2174,Z3596,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R (R Z1364 u28 28) u31 31) u59 59),(R u40 Z2446 40),Z3874⟩,⟨Z697,Z1763,(R Z2776 u56 56),(R Z3972 u112 112)⟩,⟨Z922,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3417,Z4109⟩,⟨Z1129,(R (R Z2222 u111 111) u123 123),Z3644,Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
