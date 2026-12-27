import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2577913 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 68723570810909) (lf 15638257891) (lf 10939924496)) (node (lf 12013707411) (lf 129206509478091) (lf 132506990739664) (lf 16107462768)) (node (lf 1035923583082487970) (lf 132506252353737) (lf 3514795) (lf 15436791910)) (node (lf 62125695688749) (lf 120410617757850) (lf 3359067) (lf 62125695688749))) (node (node (lf 1122313) (lf 1679555) (lf 1049465172316979368) (lf 11678187566)) (node (lf 50031738707979) (lf 5436448781) (lf 8389566579) (lf 131953073193006)) (node (lf 15637749897) (lf 1744981) (lf 3178789) (lf 131956428636256)) (node (lf 3959857203) (lf 139103053766869) (lf 3539303) (lf 3959857203))) (node (node (lf 13624369291) (lf 118211393151111) (lf 62129722712141) (lf 95667980976156)) (node (lf 157236471218190) (lf 12322848423038629232654) (lf 1693423836420833336) (lf 13826023502)) (node (lf 129204361715851) (lf 119311441748167) (lf 3522871) (lf 138553901154406)) (node (lf 12148170901) (lf 1843297) (lf 3457393) (lf 12148170901))) (node (node (lf 113811198697611) (lf 13490512009) (lf 139104396091597) (lf 12482723875)) (node (lf 10773348927599370633250) (lf 62128917192781) (lf 8658067569) (lf 16241942642)) (node (lf 1433647) (lf 1794139) (lf 3342661) (lf 1433647)) (node (lf 33539064487979) (lf 8929278099347788546210) (lf 3187075) (lf 33539064487979)))) (node (node (node (lf 1597575) (lf 1507504) (lf 15503777959) (lf 113259361976336)) (node (lf 945853788618653843) (lf 129206509461643) (lf 1990771) (lf 16912769148)) (node (lf 3825606697) (lf 8855446076609772716176) (lf 3326217) (lf 16913186940)) (node (lf 132503030849709) (lf 68725987057755) (lf 3244381) (lf 132503030849709))) (node (node (lf 1138699) (lf 1876173) (lf 1630362445917470794) (lf 13825671246)) (node (lf 102814874558603) (lf 15906480331) (lf 139104664330421) (lf 13087752250)) (node (lf 32438747488267) (lf 6241853525) (lf 3260715) (lf 15436914790)) (node (lf 102816485367955) (lf 139103322218701) (lf 3359083) (lf 102816485367955))) (node (node (lf 1171471) (lf 8486466154191170060422) (lf 59930564993069) (lf 14362574876)) (node (lf 1843357) (lf 113813078204559) (lf 68727329235005) (lf 15033172035)) (node (lf 8633913990596238000266) (lf 118761685926086) (lf 3473723) (lf 133057014022256)) (node (lf 3825623079) (lf 12987084341976450695248) (lf 3359091) (lf 3825623079))) (node (node (lf 927837190347636870) (lf 15638143177) (lf 9298240007367613317292) (lf 13825064995)) (node (lf 1482925) (lf 101553901283135817486237712) (lf 8657969249) (lf 123159127523406)) (node (lf 1360113478899384334) (lf 12765570287955625001034) (lf 3162443) (lf 1360113478899384334)) (node (lf 1414162721943142426) (lf 958565) (lf 3416479) (lf 1414162721943142426)))) (node (node (node (lf 1335443) (lf 811075) (lf 62129454243913) (lf 9664503824)) (node (lf 1946378251) (lf 8634058123378647646346) (lf 1666395641519685682) (lf 113261375242286)) (node (lf 11879653543) (lf 120410953392339) (lf 3244315) (lf 128657491050586)) (node (lf 16174686383) (lf 53332555767837) (lf 3490145) (lf 16174686383))) (node (node (lf 2885902347) (lf 56630151028807) (lf 130307900334251) (lf 1245285)) (node (lf 120409073868939) (lf 15906611405) (lf 1990871) (lf 123157785346106)) (node (lf 90067113590792198824411146) (lf 14564368595) (lf 3440943) (lf 16108003440)) (node (lf 1089970077883973778) (lf 8265136760400524181660) (lf 3506539) (lf 1089970077883973778))) (node (node (lf 43433863553039) (lf 7047028807) (lf 110016824868412175078228012) (lf 15369207836)) (node (lf 123155772539024) (lf 114363102445710) (lf 14020102025498824769596) (lf 1876163)) (node (lf 4094042157) (lf 1549291054346960968) (lf 3326269) (lf 4094042157)) (node (lf 170428060811302) (lf 15101272273) (lf 3506547) (lf 170428060811302))) (node (node (lf 10035244958226898321416) (lf 58829174317131) (lf 62129454063665) (lf 15033172003)) (node (lf 1368103) (lf 123709085573321) (lf 3227907) (lf 128656685744206)) (node (lf 97318524477583) (lf 121510733439179) (lf 3457359) (lf 97318524477583)) (node (lf 12550750362) (lf 2007269) (lf 3408255) (lf 12550750362)))) (node (node (node (lf 11208351879) (lf 1859779) (lf 7584161833) (lf 133050571571216)) (node (lf 50031738724379) (lf 7315497035) (lf 134706483585203) (lf 11677769774)) (node (lf 11879653513) (lf 133605361344659) (lf 3440927) (lf 15033213024)) (node (lf 16174686377) (lf 105181121517887267174711324) (lf 3342691) (lf 16174686377))) (node (node (lf 10403045515) (lf 127007486189767) (lf 129758144315562) (lf 16107372656)) (node (lf 10478164998020038606860) (lf 43435743043599) (lf 7852597337) (lf 131953878499386)) (node (lf 129204361732267) (lf 14832836821) (lf 3178801) (lf 16913309820)) (node (lf 4094107701) (lf 794719) (lf 3309933) (lf 4094107701))) (node (node (lf 113809185431691) (lf 7047028745) (lf 132507057873069) (lf 133051376877596)) (node (lf 1368227) (lf 53331750412361) (lf 16980476124) (lf 15705071722)) (node (lf 11611234445) (lf 119311441666201) (lf 3195205) (lf 11611234445)) (node (lf 12416622745) (lf 106993846205060452603936802) (lf 3375481) (lf 12416622745))) (node (node (lf 10035389090457605734408) (lf 99739700883462732043010058) (lf 13577380161131920359472) (lf 15436374118)) (node (lf 96218610196615) (lf 123709085573265) (lf 3350935) (lf 14631485530)) (node (lf 96768768655502) (lf 120960977617098) (lf 3162451) (lf 96768768655502)) (node (lf 68723570860085) (lf 1612345848116297798) (lf 3539327) (lf 68723570860085))))) (node (node (node (node (lf 1138823) (lf 11658617006051033448476) (lf 15638257831) (lf 95667175669776)) (node (lf 12013756563) (lf 129207314784459) (lf 132506990739632) (lf 16241279011)) (node (lf 1035920284480454790) (lf 132505178546321) (lf 3547567) (lf 15705227370)) (node (lf 62125695688721) (lf 1810525) (lf 3391835) (lf 62125695688721))) (node (node (lf 145140367032329) (lf 1679561) (lf 1080992018976014504) (lf 12483493946)) (node (lf 10404369013426366930954) (lf 7315628109) (lf 7852679221) (lf 133052584837166)) (node (lf 1400875) (lf 5973385299) (lf 3195173) (lf 133055940280416)) (node (lf 7717953587) (lf 139103053766861) (lf 3178857) (lf 7717953587))) (node (node (lf 13624500363) (lf 127007486173319) (lf 62129722712109) (lf 102265050841116)) (node (lf 10537345169) (lf 114912858300615) (lf 1693423835615526968) (lf 1753155)) (node (lf 129205167022219) (lf 14564384979) (lf 3359035) (lf 131957099724906)) (node (lf 16443154611) (lf 53332555800657) (lf 3482023) (lf 16443154611))) (node (node (lf 113811198697607) (lf 14564335817) (lf 139104396091565) (lf 12483584058)) (node (lf 1417385) (lf 53331750395921) (lf 8658067553) (lf 16913031292)) (node (lf 25841409253391) (lf 51133398278219) (lf 3162439) (lf 25841409253391)) (node (lf 1414163272303001642) (lf 827491) (lf 3219847) (lf 1414163272303001642)))) (node (node (node (lf 1204363) (lf 581699) (lf 1044962122311188646) (lf 14362476560)) (node (lf 86321931657363) (lf 129207314768011) (lf 63228563054643) (lf 102266258800686)) (node (lf 7046832169) (lf 1728595) (lf 3375377) (lf 123159932829786)) (node (lf 11879702697) (lf 53332555816989) (lf 3318163) (lf 11879702697))) (node (node (lf 1006739467) (lf 1876181) (lf 1630362445917470762) (lf 1753240)) (node (lf 120407060603019) (lf 13758980237) (lf 1135041812513980596) (lf 113262180548666)) (node (lf 58827831894059) (lf 7852466261) (lf 3309867) (lf 15704342629)) (node (lf 133603213615283) (lf 139103322218653) (lf 3391851) (lf 133603213615283))) (node (node (lf 1140973579) (lf 1646665) (lf 68727060930637) (lf 119857237147676)) (node (lf 1253521) (lf 114363102478534) (lf 68726792364093) (lf 15033983072)) (node (lf 3288703019) (lf 1777753) (lf 3506491) (lf 138554572243056)) (node (lf 466995) (lf 12987084341976450662480) (lf 3391859) (lf 466995))) (node (node (lf 1187857) (lf 15638012041) (lf 1974385) (lf 1753123)) (node (lf 1876141) (lf 123709085573325) (lf 3162371) (lf 13825253454)) (node (lf 1360112928808026126) (lf 12765570287955625000986) (lf 3244363) (lf 1360112928808026126)) (node (lf 102816351084699) (lf 1876195) (lf 3539325) (lf 102816351084699)))) (node (node (node (lf 1597587) (lf 1630403) (lf 7047274569) (lf 126453501706256)) (node (lf 3959660571) (lf 1679437) (lf 1666395090623021106) (lf 14362722350)) (node (lf 12416524455) (lf 120410819158163) (lf 3490077) (lf 131956025983066)) (node (lf 132503030849681) (lf 68725987057741) (lf 3514795) (lf 132503030849681))) (node (node (lf 5033385995) (lf 1468216364308684866) (lf 130307900137643) (lf 1876120)) (node (lf 837755303000948874) (lf 15906480269) (lf 1892567) (lf 12483076154)) (node (lf 90068884478223274941366282) (lf 14832804051) (lf 3457327) (lf 16241279077)) (node (lf 1482805) (lf 9298154428528259072156) (lf 3539307) (lf 1482805))) (node (node (lf 3154239499) (lf 5973352521) (lf 110016824881924623227781164) (lf 126454307012636)) (node (lf 319523) (lf 113813011087502) (lf 139104597410012) (lf 15435874371)) (node (lf 7315267629) (lf 123709622509781) (lf 3350935) (lf 7315267629)) (node (lf 1515577) (lf 123709823844560) (lf 3539315) (lf 1515577))) (node (node (lf 10035389073414974177288) (lf 58829979639883) (lf 13577380161132188991568) (lf 15033720928)) (node (lf 3154452519) (lf 132505178595529) (lf 3260675) (lf 131955220676686)) (node (lf 792729753094504590) (lf 121510733439131) (lf 3490127) (lf 792729753094504590)) (node (lf 102816283967642) (lf 1892455) (lf 3441023) (lf 102816283967642)))) (node (node (node (lf 13355835527) (lf 630857) (lf 108807456308923179341512744) (lf 138548129792016)) (node (lf 3959644171) (lf 5167996941) (lf 16309313715) (lf 15369355310)) (node (lf 15637815465) (lf 8043744303020015894674) (lf 3473695) (lf 15369764960)) (node (lf 16174686353) (lf 123709890978005) (lf 3359079) (lf 16174686353))) (node (node (lf 11476787339) (lf 113812943986823) (lf 129207784521898) (lf 16241590386)) (node (lf 14832345243) (lf 12322848423588720623686) (lf 7047159865) (lf 133053390143546)) (node (lf 129205167038635) (lf 16443449557) (lf 3408183) (lf 128658296356966)) (node (lf 7852204085) (lf 6376087631) (lf 3285391) (lf 7852204085))) (node (node (lf 96216999387271) (lf 14027399367) (lf 139104127639757) (lf 138548935098396)) (node (lf 1400995) (lf 62128917192783) (lf 1056863) (lf 16107044931)) (node (lf 15906218155) (lf 123709622493337) (lf 3227973) (lf 15906218155)) (node (lf 12416524441) (lf 106994141370980030466244642) (lf 3424633) (lf 12416524441))) (node (node (lf 14026940559) (lf 99740291179273090748661770) (lf 132507057856721) (lf 15704342563)) (node (lf 127005338443943) (lf 132505178595473) (lf 3416479) (lf 15034138720)) (node (lf 96218677297294) (lf 120960977617050) (lf 3277139) (lf 96218677297294)) (node (lf 33539064438813) (lf 1612345848116297766) (lf 10201726992) (lf 33539064438813))))) (node (node (node (node (lf 1204359) (lf 11658900734476825231388) (lf 128108608413863) (lf 102264245534736)) (node (lf 14161240211) (lf 129207314800843) (lf 132506990543024) (lf 16241680498)) (node (lf 1384489) (lf 132506252353681) (lf 3383707) (lf 16107880560)) (node (lf 11216124826914660876304) (lf 53332555817045) (lf 3473755) (lf 11216124826914660876304))) (node (node (lf 900812294115631238) (lf 1745097) (lf 1925227) (lf 1245251)) (node (lf 102814874558611) (lf 14027432139) (lf 112434676543674628493180980) (lf 138550143057966)) (node (lf 32438747504683) (lf 6241820755) (lf 3309861) (lf 138553498501216)) (node (lf 63225878454323) (lf 139103053766813) (lf 3211625) (lf 63225878454323))) (node (node (lf 918828891648401546) (lf 7896134315035445444742) (lf 68726792478797) (lf 10469531676)) (node (lf 1286297) (lf 114912858300559) (lf 2072701) (lf 1753283)) (node (lf 6862972516324592599178) (lf 14564384967) (lf 3391803) (lf 133056611369066)) (node (lf 16443187381) (lf 106390194929471084095537232) (lf 3506545) (lf 16443187381))) (node (node (lf 783705509597364358) (lf 15638077641) (lf 8855504637150434525356) (lf 1597475)) (node (lf 1482921) (lf 62128917192777) (lf 1056881) (lf 14362984526)) (node (lf 1360113478899417126) (lf 51133398212635) (lf 3211591) (lf 1360113478899417126)) (node (lf 1414163272303001626) (lf 860261) (lf 3375485) (lf 1414163272303001626)))) (node (node (node (lf 1335435) (lf 614467) (lf 1908841) (lf 119856431841296)) (node (lf 972878684850651272) (lf 8043708269824413548682) (lf 1666395641519816786) (lf 11677491246)) (node (lf 7046897705) (lf 63228026200147) (lf 3490065) (lf 15369715802)) (node (lf 132503030849705) (lf 68725718605853) (lf 3375457) (lf 132503030849705))) (node (node (lf 2885804043) (lf 1026937276964864194) (lf 1630362445917274154) (lf 14630977626)) (node (lf 120409073885339) (lf 14832771277) (lf 1103514964915290292) (lf 14362820666)) (node (lf 58827026554891) (lf 5973385237) (lf 3359023) (lf 15705350250)) (node (lf 133603213598867) (lf 139103053717661) (lf 3441003) (lf 133603213598867))) (node (node (lf 3154255887) (lf 5436416071) (lf 68727060930605) (lf 123155772080156)) (node (lf 1843353) (lf 936862535504150670) (lf 14020102025498824900700) (lf 1876035)) (node (lf 4094009387) (lf 6510288981) (lf 3522875) (lf 138554706460786)) (node (lf 466983) (lf 15101305049) (lf 3424627) (lf 466983))) (node (node (lf 44533509398541) (lf 1663051) (lf 62129722695761) (lf 1753251)) (node (lf 1876149) (lf 132505178595533) (lf 3187075) (lf 15369617486)) (node (lf 97318524510375) (lf 12765570287955624935450) (lf 3342667) (lf 97318524510375)) (node (lf 12550815914) (lf 1908965) (lf 3359103) (lf 12550815914)))) (node (node (node (lf 873787397950750854) (lf 1663171) (lf 7047274537) (lf 128652524994576)) (node (lf 6107144219) (lf 5436448843) (lf 16443662547) (lf 119858445107246)) (node (lf 15637749927) (lf 133605361377491) (lf 3359007) (lf 133055537627226)) (node (lf 16174686381) (lf 53332555702301) (lf 3539297) (lf 16174686381))) (node (node (lf 5033517067) (lf 1468229558448218178) (lf 129758144512202) (lf 15436284006)) (node (lf 981870491076804746) (lf 1695823) (lf 16242229462) (lf 126456320278586)) (node (lf 90068884532266470469812234) (lf 16443416787) (lf 3506479) (lf 16242221170)) (node (lf 3825639475) (lf 6510338139) (lf 3178861) (lf 3825639475))) (node (node (lf 5301723147) (lf 7047094345) (lf 139104396091627) (lf 128653330300956)) (node (lf 352291) (lf 1712209) (lf 16980541676) (lf 15436636262)) (node (lf 7315365933) (lf 119311441764505) (lf 3547567) (lf 7315365933)) (node (lf 466997) (lf 1859683) (lf 3309941) (lf 466997))) (node (node (lf 82209907429028706310520840) (lf 50033081278475) (lf 13577380161132188991536) (lf 1876003)) (node (lf 6912548903) (lf 114912858284177) (lf 3293443) (lf 133054732320846)) (node (lf 96768768688294) (lf 121510733373595) (lf 3539279) (lf 96768768688294)) (node (lf 102816283967642) (lf 57731273482311) (lf 3473791) (lf 102816283967642)))) (node (node (node (lf 13356032135) (lf 11953940565911115726914) (lf 132506789404873) (lf 10470227996)) (node (lf 6107127819) (lf 6241787981) (lf 1099011914909499570) (lf 126455514972206)) (node (lf 12416524425) (lf 8929188018558074372242) (lf 3490079) (lf 126458870415456)) (node (lf 8855234388183685070992) (lf 123709890977997) (lf 3424615) (lf 8855234388183685070992))) (node (node (lf 13624270987) (lf 118210990497927) (lf 1941613) (lf 16912679036)) (node (lf 990878240020267148) (lf 12322848423588720623630) (lf 1693423836420964440) (lf 138550948364346)) (node (lf 102816082649227) (lf 16443482325) (lf 3424567) (lf 131956831289446)) (node (lf 7852236853) (lf 778331) (lf 3375473) (lf 7852236853))) (node (node (lf 113809185431687) (lf 14564270279) (lf 139104127639725) (lf 11677319203)) (node (lf 1466531) (lf 53331750412305) (lf 25636634718) (lf 16107724912)) (node (lf 15906250925) (lf 123709622395033) (lf 3260741) (lf 15906250925)) (node (lf 101716906541208) (lf 8634112179769926238370) (lf 3449251) (lf 101716906541208))) (node (node (lf 14027202705) (lf 99740291233316286277107722) (lf 132507057856689) (lf 15704809578)) (node (lf 127005338427527) (lf 132506252353741) (lf 3449251) (lf 1753189)) (node (lf 1450033) (lf 120960977551514) (lf 3342675) (lf 1450033)) (node (lf 68723570860077) (lf 1612345848116068390) (lf 85771570872336) (lf 68723570860077))))) (node (node (node (node (lf 1335431) (lf 1515697) (lf 127008828350631) (lf 13087408144)) (node (lf 14161436819) (lf 120410416439435) (lf 132506722107568) (lf 16912449571)) (node (lf 3288670247) (lf 8265082710607389065360) (lf 3178761) (lf 16242098290)) (node (lf 11879702701) (lf 53332555817037) (lf 3490139) (lf 11879702701))) (node (node (lf 900812294652502150) (lf 1745101) (lf 59930565173291) (lf 1597592)) (node (lf 120407060603027) (lf 14832738507) (lf 139104664576181) (lf 12482797626)) (node (lf 58827026571307) (lf 7852433491) (lf 3326245) (lf 15435874405)) (node (lf 7718002739) (lf 139103322218709) (lf 3309929) (lf 7718002739))) (node (node (lf 918828892453707914) (lf 8486430125394151096454) (lf 68726792478765) (lf 113260167282716)) (node (lf 1286289) (lf 114912858267791) (lf 68727329366109) (lf 14631329882)) (node (lf 8633859947400709554314) (lf 14430134471) (lf 3440955) (lf 138554169589866)) (node (lf 16443154581) (lf 12987084341976450695256) (lf 3539313) (lf 16443154581))) (node (node (lf 927820697673220230) (lf 14027399305) (lf 9298226494919463764140) (lf 1597603)) (node (lf 1876137) (lf 62128917192721) (lf 1056865) (lf 119860592590926)) (node (lf 1360113478899417102) (lf 50033349713947) (lf 3342663) (lf 1360113478899417102)) (node (lf 1414163272302936090) (lf 893029) (lf 3391869) (lf 1414163272302936090)))) (node (node (node (lf 1597579) (lf 680003) (lf 7584161895) (lf 123154966773776)) (node (lf 1269787) (lf 8634004080183119200394) (lf 1666395641519816754) (lf 13087653934)) (node (lf 7046766601) (lf 1522266157712302146) (lf 3522833) (lf 126458467762266)) (node (lf 11879702673) (lf 68725987057749) (lf 3440993) (lf 11879702673))) (node (node (lf 5033287691) (lf 1630279) (lf 1630361895557480490) (lf 15033630816)) (node (lf 120409073868947) (lf 15906513101) (lf 1990887) (lf 119859250413626)) (node (lf 58827831861259) (lf 7852433429) (lf 3408175) (lf 16107044965)) (node (lf 1089973376486105250) (lf 139103053652125) (lf 3457387) (lf 1089973376486105250))) (node (node (lf 5301739535) (lf 5973286983) (lf 110016382146554406048989228) (lf 10469810204)) (node (lf 1843345) (lf 114363102478478) (lf 14020102025498824900668) (lf 1597541)) (node (lf 7315234859) (lf 6510288969) (lf 3178813) (lf 7315234859)) (node (lf 417831) (lf 15101305041) (lf 3473779) (lf 417831))) (node (node (lf 44533509398537) (lf 50033081294923) (lf 62129722695729) (lf 14631067738)) (node (lf 1026919682631073954) (lf 114912858316945) (lf 3195139) (lf 126457662455886)) (node (lf 97318524510351) (lf 12765570287405265141786) (lf 3359055) (lf 97318524510351)) (node (lf 12550815898) (lf 1941733) (lf 3383707) (lf 12550815898)))) (node (node (node (lf 13355786375) (lf 1728707) (lf 7584161865) (lf 131951059927056)) (node (lf 32437539397643) (lf 6241755211) (lf 16443662515) (lf 123156980039726)) (node (lf 12416589993) (lf 120410953375891) (lf 3408159) (lf 138553095848026)) (node (lf 11879653521) (lf 68725987057693) (lf 3309923) (lf 11879653521))) (node (node (lf 13624254603) (lf 118211393167559) (lf 129758144512170) (lf 15704719466)) (node (lf 10478164998020038606868) (lf 44535523139599) (lf 8658002025) (lf 128655343566906)) (node (lf 102816082665643) (lf 14295916693) (lf 3522863) (lf 16912449637)) (node (lf 4094074931) (lf 6510338127) (lf 3244397) (lf 4094074931))) (node (node (lf 5301985295) (lf 7047159881) (lf 132507057873101) (lf 131951865233436)) (node (lf 811043) (lf 53331750412365) (lf 16980541660) (lf 15704342595)) (node (lf 11879686315) (lf 123709622509769) (lf 3178821) (lf 11879686315)) (node (lf 466985) (lf 63229100089443) (lf 3252619) (lf 466985))) (node (node (lf 10035389090457605750792) (lf 58829174300683) (lf 13577380161132188794928) (lf 15435874339)) (node (lf 6912598055) (lf 132506252353743) (lf 3326211) (lf 138552290541646)) (node (lf 96768768688270) (lf 120410684874907) (lf 3244369) (lf 96768768688270)) (node (lf 33539064504349) (lf 57731273482279) (lf 3506559) (lf 33539064504349)))) (node (node (node (lf 891803995215036551) (lf 1646787) (lf 132506789404841) (lf 1245219)) (node (lf 6107389979) (lf 7315529805) (lf 2007157) (lf 128654538260526)) (node (lf 15637881001) (lf 8929206032956583854226) (lf 3522847) (lf 128657893703776)) (node (lf 1466419) (lf 139103322218715) (lf 3457383) (lf 1466419))) (node (node (lf 11476885643) (lf 127008023109831) (lf 68727060930667) (lf 10469269532)) (node (lf 221199) (lf 12322848423588720590862) (lf 1693423836420964408) (lf 13825065027)) (node (lf 129205167055019) (lf 9003002018649834406036) (lf 3506487) (lf 133056342933606)) (node (lf 12416622771) (lf 778319) (lf 3441009) (lf 12416622771))) (node (node (lf 113811198713999) (lf 15638012103) (lf 130307900154029) (lf 11678277678)) (node (lf 1859747) (lf 62127843434513) (lf 1056893) (lf 16241279043)) (node (lf 15906218125) (lf 977398781112287384) (lf 3293509) (lf 15906218125)) (node (lf 1531963) (lf 8929260084949279064226) (lf 3539321) (lf 1531963))) (node (node (lf 7674638247921714299016) (lf 120410416455883) (lf 132507057660081) (lf 16107044899)) (node (lf 783718705347707014) (lf 132505178579089) (lf 3482023) (lf 1876182)) (node (lf 26941189365777) (lf 990912328639266970) (lf 3277145) (lf 26941189365777)) (node (lf 68723570860061) (lf 1612345298024710182) (lf 9663963152) (lf 68723570860061))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3e30781830d2d 0x1d4606980d707f5 0xb3a3a9c2630459 0x59a3aac2d304b6) (w 0x17bc2cd4757809a 0x1d662f785148b37 0x1c723adc5dd0a61 0xec032475d881e)) (q (w 0x1d8617782ce8ebf 0x16fa3b1c5dd0bb5 0x1ac22dfc5db0bba 0xd641164765813e) (w 0x14b62f7852c86b3 0xf2c2ed85dd0b1d 0xee41e5458f8982 0x1d9e20784bc8bb7))) (q (q (w 0x1da6387809f0d69 0x13723b5c7590b19 0x17b426e476d8bee 0x1dc62ec876f8a0a) (w 0x13742c685ef0bd9 0x17623b9c3cb0bdb 0x103c3b383f90b36 0x150e2f785428b37)) (q (w 0x1dd639e82e70c25 0x3842af858b0a49 0x1dc42604777843a 0x1de627f859e8983) (w 0x1dc43b3477b87fe 0x1dfe2ec84be8efb 0x10d23c0c28506f1 0x1d4a3c1c2150432)))) (q (q (q (w 0x17bc2de4785854a 0xbbc17a822c8f0f 0xb14133801e85df 0x99e281851e803f) (w 0x11442ad85d70b6d 0x164c2864451843a 0x147e09f817a8a1b 0x7c22dbc0f702c9)) (q (w 0x14b42de47898246 0x14cc2e1851a8a5b 0x1e3617383ca8f17 0x1c2a3c7c09f0181) (w 0x59a3c8c3b9077a 0x12ec23c47938256 0x3740d680148977 0x97c20284208f2b))) (q (q (w 0x91c176822c880b 0x1e2c060424784b6 0x1e5e0ad84d48f17 0x18723ccc4550901) (w 0x115421a479b8192 0x1e7e0ec80ee8f3b 0x1e86362866d0029 0x15c23d1c5930b21)) (q (w 0x164c2b945718b86 0x1e9627e853c8ae7 0x523b5c76b0791 0x1602055c0a70156) (w 0x14042a545818bde 0x1ea62f485448f4f 0x1e9c2c347ab8a2e 0x1b1c33780148f4f))))) (q (q (q (q (w 0x1a2437180148cdf 0x19cc36580148dc7 0x1aa433180148f5b 0x1ebe178822c8cc7) (w 0x1eba3d8c23f0595 0x17cc26e47af873a 0xea41d3822c8be7 0x1e7e0ed879e8f67)) (q (w 0x14ca1aac35506b1 0xbac116435989fe 0x3c00980b28f6b 0x1ee61df86e48f6f) (w 0x1eee10a821706f1 0x1ef61f783f109a5 0x171a28ac7870a29 0x17d23dfc4790a06))) (q (q (w 0x137429987c18b86 0x14da3e1c1690a67 0xe8c11647c58a06 0x1f262f485e68f8f) (w 0x3ba280c5010a39 0x872336c6ff0cda 0x3740f647cb8aae 0xfc426a47cd81b6)) (q (w 0x1f343cf87cf87de 0x1ce434480ee8f9b 0x7640ed87cd0d13 0x38427c85268fa3) (w 0x149e143837c89f3 0x1f4e104815703d9 0x1f560f7803f03d9 0x5d23ebc5ed0791)))) (q (q (q (w 0x64410447d9827e 0x1f761cf837a8fb7 0x15be2c685ef0add 0xb422c1c5e90b05) (w 0x1bb43d947df846e 0x1bb617b83010d82 0x14f23f0c5710a35 0xf4032475b8eb6)) (q (w 0x9223f1c2d10596 0xef437c47e58426 0x1fa614383788fcf 0x523f5c40f07f9) (w 0x1bea32fc65f0d1e 0xee438e47ed8772 0x1fc61eb871e8fdf 0x1c6a3f9c3b90e46))) (q (q (w 0xee433947f58772 0x1fe6273871c8fef 0x1fee030813d02ed 0x1082123c247090d) (w 0x1ff6242848304ca 0x1ffe35a80930ca5 0x147628e85930bed 0x17de27284e70e41)) (q (w 0x20061318269090d 0xf8227fc4ff0b81 0x200e00780410872 0x1934392838d0e15) (w 0xfbc1578468871b 0x201e2f785a8900b 0x90c16848098bb2 0x38c07481dc9017)))))) (q (q (q (q (q (w 0x7c404181b0901b 0x14b423a480f83da 0x60c3ae816b0a5b 0x1c8407b804d087e) (w 0x56c09b87fd0d2e 0x19cc26d880f0246 0x1732408c71d0e36 0x123c2a388138bba)) (q (w 0x20560ff81a703ca 0x193440886b10126 0x3140ed81d90f3e 0x1c741eb871b0ce6) (w 0x204610387230942 0x5d4157815b08cd 0x1c8434b84870906 0x10343ae80f101ee))) (q (q (w 0x176429d84bf03a2 0x17242e5850509f6 0xf5c38d84db091e 0x1c94250871f0e3a) (w 0x1e4405680d0902f 0x1ae38f806b1022 0x1ac30780cb0c5d 0x67c0d386b103de)) (q (w 0x12cc0e98207102e 0x1c9437d84b10e46 0x16a63c385a880d7 0x119a2f7c5ef0b91) (w 0x47c2438483055e 0x3dc387478781ce 0x20661aa83489023 0xc5c1c0827f0592)))) (q (q (q (w 0x20762f785bc9037 0x7442e585e90a75 0x7b229dc1a7091e 0x904169481f833e) (w 0x1ae1dc806a9043 0x119a411c3390691 0x12c439f482587de 0x12bc38348278966)) (q (w 0x7ba413c8270e02 0x6442414829837e 0x5ac3ad81d09057 0x13aa3adc1a70256) (w 0x4290882d8bc2 0x20c6096882f81c2 0x51c0f64833824e 0x1ac40f780390fa6))) (q (q (w 0x1ac33987230eb6 0xee40cf81610092 0x20d61dc871e8eb7 0x12c43f6475b8eb6) (w 0x205a3adc75b106f 0x20dc391481787e6 0x14c40b4817d102e 0x1d6c0e8853d09fa)) (q (w 0xb14243453d8092 0x14f61dc853c8eb7 0x2bc40bc81b0c5d 0x20de1df86e90d96) (w 0x1ac241cc5e90b95 0x1843d688370a76 0xefc25086e900c6 0xee439286970e46))))) (q (q (q (q (w 0x1e443fa84b10fe6 0x1ac229dc53d0fda 0x14f60cf81a703de 0x1eb436587f5102d) (w 0xefc374806100c6 0x1fb43c883b90d2e 0x1ac240bc53b01ee 0x2ac057864d102a)) (q (w 0x1eb440b808f102b 0x1284374806300c2 0x1c9434b8723077e 0x12c43f983b90d96) (w 0x3dc3f687910fee 0x12cc3f7453b8a76 0x1c2229dc53b0fda 0x122425a48178942))) (q (q (w 0x20cc297816a906f 0x72c24785cb09f6 0x1c6436486710092 0x1b2c40a87ac8397) (w 0x72a339c08f0ce6 0x19cc031869701ee 0xefc37483d70072 0x19ce0be82088397)) (q (w 0x172c27d852f02d2 0x13ec29e848e89f7 0xf5c024869701ee 0x1843d644fb8e3e) (w 0x72c40d84fb00c6 0x18bc3c883bf0dd2 0x1c8c25081d703aa 0x1fb425984b10e3a)))) (q (q (q (w 0x1b2c38d87250e3e 0x72e1dc853b00d6 0x13ae27684eb0001 0x822276c25b0fc9) (w 0x52227dc14702ae 0x14ee0bc817b030e 0x124229ec191090d 0x13b416747e58942)) (q (w 0x17a429744ed85a6 0x36406d817a902b 0x364080453b8a76 0x16b43c4842e8203) (w 0x67c24785cd09fa 0x20ee1c0826d03de 0xbcc214843f0e41 0x9fc27e822d0b5a))) (q (q (w 0xb4c16885cd04da 0xc2c1a38311091a 0x12c439184a10d96 0x20fe1aa862e907b) (w 0x20fc1a448418d96 0xefc37482410d96 0x1eb412082d304fe 0x128441d80af0162)) (q (w 0x1ba441e84b10e46 0x9041a4483b877e 0x7940ff864d0156 0x1ac40d386cb011e) (w 0x1a5a41fc4b10e46 0x10fc09587210fb6 0xe0c13684cd085e 0x210e26d837b0702))))))) (q (q (q (q (q (q (w 0xd14420827f05a5 0x151c2d68843107e 0x173428284fd0bca 0x1ac40d3848f0b92) (w 0xefc374883d1076 0x1c9438f87230942 0x1fd43c881cb00d6 0x1fbc25887f30fee)) (q (w 0x1ae1dc87ed0966 0x2b405580630289 0xbcc11640ab8076 0xac416584690397) (w 0xe041be83470622 0x14160d381e889fb 0x15322a3c0f702d5 0x17ac28285038a06))) (q (q (w 0x172625084d08a9b 0xf7a2e6c0f707fd 0x13322f5c0df07d6 0x10421d483b872e) (w 0xa14169483d807e 0x12c42508722907f 0x1ac42a684cc9083 0x1eb41bc80af0706)) (q (w 0x23c26d8241068e 0x20f439187251082 0x10d421e843b0246 0x1e441df86e9050a) (w 0xee436584b10bd6 0x153603587ed0966 0x8b4188882306f1 0xb2c157880505e6)))) (q (q (q (w 0x10ec21a815b0a9a 0xefc2f586e9050a 0x1ac3f684b30962 0x1e441dc871b0d96) (w 0x10d40ad84fc8a9b 0x12c42f582850876 0x99418344fd8966 0x1ba2411c483090a)) (q (w 0x153427e8841877e 0x1ac365871b0f22 0xf421d406b8772 0x1ac3f6454d8076) (w 0x210e22a843680d7 0xa14420c3b91081 0x127c26948458f22 0x212609f8176908f))) (q (q (w 0x11e2425c49f09ad 0x213e207884d85ce 0x124a428c3b90c5d 0x8641ef4853834e) (w 0x8dc184485581be 0x1f1a184c2d3059e 0x215e1bc87c78742 0x1a5c3a7852d02cd)) (q (w 0x1e7c104452d89b6 0xc5c1c080ab01a2 0x14b4031816f002a 0x10f409187f70f22) (w 0xec024884108ba 0x1c843ae86cb0876 0x1fd442a843508aa 0x12cc03588450962))))) (q (q (q (q (w 0xc5c1c040ab8fda 0x51400a852d815e 0x1b2c055805f00ba 0x10d422e87f70f22) (w 0x10ec01d884100d6 0x12cc25887f510aa 0x2ae1dc88450fda 0x8dc1bc83a10459)) (q (w 0x2ac1698213068e 0x215421a845b1082 0x1fb43fa84b30962 0x2ae3c8884500d6) (w 0xd223a7c3b90f59 0x8b411b82cb04c6 0x3a425687968f3f 0x215619d84ac908b))) (q (q (w 0xb2442880131031 0xc5c42087f504fe 0x21663c8874f0fda 0xde41d083a30f3d) (w 0x1d3c009831710b2 0x1fd43c887ed00d6 0xe8c3a9479f9082 0xe8e1bc82cb0742)) (q (w 0x203c42cc1c309ad 0x56c0a3480f83da 0x214242dc4d9101e 0x9041d1827f06aa) (w 0x210403587f50012 0x1e443f683430f3e 0x172e40a85ca8747 0x69c09584930a8e)))) (q (q (q (w 0x1c7c39186b10d2e 0x211a2a3c7f30772 0x51a423c48d087a 0xdcc0f84851908a) (w 0xc442a38851101e 0x18c1d183490616 0x2ac035879f0482 0x21043fb87f50f22)) (q (w 0x1fb425987ef0962 0x7c42a343a38092 0x18401e83810616 0x1241d180390076) (w 0x12c442087910156 0xe8e3f684b30fde 0xa1c1b88851101d 0x12c41a3831105a6))) (q (q (w 0x134c17984648a8f 0x1a5a3cfc4ad045a 0x2bc1bd480f8772 0x8b43a783a110bb) (w 0xb4413f82370482 0x1e443f6806b059e 0x217e1d188410fea 0x1fb413f82c31031)) (q (w 0x206642087f50f22 0xb4c05782410e9d 0x21043c887ed0702 0xe8442848618746) (w 0x216a431c37b03e2 0x12c4430886306ea 0x1fdc42083a30a8e 0x2ac3f687910fea)))))) (q (q (q (q (q (w 0xa1c1c0485b80d6 0x1ac2a3885b0162 0x1fd43c887ed0156 0x151e1d188410fee) (w 0xd1c11b87c70fd1 0x216e007828705a6 0xde410982370f8d 0xbd4068486185a6)) (q (w 0x8b411b82d11032 0x9fc10a83a1074a 0x1fb43fa83a310c2 0x2066420879100d6) (w 0x1524431c5c30b5d 0x1ac40958505085e 0xdec04783b90e46 0x1ac430826d1032))) (q (q (w 0x1fcc42087f50f22 0xe8c25884b30fde 0x203c05588350fda 0x3943cf45058a8e) (w 0x8b400f810101c6 0xb443a7827f06e2 0xd1c18b831105a6 0x12cc0558505042e)) (q (w 0x21041d1885b0962 0x1ac3f687910fea 0xbcc23284d8803f 0x5742694101845a) (w 0x3a442284ad02ee 0xdc4080c2d10202 0x85425883470622 0x8dc080450584fe)))) (q (q (q (w 0x5da080c4b1045a 0x151e26c815b02ba 0xb0c26b833b0691 0x1e4413f81010a0a) (w 0x1fb43fa8841042a 0x1ac1d1801f0156 0x152608881768203 0x90429d81490206)) (q (w 0x151c08082d110be 0x85442d84b30fee 0x21041d1801f0a0a 0x2ac3f687910fea) (w 0x1e141a4410180d6 0xe84116823705a2 0x85413f85050202 0x1fd442083a30156))) (q (q (w 0x7c03587ed0f22 0xb4c1a38860803f 0x1fd442083a3003e 0x7e03587ed0f22) (w 0x16aa035c03f02f5 0xcd418e40ab8bd2 0xe8e23f84648203 0x78a282c43d09b1)) (q (w 0x3c420545478a06 0x16ae40a85aa8e9f 0xe023c2c33d09b1 0x15e23c8c215042e) (w 0x1e7e2ab85798bc2 0x9e42ab85e10ad1 0x128437b4279843a 0x1ebe1cd87ae8ad3))))) (q (q (q (q (w 0xe023f6c2f707a5 0x5f423b47ef850a 0x1fd618a83808fe7 0x16723fbc43f08ed) (w 0x8fc169459d8bba 0x177601c82ce847f 0xde2407c39d0459 0x741a44815873a)) (q (w 0x206611b82ca803b 0x108241ac2a706f5 0x210624084850236 0x21161a983570459) (w 0x216e15383710692 0x10a2407c39b101d 0x5040bd4847908e 0x2196431842c90bf))) (q (q (w 0xb2a178c2f10f69 0x1efc29b47b585ee 0x441685568a6f 0x6844174557843a) (w 0x20b6180822c8f7f 0x17121eec3eb07b9 0xa1416545c58b26 0x21a61cf84d690cf)) (q (w 0xe02435c4d70d49 0x101c2f54835906a 0x21b625084c0880f 0x17c2437c5ed078d) (w 0x21c626e83690b06 0xf7e25884b307bd 0x9d613782750aad 0xdec1bc8041051d)))) (q (q (q (w 0x70c24c84ac90e7 0x119e15884668933 0x8b243ac43f0851 0x20b21adc35d06b6) (w 0x2541b6435d85fa 0x170c2c2482d84e6 0x9cc21783690b5e 0x21de0e181ec8b5f)) (q (w 0x5ea43cc38906d9 0x1042ee45498a92 0x137428e80c08bbb 0x12342c985d08a3b) (w 0x154c2b645d18b0e 0x9ee000827b09ee 0x164243dc45b0869 0xb9423945918b8a))) (q (q (w 0xb6c23945c58822 0x21fe16c83ca90fb 0x22061e582db0d41 0x21ba441c5f109b9) (w 0xe244354885872e 0x221e1c4886e90d7 0x17c2435c38310d5 0x179e26e85e70bd2)) (q (w 0x158410e45f1899a 0x13743e0859e8ac3 0x167e350840f07f2 0x170c2fac5f509b9) (w 0x167e2cf869c8b87 0x17e23e0c4b10d25 0x222626e81e90a06 0x16fe3b385bf08e5)))))))) (q (q (q (q (q (q (q (w 0x222e17380cb0c05 0xb2a2a0c5550a81 0x1702446c2cf0036 0x170e23985c18b86) (w 0x822447c0c50c41 0x1ecc26b489183a6 0x17a62f488829127 0x92244ac2db0791)) (q (w 0xfe2124c2cb111a 0x156c10e4897881e 0x15162f485448ab7 0x20522f4c3b5110d) (w 0x27c1b648158506 0x157e2af821c910f 0x872228c15308a1 0x164c2c3479f8f3e))) (q (q (w 0x226605883808b0f 0x1a5a2a2c54503c9 0x10c146489b90de 0x1e0244ec437086a) (w 0x13c060489f8736 0x17ae10c85ea9143 0xf72203c213080d 0x36407f43dd81be)) (q (w 0xc6e10b831a81ff 0xf82256c3f10959 0x84c12243e181be 0x6c606e81b0848b) (w 0x51218fc217063d 0x36c0a4414581b6 0x51e06d81468293 0xc72146c2150519)))) (q (q (q (w 0x364081431d842e 0x10161f684048207 0x6ba255c3f10955 0x85414841af81ba) (w 0x11961f784648523 0x108a147c215051d 0xfbc234442387da 0x10861f6842088d3)) (q (w 0x2152080c2170201 0xfc424c485587e2 0xf7e06f83de8933 0x1d9a099c0d50265) (w 0xf9420d476789ca 0x12961f484a48837 0x9f211ac20b0469 0x35409a427d841a))) (q (q (w 0x114e1f38452826b 0xc3a227c3e7089d 0x354098430f841e 0x8ce10582328263) (w 0xf6a1ecc0d707b1 0xfbc1d143db81ae 0x21e61da88788747 0x166a3c6c4e90f19)) (q (w 0x36c27d459b89ca 0x13f63c884fc89f7 0x200a13dc20d04f5 0x354419480381be) (w 0x206e3c8881a9067 0x216a13ac20d04e9 0x84c123485b842a 0x214606d8850848f))))) (q (q (q (q (w 0x227ac4f50001 0x13bc00044f789ee 0x13c6278800089df 0x382000c4f30001) (w 0x148c07044f38a42 0x38629280e08a43 0x872291c5590439 0x17e426e421d8aba)) (q (w 0x144e2c9851289bb 0x158a287c5550a1d 0x178c27745258bc2 0x14862f1852089df) (w 0x13c2291c5e30a45 0x175c2ad44f18bae 0x14a62dd85288aab 0x872000c5bb0001))) (q (q (w 0x162c27a421d8b76 0x15662c5855e89eb 0x1542284c5530a11 0x154c27b45518aa6) (w 0x36606c801489ef 0x5206fc0df0029 0x37400a40db81b6 0x154e33c801481bb)) (q (w 0x522adc6850029 0x19f400a455d8d02 0x5630080148abf 0x3ba003c00701dd) (w 0x44077400d801a 0x3be33380ee8023 0xf6a1ecc21107b1 0xf8c1ec43db8422)))) (q (q (q (w 0xf6e1f183da87b3 0x10121f0c3eb07c1 0xcd424c4405822a 0xf7e10c83de8933) (w 0x3ba06fc21901bd 0xabc1d140ef8da2 0x154e36a85528747 0x15722adc6e10ab5)) (q (w 0x1b642af455d8dba 0x5630380148abf 0x17a22b1c03f1005 0x8bc165458b89c6) (w 0x38c21084868b27 0x21042ddc82502ba 0x3400380dc8baf 0x178e13988708bc3))) (q (q (w 0x17a620984150eed 0x7ba2fcc03f028d 0x170423b4601810a 0x199e13f82488b83) (w 0x30233cc4611081 0xf4148467d8fc2 0x2092340c2d10596 0x1a16240848702ba)) (q (w 0x1a8443a88630be9 0xec0a346d18d3e 0xb7c33e82bc8dbb 0x10fc2e0467d809e) (w 0x23c185837a8b83 0xeec13a836c8fc3 0x228e06686209007 0x135a3f9c43d0fe5)))))) (q (q (q (q (q (w 0x56c23448a5866a 0x22a621a843b114f 0x362455c17d1121 0x15642dc48ad8032) (w 0x1472457c155089e 0x12cc34e451d809e 0x1d9c40488749163 0xb4a3b3c4a107ae)) (q (w 0x223432f48098092 0x1a4a43ac3770bba 0x112c3bb48b38622 0x67c24748b5889a) (w 0xc2c1368378916f 0x22a614288a89173 0x114a2e8c5d106d1 0x22ee2178429029e))) (q (q (w 0x106a45ec38309b1 0x22fe26084bd021a 0x1a7c13983d70851 0x8b2460c43d08aa) (w 0x8d21d6c3ad075e 0xf0c29182bb0aca 0x42425f4235869e 0x13321d7c41908f2)) (q (w 0x223c32048c3887e 0x1e8c1e4838b111f 0x113a462c2db0eda 0x55626684d102aa) (w 0x30c32080951005 0x1a641e482dd0c06 0x12cc420444f8cba 0xd3422786209007)))) (q (q (q (w 0x1db43d18587069e 0x9cc11a444f90de 0x1a6422a88c10d3e 0x1a941c283870d1a) (w 0x22f435242358712 0x15cc05582350712 0x1a84227876d1106 0x31c3014235918a)) (q (w 0x1e8c1e588c185ba 0x113c1c586410eda 0xb6c3eb4235846a 0x12c4351444f8d42) (w 0x97c12d8480918b 0x8d44628692918f 0x12141328482846b 0x232e0cd84869193))) (q (q (w 0x22fa061c0c30c41 0x148c2d285f30ec6 0x15542c483988b4b 0x162616d87728733) (w 0x10d245fc30f0919 0x1902466c4570506 0x9f2460c3971182 0xf5c15f82bb005e)) (q (w 0x15e446088bf07ea 0x104c2aa87cb0ad6 0x1a3434c84a1097a 0x15cc2f987631026) (w 0xfd61c783930eda 0x1584060805509ed 0x1974346869905b2 0x23c1e5838f0726))))) (q (q (q (q (w 0xc561c1831506f6 0xb6416d83f50b49 0xe3c1c9868d0d32 0xc5435183cb0942) (w 0x99c34982350d2a 0xc563b687a309ba 0x23c1e582b70181 0xf5c214826d06fa)) (q (w 0x115434f84b30d3a 0x1a4c1c184d9087a 0x220c05584dd04ce 0xc54352876d0f46) (w 0x1e8c44082350d2a 0xc5634988c50eda 0x1a4a1fac397111d 0xa8c22845a59162))) (q (q (w 0x1146207847308f2 0x1a84440c45509b1 0x1a3434c842508a2 0x22fa447c6a50706) (w 0x1a643e585791096 0x10a2425c3d70d1a 0x212a460c2a3052e 0x230434f85f31026)) (q (w 0x1694447869f07ae 0x220c2fa80ab09fe 0x8d41c183f50d4a 0xc541e1834d069e) (w 0xc5634984b10d46 0x16e40aa43f590de 0xb5c1e441558ab2 0x1a3434c842502aa)))) (q (q (q (w 0x1284235834d069e 0x212e3cf88be8b4b 0x169434f83d7088a 0x204c3e487a3099a) (w 0x1a742f988830eda 0x1a6435184a10966 0x12c41a6834f0d1a 0xfd411a8693062a)) (q (w 0x1f1c46383488b4b 0x231634d868f09b2 0x10d4462837109b1 0xdc622a84b30bd6) (w 0x13cc13884490851 0x11240168130918b 0x9c415e8429085e 0x15ec294821d05ae))) (q (q (w 0x1a6424788bf034e 0x23143e542718d1a 0x10f41b984d88a53 0x9dc428842903ea) (w 0x69c275868b0052 0xc2c1888493033e 0x8bc07a85290692 0x12e425183f907f6)) (q (w 0x12cc34e83d704e2 0x167440980ab0ae6 0x1a7c2f988830eda 0x1a6434d86a306e2) (w 0xd3c1a5865d0d1a 0x1a541fa8693069a 0x12c42d286a5046a 0x128446142358d26))))))) (q (q (q (q (q (q (w 0xc5411a844e84e3 0x2c4145837c846b 0xc561cb83c684ef 0x98e13182690f31) (w 0xfd61be80850639 0x1802227c2690d09 0x4ec2344529810e 0x12422d2c43b086a)) (q (w 0x1a5a428c37b0616 0x136211ac2351146 0x10742f548c388c2 0x227622a8799113a) (w 0x10d421d82b1114d 0xc2c1368846914f 0x10d2423c37b06fa 0xfc0a248c588ae))) (q (q (w 0x117e21a843b08be 0x1d4e19c82ad0ea5 0x21ea1fac3f506f1 0x20c0d842838506) (w 0x123243dc1ed03e2 0xff2467c5f31026 0xd743cc43fd881a 0x234e21e88bc91a3)) (q (w 0x121a13ac30d04e9 0xab411648d585aa 0x236623184d491af 0xfd246dc26d0b25) (w 0x237645488a7044e 0x237e3c0833107e9 0x92213cc03504f1 0x302124c2cb04ba)))) (q (q (q (w 0x9fc1fa48e18092 0x23960ad814491c7 0x239e02e80590cbd 0x23a619e83350f01) (w 0x2372475c22711c5 0x23c47048dd850a 0x55414f83c891db 0xec1674155899a)) (q (w 0x2312477c2890876 0x23b41be48c58502 0x21443a48f1850a 0xa143c0837d10eb) (w 0x1594170852291e7 0x1a842cf83c90466 0x23d611a868d0d32 0x1dbc2c6888b0791))) (q (q (w 0x552445c6a10c42 0x1a3434c858d0bca 0x1094250876f08d6 0xb0c40141558d4a) (w 0xc2c4384803846e 0x1a5413688030692 0x55422a8371086a 0x222c1a6834f0696)) (q (w 0xf7c34b86a31136 0x55611a86910d36 0x1dbc2c683d711e9 0x1a74437834d069e) (w 0x3d41fd43718966 0x72425f4415882a 0x7b2438c3fb1007 0x10f4215888b8246))))) (q (q (q (q (w 0x10341e482d50902 0x67c0d3868b10e2 0x2ac2ec858d091e 0x204c2ce83711106) (w 0x1a741eb876f0be6 0x1d4301468b8966 0xb2c16982fb0092 0x9b414a829b0296)) (q (w 0x112401184290856 0x159c29185210a12 0xfe411782330aca 0x105434584a30972) (w 0x21bc1a7834d06e2 0x220c285859d0156 0x1a7c1eb876f0be6 0x1a64259869d02aa))) (q (q (w 0x8d4348865d0d1a 0x1d634986a30d2e 0x239c32f8289059d 0x239c17a82d10476) (w 0xc64057838082ab 0xbd614087608477 0x1a3c0aa88e7045a 0xaa424041558d36)) (q (w 0xdc614082ca8633 0x20620e5c2ed0395 0xaa42dd444985e6 0xc6618c86848a13) (w 0x1d2284c5091081 0x67c24940758f82 0x10ac2e282788a17 0x17d436880ab09fe)))) (q (q (q (w 0x1a3434c83d71106 0x1a7c350843f046a 0x117c45442799162 0xdf405684b30bd6) (w 0xe3c1c18279050a 0x1a541cb86410726 0x1a5c03a86a50712 0x9e635182350d22)) (q (w 0x1a4a22fc24305a5 0x22cc116427984f2 0x23cc3c082ed05e6 0x1a541c1869b0d1e) (w 0x1a4434b80750712 0x9543cf4521846a 0xf2c25084bd117e 0x220c2c685d91072))) (q (q (w 0x12cc34e83d70ede 0xe4c1c7868d0d32 0x1a9434b80750712 0x212a12ac6930d3e) (w 0x220c41c84a1069e 0x954259869d07ae 0xe3c34686990d26 0x1a5c03a83890726)) (q (w 0x9e4290869f0d4a 0x1a4c25886a50d46 0x9e6259869284ab 0x1d41c580c30c81) (w 0x1dbc2c6878d0c06 0x22f2061c6970d42 0x118445e452188aa 0x238416745238d02)))))) (q (q (q (q (q (w 0x10f4214826d06ca 0x8bc1fc840d0902 0x16741e582d50a46 0x17cc2c685010156) (w 0xf5c3b7876d1106 0x1a7406185210d3e 0x1a5c34a86a304f2 0x8d4348807504aa)) (q (w 0xf0c1a784508187 0x1484350876f0b7a 0x1a6421284b30d3a 0x1a541c284c50d1a) (w 0x167a290c0750d2e 0x8ca2cfc69d07ae 0x93c2ddc7cb0a4a 0xe1c34686990b3e))) (q (q (w 0x8d434b8075070a 0xd2419a886a8b3f 0x148c17682f3045a 0xd2c34a869b0d1e) (w 0x12341b188ba8a47 0x95c2ac85b90972 0x11ac291822f07f2 0x2ac41c859d0b3e)) (q (w 0x1a741eb88830be6 0x30c290869f0966 0x1a4434686990d26 0xe1c12a84c5046a) (w 0x1d434a86a3070a 0x176425e40c38d2e 0x3fe08880fe8a43 0x103423684810d41)))) (q (q (q (w 0xb4421e822f07f2 0xf2c476842905aa 0x163428080ab0b3a 0x1dbc3b688830be6) (w 0x1e04136869f07ae 0xe0c34b837906f6 0x30c11a869100ea 0x44635182790d3a)) (q (w 0xf2c42382d510e9 0x220c2c680ab1072 0x148e34f83d70ede 0x1654169826711d9) (w 0xdf434983cb068e 0x1a5c479828505aa 0x8d434880750706 0x44429181110186))) (q (q (w 0x95403a83830d2e 0x1a7411a86910186 0x23c2088c6a304f2 0x92c184888f0a2a) (w 0x23a4080822d02aa 0x10d4042845509ae 0x1e04142828306fa 0x13141c1869b0d1e)) (q (w 0x95406182350d22 0xf0c13c85eb0d3a 0x1d408883290d2e 0x12e411983f88203) (w 0x1f2c2928579117e 0x23043468699069e 0x17cc05588390b3a 0x40434f83d71106))))) (q (q (q (q (w 0x30c11a83610d2e 0xca435182790d3a 0x1d63e080750222 0x8b2061c04b09d5) (w 0x89c23241018cf2 0x1d645180748223 0xb2a0aac39d11c5 0x130a11ac23710b6)) (q (w 0x139c34b42558ee2 0xf2e25384d484f3 0x1d603a88a304f1 0xc7213cc5730b61) (w 0x57426a4515810e 0x11615580448a47 0x7d204cc09906d5 0x48c0bb42ab827e))) (q (q (w 0x105c20c88b48a4b 0x16e604d84f68b3f 0x13622e2c09d09e9 0x2b40f84603874e) (w 0x640b880fe8c83 0x5c609f81f081ff 0x5ea32ec06105a5 0x237a32fc5490206)) (q (w 0x2141bc4679850a 0x5240ba468b86fa 0xf7424e84b48d1f 0x1a5615282908d23) (w 0xa3234bc1ab03d9 0x1a6621d84370552 0x5e234dc1ad03dd 0x57426c469d80be)))) (q (q (q (w 0x45608a81028d3f 0x1a860f8808303d9 0x1a9604a83bd0181 0xcd624a83350959) (w 0x1256120805d05a1 0x1422368c7c706f5 0x69c247444f889e 0x1dc640e84728ec3)) (q (w 0x1ff23cfc1c30361 0x59a3e0c0e30312 0x14dc0b4481d8f8a 0xdf419988d68a6f) (w 0x212e12d88478702 0x5ea34ac69505a1 0x10d242dc0db01b2 0xb3a435c43b11ca))) (q (q (w 0x10ea425c2d31096 0xf5c2464871850a 0x223e21e843890eb 0x12422ddc20b0b75) (w 0x1f140b2489b9072 0x22c60d381d09147 0x22ce10883e3105d 0x1d2245dc1950411)) (q (w 0xccc1be48c185ce 0x1c7244cc899063a 0x97c16848d781ee 0x1b42470c2f30d0a) (w 0x1e4411283a1114a 0x6840fc81e28743 0x238e1eb848e914b 0x239621b82a90875))))))))) (q (q (q (q (q (q (q (q (w 0x239e02b804d0c11 0x1f0a299c53302d5 0x24c32b47c381ee 0x116421b48ed8d72) (w 0x23c6270847288b3 0x21f2479c2db0579 0x151c26e487d89d2 0x4c427a852a8a8f)) (q (w 0x23d60c786188263 0x1cd400680070ab5 0x62c0c3800691ef 0x62c0c385e091f3) (w 0x36c06c817491f7 0x366077800d000e 0x5dc0ba80391159 0x36247ec6a1115b))) (q (q (w 0x23f40f840d98022 0xc7a47fc13711fb 0x12b2480c3730666 0x240e26c84d5067a) (w 0x120c24382af1049 0x24160438380855f 0x241e08b811302e9 0x12b218dc3330635)) (q (w 0x1e5c0ad83338f0a 0x1e5e23187c08f0b 0x7b222ec45d086d 0xccc25547c1837e) (w 0xb7417386f28667 0xe241c5865a8957 0x1ac41c586429213 0x243622a84829217)))) (q (q (q (w 0xa3a487c2730575 0x7ba147c381106a 0x1c5a41ac8290362 0x2446484864b072e) (w 0x244e30d84a10c31 0x1a6248ac2b108c9 0x4fc21d4699827e 0x1a462578690922f)) (q (w 0xeca48cc40b0969 0xe321d9c223044a 0x12bc1ee438d9222 0x214350849d027e) (w 0x135a1eec0130d36 0x71424ec4d5122a 0xc6e1b9831a8d37 0xab43d987c70761))) (q (q (w 0xc1a156c33d075a 0xec0a44373844e 0x44c071890702f2 0x103c23a43ad822e) (w 0x135415684d88763 0x24562fc8828855b 0x135248dc35d07a5 0x9cc1b6491d88aa)) (q (w 0xc0e181822c923f 0x170e270843f0b85 0x248626f84e70e49 0x1dee1eb877b0be9) (w 0x822211c2650845 0xec0ba4923830e 0x249e16a83d2924b 0x2382492c92502f1))))) (q (q (q (q (w 0xdec1c648e18446 0x14c27b49298706 0x12a4116492b8ac2 0xf8610c83e0925b) (w 0xe8a1efc3eb07bd 0x21448043a382ba 0x11601b8044810b 0x221a233c3ef08cd)) (q (w 0x13843fb4887877a 0x178600885e08fef 0x1e5a2e4c4df0b91 0xfac2b1479781d6) (w 0x20b61dd882c8ac7 0x1e3a450c3bf1141 0x35c459478f877a 0x225627488949167))) (q (q (w 0x211a439c7bb10e5 0x35409848478f22 0xe8611583a08263 0x21b23bec4e50ef9) (w 0xeec2d7486d89be 0x199e11186668b5f 0xeba33ec3bf0cf9 0xf9c45a43af89ca)) (q (w 0x87e10f889c916b 0x17a22cfc3e50b3d 0x10c14645e987ca 0x178244ec435086e) (w 0xedc47945e181de 0x22561db889491e7 0x9c20d6c1ad07b9 0xeec2f1427189ca)))) (q (q (q (w 0x87e111821e87bb 0x1192228c4e508a1 0x203410445e382b6 0x1041ba82909203) (w 0xc00280b2925f 0x24ce1eb83fa9263 0x52249ac2851095 0x10cc021893782b6)) (q (w 0x5d449289369273 0x20961118824926f 0x24ee1f683ef0905 0x22b2412c8250841) (w 0x103c3a0493d807e 0x10d40218144927f 0xb7c3744145886e 0x239423442df8c1e))) (q (q (w 0x103c39f4469886e 0x216e008885a91cb 0x62c07788f9001a 0xa2427648f9830e) (w 0x205c38342898006 0x2506139842e902f 0x9a4a1c47f0869 0xbdc068402784d6)) (q (w 0xacc023426b85f6 0x5e420282d0808f 0x17e62fc81ee8567 0xcce231833311b1) (w 0x236639a84a10e71 0x4437184a111ed 0x1b8e46c8007001a 0x37a4a2c13f086d)))))) (q (q (q (q (q (w 0xfac003800d0022 0x1d2c2508748928f 0x252e0c582089293 0x1a840f880410169) (w 0x92410982ca929b 0x103c25f424987a2 0x2bc48281ee929f 0x117e031845e920b)) (q (w 0x16924a8c13f11f9 0x169610c82150442 0xdf24a9c09109ed 0x64c0bb4955815a) (w 0x1a6e074869a8327 0x126624c808509ad 0x127448181110959 0x255e1ba894c8223))) (q (q (w 0x2566234815d086d 0xe02412c825055d 0x10c167495b84da 0x179c2e440438076) (w 0x2bc45645e789be 0x257e259862a92bb 0xe6c11682350c55 0x7c1ce86270c66)) (q (w 0xe6e1de862c846b 0x8d600f83cf046a 0x8d41cec3bf0c51 0x4400380da846b) (w 0x258607b86ee877b 0x12124b1c3270b75 0x24c3254965855a 0x259e060878f0c97)))) (q (q (q (w 0x172e24785cb02c9 0x192a4b4c3d70e1d 0x139c3eb464b813e 0x4400387ac92d7) (w 0x139c3b947ad801a 0x640a4817692db 0x18d20a4c1030006 0x1c6c3d6496f81ee)) (q (w 0x4400385528f5b 0x188a4b8c729001a 0x33431b4973819a 0x23de00888f692eb) (w 0x25de21e826d0859 0x121a451c8a309b9 0x12c4356497985f6 0x25f627085f492f7))) (q (q (w 0x4ca22ec13b08b9 0x25fe0f181e50062 0x22c24c0c0570dd1 0x17642a084bf07ee) (w 0xd7a1fbc76f09ba 0x3f4205433b8676 0x3e607c81789307 0x1b924c2c0cd0c55)) (q (w 0xe3c2ac4987850a 0xe4c1c785609313 0xa2e145843a9317 0x262243fc34f10fd) (w 0x75427c49898726 0x205c25f498d83ae 0x1c1c40b8760931f 0x17602e880a8ec3))))) (q (q (q (q (w 0xc3a4c8c2730df1 0x31c3244993813e 0x265e431842a932b 0x19224ccc3890791) (w 0x17743d0499b818a 0x267e142888c933b 0x268602c8287059d 0x25f24d1c09b09d5)) (q (w 0x10e24bec43f132e 0xa143f344398502 0x27c2a247b98f72 0x1bea4d2c6f90fce) (w 0x213c30549a7819a 0x5f40c8818f0e0a 0x79c0248524909f 0x76c33645258182))) (q (q (w 0x26ae062862a9353 0x26be04989ad8c92 0x140c133884f0a4a 0x14962fa84ff09ba) (w 0x1494427c9850df5 0x149626f84af0e02 0x182a4d8c0c70c15 0x149435649b38196)) (q (w 0x26d64c2801e8a4b 0x7fc4d645258a4a 0x149629286ad136f 0x15120aac22702a9) (w 0x7c37d84e3135e 0x1ab44c28707034e 0x149629286ad136e 0x266627082e71331)))) (q (q (q (w 0x1bec17383970fad 0x155a4d7c4e1003e 0xa84015832f04a6 0x3041e383c909a2) (w 0x1e8c2f280b9016e 0x152c2a185130a02 0x7fc049839703ca 0x1f6a197c4e30772)) (q (w 0x12bc38043b9837e 0x26ee00c81149373 0x1be24dec38b0131 0x23c04f830b06f6) (w 0x150c2f781e50922 0x20e404788508a87 0x21464d288830a8a 0x13aa4d2c0f103a1))) (q (q (w 0xae04980c10056 0xbc0f487a7110d 0x27c06084eb005a 0x26fe0d385448f4f) (w 0xdb403c829b0f95 0x143c2c080210f4e 0x16542c6808d04ce 0x86049838b0792)) (q (w 0xaa433e898708c9 0x1e637c83f504da 0xd3c1a681a70042 0x163c31587070696) (w 0x129c25481c7038a 0x1b0c26b84d9093e 0x7c272866b0dfa 0x24c38286fb05ce))))))) (q (q (q (q (q (q (w 0x1e9c0fd84f28043 0x16542c682670a86 0x1bf4361838b0792 0x1c1c03c81a70cd6) (w 0x127c25384a903ae 0x24c26b84d90042 0x13940be89ab0c92 0x61c0c5866d0366)) (q (w 0x182c37d82e7003e 0x860c88705031e 0xb9c010838312d5 0x63c305801f0df6) (w 0x1ab44c281910e0a 0x135a010c5250e12 0x24341d64079838a 0x30c3e541c7823e))) (q (q (w 0xd3428083950182 0x25b43b6896b069e 0x774065860b05ce 0x7c33586fd0d86) (w 0x30e04986fb09ce 0x253a14dc1db0c55 0x23244b243f589ca 0x12a636286ff08c6)) (q (w 0x19b425480c30e09 0x3140ec81db0c92 0x1c2435682090c56 0x864c280210a4a) (w 0xac15082530f95 0x2e41e383c9065a 0x144c28087a3016e 0xf6c20a402b8126)))) (q (q (q (w 0x13ac27a84f30b2e 0x2004158822c816f 0xac2a540b9890a 0x138c049839703ce) (w 0x1bf436180c50c92 0x1c2437d801f0cd6 0x30e0cd860a8057 0x25e2150c1d7105d)) (q (w 0x68405b42b18336 0x7440ea82a0816f 0x13742a080f7016e 0x49409485f30b3a) (w 0x1b0c315802b104e 0x7c349866b0dfa 0x122438486fb09c6 0x1344d8402b884a))) (q (q (w 0xcb638080f702d6 0x742254c0210d26 0x3dc09481e10542 0x1b0c25787010952) (w 0x84349866b0dfa 0x7fc32481f903fa 0x742150c6ad0e12 0xaa254c1d701e6)) (q (w 0x15043e280210542 0x1bec271801f09ba 0xcb2015c6ad0e12 0x79c0498649095e) (w 0xac4db87030256 0x140c3e280210d26 0x1c2437d84e309ba 0x5aa015c6ad003e))))) (q (q (q (q (w 0x3cc45942a1817e 0x78c04d81fd0542 0x140c3e288a51112 0xe0c428432d89ba) (w 0x75c459450f8bce 0x3cc45843f787ee 0xf642cc898d09f2 0x109428781f907ee)) (q (w 0x13742a0866b0dfa 0x69c19681250252 0xfdc095870287ef 0x205c3b081a7065a) (w 0x17cc409802b0e0e 0x7c35680210d26 0xae38486fb09c6 0x7f407989a309e5))) (q (q (w 0x22240f188a50542 0xcb626e85030f8a 0xfea015c9850055 0x4ac2a343db87b6) (w 0x10b41d2850487ef 0x28605080330df2 0x3dc0f3c2a103cd 0x4a409280b68a1f)) (q (w 0x19ac37e86c30a1e 0x79e09581e6816f 0x4a409281d5105d 0x1b0c0f184a903a2) (w 0x143e07b866b0dfa 0x79c28781a7016d 0x1ea43e285410b3a 0x3dc44184dd0be6)))) (q (q (q (w 0x79e27389b9016f 0x3841ec84a3091d 0x49427a850f8b2e 0x78c25485138252) (w 0x79c38381a707ee 0x13743d488390a82 0x1bf436180b71106 0x8434986ad0cd6)) (q (w 0x2de37d84e7003e 0x103c38281991219 0x11541e541e7881a 0x103c0f387050cda) (w 0x1c140ca890c83cf 0x79e206840f03ce 0x1bf436180530f7d 0x14c27a43f78cd6))) (q (q (w 0x54409281648a4b 0x17541a684a48a87 0x42c27a84bf0986 0x5f444883f700a6) (w 0x6840f0816b02ca 0x1224262866b0d86 0x150c3b186fb09ce 0x79c1ed41e181ee)) (q (w 0x22220f3c489084a 0x1c0c09583db8542 0x7444c6859903ce 0x15042ce854303c2) (w 0x139c26e85f30f8a 0x1bec00f866b0dfa 0x2dc01586ad01ee 0xf6a0f0c0210d26)))))) (q (q (q (q (q (w 0x13aa0f3c4dd0f8a 0x75427981e70252 0x15042a188b10952 0x1b0c27384dd0f8a) (w 0x79e0d3866b0dfa 0x1ab407b81e10e0e 0x1bec00f80210d26 0x79c41341e1816e)) (q (w 0x7c37d80b703c2 0x79e35680210d26 0x25e04b80a10c91 0x18ac41781fb1335) (w 0x26c27a40a183aa 0x2fc0b381510a1e 0x20e433586fd0d86 0x222426e87c51106))) (q (q (w 0xf6e21284e7034e 0x1304248834d1325 0x5442be84f3037a 0x2fc3c984f709d6) (w 0x20e433586fd0d86 0x139c26e87c51106 0x1c0c04b80a1034e 0x1bf4361888907b6)) (q (w 0x139c44180ab0cd6 0x13e204bc707034e 0x4ac28940a18946 0x26e438381a7012e) (w 0x220c41c81e701e6 0x19ac37e86c309ce 0xac01086930d5a 0x78405b86fb003e)))) (q (q (q (w 0xae22a84848043 0x8204bc3390171 0xbdc2434021930a 0x153401f884a816f) (w 0xbfc18140b98876 0x8c416c82ba83c3 0x79e2b6856104fa 0x13520e3c18d038d)) (q (w 0x24943474231838a 0xc0e0be88d485ff 0x28a19cc137055d 0x1fa051c4f10a22) (w 0x18c0bc43db85aa 0x12461a5808c87ef 0x185a251c06302f5 0x1296255860905b6))) (q (q (w 0xef222cc13b08b1 0x10e21dec0ef001a 0x3405a443988b6 0xa5449544ab8022) (w 0xdac1b686a50646 0x21bc2c1825304ce 0xe2c44187d709ba 0x115430a44c3812a)) (q (w 0x51c35045118c2e 0x7b2289c1b10016 0x1cd447b45438bf2 0x15b60e681688a8f) (w 0x160630d83890c19 0x12ae1de84ab03e9 0xe461ca83910ac1 0x22ba1cac5010d49))))) (q (q (q (q (w 0x163e26684d1053e 0x1f5c2c1829506d9 0x2d22eac3871106 0x12aa2fcc003000a) (w 0x70c2f044ab8bc2 0xdb413a836a8cfb 0xdae3c4842c84eb 0x1a3e378843f0de5)) (q (w 0x3400380110ab9 0x1cbc36d87768d5b 0x55c1de47618cfe 0x1e4e07b89328eef) (w 0x19523d3c0c50ca5 0x31432647bf818a 0x1ad44a786b8905f 0xe2c3b586a490a3))) (q (q (w 0x2296074849c8d4b 0x67607280e90339 0x2282457c0570d55 0x14430548d58126) (w 0x24364d7860a91ef 0x2d60f787d50169 0x4400680070cdd 0x1ab639886ac8023)) (q (w 0x17ea008c70d0021 0x1c361e4862905ba 0x1bda3eac3bd03d9 0x195a323c647072e) (w 0x18f2495c74b072e 0x18e24b2c70d0712 0x17b41e4862905b6 0x261e34786f68bdb)))) (q (q (q (w 0x184a435c28510d5 0x3a41994993818e 0x268e22a81448667 0x24aa4b2c9650c59) (w 0xb7430c492b85b6 0xe5c4ca49b18dea 0x148e291849c932b 0x1aba12ac40f04a9)) (q (w 0x254357490b9216 0x10fc1d849b78c86 0x26e630d86150c2e 0x1d243a1894911c5) (w 0x270e06586049383 0x59a4e2c43f0be1 0xb9c32b478b8f16 0xa9c49745fd8bfa))) (q (q (w 0x9e0908026925f 0x243a023c15f008d 0xed44de415f8776 0x199e1108666921f) (w 0x20ea43fc3b710fd 0x13941d8483b89c6 0x26661da89988763 0x91a3fec93b0ff9)) (q (w 0xed435242479276 0x255e4ab81f08d4b 0x130a1dfc3bf0a39 0x139c43f43b5876a) (w 0x14761dd891e8987 0x25a2e0c4e10b81 0xeec13a40979276 0x79e1db81e684eb)))))))) (q (q (q (q (q (q (q (w 0xdca1dbc2dd0579 0x270439e4373844a 0x21fe0ad83bc8777 0x24b23eac5e10fa9) (w 0x3b43e384d71186 0x247e0ab81469187 0x382496c43f0e3d 0xc0c03949bd8886)) (q (w 0xe0c493407180e2 0x4fc2d288fc80e7 0x169641287fc8607 0x8ca412c90d0c91) (w 0xb9c2c0490d8ace 0x27060b782ce924f 0x7924e3c8a10c2d 0x13624e4c1ff0126))) (q (q (w 0x4dc1de49cb8f66 0x103c42689b8939b 0x26e60628634909b 0x273e33d86d71169) (w 0x274614288a70d15 0xdea145c1410515 0xccc4d149d3874a 0x8a4154884093ab)) (q (w 0x8a634082cb0446 0xbb611382ed0201 0x98612e82610119 0x13b24ebc1cb0595) (w 0x25024ecc0410072 0xbec4d049db87ae 0x24c606489309343 0x5e40bd81171399)))) (q (q (q (w 0xf601e82d0822f 0x22624e6c7670e0d 0x166a44cc00b0162 0x23641eb876711b6) (w 0x16fa2cdc7350e5a 0x1cb439c88d9087e 0x11ca2dfc40f09b6 0x16a626d84290b52)) (q (w 0x136c21f877110e9 0x3a442a88688ecf 0x1dc433c84648ee3 0x7c0aa839f09b2) (w 0x9243dc844e8cf3 0x7c17b86670dfe 0xd5c08042498fce 0xd041bc410186a6))) (q (q (w 0xc62227c01f0f6a 0x175a284c50907da 0x4022ebc68507da 0xfbc240466785ee) (w 0x17741be43ed87da 0x60c30545dd850e 0x3341ce47e78e0a 0xd0c40a439d803e)) (q (w 0x9fc4224343908a 0x16fc398427f842a 0xfb413f45bf8e52 0x1ce2227c01f089e) (w 0x9fc39487310b36 0x166e259801f0696 0x20561bc83410595 0x113e1ce844f0b36))))) (q (q (q (q (w 0x113c3de827f1029 0x1e0213fc39d003e 0xe7413f88670682 0x7a13fc01f07a6) (w 0x6cc41943419262 0x7b40cf81b10952 0x10a4091821107c6 0x109c45b444f885a)) (q (w 0x81c0b384fb03da 0x113c21e848502fa 0x1f142a088070bde 0x128425e85df0bb2) (w 0x18c349882709b6 0xfcc405840d0092 0x1c241a582490d0a 0x113a124c7a10e06))) (q (q (w 0x171c2de8541100e 0x102c3f3840d08ea 0x90c03180190d26 0xf8426d880b00ba) (w 0x1763818705087e 0x1c1402e89cd0e01 0xd2c3d083410492 0x9fc381870902aa)) (q (w 0xdec1ce87e9003e 0x8442e837904da 0x14a418e405d84fe 0x9fc010805d0662) (w 0xe743dc88de80bb 0x107c46180068493 0x90c00c840b083a 0x1dc41f084b51016)))) (q (q (q (w 0x1eec124805d0cf2 0xe7413f86ff003e 0x1e8442e8020863b 0xe7413f85dd063a) (w 0xb4407f8918863b 0xd7c134825d1002 0x17433c831d0662 0x1eec1ad824907c2)) (q (w 0xe7413f81550dfe 0x17600f83d3003e 0xfac45484b30b7d 0x55600f834b108a) (w 0x92621f83d70b51 0x5541bc82c30691 0xbdc3dd82d505d6 0x5561ce801f00ba))) (q (q (w 0x1cb4394840f0ecd 0x1cc439c873511b2 0x554185831105e2 0xbdc16a87bb0966) (w 0x5561ce801f00ba 0x22a418883eb05e1 0x55417582f70f02 0x7c1ce87bb00ba)) (q (w 0xe8c480846482ab 0x227c12ec0cd09b2 0xbc418882eb05ee 0x7c02e81550f7a) (w 0x1a4a0aac7bb073a 0x11cc3f3840d1306 0x1c1421f84db0fee 0x7c1e8805c84ff)))))) (q (q (q (q (q (w 0x21dc0e0833e863b 0x10b409181ed0362 0x1e8413f85bd100e 0xde442e826d0586) (w 0xbc417c82d50fd2 0x10fc1f087bb0dfe 0xbdc0aa87050e06 0xcc61ce801f00ba)) (q (w 0x90c16188990f41 0xd061438898867f 0x108c0f680e50361 0x1f9c0b3840b0246) (w 0xb4c34980490032 0x7c17b82f908be 0x9b41bb836a86b7 0x16f43e2880706b6))) (q (q (w 0xcfc3d0827f0b8e 0xbe416a83310626 0xf843dd86ff05e2 0xbdc3828703087e) (w 0x5541a0801f00ba 0x22e43b3427f873a 0xb5420787070492 0x7c02e82f70e0a)) (q (w 0x1c0c40b8709073a 0x9fc010424982aa 0x1c241248701063a 0x48c447424982aa) (w 0x1f1427f816708ee 0x9fe26d85d30b9e 0x1f9c13f848d104d 0x20fc02480630d26)))) (q (q (q (w 0x8413b833f01be 0xbdc38282f905aa 0x1ee4345801f00ba 0xe743c0830b02aa) (w 0x23742f583f307aa 0x17417b88170492 0x9260aa839d003e 0xbdc12482eb04b9)) (q (w 0x9761ce801f00ba 0xbc412e88e909ad 0x1740aa87bb0dfe 0x17600f8249073a) (w 0x55610a82811089 0x210410984571089 0xd5c0aa87b10f6a 0x3341cd41558fda))) (q (q (w 0x26d4258805d003e 0x7c066823480bb 0x8d60668632803f 0x19200fc01f00b9) (w 0x6541de405d82de 0x23bc02e843a80cb 0x9264a6843a80bb 0x38212ec43f139d)) (q (w 0x7bc4ea4277882a 0xa0622a889c84ff 0xbae27284df0e95 0x14ca17cc9370909) (w 0x2282189c01f01ee 0xc7600f82dd0ed6 0x1f5a198c40f0ea1 0x24b4390433f803e))))) (q (q (q (q (w 0x1b9c16d87128683 0xd7e00f886e86b7 0x23221b5c01f0edd 0x139c3d6437788aa) (w 0xe760cc81950737 0x4ac1e8c4e70e3d 0x1c2a211c01f00ea 0x7c1e3444f89ce)) (q (w 0x115e07b8612878f 0x7bc0d581370bc1 0x36c456445f83e2 0x3e2054c0a9014a) (w 0x1a3c21540f9831a 0x1c9226dc6f70de2 0x3140ee43418682 0x14ce09e80da89f7))) (q (q (w 0x25aa2cdc0f70e79 0x7c2f945a9803e 0x171e1a687608b7f 0x24022e7c01f0bd9) (w 0x1f32291c49d0a46 0x17763ed819111fe 0x302032c19900c9 0x7c3c640c1803e)) (q (w 0xdb600f836c8bbf 0xf221b4c01f06d1 0x7c1e243c9803e 0xdbe00f836e878b) (w 0xafa15ec01f0579 0x7c15d42bf803e 0xb0600f82c08577 0x13022f6c01f10d9)))) (q (q (q (w 0x7c26e44c1803e 0x17ce00f888289bb 0x17d233cc01f0ed9 0x7c2e845f5803e) (w 0x1a1600f88888ba3 0x1dca03ac01f00e9 0x7c04c468f803e 0x170e00f85c28133)) (q (w 0x233a373c01f0ef5 0x7c3be4729803e 0x17c600f85f08e5b 0x179a39cc01f12cd) (w 0x7c2a245e7803e 0x1d9e00f896c8a8b 0x17023b5c01f12f9 0x7c19645c1803e))) (q (q (w 0x1db600f88a2865b 0x17523b7c01f0f85 0x7c38645d5803e 0x1dc600f89be8e1b) (w 0x9523b9c01f0f15 0x7c4e24255803e 0xede00f83b68ef7 0x259218ac01f0629)) (q (w 0x7c442477d803e 0x7e00f85888f03 0x1ad21cac3950cf1 0x1e422c4c65303fe) (w 0x64081478b8f6e 0x19c0bc478d82ee 0xbf423d889c8f63 0x5d44dd817685fb))))))) (q (q (q (q (q (q (w 0x1ede026860a88f7 0x30203bc2e700ed 0xb3437a47b98126 0x15be2b783c8859b) (w 0x1f0e0ed81d90a8d 0x17ca3ebc26709b9 0x2c49e47e78f92 0x201e09586848fd3)) (q (w 0x13e23abc1830ead 0x1a54169480b82a2 0x205609f865e8d2b 0x20fe22a83771395) (w 0x302146c2a70519 0x216a2bac57504ce 0x11a006c00d000e 0xde167807f006e))) (q (q (w 0x10c14889c1028d 0x1f0443d404382ae 0xa463c6817480ff 0x1a023c6c17b00e9) (w 0x69c2e5485b84be 0xf3c10f45cb81ee 0xaf2433c39f0f66 0x9b404785758aea)) (q (w 0x52436c3790da2 0x30200ac00f0026 0x17e441a486f809a 0x11543c182ac90eb) (w 0x10d4152889c9107 0x10d60c488fe854b 0x1372442c3830791 0x1f9c26748898a82)))) (q (q (q (w 0x19e428080c08fcf 0x226c2f9488f80ae 0x226e2b885f49133 0x30244ec2fb0909) (w 0x21942fa489f8f6e 0x22863b7870090cb 0x121a451c389078d 0x61c47e48a9883e)) (q (w 0x6c12248ad826e 0x91643185f48037 0x1f9e21f84e10fcd 0x1edc45bc0cb0c55) (w 0x24427548b98d26 0x19ae361866b0182 0x14dc08782590045 0x14d428682e700ee))) (q (q (w 0x269c274818302d2 0x14d4280866b0a0e 0x22e431580f702d2 0x1a4c45b860b0306) (w 0x177a011c62b1336 0x6c437d80810922 0x14d40f780cd0f46 0x1d5c08c808f0c56)) (q (w 0x21ec09187770ee6 0x1edc0c18209033a 0x1a4c23586ff0c16 0x8c3808021095e) (w 0x21c0d84023916e 0x20617383c880ef 0x2282087c78500fd 0x1f44272810f095e))))) (q (q (q (q (w 0x1edc0c1862b03b2 0x8c34988b70c16 0x742011c021098a 0x26a208cc0f71112) (w 0x32c412425983b2 0x1c240628491819a 0x128a011c62b0046 0x26bc4d940fd81fa)) (q (w 0x20446984768a0f 0x63c305853585ce 0x4dc3e6820902fa 0x1bec283870903da) (w 0x26ac324862b019a 0x8c01081d1033e 0x17d427f85bf0f4a 0x177a335c6790f46))) (q (q (w 0x63c30582e70976 0x213c0e9820902fa 0x19e427f87a30cd6 0x12ee27280230bea) (w 0x1b922efc1db0411 0x1e8427284a3077e 0x1a84305808f0072 0x147c0ba818f02e2)) (q (w 0x3c40108023027e 0x13941df466b8976 0x16c251860b0dca 0x8c0f580830f42) (w 0xe425d80f10042 0x964315405b811e 0x4dc0b784a38412 0x84011805b03da)))) (q (q (q (w 0x128e0c584a280b7 0x1bfc24e84a7077a 0x7b409b866b08d6 0x18aa3bbc0230042) (w 0x1ddc38489ab0922 0x6ac47d81728923 0x1b1424881eb0106 0x3c401080230dfe)) (q (w 0x178a248c05b0976 0x136437c817b11d6 0x20437283830716 0x1c24065860b009e) (w 0x192406686fb0a0e 0x140431580c1018a 0x13941b586790b1a 0x8c235805b0922))) (q (q (w 0x23c33584bb01e2 0x1bfc251845e80b7 0x8c02d81f1026e 0x70c088445f8042) (w 0x1be2248c137093a 0xe0c185836306fe 0x10b413682710fca 0x204c2488709087e)) (q (w 0x17d42df85e510c6 0x117c38384e506d6 0x7bc0f8819f0246 0x84011846b00b6) (w 0x102a011c66b0e06 0x16e0bc8487058e 0x240a1b1c87709a9 0x177431542318462)))))) (q (q (q (q (q (w 0x8401187050d8a 0x102c12d801a88bf 0x107c07d88a902f2 0x8423e88fc8037) (w 0x128e01187050d8a 0x1b1425dc47f11f9 0x1c12283c13f086e 0x121a2eec0230322)) (q (w 0x10dc2ee84a30a0e 0x8c3828021027e 0x1b142ee88fc8947 0x1dfa335c0210a0f) (w 0x1f6c0e9877786d6 0x4dc2ee82af081a 0x137c40b84a30cd6 0x1c2401187050042))) (q (q (w 0x4fc283445f88be 0x117e010845f07c2 0x1b9418ec4e70639 0x1b141e781cb0df6) (w 0x1202251c3830dfe 0x23c25184018802 0x70c0cd81ef0c16 0x8c4481833d0412)) (q (w 0x8422a84d909aa 0x17ac011870507c2 0x8c20087048463 0x99c44f44018bd6) (w 0x66c40b848f0ba6 0x7b4104808f033e 0x1c14218807f03e2 0x117c34987070046)))) (q (q (q (w 0x8411883e107aa 0x1bec1cb89ac8863 0x141e047889e8947 0x123c0cf866b83de) (w 0x18ac13385ef0196 0x128c1e485950b1a 0x205c26f89850df6 0x100416a87090e0e)) (q (w 0xf5422f86930862 0x82118c0210462 0x1f34315440190f6 0x1c22218c2090666) (w 0xcfc0cd8431132a 0x1c1401083050df6 0xdfa251c2d50046 0x192405681ef0a2a))) (q (q (w 0xe0c1c483970df2 0xb5437d8373067e 0x1456283837c86ff 0x9bc10e857f06a1) (w 0xf3c19085150df2 0x1c241bf83c106ba 0x1bfc36186c50dfa 0x9b426e82670e0a)) (q (w 0x14415f824f057a 0xb5433c85730c16 0x2644381421d8dca 0xc041e788830a2a) (w 0x9be13686e50dfe 0x10c419f847f1179 0x1c1410e826f0df6 0x14415e84dd04ce))))) (q (q (q (q (w 0xb5433c85730c16 0x1d3c380421d8dca 0x48c189816b04df 0x9cc381843b05fa) (w 0x1441e785150df2 0xbf613686e50c16 0xbf437d821d0d1d 0x14415e82bf045e)) (q (w 0x99c2b984a30c16 0x1b9426e86790f8a 0x1a4c01187050042 0x87616a823108be) (w 0xbf637f8507108d 0x220c15683a30861 0x1bfc36283890e12 0xd4617b86fb05e6))) (q (q (w 0x11407481590801 0xcdc1cb8649017a 0x141c1d0837b0e12 0xe0c1a886f905fa) (w 0x8426e833f04ce 0x72c16a845f0d26 0xbec17986c50dfe 0x1c1410e82f70df6)) (q (w 0x14406140458046 0x48c05ec17d02ce 0x8c38288430056 0x30e22f86930462) (w 0x103410481d3131d 0x2f410ec48702b3 0x13743e2836b0bb2 0x30c01187050246)))) (q (q (q (w 0x117c34984dd0f8a 0x562179c0450dca 0x1dbc137415988fa 0x9be160822f02d2) (w 0x5f413788cb11ed 0x10dc1368159090e 0x15cc06182f30876 0x137433c85d90f8a)) (q (w 0x8c4011870506d6 0x117c34986e5008a 0x5a407988328187 0x182c33680510366) (w 0x6540cd8199017a 0x1c1436186fd02fa 0x1a4c26e87c50046 0x8c382821d08be))) (w 0xdac2ec8703008a 0x7720acc6e50186 0x1f3403f811f122a 0x87619984870412))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832650),(3,1026919682631073927),(6,68915929865478614002499726),(8,981883686357368922),(10,107212048482320),(13,596756922740528242234702028969),(14,972895731106242695),(15,576522881220673615),(16,1753274),(17,1753201),(19,128103306305670),(21,1139543212648169648),(27,586846450401634976841080094856),(30,936862535571259531),(33,70730204164734479723012267),(34,133055269970048),(35,130302598029450),(45,596757225156504630374375481510),(46,4766925868627680023343532468199558),(50,1085492866602901675),(53,788221204657979531),(56,82215848109282772222312456),(57,123709554401361),(58,1425454),(59,133055068405939),(60,139102986379445),(63,133053457834154),(64,12987084350772745043985),(66,133055739748507),(75,8892326058356624605360),(76,12765561280206010277917),(80,123616982111678016830898210),(81,27203266172774358056132618),(84,58639802126322834567553158),(85,3416427),(90,981887535050621074),(91,1085495068646301872),(92,581900735574761486513669161099),(94,91282791675415663032524842),(96,19193348110),(97,1090000316802908288),(108,8412526042313250930856),(109,873792345753075846),(110,873796743799586950),(111,124804368777350),(112,14905419600110310195234),(119,107214464712872),(124,1085463728806281351),(126,1040445325121503367),(127,11879637135),(128,5132046386344455527119172654465218),(129,126455112851590),(135,9335142475223610589357),(136,9335142504363957059756),(138,128108541042822),(139,68915671633582329186009230),(140,576517380910759983),(152,2435231451799768883210),(153,10994736874783114616842),(154,10994736881380184383498),(162,8707921672960638042284),(163,1053937981860438154),(164,579425458483167335003517681831),(170,596758131740184380453814927567),(172,1135040161367310464),(175,12322906976431257542726),(184,129205167055002),(201,1085463728873414798),(206,1080963428250927248),(214,1099011912291967123),(215,133053390684339),(216,133052988022930),(227,9335137971074227364009),(229,8892357580805304344770),(240,8892357580805304238225),(243,4549806655356813774617112663118893514687528970),(270,626470808782873704366595244206),(271,626470808782878213465190285513),(276,72846414743955678869184710),(280,16242204886),(281,179225630408775),(282,1876193),(285,1094495119531794579),(287,1040449725315760270),(290,2973824),(291,72846340956976084891861126),(292,8670987648018593169564),(298,576522881623326776),(300,117660160721049),(302,579393721486876025016562384936),(304,905332938857717908),(305,1139543212648243401),(307,3547423),(309,1085482423054205080),(312,14020088509202183315548),(314,7017998479299053705295269300813850),(315,1000363754403922464456093040674),(316,2974031),(317,3911061066183835140106),(318,12175328519691929477130),(319,626470808782878217861223268506),(320,76473450479738995181469900),(321,1139539913509396685),(324,8671005660219421343883),(325,1058470171944280203),(326,995415378242396298),(327,8634062630277010899082),(328,1035924683063902376),(333,14362812585),(336,1360112928808026139),(338,8707921672962785812686),(341,1058448728716075162),(342,9335115476167445512386),(343,9298244509318241452204),(344,132506722099345),(345,8597119600882410184846),(349,1504246261309063238),(350,1504246261309063182),(351,1504246261309030414),(352,1504245711217672206),(358,73147686842055714153578574),(367,8265069165717538734161),(373,16913399937),(374,626470506145563408941379551426),(375,8412670175645416308881),(376,8412728724089973891266),(378,1058459725644046478),(380,72846414644858892733243558),(383,8633913992795529773222),(385,9298240006265349996719),(388,594278926635913260167079264398),(391,185823505580115),(393,576517380306714638),(394,12987084357369814777885),(396,9298244509318241714379),(397,995413179554291858),(398,436899746691629073),(399,1089990970819895442),(406,2596457944502815885657300934148130),(407,309515236545801054768156917789),(408,196820165517347),(409,139104463233197),(410,16443400372),(412,623994626214584604382704558251),(413,1103501220080320664),(415,70375254491216),(416,9298240005718076661856),(417,71032804631087402815512770),(426,8412692696941886718105),(428,3481903),(429,8855419053355559501905),(430,8892357587952331268290),(431,70375254491224),(433,1139540460647653546),(436,1558296054712647754),(437,3383424),(438,1558296054712582170),(439,1558295504352788506),(440,1058460275534569670),(441,1008923428546789520),(443,1139543212648112304),(454,1135030266030686301),(456,123314123386407213708361757),(458,70374851321870),(460,2515266406971510306941989988876316),(461,1008905284121591937),(462,1085490667579646081),(465,130307833077937),(470,1053944579802652841),(471,13873608931871713525801),(472,1657386792527913008),(473,1135028616763613340),(474,316942876781625930256325296157),(475,12322861933837510909966),(476,132503299317935),(477,916151800327122249307646722098),(478,1026919682631098536),(479,70374045990929),(482,12987084341976316444752),(483,1585337444088905816),(484,1585337444088905808),(485,139104530301109),(488,128657893892202),(492,194620672491619),(493,6493907013966452818001),(494,4722848418613416312911),(495,1859799),(496,16242262243),(502,16175112400),(506,1693417239149862968),(507,932341891634348167),(510,1612416766616059942),(514,15637995687),(515,133056142303399),(522,196819494387753),(525,13282160193960348811304),(528,128108541313192),(529,8634085128478770290731),(538,1085474175374975149),(540,1139539912234213546),(548,1085485721589465289),(551,123159933100122),(552,500916249433730844048614312445708524388418),(553,13429788193594314162220),(555,1035907082286850064),(556,1085496717980688557),(558,1139539913509134509),(559,16242098351),(562,1080994218401956012),(563,1135037413930541228),(564,9298240006267967209642),(573,1049465168827113642),(584,626470808745980204673767170219),(586,968388282986668167),(588,1139543760793133211),(590,1139544862251368620),(594,1080977169931051089),(596,170427658133545),(597,68916815340722098231640220),(598,134706416484532),(605,72846525329831333402632362),(608,70376529526840),(609,193520556695625),(621,896344759624742151614636867626),(622,3539072),(629,213859441065994),(630,8486466158039661658246),(631,216058464321546),(632,218257487577098),(633,14315123789751604543522),(634,222655534088202),(635,224854557343754),(636,15089887040847405711394),(637,101716906541213),(638,76170997632377407489564826),(639,3481969),(640,3514655),(641,3547451),(642,16980344941),(643,1288147151575187503),(644,76171219020333936612565192),(645,1666430276136091730),(646,3514641),(647,67133518563449852033142546417290903586),(648,9335119933581074186256),(649,73148646005183659518574764),(654,12765628834750780792858),(655,1058448728514674830),(656,1855553423006302296),(657,1139544862251368600),(658,1823994136123162639),(659,990912328437547147),(660,14161502355),(662,986406529451647123),(665,7158178969948368552070),(666,911230263720794993871383035921),(667,316946806048744545341571121166),(669,8633913992245169733770),(670,132506722107567),(672,3547447),(673,1053945129088696492),(674,576493741612089370),(675,1089970077414260850),(676,96218677321870),(678,129207784038539),(680,3350845),(681,1035908187906162790),(682,14647165200672710262850),(683,30226244885683271100547082),(684,14942313105852063088706),(685,1089951383434608754),(686,1080944184179867760),(687,1053922586415644778),(688,15052993570294320398402),(689,1090000867430719627),(692,1135020363647705166),(694,1360118426768891918),(695,1508776250423607376),(696,3481935),(697,3514703),(698,360331405865205774),(700,3187027),(704,9298140877039728304144),(705,3416411),(707,3514715),(708,8486340029207381065789),(709,68725987041368),(711,4237315833064222388369022851401518292576829506),(712,3023201),(713,114363102478407),(717,1080990361922691111),(718,3449191),(719,309519165997612314212440637474),(722,76171219020333934464827560),(724,6510313552),(725,2973999),(727,32342381650910976496230442),(731,1360143715536330794),(732,1842008535437951003),(733,3689727159996663791687),(735,3440768),(736,563012083009585200),(737,563012083009781840),(738,1824007881293578267),(739,4868055632764935815341953088061480),(740,1711436585595797564),(741,287236849531992808751834193962),(742,1612345298024710191),(743,8855364980475297538140),(744,35063091961364546388115530),(746,576514084724908058),(747,76171219020333936612573384),(749,1585337444088873040),(750,14362747055),(751,11812544665),(752,1026919683100868776),(753,1080994218401956011),(755,68727195009084),(756,259998541189180248672323338274),(757,16242229475),(758,68727194976312),(760,576529479565672540),(761,3408000),(762,3473536),(763,16107962497),(764,119857237680263),(766,8855139796093801996316),(768,116011027546259),(769,139104060448981),(800,120409073991837),(803,9298086840441269624910),(805,119857236893723),(814,932356186829086859),(815,1035924132972314758),(817,837749804301860922),(819,5132046386344455527119172654457026),(821,10552501483298404565039),(822,117659825176744),(823,981864992377716826),(825,1507377),(828,3506304),(830,1103507265045233832),(832,8634058125577939419334),(834,576493191252230170),(836,1135006073687965820),(837,120960977551507),(839,70375254458448),(840,73753441168072177142481074),(842,8634058125027579117706),(843,133603213615274),(844,71032730812578761746538634),(845,1139542662825058485),(846,932341891634348177),(847,139102986313901),(848,12550750355),(850,4722803382066648162318),(854,1080962878159519856),(872,76472970792326687394119834),(878,1053937981860438159),(881,9298248983227028275317),(883,4722884455657577693222),(886,9335137992517120303182),(902,106393072869272052497653852),(916,576524531696156754),(918,63779258556504),(924,1288149350664855566),(936,196819561537571),(937,1026942225639678146),(938,113813011112078),(939,1360149213027319825),(940,3383583),(941,8892375592454631850127),(942,1035951067181686880),(943,783720353071489158),(944,594245071879327059109264850984),(945,3449209),(946,1008908577555570715),(947,6510280784),(948,1035947773545725979),(949,563012083009732650),(950,576487143736950822),(951,576517380373864462),(952,576523978249035802),(953,216198623455821838),(954,8855473062466563088465),(955,70376529657912),(956,3481959),(957,4722929496602325114972),(958,871585958027251676400141205601),(960,576529478290440221),(961,15839617219),(963,76171219020309195453202601),(964,12550619179),(965,120409610993820),(966,93469629595694),(967,157236270161934),(968,14698438810),(969,13208386729564038815791),(970,8965991420966902775942),(971,1139543212312354989),(972,1139543212648366288),(973,15100739612),(974,1139543212648317130),(975,134706416214162),(976,117657543196806),(977,3514721),(978,3449143),(979,126454105686044),(980,3416379),(981,2580767),(982,1008905284121591904),(983,68917073748282960456048834),(984,62266173752288552179286150),(985,9335079445721964413122),(986,1085491219147604166),(987,117657408233487),(988,157234122432526),(989,14765744323),(990,16980418780),(991,128653128974364),(992,102816753819818),(993,1089972826193207410),(994,3547439),(995,9335079443522806939842),(996,3416445),(997,14315123807345938333762),(998,1139513522478481561),(999,2072805),(1000,842274846687830140),(1001,102816686686381),(1002,1026923531458674856),(1003,2351232),(1004,1058448728581857446),(1005,16174743727),(1006,1139534415481421978),(1007,968388282987126926),(1008,120960976576539),(1009,7674777888649368436870),(1010,1666400589322010674),(1011,563013732679901244),(1012,873795096478441611),(1013,1612350795918393382),(1014,1085491220020134095),(1015,1058466323049865370),(1016,8634085096041432768608),(1017,13577871088677286715472),(1018,1094495120404332698),(1019,13577366650333239574576),(1020,126458870636646),(1021,932347939015483531),(1022,1085497268004847784),(1023,1035930179346415643),(1024,132505715417264),(1025,13872528067960540389415),(1026,1135039063399211180),(1027,4722848400468722704410),(1028,113813011087375),(1029,123616354679158742884614178),(1030,12416557208),(1031,8412728729038447247554),(1032,1035947767102824487),(1033,3449203),(1034,8671005645373866885254),(1035,138554707198069),(1036,968388282987135177),(1037,564566854535789587791952896143),(1038,1950085030084952078),(1039,12550750259),(1040,968387732895285383),(1041,72846488503903778604712080),(1043,933990),(1044,102816753819802),(1045,132506990739631),(1046,12765628834750780792861),(1047,123155570753564),(1048,2170465435547780508135757516701730),(1049,32342455320772238196957224),(1050,1089973926577258642),(1051,15436791923),(1052,3416435),(1053,14020088509751603503133),(1054,129207784136843),(1055,76473450479740095162761392),(1056,8892393619499203035336),(1057,1139543212648317098),(1058,8412728726839155589314),(1060,1058448728581857422),(1061,68916852324294334302339214),(1062,61149599567608196705190763348494131248),(1063,1753184),(1064,931003453578122858288237723704),(1065,1666395090623021115),(1066,134706416525492),(1067,76472970792326687528386754),(1068,139102986346675),(1069,70730757612093237240627401),(1070,990912328639144083),(1071,1058442130840731787),(1072,626466576730762746629197480078),(1073,3481963),(1074,576520133112578090),(1075,5132048865549338369752181948137666),(1076,139104597319899),(1077,71032730817082911062605962),(1078,42041460300847410784164117699071959054),(1079,157233317101585),(1080,1058470171944542378),(1081,8634067138824709456076),(1082,73148055709376048048259207),(1084,12765709902292852490266),(1085,133053457793194),(1086,13577312604388730871887),(1087,1067478468093370536),(1088,139104396075228),(1089,9335137998015148204232),(1090,1585388573460013136),(1091,1558296054712582203),(1093,12550815787),(1094,114363102478471),(1095,70374046162970),(1096,1441849),(1097,9335151504965538218178),(1098,1585329197751697487),(1099,1612350795918622790),(1100,576524531696025650),(1101,2744448),(1102,1085497266461343889),(1105,12987084357369814802520),(1106,1139544862251368629),(1107,9298240006267967611082),(1108,1085494517749383337),(1109,466993),(1110,106665178685613),(1111,927843781712404495),(1112,1396179110363332646),(1113,445884953365118986),(1114,2535581007851665260734022372622370),(1115,1753233),(1117,16174743725),(1119,111838108835827811588194388),(1120,8929305058264664907793),(1121,9335137989217176010933),(1122,1085496717980852429),(1123,132506990485703),(1124,132506990485680),(1126,1085496717980950733),(1128,626470506330048875623198916802),(1130,1288072928096919569),(1131,1035951066040360999),(1136,9298244509316563935374),(1137,13651113095330943262770),(1138,1089997561312190569),(1139,113259361722383),(1142,1080966175620202523),(1143,1058470171206344843),(1144,13577366650333306880080),(1145,12322934001327489499150),(1146,1089968428347703312),(1148,1026919682966675598),(1150,873801143859667114),(1152,11812577432),(1153,139104463192244),(1154,120410080764051),(1155,101716571013289),(1156,1134992874514653275),(1157,8265123232005697019962),(1158,224305607147591),(1159,12765583798204147130397),(1160,1135026963334570077),(1161,1135040156668960784),(1163,1058470170803527855),(1165,72846193360509896266252482),(1166,139104597450987),(1167,1053939631262097546),(1168,16913268865),(1169,12349464749),(1170,96768768655499),(1171,76170370064718250629636177),(1172,9298167934925336166493),(1173,76171181775491893016797263),(1175,128657693171867),(1177,13208386729564038815782),(1178,71032804604059206437519502),(1179,8744810635517526139046),(1180,130305752514731),(1181,16175112368),(1183,1135033558256984169),(1184,13355924648408021327914),(1185,8892389113699277291697),(1186,1062978719843836079),(1187,124806650757288),(1188,1135040163111411824),(1189,12349464745),(1190,981896331747737756),(1191,13872528067961144795192),(1192,1058452577610760367),(1193,1842008533760188443),(1194,990912328102273181),(1195,995407130629849244),(1196,9298240006267967250602),(1197,120410617364555),(1198,66195846802871445708161179),(1199,1892504),(1200,1035941169227751463),(1201,35364769946384300396576839),(1204,8486484121854260568154),(1207,126454038126631),(1208,1035926881885814886),(1209,15101018170),(1210,15705317482),(1211,1630433370859986986),(1212,1085495067438088337),(1213,16308977722),(1215,777516413555760094553181634604),(1216,1008919572671488015),(1218,1843414),(1219,9298240005716868702286),(1220,122408351372412926619615298),(1221,123315045737123898500644930),(1222,1842027227001487394),(1225,126454374121488),(1227,1914089222441812010),(1228,12987070839973862924305),(1230,7896143326080037699718),(1231,1058466322915647623),(1232,1085487920612253835),(1233,76473450479738993033724076),(1234,170435509944370),(1237,1753245),(1240,8929151952371149709393),(1243,981886983817609243),(1244,15436324966),(1246,1000289707918863523600560095266),(1249,102264849514512),(1251,10552618553244786483226),(1252,1414199006430904349),(1256,76171182131347190535807123),(1257,1139531116342124698),(1259,72846193301955953345216706),(1260,8486466158036507517062),(1261,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577913,get4 s2577913 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577913 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9be091850703e1 0x56410e819b017a 0x11401187050042 0x30c26e82670f8a) (w 0x2f622f86930dca 0x30e0f886a11339 0xc64167888d0dba 0x57405e845f0042)) (q (w 0x8c38284870902 0xb420acc425008a 0x30a07fc40b01fe 0x8e412188c30086) (w 0x66433684b501fe 0x121c0ae82310d8a 0x1c1424084610042 0x2f421281590046))) (q (q (w 0x1741674043808a 0x90c3d086a10866 0xac447784b501fe 0x8c401080430e06) (w 0x1c142438481017a 0x1dda021c0450046 0x8240e9840d102e 0x115410e405d8086)) (q (w 0x1c14010848500ba 0x116022845f0046 0x1f1425f87b70ad9 0x1761b584dd0bb2) (w 0x17424f84d5102d 0x1140be847d0336 0x10c206845f0d26 0x213a021c0230e0a)))) (q (q (q (w 0x822021c04309ce 0x1c1433681990536 0x12bc3fe40458046 0x10c0718463032a) (w 0xc6a02ec0230e0a 0x11540a38691035a 0x7bc26a84d7007e 0x1140d584a703da)) (q (w 0x8c38286c500ba 0x2192022c0210086 0x254c060405d84e6 0x67c4458312817b) (w 0x30e07b87a503a2 0x14c428c826f02d5 0x12bc38080f70186 0x10d43058693009a))) (q (q (w 0x10c36282590196 0x1c14022870909be 0x18ac0e980210046 0x3dc3b640c38412) (w 0x6ac0f68123104e 0x122407fc1950cda 0x11438484df0086 0x5f401080230e0a)) (q (w 0x1d208dc0c30236 0x30c08d81598322 0x3fa061c0230e0a 0x137c02184890332) (w 0x8c38280450e12 0x1774349817d0042 0x150444881d081ff 0x67c26f80f709ba))))) (q (q (q (q (w 0x46e07f80450e12 0x1c240d5c4df09b9 0x22dc335421d808a 0x876010821d04ce) (w 0x872118c0510edd 0x10c24488270236 0x87619c88fc8237 0x8e60bb87e900cd)) (q (w 0xaac3ca849b0a99 0x5dc00c88b70472 0x30c10e813f02ea 0x1c143628043008a) (w 0x46c34980ff0046 0x1a9432442398042 0x8ec0fa80a50df2 0xb143ca87a10df6))) (q (q (w 0x1c2426f87fb016e 0x64024848705aa 0x87409f817502ee 0x1b1402180450186) (w 0x1a4c07f80230e0a 0x8611c80210236 0x9fa011c1d90fb5 0x10e3f185eb0bf2)) (q (w 0x155a022c22310b5 0x2644438323005e 0x140406085870baa 0xd7c12980930cf2) (w 0x21143f64099867e 0x12bc1f0840a814b 0x138c1cb833e816f 0x3fe25085f08187)))) (q (q (q (w 0x44208dc301101d 0x91421741f58d36 0x1c4c04f86b8843b 0x8e6074887a8447) (w 0x69c342423b8912 0x1340c1876e8487 0x9660668722848b 0x12cc383426f8c76)) (q (w 0xa6e3eb878e84ff 0x2e2155c0c50cb1 0x139433c40b9850a 0x6642a342c58a02) (w 0x1343b942f3832a 0xc0613f873e85fb 0x25a18dc8e508f1 0x6242f040978ea6))) (q (q (w 0xce63f8871c866f 0xd4625282df0e41 0x1ac21bfc0cb0c69 0xf0621183a189ce) (w 0x255a200c00313b1 0x7b40f888590176 0xb3c1d182ac8817 0xaa42f144238eaa)) (q (w 0x7bc211892f09b2 0x12740bc88f90386 0x1ab2211c8ad027e 0x24c17e443189ca) (w 0x10d6065861885fb 0x8e62f1823908c9 0x117e11283110da1 0xc521f7c3ef10fd)))))) (q (q (q (q (q (w 0x13a4040431589c6 0x126e27188a28103 0x25a022c2650089 0x8ac22f40979276) (w 0x9961f688408457 0x552156c7cf0559 0x3bc006415585ee 0x3be270877a801b)) (q (w 0x6a22fc4e30f01 0x139c426401b831a 0x124609f84908947 0x952252c7c710d9) (w 0x137c07f425589ca 0x2e600780b881ff 0xbb200fc4e9003d 0x3a408742218442))) (q (q (w 0xbb627383b4821f 0x1e0ed81d9000d 0x1f4a1dac0cb0c35 0x139447644af901a) (w 0x141e2728616896b 0xdbe1b7848b1281 0x195a245c7cf0fa9 0x139435c451589ca)) (q (w 0x14c642c85e08a33 0x30209cc1390521 0x19a2a3c739136e 0xcfa2a6c0050016) (w 0x1fcc10442dd85ba 0xe2c04c456d89b2 0x78412d83068133 0x84c241848708c2)))) (q (q (q (w 0x38c3e8894a83c3 0xaf447982de84b7 0x10a413c82bc85bf 0xc1e0c6833684f3) (w 0x11e423a82db130d 0x3c407b878c866f 0x165616d86b88aff 0xf1c2ed82d91315)) (q (w 0x72c01e84488bbb 0x12cc010403d846e 0x178e21e82648bc3 0x3a425884ad09a9) (w 0x57634f83a702ba 0x23c22f7c2730579 0x192c4db460b887e 0x192e08982088c93))) (q (q (w 0x10ea335c5bb07f1 0x86609f8219042a 0xd0e1cf834307a5 0xd16422834506e1) (w 0xdc614a829f0851 0x1ad2271c4e30be1 0x16da348c6b707ae 0xf7c21d46938256)) (q (w 0x4d629581348d37 0xc344a080310aad 0x14741608371049a 0x9cc2f783dd07ae) (w 0x161c2fa88630ae2 0x1424167424d8cf2 0xdc602686168583 0x3fa28ec98d129d))))) (q (q (q (q (w 0xdac2c683c508da 0x11ac06585fc878b 0x11dc0dc880a8aaf 0x6d428745fd899e) (w 0x17f421f844d0b3e 0x105c4c589890aae 0x193c39684bd021a 0xe3c25086450c7e)) (q (w 0x17942ec85bd0c3a 0x13942df881306d6 0x17f4226898c821b 0xd3c1e1898b075e) (w 0x16f42ec85e5021a 0x191431f864f06d6 0x2632086c4a109ca 0x18fc327864303fa))) (q (q (w 0x6dc18787e4836b 0x1f9c2e0815109f2 0x16fc40988bf07b2 0x176425f894f0832) (w 0x1f2c2cb857906d6 0xd3c1e1898b1312 0xe3c1c9810d0bda 0x191431f864f1212)) (q (w 0x193425084c509ca 0x167c0db850e821b 0x139425f894f0832 0x80a0dbc44d0942) (w 0x6dc0dc81b503be 0x112c2b085590aa2 0x179c07f8813089a 0x191431f864f0b7e)))) (q (q (q (w 0x176425080ef09ca 0x13941a6834f06d6 0x14820dac10d0c9a 0x4340da836b078a) (w 0x33425084e50c9a 0x180405a410d8c3a 0x4fc4ac8302816b 0x3f41df86f4836b)) (q (w 0xb3207ec74d09c2 0x217c4028407077e 0x37c01c80410ac6 0x7c447a808f01fa) (w 0x1b8445683030d42 0x4fc3a4874d09c2 0xc02020c1b50bd6 0x33431d40df8ede))) (q (q (w 0x37c274826e81fb 0x18643518183009a 0x6a4179889081bf 0x9fc08c873e836f) (w 0x3f439184e7036e 0x1a8c0cf80df0e92 0x3f6065863a81bf 0x5fc27940df81be)) (q (w 0x48c0b5816701e6 0x30404881f109d6 0x1a0c26e87c504ce 0x196427387330dbe) (w 0x32c0628619009a 0x1a8c31d80cd0e46 0x37e06f81b10366 0x3f430c87d710dd))))))) (q (q (q (q (q (q (w 0x37c04786a309ce 0x16dc41340df84de 0x1f34091820902fa 0x37c35181ed0666) (w 0x1d3208cc51b06b2 0xb143a481190356 0x21bc21a411984ce 0x7ba08cc1190d46)) (q (w 0x18ec06f8119011e 0x46605681ee81bf 0xa6a0d5c4e704dd 0x1a8c07e8619009a) (w 0x6ac38a80df0d76 0x14043dc82aa8357 0x139c02b863b0cf2 0x9bc35180df0d76))) (q (q (w 0x7f605c886a836f 0x1d14095804d0625 0x1cd439f85eb03fa 0x1bd406f86bb0d46) (w 0x3f430c81ab036e 0x6ae1f9882681bf 0x139c12c40df81be 0xaf206fc63b01be)) (q (w 0xdec13683830ade 0x22141bc41b78702 0x15d43ac826d0b1a 0x6de0db808f0182) (w 0x4fc48b840b10f5 0x3ec0c6805a8407 0x1eac3dc405b883e 0xb6c06140fb9392)))) (q (q (q (w 0x96602480c0831b 0x121213fc3771105 0xaa155c8c9055a 0x644460427f84fe) (w 0x1472156c0df11ea 0x11042698561093e 0xd3c239843d0886 0x1ccc36f868311ca)) (q (w 0xdac2de85bf0ec6 0x1a3c19f83290706 0x1d140d5873f09ce 0x170c0d588e4858b) (w 0xb163a282c50e9a 0x254407081f90d75 0x42c23784cf02a2 0x37c37087330d06))) (q (q (w 0x25fc0d0859e82a3 0x132c22680410d76 0x58436f868308ee 0x1ea41b585bd01be) (w 0x1d34212846b0be6 0x7e425c815083f3 0x1a3c194836b0bca 0x1b7c4c4852b058a)) (q (w 0x1d3439984e7067e 0x1aec0d0897e82a3 0x109406f81610082 0x13e2020c5f30f52) (w 0x54c2638041075e 0x54423984790996 0x1a0c4c4898b0a56 0x16fc3b187330dbe))))) (q (q (q (q (w 0x139c19f836b0b7a 0xd3c3a682c508d6 0x209a020c4e70d1e 0x16f439986df08a2) (w 0xd3c262842506d6 0xcfc19482c50082 0x18ea020c4e70d1e 0x1f0c1044151818a)) (q (w 0x1d2406f81ab0f2e 0x1962020c63b0082 0x1043a680c302a2 0x1d240d5831a8083) (w 0xdac2de80df0322 0x106020817d09ce 0x8bc20487eb0e7d 0x17c34e82d101e2))) (q (q (w 0xb6c17386f50c32 0x26c20a8c2d501be 0x1d2207ec04101fa 0xb44202848702a2) (w 0x167406f805f02f2 0xab416a84e70b7e 0x1c520a8c0fd0082 0x31432c80951036)) (q (w 0x156c12c808f0e6a 0x121c159806300c2 0x1d24383863b01be 0x3f40a8861905ce) (w 0x140402082d5055a 0xb4a020c4e70cf2 0x37e142824100c6 0x1d6a07ec2b3090d)))) (q (q (q (w 0x212448b8019022a 0x10413740198fb2 0x246c16888668083 0x1e64131816f04be) (w 0xae112802b1086 0x16d208ac47d08f5 0x54c237845309d6 0x24cc0b5876d005e)) (q (w 0x17d43bc84dd0f8a 0x5461eb821d0532 0x18a431986270689 0x1de42c988968343) (w 0x18a417884e50bea 0x6ae1a986330c4e 0x10ac0dc814d0bd1 0x179443184bd099e))) (q (q (w 0xdac2fa83250bb2 0x137c2f680ff0e52 0x99431e843d0942 0x18cc312861f0442) (w 0x7e631a83d70526 0xa9c15484d90c79 0x18e439681ab0942 0x12c402083d703f2)) (q (w 0x21141ab834b0c6a 0x18cc313862905e2 0x684259863706a6 0x18cc313862905e2) (w 0x224c31e41a186a6 0xd2c396849f0942 0x18e4319862706ae 0x12cc31a84b10082)))))) (q (q (q (q (q (w 0x13440ff879a8357 0xd74259810083f3 0x18cc31383530356 0x64411886208203) (w 0x33c2fd820902fa 0x6841a584c103a6 0x137c0d584b30c6a 0x1020d0c1010c7a)) (q (w 0x88625081ab8962 0x406080863d0342 0x1dbc189817f1061 0x18c4312861f00a2) (w 0x255a0bfc0cf0bf6 0x89401e8449028e 0xbdc23380c904ca 0x18840bf86290fda))) (q (q (w 0x137c08086270c66 0x75c31a86370c7a 0x1f6c0e988bb03aa 0x2404157403d83a6) (w 0x12bc2a1417f8322 0x3dc0e8819f0343 0x12fc206817f0c42 0xdac2a085d9007a)) (q (w 0x88431a84df09ba 0x12ec1e9403d8c7a 0x128421e85f10706 0x12c41ef8041128a) (w 0x137c0808627027e 0x9b434d417f8c7a 0x14418982bd0246 0x18a416a83050bf6)))) (q (q (q (w 0x404319815507a6 0xa920aac5f50ae2 0x5f4242811b05ee 0x10f421b81230b6e) (w 0x17940aa8383099a 0xf7c26e836b0f8a 0x18f426f86270c66 0x18f4110817f0c42)) (q (w 0x7e201ec635007a 0x23542fd411b8706 0x32406786290c3a 0x99c2f2811b0fda) (w 0x137c08084dd06d6 0x88401e86230c7a 0x57a01ec4b30c7a 0x161c416411b9136))) (q (q (w 0x231c21e84290b62 0xf5c1d5861d0706 0x18dc13980410c6a 0x12c41ae87b3043e) (w 0x246c1cf862d0c52 0xf431386330202 0x33c2a6857e82ab 0x12dc091877907f6)) (q (w 0x17442d783dd0b0a 0xf5c185831f06d2 0x5541a482730082 0x18d4314821f0c6e) (w 0x18b43d9838306ba 0x40448d84b1073e 0x55601e86270c66 0x5f431080950ee5))))) (q (q (q (q (w 0xddc01580490246 0x8a41688455086e 0x18b430e8155046e 0x246c3d9839f0756) (w 0x189c319803d06ba 0xae25885eb0202 0xf5c139850504f1 0x10431682810c6e)) (q (w 0xb5411384b10bd6 0xc142fd804f0c6a 0xe9c3f6862907a6 0x556080803d0056) (w 0x13c0aa83110949 0xb5411286270c66 0xc142fd87ed0c52 0xf401583a707a6))) (q (q (w 0x9c2015c4b30202 0x123a01ec60b00e6 0x18f4291849f1006 0x1de44098933007a) (w 0x16fc2de85d90bca 0x18dc1eb836b0bea 0x12c402084e50202 0x18e42598635081e)) (q (w 0xb541a1403d8056 0x3dc1ca85370c5a 0x188430e804d0306 0x189c31982030192) (w 0x103c25883df09ca 0xac31c84b30c6a 0x9143104073807a 0x18d401e8073036a)))) (q (q (q (w 0x18e427284b307be 0xf606785fb0056 0x1ce27081ff0a89 0x12409185490521) (w 0x24c3dc80750486 0x33c30e85fb0306 0x99c23c817d0192 0x1041b584dd0b7a)) (q (w 0x12cc31a840f0962 0x139401e862305aa 0x1f7a0aac02b0c72 0x18f43dc87b30092) (w 0x69c26e807304ce 0x24c1e984e50c66 0xf431180c90c3a 0x18e4313810102aa))) (q (q (w 0x18a2039c1ab0056 0x17ec0498073077e 0x139406480cf0c3a 0xac31c803d0c46) (w 0xe141c387ca80e7 0x556095832c8203 0x69c12187e11131 0x16f42c6853482bf)) (q (w 0x23c3c4816682ff 0x18e20fcc86f009a 0x12cc00d420389ca 0x43c0ee811100b6) (w 0x257c31a401b87c2 0x896258802080b7 0x1b2c114c4e706bd 0x916273862e8463)))))))) (q (q (q (q (q (q (q (w 0x1e7a12fc4e70bb5 0x1c7a131c083092e 0xf02132c4e712ea 0xf4315426f82c2) (w 0x7b413181f084f3 0x17dc06682eb0a46 0x99409585190246 0xa0626f863c84c7)) (q (w 0xf2149c921019a 0x12cc3fc403d819a 0x98400b8024854b 0xd5200bc349011a) (w 0x34400b834b0462 0x7041c180bb08c2 0x122c298849906c6 0x8240cc819b0962))) (q (q (w 0x1f3c0f881ed1176 0x94258807e804b 0x98c010803d1242 0x25cc13740258246) (w 0x96132812b004a 0x10ac02083d70ff1 0x135421e84b10966 0x5f40b2852f0156)) (q (w 0xf407b82a4807b 0x70c01283d11242 0x6640ca839b0042 0x1dcc13c8648807b) (w 0x21a406480cd02fa 0x12416888e6811b 0x23402685fa82cb 0x19f2046c0cd0336)))) (q (q (q (w 0x94046423187e2 0x6640ca8231007a 0x1cc010403d8526 0x986067819c811b) (w 0x33c28a82fd0a0d 0x5f401285190192 0x33413c4263807a 0xf601e85f704c6)) (q (w 0x6fc0d7810f0a25 0xf41048161044a 0x236066808c807b 0x7a201ec03d0525) (w 0x43e3e285030542 0x1b02131c2f7059d 0x99610982150f6a 0xe7c34082370c55))) (q (q (w 0xa4c1d480cd0f66 0x9e6066862884df 0xa4c376826504de 0x9be14986ed07da) (w 0x120423088450c55 0x1ef406682f70fda 0x9bc13282790526 0x1ef42598666854b)) (q (w 0xcec26b42ad8fda 0x3343f68269055a 0x99413782a504f2 0x32c12242658526) (w 0x9be27386ca84d3 0xf94128829912c5 0x10ac217848f0926 0x16cc2e9879307fe))))) (q (q (q (q (w 0x3dc1eb810f0b42 0x43e0d385e10ff2 0xe8413cc3330a85 0x940b08489021e) (w 0x99414983d1007a 0x9961128040821f 0x9bc155410f821e 0x240a152c1990533)) (q (w 0xa9414942ad8912 0x2de32580b6854b 0xad40f0826906e5 0x10aa0f0c19901ce) (w 0x3dc1eb816b0b56 0x22a40f080b684d3 0x15c13487f9083e 0xa9421e82250082))) (q (q (w 0xf4408780250332 0x17843fc40b78526 0x9941e8802504d2 0x150c2e583a083c3) (w 0x1fe41eb84d5093e 0xf4401e81610bc2 0xf2c020802502fa 0x78421e81950736)) (q (w 0xa4c05b810f00ae 0x15c0f0843d0556 0x2de087829304de 0x43e10480cd03b9) (w 0x2dc066802b0c55 0x12c44c285f68057 0x229205bc0410056 0x33c28341e1894e)))) (q (q (q (w 0x7a42a5850110de 0x69c2fb8025096a 0x68401580b70a32 0x5842fb80cd0192) (w 0x792012c02b007a 0x822015c1f7034a 0x20fc101403d837e 0x2de07680250c4e)) (q (w 0x87c20e88c70085 0x1ecc118835d11a2 0xf2c301839f0756 0x220448e819b0f06) (w 0x3b4074816108aa 0x98414080b7004a 0x10e14080b702c2 0x10c4104815d0c55))) (q (q (w 0x268a05bc04303ba 0x940b089470916 0x3ac0ca827e82bb 0x10c01280b702ba) (w 0x66413f40438502 0x10c140820301ce 0x113a021c0cd004a 0x160c047837506da)) (q (w 0x8c40a2852f03de 0x5f40ca81990b6e 0x136413f891d0706 0x1fe422a81610f9e) (w 0x9b442181230bc2 0x10c49085f70f3a 0xf2c1ce40b7804a 0x2dc1f585eb04fe)))))) (q (q (q (q (q (w 0x17dc49084550bc2 0xa62012c0250086 0x9403a85f70322 0xe6c01182448087) (w 0x17dc012807508c6 0x52449b40b78086 0x40a0a2c02500ea 0x2ec068401d803a)) (q (w 0x91c16383728177 0x7bc00280770692 0x1f6c04b80bb106a 0x121c03d82250042) (w 0x2ee01280750322 0xfdc0f780a901a1 0x12b42478373033e 0x204c05d84d7093e))) (q (q (w 0x1fe41eb842b0b5a 0x45c020801b00f6 0x44c11284870246 0x71c12d811f120e) (w 0x10c21e80b701ca 0x1f6c49d827f07a2 0x1d42fb826f0322 0x21d200dc4c5004a)) (q (w 0xbdc43980670a9a 0xcd411383d30472 0x249425688550fb2 0x3240678225022e) (w 0x43c08987cf09b2 0x82400d84d7038a 0x80a021c02500ea 0x334104810f038e)))) (q (q (q (w 0x10c00d802500ea 0x1ec2021c20900f2 0x7401f85f9008a 0x2d441487c10842) (w 0x1d408f80210966 0x51200ec1bf004a 0x36400e82f90806 0x9fc2438485023e)) (q (w 0x203406480cf1276 0xf3c1e68209019a 0x10c1cf802500ea 0x6c06682030036) (w 0x6c0668202803b 0x9403a801d0322 0x12432f401b8526 0x9600d84dc803b))) (q (q (w 0x22d2021c01b077d 0x6c447404583ae 0x115c028896080f7 0x2a602b86c080a3) (w 0x239c06580570c51 0x2de24481b0816b 0x12f205dc01b078d 0x6c25f40d18036)) (q (w 0x44e00d84cc81b3 0xf2208bc01b08e9 0x12240d7411f8036 0x5263fa8040828b) (w 0xdaa0aec4890bd5 0x6c2df41958036 0x69600d85f28343 0x17d20d7c01b0cf1))))) (q (q (q (q (w 0x6c34241b18036 0x2162448084837f 0x1020e2c01b0dcd 0x122448941ad835a) (w 0x7762448948838f 0x4420f2c4890dc5 0x25ec02041118912 0x87e00d85448407)) (q (w 0x1dba112c01b0ed9 0x6c2c742318036 0x91600d85d48473 0x21ea123c01b0e19) (w 0x6c428425b8912 0x9a600d877084c3 0x1df2137c4890665 0x12241dd42818036))) (q (q (w 0xa6600d83128527 0x1e7a03fc48900fd 0x6c12142a58912 0x87600d821c8487) (w 0x26202ec01b00b9 0x122424840998036 0xace00d8898855f 0x201a162c01b0b9d)) (q (w 0x6c14d42c78036 0xb3600d85dc8537 0x15b2175c01b066d 0x1a5c02042f18036) (w 0x93600d824c85e7 0x1da16ec01b05b9 0x6c0db40778912 0x54600d8150836f)))) (q (q (q (w 0x226a08dc01b0235 0x6c0aa42fd8036 0x57e00d815e82ab 0x7d200dc01b02fd) (w 0x122413c417f8912 0x1060f0804083eb 0x1e1a0f0c27306dd 0xf5c4cb427981c6)) (q (w 0x1bbc37883018362 0x1744b4842a8607 0x1ad202ec1b110c6 0x24ca182c6b7038a) (w 0x1e4c35a4313881e 0x7c355431b8d6e 0xb1a18fc6b90d62 0x2140d542c7834e))) (q (q (w 0xe242d440858692 0xcce3bc81b0865b 0x123a19ac26f04c9 0x13411841c98392) (w 0x38c09b8290866f 0x13fc1c182f08677 0xc0219fc1b10b52 0xe0c12343438246)) (q (w 0xd1640981a0848f 0x18ca1a5c21912a1 0x10fc1804353818a 0x138c0dc804486af) (w 0xf0c1a683f50b92 0x69439687630f92 0x1b3433a81e50342 0x3ac07387cf0d12))))))) (q (q (q (q (q (q (w 0xfb439882e501da 0x11611a871b05aa 0x25c402281ab0cd9 0x11607680eb01ce) (w 0x19b20f2c3530ca1 0x3ac07380450966 0x30c0f2404581da 0x1f3c34482350e36)) (q (w 0x3b407380eb008a 0x39e0c18336808b 0x3ae3fb85911331 0x1ac439081830d25) (w 0x1f1438f860f0e3a 0x3aa076c0250b52 0x14440e40eb85ce 0x8b2028c225004a))) (q (q (w 0x1141aa4183808a 0x8b602284fc83cb 0x212a11ac04510c1 0x11442b4337808a) (w 0xd5602286d086a7 0x72a1aec0450f5d 0x11447c41cb808a 0xda602284aa86bf)) (q (w 0x275a1b5c0450779 0x114407436d808a 0x196022806486df 0xbba006c0450019) (w 0x11405c42ef808a 0xdce02284228173 0xc1a003c045000d 0x11449a4307808a)))) (q (q (q (w 0x7f602281fc86ef 0x29213fc04504fd 0xd041804045808a 0x1eb4011862e814b) (w 0x8e19a87db075a 0x1ff4148815b0b49 0x1f6c0c883ad0046 0x9e42d240238bc2)) (q (w 0x23f421e834284f3 0xcec13c82650556 0x1f6c2f0871d0046 0x8e38f86cb0322) (w 0x18ba148c17f04c9 0x6b447e8533000e 0x1d8c1fa849f0942 0x1b2c14887250342))) (q (q (w 0x74c38e80230e42 0x6b6103833b040e 0xd041d842078412 0x1c840ca85bd0e3a) (w 0xc4c0e483f48523 0x1274020849f0672 0x1d8c2ce88130522 0x5f40c587ad0342)) (q (w 0x1c840d68923040e 0x178438e871f0046 0x183c02782de8047 0x7ec13b40418dd2) (w 0x19c401582690672 0x6ac38e86b10e32 0x1ee402584b309ea 0x32c326860f0126))))) (q (q (q (q (w 0x1674281862f018a 0x6bc0d080250a02 0x8c35886c90ce2 0x12cc36140238042) (w 0x83c1088852835b 0xbf415d41c9868a 0x83e0d586c2840f 0x45429e42778392)) (q (w 0x9dc353813f128a 0x4560d6820f02ba 0x1afa0e4c1c90d4d 0x251423f8019040e) (w 0xb540ae820d0416 0x6b410781150392 0x3dc19983fe8033 0x82c00c81158d1a))) (q (q (w 0x660d686d30422 0x10a4206843d1055 0x6c42ce886307f2 0x844106820b0342) (w 0x6b436980190dae 0x82c0d686d3022a 0x167444b40198422 0x1b6c108820b0342)) (q (w 0x660d686d30032 0x45602a809d0181 0xa1416983470469 0xdf434580b2835b) (w 0x60c18883528167 0x81e42c80b68393 0x82e30480cb0c51 0x4e2106c2fb0929)))) (q (q (q (w 0x249c3a5413981c6 0x163412f858b0452 0xc4275420f832a 0x4c2108c01900f6) (w 0xd9c10e8429029e 0x2740d280ab07ae 0x93c068414f8032 0x5a068c41307f2)) (q (w 0x50c42140178616 0x4542758100846b 0x1d9c114850105b2 0x46a12fc019035e) (w 0x641e18101049e 0x9de09181be8237 0x22c2148c4b30e09 0x13ac27980f503ae))) (q (q (w 0x7ec0fb87b9005a 0x87c12185010f4a 0x19fc0d381af0342 0x2bc35c808f0e5e) (w 0x6439e80a70cae 0xb7e0d5870483ef 0x1d2a0fbc29103ee 0xe0c18e42fd93a6)) (q (w 0x1d2c3ee837b0e42 0x195c476804f01f6 0x31430b86f30d72 0x21c0cf80cb03ee) (w 0x135414940fb8c72 0xe041368429087a 0x6941eb88631072 0x67c259873d0362)))))) (q (q (q (q (q (w 0x3ec3f7874305be 0x3ee382808703ee 0xbf218ec3170e09 0x1cbc33f88ed02aa) (w 0x69c16380190d72 0x1fbc3a182df00ea 0xbf635c81f7063a 0xb7c07d81c30289)) (q (w 0x224045863881f7 0x22607d831d03ee 0x1404091801d0f71 0x69c14881af037e) (w 0x22447686570d72 0x7617e82df000a 0x1cf41eb87890439 0xe0413687050966))) (q (q (w 0xc743f78743003a 0x1d0a00ec2df03ee 0x12c174408987ae 0x15542758577022a) (w 0x22e00c83850202 0x13c207dc0191065 0x6400041458032 0x6fe00c84f48003)) (q (w 0x11420fbc01909ed 0x641cc42918032 0xba600c87ca85bf 0x13aa17ec0190ac1) (w 0x64277431d8032 0xce600c859e8667 0x16e21a0c0190b89 0x6409843438032)))) (q (q (q (w 0xd1600c89528263 0x79a197c019065d 0x6429241e78032 0xde600c839086a7) (w 0x8e2051c0190145 0x6417642398032 0x2f600c80bc85db 0xb3204cc0190131)) (q (w 0x6412642cd8032 0x54600c8150849b 0x552080c0190201 0x1842ae40198032) (w 0xe1623584a282ab 0xe1e0078287066d 0xa1c11f803f0cbd 0x3c19b80610006))) (q (q (w 0xcda1c7c061050e 0x1974007840900d6 0xc030838f09da 0x20644c24061850e) (w 0x3c293836f06ba 0x7c4076406b850e 0x1641b682cb05aa 0x57405c83110076)) (q (w 0xdf41c1800f0966 0xe1c03582870292 0xe041a3806100ea 0xa2201dc021050e) (w 0xe401f82870d36 0x714309403f8076 0x1404437861508ae 0x13b411781ab035e))))) (q (q (q (q (w 0xa1c00189a105a6 0xfc01d8039011e 0x1812001c06100ea 0x14044378615058e) (w 0x99402cc075035e 0xfc01d80b1011e 0x6ac200406b80c2 0x24340e240b98076)) (q (w 0x3dc076c1f70822 0x1ae435a86610636 0x32c31b4149858e 0x6842ce81490513) (w 0xa415a806b0172 0xc0308075011e 0xe01d80b1007e 0xa1c001823f0041))) (q (q (w 0xba2001c03b0072 0x12841fa4039863a 0xfe18e84f28077 0x1e82030c2db036d) (w 0x544180406b8966 0xa6405480748173 0x202414c414980ea 0x154c10981230292)) (q (w 0x36c10a807500d6 0x5460d587a08293 0x1404060808f0f21 0xd9c28541b7835e) (w 0xf5c047821d03de 0x204c10c855f0182 0x6bc0d086a90a02 0x544091866f0536)))) (q (q (q (w 0x36c0a4806b0aa6 0x1b0440480db036e 0x8fe06d82150426 0x63c0bc864b0205) (w 0x8fc02786070092 0x40e06d806b0292 0xa1e3dd83a50f15 0x6da14dc08f0181)) (q (w 0x542081c0db0206 0x9cc091821d07ae 0x157c11f806b0aa6 0x19bc0a480db0432) (w 0x90c0a8406b8206 0x19bc0358663013e 0x402035c1230206 0xd3c01c40db863a))) (q (q (w 0x47c14a802f061a 0x304443890f0176 0xe2c28085870f46 0x5d40e989a48073) (w 0x152c0f481230412 0x16a2080c1a70a7e 0x15cc16b82bd052e 0x22c13a4149835e)) (q (w 0x93c06d408b8182 0x36e08a83650576 0x22a0a8c38901fd 0x140416b82d905b6) (w 0x1fba045c1af0b0e 0x18ba053c317014e 0xfa4279407380e6 0x494094848f063a))))))))) (q (q (q (q (q (q (q (q (w 0x6de45980d5034e 0x15920f4c35301c1 0x43432b423f8666 0x8042f3410d8cb6) (w 0x9ce1cb80fe8403 0x1d20b9c17300e9 0x12a4099405f80be 0xc740df84f30a56)) (q (w 0x9a4015802d03f6 0x69c3dc80930486 0xce40eb80d883f7 0xd3c1a6823904ba) (w 0x117c061883b072e 0x1764395867b0942 0xe5c10081950bca 0x822100c7470f7e))) (q (q (w 0x56c3e6811100ca 0x1d0a088c2ad04b6 0x7e400d80750322 0x824065817d0c2a) (w 0x7ec35b811103b2 0x1cac33d80c50caa 0x140c2a082670f8a 0x6ac1008195004a)) (q (w 0x87200dc6370e06 0x1d2088c0310066 0x4dc03a41f9915a 0x7ee1d2864c826f) (w 0x4e20b8c17100e9 0x1d943854139830e 0x6260c4833a830f 0x5aa100c2e50ecd)))) (q (q (q (w 0x55212ec0d501a6 0xe4c08f415580c6 0x6fc295427585ae 0x6fc2cb41338266) (w 0xdec185849307b2 0x21f214ac4250706 0xb3214bc3e507ce 0x9d426182fd069a)) (q (w 0xaf602e83028577 0x722166c04f076d 0xd3414841c98892 0xb6c00f88950986) (w 0x20840104297852e 0xc00e81550aba 0xd3c11c401d850a 0xe24196858b069a))) (q (q (w 0x198a0aac1950bca 0xe00180a701be 0x47c05d82530471 0xb6c06d8894814f) (w 0x36e0e582d08177 0x37e3ee89d30c99 0x60a08fc39f03f5 0x98a0fdc2ef0fbe)) (q (w 0x8e617b88e10a12 0x86e10d829d0521 0x1bcc33f872f0115 0x1aaa045c35b0446) (w 0x45418e42538b2a 0x1d9c2d485010236 0x1aac12986b7035e 0xdf208ac6b30cc2))))) (q (q (q (q (w 0x55c13f4263914e 0x1a1a0abc8431346 0x35406b867b0ed6 0xa46011807481af) (w 0x187a14ec0cb0c45 0x187216bc63f018a 0x18f4318861f065e 0xbbe24f82b285b3)) (q (w 0x136200dc01b0e3d 0x1d5c4c94303874a 0x24c2cd80f70ca6 0x6c09582c70542) (w 0xc362f080250f8a 0xe94181897706f9 0x1d418682648623 0xc5e4dc87fe861b))) (q (q (w 0xc9c187432f8bc2 0xf5c19bc493091e 0x204c1a1857d065e 0x35c0d3809f0342) (w 0x68440981a70526 0xcbe00d82650bc2 0xf5c3a089b90b11 0x4bc000857b066e)) (q (w 0x9a40d3824301aa 0x68440983610356 0x88407743398042 0x1c3c3a0873d0712) (w 0x6f420a84f281df 0x4bc247831d07d2 0x69c12183d7029a 0x684409859d04d2)))) (q (q (q (w 0x35e00d80d70356 0x6ac16a82cf0115 0x1c4c43c832d04da 0xce407780d70e96) (w 0xcbc06080210092 0x140418680230036 0x22e2f081af0b0e 0x119417880c51019)) (q (w 0x31c1be82a90eea 0x1cf43ff83a50606 0x23c2f081950b7a 0xa7c236866a81af) (w 0xe0c21485a9112a 0xe041bd824b04da 0xc2c1f4832706aa 0x69c1eb8493091e))) (q (q (w 0x204c2ce81950b1a 0x9940d280ab0342 0x248a110c08f050e 0x119407480e309f6) (w 0xe94181837d0552 0x23c06b822111da 0x127c0e983f481af 0x2041c184d705e2)) (q (w 0x1924063860d05ce 0x27c06b87690446 0x6542ec85bd0b1a 0x41c08b40d78bc2) (w 0x13cc0eb84191162 0x18d406286530056 0xf8c1eb84270e7a 0xc74000857b066e)))))) (q (q (q (q (q (w 0x90c0a680d5025e 0xd840d58269034e 0x204c3d281950b7a 0x8401285030342) (w 0x18d404c87a68057 0x26639386770e1e 0x15ec1028039066d 0x41f481bd0a9e)) (q (w 0x354097848f063a 0x69c12183d7029a 0x6bc0d0881304d2 0x8401580990356) (w 0x178404584c501ae 0xae18680230036 0xa1437782951129 0x23c0ae81a704c6))) (q (q (w 0x163439e86770136 0xe60d08813032a 0x22e26b830b05dd 0x69c01c83a513a6) (w 0x1da43ff808f04ca 0xac2f0871d0bc2 0x57c264863c8073 0x78c06282c50706)) (q (w 0x9428181a70246 0x4e42348093021a 0x5740478263050a 0x18b204cc02b0bc2) (w 0x26406bc649018a 0x16a204cc265013e 0xba4083c2e10436 0x7341fa82550656)))) (q (q (q (w 0x8cc19b87eb07c6 0xc741a185670afa 0x27c20782970ea2 0x16f42c684c50136) (w 0x204c2ce81950bb2 0x45e21281a70342 0xdf4288826d0599 0xe9418186f3018e)) (q (w 0x92c08b88ed003a 0x1094010822b0306 0x1e440d785730072 0x57404c8283011e) (w 0x18b200ec02b0bc2 0xe0c03c801103b6 0x18341738081067e 0x741118649018e))) (q (q (w 0x163404f85e10272 0x9940158099032a 0xa1406380408023 0x1c84047826304da) (w 0x37a00ec0930c9a 0x69c00e811f0116 0x15cc049808f02ba 0x440c38265035e)) (q (w 0x4ca008c02b0bc2 0x90c06a802d029a 0x7628080c104d2 0xac0b08425035e) (w 0x22ca008c2650022 0x22c4092810903aa 0xf6407b82990462 0xd0c2cc857d066e))))) (q (q (q (q (w 0x109404d80bf04ba 0xd8401287c51026 0x6843d281a70056 0x82a016c01100ea) (w 0x7f4016807b10de 0x6bc28080750056 0xae2f0815d0022 0x39c30680cb0c59)) (q (w 0x1d404f87690446 0x12a4279402d8bc2 0x6e425481b68073 0x14c09281631162) (w 0xb406082690486 0x140403a81a70056 0x68440987a5035e 0x802008c2650022))) (q (q (w 0xf5c18b402b869e 0xb5c1a1857d066e 0x27c04981a70bc2 0xb600d81a11026) (w 0x304024827702ed 0x69c01681010a02 0xb613280110322 0x1ffc00c83110e81)) (q (w 0x34c40880f70e4e 0x69c047809f0542 0x943e2812b058e 0x662f081a50156) (w 0x6c016807504ca 0x1c123837c805b 0x5e40ba80671272 0x1f6c0e988b101e2)))) (q (q (q (w 0xa2c13f822d1046 0x8406b8191119a 0x23c01681390022 0x1e940ca858d013e) (w 0x1e2f0815d0342 0x69c06380cb05b1 0x644016800704fe 0x8b2003c2650022)) (q (w 0x23343c882850392 0x109400e81008083 0x440c88161005a 0x1e1328007003b) (w 0xc3c19183250451 0x42407081bb0566 0xa6411888b1024a 0xcdc1f183d901ee))) (q (q (w 0xd0c0df85990afa 0x27c0d380bf04ba 0x68440987a50136 0x1d421280250f8a) (w 0x66c308803880cf 0x22c40e981b90412 0x21bc060831d02c6 0x1e9406a8129024a)) (q (w 0x68412182690a02 0x4403a81a7035e 0x994016800700ce 0x8c00c8074800f) (w 0x31431740198036 0x8e00380930c9a 0x7fc417401d803a 0x55c392821f0c5e))))))) (q (q (q (q (q (q (w 0x69c00c8023003a 0x1784003801102ba 0x93c1bc400784ca 0xc7c44a80a3057e) (w 0x1acc355811504a6 0x15cc0ca858d0d62 0x7dc05f86b9035e 0x198435b86910222)) (q (w 0x24cc12882328023 0x6635b86b5060a 0x73c249814f066d 0x159400882b50032) (w 0x198400083330af6 0x684409859d0d6a 0x178435b86910222 0x80a000c161000e))) (q (q (w 0x60008011800e 0x6635580431385 0x7635b83130d69 0x6cc18081bf1379) (w 0x14ec1af81230052 0x3c407a817902f6 0x1ad433086b3003a 0x1ae40d0859d0d6e)) (q (w 0x140400080c10092 0x80c2f08007035e 0x8fc1194001800e 0x39c14e8604803b) (w 0x403a85e10d6a 0x162000c0070d72 0xad4158801d013a 0xf0c2f740238cc2)))) (q (q (q (w 0x1aac457825f049a 0x1ac433086b30046 0x40d785730d6e 0xc14128840d02c2) (w 0x167418d86b501ee 0x1c2f080110342 0x7408880588047 0x1adc33082b50562)) (q (w 0x94420681610d22 0xc6c35a80f7060a 0xa62f081a10b3a 0x14e40c2837905b9) (w 0x84408580a303ee 0xa641188111024e 0xa435588af00f6 0xc6c18282510046))) (q (q (w 0x1ad433086b301ee 0x6842ce86b70d62 0x44348800108d6 0x1af2011c0070bc2) (w 0xbfc16a83350186 0xd40fb402985f2 0x16a4180842906f2 0x121c24182d5087a)) (q (w 0xc144998251081a 0x314321802901e2 0x188c01180750322 0x1ac435a86610d66) (w 0x2ac0d0859d0d6e 0x443488001034a 0x4d2000c0070bc2 0x8c4018814b037e))))) (q (q (q (q (w 0xba2011c0bf0532 0x1abc19082450056 0xbd418e81fd03f6 0x3040248053115e) (w 0x58407386050046 0x1ad433086b30d52 0x57400084250d62 0x6bc28086b90022)) (q (w 0xa600380210bc2 0x1674015801d0fd5 0xc321402d8342 0x27404880038d5e) (w 0x1ad433082b5005a 0x8435c85e10d62 0x40148075000e 0xcc0fb81e68063))) (q (q (w 0x23cc0a480bb0652 0xc4355831f112a 0x1ad433086b3017e 0x1ae400084250d62) (w 0x15cc28081950b1a 0xc600385e1035e 0xad4016804b1385 0x1ae435886b50cc2)) (q (w 0x140401880c10c46 0x642f08007035e 0x6600386230062 0xb60ca85bd020d) (w 0x19841a2809d0005 0x5e40c786048007 0x304024804b0063 0xba417e831d0006)))) (q (q (q (w 0x95419584a1005a 0x198435982610056 0x4421286b10d6a 0x14040ca85d90d72) (w 0x1d401085e1035e 0x73407880010052 0x23ca001c0070032 0xb602a80c10066)) (q (w 0x2ec479814904f9 0xb40ca858d017e 0xce0d785010ae6 0x30402180490061) (w 0xb40a2856b0066 0x3c400186ab063e 0x1acc01480750032 0x421286b10cc2))) (q (q (w 0x6bc2b985010d72 0x23c0204003800e 0x2ca00cc0c10a8e 0x16a41c1890b050a) (w 0x5dc07e814105aa 0x64406280190092 0xc008815d0d62 0x17840d785010002)) (q (w 0x6600386230042 0x91443c805304f5 0x8c35786bd0182 0x6403a81fd02ae) (w 0x1ac435a8661056a 0x440ae8001084a 0x6bc2c385010006 0x1af2008c0070bc2)))))) (q (q (q (q (q (w 0x1acc05e827f0576 0x270a00cc6430cc2 0x6440628019009e 0x163400180010d62) (w 0x188c0d78501032a 0xe00380110d56 0xc03a802300f5 0x1ad433080110d56)) (q (w 0x421280070bc2 0x1f6c03a4001811a 0x1e1c185a88007 0x115c2cd89990e81) (w 0xd34053401181ee 0x1bbc2b488e28033 0xb6061863c8053 0x124c185895b0439))) (q (q (w 0x1d2018c1a11026 0x4fc03a4033831e 0xe60318074806b 0x1d2020c1610ebd) (w 0x5840a3404382ea 0x16609e80748097 0x1a2031c18b00e9 0x5bc03a406782c2)) (q (w 0x22e0b6807480d3 0x1d2048c54900e9 0x1a6403a409391fa 0x26e28f80748133) (w 0x1d204ec19300e9 0xee403a409f92ba 0x29e0b0819c8147 0x1d2006c00d00e9)))) (q (q (q (w 0x58448f40ab855e 0x2ee07c80748167 0x1d205fc37300e9 0x6d403a40d3860e) (w 0x35e0b081f481ab 0x1d206fc21900e9 0x5842a140f981fa 0x406299807481fb)) (q (w 0x1d2083c18900e9 0xd2c03a4109902a 0xfa41f1848e80eb 0x226044873c822b) (w 0xb3c11783fd0631 0x1d8206dc1cb01b6 0x77c0004117888e 0x414d81f0823f))) (q (q (w 0xd40848049024b 0x81c0f641298002 0x4a400281f106ea 0x57401a843b01aa) (w 0x99401282670002 0xcfc4e386f28253 0xcc04580bf06a2 0x7bc104808f00d2)) (q (w 0xa4409b80ab02fe 0xa9424e408b8002 0x22c11d81ed0d42 0x2f41bc40ab8002) (w 0x2aa05fc8950572 0x4a4095c02504ce 0xe0c1368954825f 0x1d0421f80ff085a))))) (q (q (q (q (w 0x67c149803107ae 0x6c443180ad0232 0x3fe00081a11026 0xb4c29680390205) (w 0x87444b826d045e 0x48c0d8877907ae 0x9ca01cc00100b2 0x8401c8741087e)) (q (w 0x111c06885c68073 0xc5420a81a3088a 0x224149830103ba 0x43401c873d0e96) (w 0x163400d829101fe 0x6c43bc81950bb2 0xe609181a11026 0x225c1f38687017d))) (q (q (w 0xc041ab84db043a 0x99c0ca858d07ae 0x6c44318779004a 0x63437740bf8056) (w 0x2fe05f81198e82 0x30c10e82b70179 0x1bcc3a580890576 0x163405f867f0e5e)) (q (w 0x2f60128267032a 0x6c14880ff021a 0x1c7201cc0390246 0x5f41c240a5814a) (w 0x3c43c6804300be 0x190408640438626 0x1d0421f84a11076 0xa4a02fc0010086)))) (q (q (q (w 0x17942de805f103e 0x204c0d88779032a 0x202fc0010342 0x44409840bf8c82) (w 0x52c0b980490182 0xc4c17580f102fa 0x6542de83d7081e 0x6c43bc802504ce)) (q (w 0x44605e8119023e 0x20ec08bc34d022d 0x130c18a84150346 0x22414981dd04ea) (w 0x444379873d0e96 0x1de40ca85e50b1a 0x4460d088130362 0xa4402f80bf021a))) (q (q (w 0x4a409780390036 0x17e0f880008073 0x2052c0a50e3d 0x4ec00040bf8352) (w 0x4a60a180008233 0x201ac0350001 0x2bc00040b18162 0x2b60568000815f)) (q (w 0x2097c1eb0001 0x7cc000413183da 0x4d60f780008267 0x209bc1370001) (w 0x1f34000405980b2 0x4ee41480008273 0x209ec5290001 0x1a84000413f90ba)))))))) (q (q (q (q (q (q (w 0x24e04980008283 0x204cc0990001 0x1f04000409b8136 0x5164a680008287) (w 0x20a3c9050001 0xda4000409f813e 0x1fe03f80008293 0x20a5c25b0001)) (q (w 0xd8c000414d82e2 0x55e0fc8000829f 0x20afc45d0001 0x116400041618492) (w 0x5b6205800082c7 0x20b7c2f30001 0x35c00040d581aa 0x37e06f800081af))) (q (q (w 0x207ec0fd0001 0x41c00041018202 0x4260848000820f 0x20b8c2350001) (w 0x47c011400180ea 0x36048800c8047 0x169201cc03904c9 0x21403c407582b2)) (q (w 0x8f40ac80031002 0x16405781031186 0x2ea03cc039106e 0x1e41b5809184b2) (w 0x941338039020e 0x23c02c80af0206 0x94133809080f3 0xe4083807900ea)))) (q (q (q (w 0x23c02c80af0206 0x1d61328135006a 0xd2416482c301f1 0xa3c0698021012e) (w 0x21c05f8147027e 0x4bc02c80390202 0x2da03cc03500ea 0x1d403c80050146)) (q (w 0x27a03ac2650072 0x1d401c805f02b2 0x1d60a6812a8073 0x16e02d83570c79) (w 0xed402d4079818a 0x1e448882710102 0x2940ca85e50b1a 0x67c14981230036))) (q (q (w 0x3540d08813026a 0x186a03cc03902ba 0x1e2040c58104e2 0x76c1b5407980ea) (w 0x16c31c408783b2 0x1d0202dc123010e 0xe14040870f01d6 0x3441718116810f)) (q (w 0x714107832d01ea 0x185c044874b0602 0x21c39e871303ba 0xdac34a81b3045e) (w 0x5f4019806300d2 0x16f400d805b0412 0x1de40ca85e50bb2 0x29402c81370362))))) (q (q (q (q (w 0xce0ae80d50246 0x1c3c3a0843f02a1 0xb7c4ed874080b3 0x1741a682a3087e) (w 0xa400f88950056 0x6542c68293022a 0x68440981b110c6 0x31406382808053)) (q (w 0x10c02c405b821a 0xa4c0cf81328087 0x35400d82910086 0x1de40ca85bd02ba) (w 0x1660d088130362 0x6542c6811100b5 0xa440ae80d500b7 0x1640ae80d50036))) (q (q (w 0x99401c807500f2 0xcc01a812a80b3 0x52a019c2650072 0x57406a843b02da) (w 0x162c19185ba80bb 0x34424681cf07fe 0xa4c044874b048a 0x1cbc39e871303ba)) (q (w 0x23c00d80ab0086 0x16f40128267056a 0x6c43bc81950bb2 0xcc02e81a11026) (w 0x32021c03900b2 0x99c0b7815704b2 0x1640478043004a 0xc4c389400d8066)))) (q (q (q (w 0xa407781cf03c2 0xaf405e8021130e 0x164047808b0036 0x6bc2c3802504ce) (w 0xe40d888630ef2 0xa601a8123001a 0x16a019c83d0131 0x94133801b0156)) (q (w 0x340ae80330052 0x36132803900b2 0x2140d582070261 0x4240f280050482) (w 0x12414880350872 0x18bc13380c10042 0x352014c08f004a 0xa4010829107be))) (q (q (w 0x26a014c00d00b2 0x3041fd804901e2 0x940d882670ef2 0x23c148803307aa) (w 0xa4390875d0e3a 0x3601c8059001a 0x600681590001 0x10f409183010c69)) (q (w 0x82415580930272 0x41c0ac82650036 0xa014c00d0002 0x34083815904f2) (w 0x604680010052 0x1c3c38b83570e21 0xf405b40038e26 0x2bc0588552801b)))))) (q (q (q (q (q (w 0x62f080008053 0x16a430e838b0c59 0xbf405080d88067 0xb84172818108e2) (w 0x5ac0c1859b0642 0x12411b825d02ce 0xcc16a82cf0596 0x65c317820903a6)) (q (w 0x41401080cb018e 0x6c41ac81950bb2 0x40d08813022a 0xd40208308806b) (w 0x23401081230002 0xf6a01ac147000a 0x11c1048033023a 0x32c06381970c5e))) (q (q (w 0x166c3ab84568067 0x6c41ac88e702d6 0xe406780328073 0x116c0a3803500ce) (w 0xfbc0ad804b0866 0x140918001055a 0x4d40cf80b70016 0xce05b8134800b)) (q (w 0x5ac026808106e1 0x1e8c052801b0022 0xd640ca85e5035e 0xbb201ac0030362) (w 0x31c086862d0c3e 0x67c08a80cb0c5e 0x33c0d08813026a 0x235a01ec15d13a2)))) (q (q (q (w 0x742008c8110022 0x1e8c00882251156 0x67c0d087a5035e 0x274401e808d026a) (w 0x1d02008c12302ba 0xc449483d704e2 0xa4c0ca85e501fe 0xc600d81a11026)) (q (w 0xe3417682710d0d 0x29400d80310006 0xa4c08a81950bca 0x33c08681a11026) (w 0x4d40cf8077018e 0x67c018403d8246 0x43c01a8135027a 0x2cc02580e3007a))) (q (q (w 0x4019800b0022 0x191a008c0050246 0xb6162802d1256 0xb438e89810531) (w 0x4067810d0196 0x48c0638038805b 0x48c01680388063 0x400280110062)) (q (w 0x24fc3c9400580be 0x302008c7410e8e 0x2c02540238046 0x9bc03280b704fe) (w 0x14000805f026a 0x31c01380368017 0xbec44e82b1041a 0x9e37b861b0196))))) (q (w 0x22740a48121006d 0xb6063897905f6 0x18340aa808d0c1d 0x10942358377005a) (w 0xddc0168611038e 0x1340be8027016a 0xa642db804900ae 0x9e00081b106b2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1589294),(1,623994323983120710564492034090),(2,8855473089959588741235),(3,14831853648),(5,9335088435876037083251),(6,98418103042163),(8,886441239089080121053584171055),(10,107212048482320),(11,534855083523247073059648176211),(12,63145469517484062153582066820149117017),(13,15705309290),(14,351320358118506506),(15,62128917250127),(16,214),(17,10552015048350368022542),(18,432),(19,343044673616577621476331948504580411416618),(20,1035948321221427302),(21,7584096329),(22,596752993030485081008647577742),(29,13872514556612506869816),(31,3689583026114474033162),(34,72846082657524706488975554),(40,8486430094597690875946),(47,1392794),(48,8080619722335448588302),(50,132503232192683),(53,94018043199622),(56,82215848109282772222312456),(57,14429651040),(61,5301985306),(63,12416532595),(68,8855491124144945102947),(70,225),(78,1085460978416599086),(82,623994323983120713863026966570),(83,1080963428250681391),(84,113262784274447),(86,14698127515),(90,13824811023),(91,98968060182643),(92,307043890308155357140560953378),(95,12148170899),(96,19193348110),(97,68725986951197),(107,9335137997462036176943),(108,206715971502136),(109,59488064575352934451744788000841457702),(110,873796743799586950),(111,15772180526),(112,14905419600110310195234),(115,62129319567377),(118,2332756911211460549556515652255754),(125,3948053620327037886504),(126,128654807236655),(137,1711436585663037532),(140,15772000427),(141,960673812940915499691307376719),(146,19194527758),(148,15771984011),(151,12013887643),(152,1458346),(154,1458330),(156,139100637462681),(157,12416622746),(160,1392787),(161,12416622762),(162,119860391919772),(165,12080988275),(167,139104060088490),(168,563013182588461147),(174,15436898419),(175,139103993348269),(176,1058470171877130396),(177,132506923581613),(178,936857583808274447),(184,1139543212648317067),(193,116561924391106),(202,413),(208,420),(214,9335110967620418527374),(215,428),(216,424),(223,27179368458),(226,517972787932479526),(229,1085484072456282306),(242,977399330331181209),(244,30225064163442769587879951),(251,27447803914),(259,1139531664017473651),(261,13825064976),(270,58830449360938),(274,26391433527334),(278,9298217479472999424154),(280,56628070440974),(281,179225630408775),(284,76171219020333937753448590),(302,166029410197518),(306,114),(307,3547423),(309,1085482423054205080),(312,14020088509202183315548),(319,139104396075184),(324,15704662122),(326,995415378242396298),(332,56628003291150),(345,63779392602162),(352,623994626214575608730402488462),(374,3689785713936698720285),(384,517973337956999210),(391,185823505580115),(393,13208386732862775025702),(398,26105626634),(408,196820165517347),(416,222657211809819),(427,4612203994514123972650),(428,3481903),(437,98967590625448),(440,1080943082922696719),(443,8670956116774357254286),(447,15436226662),(465,130307833077937),(473,1135028616763613340),(522,196819494387753),(525,13282160193960348811304),(564,9298240006267967209642),(586,968388282986668167),(589,1585335794821455960),(640,3514655),(646,3514641),(686,1080944184179867760),(697,3514703),(700,3187027),(724,6510313552),(731,1360143715536330794),(742,1612345298024710191),(747,76171219020333936612573384),(751,11812544665),(752,231),(753,1085493967993765997),(758,68727194976312),(759,12322906976431257542670),(825,1507377),(939,1360149213027319825),(940,3383583),(956,3481959),(969,13208386729564038815791),(974,1139543212648317130),(978,3449143),(989,14765744323),(996,3416445),(1010,1666400589322010674),(1013,1612350795918393382),(1033,3449203),(1051,15436791923),(1052,3416435),(1054,129207784136843),(1057,1139543212648317098),(1073,3481963),(1079,157233317101585),(1080,1058470171944542378),(1102,1085497266461343889),(1106,1139544862251368629),(1122,1085496717980852429),(1123,132506990485703),(1136,9298244509316563935374),(1166,139104597450987),(1175,128657693171867),(1185,8892389113699277291697),(1207,126454038126631),(1208,1035926881885814886),(1231,1058466322915647623),(1237,1753245),(1244,15436324966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577913 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x9c018c12300bd 0x1bc038402782c6 0x184c20680c300da 0x32c06c871d0ca6) (w 0x25bc0e680cd018a 0x6bc286816702d6 0x6c41ac81950bb2 0x184c1bb802c8067)) (q (w 0x12402b804d0dde 0xb64b881990002 0x128401680310065 0x58c00080270e82) (w 0x1441b800b02ba 0x140412e8022804f 0x8e0d88359035e 0xb60d181d503a1))) (q (q (w 0x2e40968127007d 0x1cdc3a383d7082a 0xb40d887790d0e 0xce0d087a501ee) (w 0x6fc20a83e501c1 0x4b409383d70f26 0xd6412e82990046 0x3dc01681b10ef2)) (q (w 0x4d201ac1a10f4a 0x6c1eb848f033e 0xde0d088130472 0x8940a9866903d1) (w 0xf5c20a80fb0602 0x15c01b86f10dd6 0xcc25080350092 0x1e940d88779005a)))) (q (q (q (w 0xce00080f70342 0x169c2bc8341061d 0xc8c12b841b0b46 0x73c2f680d90566) (w 0x6542ec80f3039a 0x42c06c40358942 0x5a40b580fb03ae 0x14040608035005a)) (q (w 0xd640ca85d9035e 0x19dc0d087a50362 0xb6250873b0e4e 0x184c47082fb0581) (w 0x12402b804d0dde 0x40198741005a 0xbc01f402d88d6 0xa64180821d088e))) (q (q (w 0x14013802c805f 0x3ec01740058016 0x1f424a80b48017 0x8240be80a702ce) (w 0x16da013c1230042 0xb60d883590ce6 0x4a405f802701b9 0x1402f813b026a)) (q (w 0x9e00081b106b2 0x3a407e81c31149 0xd5c1448614805f 0x1de400880e70062) (w 0x2a008c02f0362 0x1d2c0448743082a 0x6cc008867f0e5e 0x2e01781b10ef2))))) (q (q (q (q (w 0xc0a880cf0149 0x10b4309826d06fa 0x6c443183590eae 0x1cec1388383087e) (w 0x6542f2873d0e82 0xe017800b0062 0xa005c2510039 0xe0028001004e)) (q (w 0x59a008c0f70449 0x1f92013c1b106b2 0x18d441c81e5002e 0x184c000886f0a2e) (w 0x2544dc8652802f 0x20dc116870f002e 0x443a08135033e 0x5f40cd8051118a))) (q (q (w 0x7040e1800d123a 0x4d409d8123017e 0x3940ae800100be 0xb3a00bc003000a) (w 0xce44e82fb0866 0x5f401ac13b0411 0x4b4079803e806f 0xd640138169024e)) (q (w 0x66c01a40398362 0x6cc01c804d0c26 0x1cec01b87270cee 0x400b8003000a) (w 0xdc01880108007 0xe00080050006 0xa41428943133d 0x8240ec826a800b)))) (q (q (q (w 0x2b40148005133e 0xe2400c849a800b 0x1d642c685170f92 0xecc2f18112802f) (w 0x11406482f70706 0x145c3e480170e3a 0x1d04393846b084a 0xdfc30940178e1e)) (q (w 0x5c014c86f0033 0x8425080050002 0x1d0403d86ef118a 0xc047815d0002) (w 0x58412089aa800b 0x66c23f887102ca 0x50406e8209016a 0x48c21b81310286))) (q (q (w 0xc41e80110462 0x17ea00bc00102ba 0x1ec02686290066 0x48c14c80318092) (w 0x5f4104807f03b2 0x23c0008005002e 0x177c01840058006 0x58c0a5806506d6)) (q (w 0x1404060815d000a 0xc0478001035e 0x18e401d863c800b 0xb200bc1d303b2) (w 0x5c07484690246 0x6542ec815d0032 0x140d7850110de 0x5e0008003011e)))))) (q (q (q (q (q (w 0x74c0ed803b0c71 0x5f410481db0c7a 0x48c08c836b0022 0x640ca85d90296) (w 0x6bc280886f002e 0x4001808f000a 0xb440248026800b 0x5f40c181cb118e)) (q (w 0xdd4153828d067a 0x48c26c84d504fe 0x210c22a81710f3a 0x183a00bc15d0002) (w 0x1fac06682330056 0x1de400083710bf6 0x31c0a240278362 0x18c4176402b8876))) (q (q (w 0x31c039862d0c3a 0x440be82090272 0x159c013802b0246 0x6407b805303ee) (w 0x3040248021035a 0x1404437815d02be 0x23c03d8017035e 0x4600080050006)) (q (w 0x6400883310cfd 0x140443781b10ef2 0x23c0008017035e 0x21bc10580050006) (w 0x403d81af0a02 0xa2002c003011e 0x23c00081af0a02 0x17fc209801c8023)))) (q (q (q (w 0x6c17d8793038a 0x238407b82390bae 0x6c43bc80db044e 0x1e4a00bc00101ee) (w 0x3dc30a85ff01da 0x173400583fa8037 0x6c43bc867f0112 0xc4c31b401d81ee)) (q (w 0x5c00e801b0196 0x21bc03d81b10ef2 0x140406080530092 0x4407b808f035e) (w 0x5e0008003000a 0x19a43c9800b0389 0x4407b80170de2 0x14c03d81b10ef2))) (q (q (w 0x140d785010182 0x2e0008003011e 0x24bc1d182cf0169 0x2dc103800d029e) (w 0x12406b8083025e 0x18dc30f80b8801b 0x6c0a580cb0246 0x1de4006801d005e)) (q (w 0x3dc02984c50362 0x21bc03d80c10032 0x40128267011e 0x178400280030016) (w 0xe004800184ca 0x2002c2170001 0x3c00040098426 0x3600980008017))))) (q (q (q (w 0x2007c2150001 0x1b3c00040118cca 0xc006806a8027 0x18436540178016) (w 0x8a002c001000a 0xb6c0d785730bde 0x1b0436580050d8e 0x42f086d50aba)) (q (w 0x6600680030016 0x407380cf0029 0x157405480190006 0x2c00085e10daa) (w 0x1b1a00cc00d0006 0x1b2c16d80050bde 0x1c3dd40058002 0x46a003c0010d96))) (q (q (w 0x1b1c00f85a9063a 0x15cc0028055000e 0x1b0436582db035e 0x6406f86d90aba) (w 0x2c00080130022 0x16046800d0006 0x492003c09d0029 0x2e00b81af0a02)) (q (w 0x1b04024804f000d 0x5c0018001000a 0x4054800a8007 0x4001800a8003) (w 0x124007800905a6 0x16 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h11 h15 h27 h31 h55 h59 h60 h61 h79 h80 h91 h94 h95 h96 h123 h124 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u27 (R u15 (R u11 Z518 11) 15) 27)
  have u9 := (R u27 (R u15 (R u11 Z524 11) 15) 27)
  have u3 := (R u27 (R u15 (R u11 Z529 11) 15) 27)
  have u43 := (R u27 (R u15 (R u11 Z531 11) 15) 27)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577913 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z1519,(R u123 Z2622 123),Z3899⟩,⟨(R u65 Z440 65),Z1881,(R (R Z2906 u119 119) u128 128),Z4010⟩,⟨(R Z965 u91 91),Z2054,Z3337,(R Z4118 u43 43)⟩,⟨Z1186,(R (R Z2328 u111 111) u125 125),Z3733,Z1186⟩⟩,⟨⟨Z141,(R u98 Z1731 98),(R Z2697 u124 124),(R Z3922 u12 12)⟩,⟨Z638,(R u34 Z1918 34),(R u60 Z2966 60),Z4030⟩,⟨(R u82 Z1012 82),Z2117,Z3488,Z4137⟩,⟨(R u27 Z1236 27),Z2361,Z3792,(R u27 Z1236 27)⟩⟩,⟨⟨(R u65 Z238 65),Z1790,Z2756,Z3943⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R Z1984 u55 55),(R u60 (R Z3094 u59 59) 60),Z4080⟩,⟨Z1065,Z2198,Z3579,Z4157⟩,⟨(R u82 Z1322 82),Z2435,Z3829,(R u82 Z1322 82)⟩⟩,⟨⟨Z342,(R u98 Z1829 98),Z2793,Z3985⟩,⟨(R u18 (R Z900 u2 2) 18),Z2025,(R u63 Z3266 63),Z4098⟩,⟨Z1129,Z2276,Z3641,Z1129⟩,⟨Z1452,Z2539,Z3866,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R u123 Z2640 123),Z3906⟩,⟨(R Z455 u75 75),Z1894,Z2912,Z4016⟩,⟨(R u18 Z981 18),Z2063,Z3359,(R Z4123 u43 43)⟩,⟨Z1212,Z2332,Z3745,Z1212⟩⟩,⟨⟨Z194,(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),(R Z3928 u12 12)⟩,⟨Z652,(R u98 Z1937 98),Z3010,Z4052⟩,⟨Z1037,(R u34 Z2128 34),Z3522,Z4142⟩,⟨Z1267,Z2369,Z3801,Z1267⟩⟩,⟨⟨Z300,Z1796,Z2763,(R Z3950 u43 43)⟩,⟨(R u96 (R u80 Z819 80) 96),Z1997,Z3196,Z4085⟩,⟨Z1074,(R (R Z2218 u75 75) u111 111),Z3594,Z4162⟩,⟨(R u27 Z1343 27),(R Z2459 u16 16),Z3833,(R u27 Z1343 27)⟩⟩,⟨⟨(R Z352 u79 79),(R u98 Z1839 98),Z2805,Z3993⟩,⟨(R u82 Z910 82),Z2034,(R u63 Z3272 63),Z4105⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2297 u61 61),Z3661,(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3875,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R u1 Z1669 1) 34),Z2653,Z3910⟩,⟨(R u15 Z620 15),Z1903,(R (R Z2935 u59 59) u61 61),Z4022⟩,⟨(R u82 Z997 82),Z2091,Z3445,Z4128⟩,⟨(R u96 Z1217 96),Z2342,Z3762,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z211 1),Z1752,Z2733,(R Z3932 u12 12)⟩,⟨Z664,(R u98 Z1948 98),(R u127 (R u123 Z3056 123) 127),Z4056⟩,⟨Z1044,(R u98 Z2145 98),Z3539,Z4146⟩,⟨(R Z1285 u91 91),Z2377,Z3808,(R Z1285 u91 91)⟩⟩,⟨⟨Z310,(R u34 Z1802 34),Z2778,Z3954⟩,⟨(R u80 (R Z825 u79 79) 80),(R (R Z2009 u111 111) u119 119),(R Z3200 u61 61),Z4090⟩,⟨(R u18 Z1087 18),(R (R Z2245 u12 12) u43 43),Z3604,(R u18 Z1087 18)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R u80 Z2479 80),Z3840,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨(R Z374 u16 16),Z1855,Z2878,Z3999⟩,⟨Z917,Z2042,Z3321,Z4109⟩,⟨Z1161,Z2307,Z3684,Z1161⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3882,(R (R (R Z1497 u94 94) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 (R u65 Z1695 65) 98),(R u60 Z2665 60),Z3915⟩,⟨Z628,(R u34 Z1911 34),Z2948,Z4026⟩,⟨(R u82 Z1008 82),Z2109,Z3463,Z4133⟩,⟨(R u96 Z1226 96),Z2354,Z3774,(R u96 Z1226 96)⟩⟩,⟨⟨(R u65 Z231 65),Z1778,(R (R Z2750 u119 119) u125 125),(R Z3936 u12 12)⟩,⟨(R Z695 u16 16),Z1971,(R u60 Z3085 60),Z4061⟩,⟨Z1053,(R u98 Z2154 98),Z3545,Z4152⟩,⟨(R u18 Z1299 18),(R u63 (R u15 Z2392 15) 63),Z3816,(R u18 Z1299 18)⟩⟩,⟨⟨Z330,(R u34 Z1815 34),Z2783,Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),Z2016,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4094⟩,⟨(R u82 Z1108 82),Z2258,Z3633,(R u82 Z1108 82)⟩,⟨(R u96 Z1432 96),Z2511,Z3858,(R u96 Z1432 96)⟩⟩,⟨⟨(R Z379 u16 16),Z1874,(R Z2884 u55 55),Z4006⟩,⟨Z949,Z2046,Z3328,(R Z4114 u43 43)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3697,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1507,(R (R Z2615 u55 55) u59 59),Z3886,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1521 u32 32),(R u123 Z2629 123),Z3900⟩,⟨(R u65 Z449 65),Z1886,(R (R Z2907 u119 119) u128 128),Z4011⟩,⟨(R Z967 u91 91),Z2056,Z3339,(R Z4119 u43 43)⟩,⟨Z1192,Z2329,Z3735,Z1192⟩⟩,⟨⟨(R (R (R Z165 u2 2) u3 3) u12 12),(R u98 Z1735 98),(R Z2699 u124 124),(R Z3924 u12 12)⟩,⟨(R Z643 u9 9),(R u34 Z1922 34),(R u60 Z2969 60),Z4031⟩,⟨Z1023,(R u34 Z2119 34),Z3489,Z4138⟩,⟨(R u27 Z1239 27),Z2363,Z3793,(R u27 Z1239 27)⟩⟩,⟨⟨(R u65 Z239 65),Z1791,Z2757,Z3945⟩,⟨(R u80 Z814 80),Z1985,(R u60 (R Z3096 u59 59) 60),(R Z4081 u43 43)⟩,⟨Z1069,(R u123 Z2199 123),Z3589,Z4158⟩,⟨(R u82 Z1323 82),Z2446,Z3830,(R u82 Z1323 82)⟩⟩,⟨⟨Z345,(R u98 Z1836 98),Z2794,Z3986⟩,⟨(R u82 Z906 82),Z2026,(R u63 Z3267 63),Z4102⟩,⟨Z1141,Z2281,Z3642,Z1141⟩,⟨(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3868,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1663 1) 34),(R Z2643 u119 119),(R Z3907 u43 43)⟩,⟨Z486,Z1898,Z2932,Z4018⟩,⟨(R u18 Z983 18),Z2064,Z3392,Z4124⟩,⟨(R u96 Z1213 96),Z2333,Z3756,(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z195 1),(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),(R (R Z3929 u12 12) u43 43)⟩,⟨Z653,(R u98 Z1938 98),(R Z3013 u124 124),Z4053⟩,⟨Z1038,(R u34 Z2131 34),Z3524,Z4143⟩,⟨Z1268,Z2371,Z3803,Z1268⟩⟩,⟨⟨(R u15 Z302 15),Z1799,Z2767,Z3951⟩,⟨(R u96 (R u80 Z820 80) 96),(R (R Z2005 u111 111) u119 119),Z3197,Z4086⟩,⟨(R u18 Z1077 18),Z2223,Z3595,Z4164⟩,⟨(R u27 (R u11 Z1344 11) 27),(R Z2460 u16 16),Z3835,(R u27 (R u11 Z1344 11) 27)⟩⟩,⟨⟨Z353,(R u98 Z1841 98),Z2859,(R Z3995 u43 43)⟩,⟨(R u82 Z912 82),Z2039,Z3317,Z4106⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2299 u61 61),Z3665,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1490,(R u98 (R u82 Z2577 82) 98),Z3879,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 (R u65 Z1689 65) 98),(R u60 Z2655 60),Z3912⟩,⟨(R u15 Z621 15),Z1905,(R (R Z2938 u59 59) u61 61),(R Z4023 u43 43)⟩,⟨(R u82 Z998 82),Z2097,Z3456,Z4129⟩,⟨Z1218,Z2343,Z3763,Z1218⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1768 u3 3) u43 43),Z2736,(R Z3933 u12 12)⟩,⟨(R Z665 u79 79),(R u98 Z1950 98),(R u127 (R u123 Z3061 123) 127),Z4057⟩,⟨Z1046,(R u98 Z2148 98),Z3540,Z4147⟩,⟨Z1288,Z2380,Z3809,Z1288⟩⟩,⟨⟨(R u15 Z314 15),(R u34 Z1810 34),Z2779,Z3955⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2010 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),Z4091⟩,⟨(R u18 Z1089 18),Z2250,Z3613,(R u18 Z1089 18)⟩,⟨Z1394,(R (R Z2482 u111 111) u128 128),Z3841,Z1394⟩⟩,⟨⟨(R Z375 u16 16),Z1866,(R Z2880 u55 55),Z4000⟩,⟨(R u27 Z922 27),Z2043,Z3323,Z4110⟩,⟨(R Z1176 u95 95),Z2309,Z3686,(R Z1176 u95 95)⟩,⟨(R (R Z1498 u94 94) u125 125),Z2594,Z3883,(R (R Z1498 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 Z1719 34),Z2670,Z3917⟩,⟨(R u15 Z632 15),(R u34 Z1912 34),(R u123 Z2953 123),Z4027⟩,⟨(R u82 Z1009 82),Z2112,Z3464,Z4134⟩,⟨(R u96 Z1228 96),Z2356,Z3784,(R u96 Z1228 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1779,(R (R Z2752 u119 119) u125 125),(R Z3937 u12 12)⟩,⟨(R u80 Z701 80),(R Z1979 u55 55),(R u60 Z3091 60),Z4062⟩,⟨Z1058,(R u98 Z2157 98),Z3574,Z4153⟩,⟨(R u18 Z1303 18),(R u63 Z2396 63),Z3823,(R u18 Z1303 18)⟩⟩,⟨⟨Z332,(R u98 Z1826 98),Z2787,Z3960⟩,⟨(R u82 (R u65 Z862 65) 82),Z2019,(R u63 Z3235 63),Z4095⟩,⟨(R u82 Z1109 82),Z2262,Z3635,(R u82 Z1109 82)⟩,⟨(R u96 Z1437 96),Z2513,Z3860,(R u96 Z1437 96)⟩⟩,⟨⟨(R u80 Z388 80),Z1875,Z2897,Z4007⟩,⟨Z950,Z2047,Z3331,(R Z4115 u43 43)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3703,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1508,(R (R Z2616 u55 55) u59 59),(R Z3895 u12 12),Z1508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1526 u32 32),Z2630,Z3902⟩,⟨(R u65 Z450 65),Z1892,(R (R Z2909 u119 119) u128 128),Z4012⟩,⟨Z970,Z2057,Z3341,(R Z4120 u43 43)⟩,⟨(R Z1208 u32 32),Z2330,Z3738,(R Z1208 u32 32)⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1736 98),Z2700,(R Z3926 u12 12)⟩,⟨Z650,(R u98 Z1932 98),Z2990,Z4033⟩,⟨Z1025,(R u34 Z2122 34),Z3495,Z4140⟩,⟨Z1242,Z2365,Z3794,Z1242⟩⟩,⟨⟨(R Z296 u66 66),Z1794,Z2761,Z3947⟩,⟨(R u96 (R u80 Z815 80) 96),Z1988,Z3177,(R Z4082 u43 43)⟩,⟨Z1070,(R u123 Z2204 123),Z3591,Z4159⟩,⟨(R u82 Z1329 82),Z2456,Z3831,(R u82 Z1329 82)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1837 98),Z2802,Z3990⟩,⟨(R u82 Z907 82),Z2028,(R u63 (R u60 Z3269 60) 63),(R Z4103 u43 43)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2285,Z3644,(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3873,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 (R u1 Z1666 1) 34),Z2647,Z3908⟩,⟨(R Z615 u75 75),Z1900,(R (R Z2933 u59 59) u61 61),Z4020⟩,⟨(R u18 Z985 18),Z2070,Z3397,Z4126⟩,⟨Z1215,Z2339,Z3758,Z1215⟩⟩,⟨⟨(R u1 Z206 1),(R u98 (R Z1745 u66 66) 98),(R (R Z2724 u55 55) u61 61),(R Z3930 u12 12)⟩,⟨Z654,(R u98 Z1942 98),(R Z3015 u124 124),(R Z4054 u43 43)⟩,⟨Z1039,(R u34 Z2132 34),Z3536,Z4144⟩,⟨Z1280,Z2374,Z3805,Z1280⟩⟩,⟨⟨(R u15 Z308 15),(R u34 Z1800 34),Z2768,Z3952⟩,⟨(R u96 (R u80 Z822 80) 96),(R Z2006 u111 111),(R Z3198 u61 61),Z4088⟩,⟨(R u18 Z1081 18),(R u60 Z2235 60),Z3596,Z4166⟩,⟨(R u27 (R u11 Z1349 11) 27),(R u80 Z2474 80),Z3837,(R u27 (R u11 Z1349 11) 27)⟩⟩,⟨⟨Z369,Z1852,Z2871,(R Z3996 u43 43)⟩,⟨(R u82 Z914 82),Z2040,Z3318,Z4107⟩,⟨Z1156,(R Z2300 u61 61),Z3670,Z1156⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3880,(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 (R u65 Z1692 65) 98),(R u60 Z2656 60),Z3913⟩,⟨(R u15 Z622 15),(R u34 Z1906 34),(R u123 Z2941 123),Z4024⟩,⟨(R u82 Z1000 82),Z2102,Z3460,Z4130⟩,⟨(R u96 Z1223 96),Z2344,Z3764,(R u96 Z1223 96)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1770 u3 3) u43 43),(R (R Z2747 u119 119) u125 125),(R Z3934 u12 12)⟩,⟨(R Z666 u79 79),Z1958,(R (R u123 (R Z3068 u91 91) 123) u124 124),Z4059⟩,⟨Z1048,(R u98 Z2151 98),Z3542,Z4148⟩,⟨(R u18 Z1290 18),(R u63 Z2385 63),Z3810,(R u18 Z1290 18)⟩⟩,⟨⟨(R u15 Z315 15),(R u34 Z1811 34),Z2781,Z3956⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4092⟩,⟨(R u18 Z1094 18),Z2253,Z3620,(R u18 Z1094 18)⟩,⟨(R u60 (R u27 Z1398 27) 60),Z2488,Z3848,(R u60 (R u27 Z1398 27) 60)⟩⟩,⟨⟨Z376,Z1867,(R Z2881 u55 55),Z4002⟩,⟨(R u27 Z926 27),Z2044,Z3325,Z4111⟩,⟨(R (R Z1177 u95 95) u119 119),Z2311,Z3688,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2597,Z3884,(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 (R Z1729 u2 2) 34),Z2679,(R Z3918 u12 12)⟩,⟨(R u15 Z633 15),(R u34 Z1916 34),(R Z2963 u125 125),Z4028⟩,⟨(R u82 Z1010 82),Z2114,Z3465,Z4135⟩,⟨Z1231,Z2357,Z3787,Z1231⟩⟩,⟨⟨(R u65 Z233 65),Z1781,Z2753,(R Z3939 u12 12)⟩,⟨(R Z722 u94 94),(R Z1982 u55 55),(R u60 (R Z3092 u59 59) 60),Z4064⟩,⟨Z1063,(R u98 Z2160 98),Z3575,Z4154⟩,⟨(R u18 Z1306 18),(R u63 (R u15 Z2398 15) 63),Z3826,(R u18 Z1306 18)⟩⟩,⟨⟨Z333,(R u98 Z1827 98),Z2788,Z3981⟩,⟨(R u82 (R u65 Z864 65) 82),Z2020,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4096⟩,⟨(R u82 Z1115 82),Z2267,Z3637,(R u82 Z1115 82)⟩,⟨(R (R Z1444 u91 91) u124 124),Z2537,Z3861,(R (R Z1444 u91 91) u124 124)⟩⟩,⟨⟨(R u80 Z399 80),Z1877,Z2898,Z4008⟩,⟨Z962,Z2051,Z3333,(R Z4116 u43 43)⟩,⟨Z1182,(R (R Z2326 u111 111) u125 125),Z3706,Z1182⟩,⟨Z1509,(R (R Z2619 u55 55) u59 59),Z3896,Z1509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u96 (R u80 Z1649 80) 96),Z2636,Z3905⟩,⟨(R u65 Z452 65),Z1893,(R (R Z2910 u119 119) u128 128),Z4015⟩,⟨(R u18 Z971 18),Z2059,Z3351,(R Z4121 u43 43)⟩,⟨(R u96 Z1210 96),Z2331,Z3739,(R u96 Z1210 96)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1739 98),Z2707,(R Z3927 u12 12)⟩,⟨Z651,(R u98 Z1936 98),Z2998,Z4051⟩,⟨Z1027,(R u34 Z2125 34),Z3496,Z4141⟩,⟨(R u27 Z1248 27),Z2367,Z3799,(R u27 Z1248 27)⟩⟩,⟨⟨(R Z298 u66 66),Z1795,Z2762,Z3949⟩,⟨(R u96 (R u80 Z817 80) 96),Z1991,Z3194,Z4084⟩,⟨Z1072,(R u123 Z2210 123),Z3593,Z4161⟩,⟨(R u82 Z1334 82),(R Z2458 u16 16),Z3832,(R u82 Z1334 82)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1838 98),Z2804,Z3992⟩,⟨(R u82 Z909 82),Z2031,(R u63 (R u60 Z3270 60) 63),Z4104⟩,⟨(R (R Z1153 u31 31) u55 55),Z2294,Z3651,(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3874,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u34 (R u1 Z1668 1) 34),(R u60 Z2652 60),Z3909⟩,⟨Z618,Z1901,(R (R Z2934 u59 59) u61 61),Z4021⟩,⟨(R u18 Z986 18),(R (R Z2086 u9 9) u43 43),Z3399,Z4127⟩,⟨(R u96 Z1216 96),Z2341,Z3760,(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1746,(R (R Z2726 u55 55) u61 61),(R Z3931 u12 12)⟩,⟨Z663,(R u98 Z1943 98),(R u127 (R u123 Z3055 123) 127),Z4055⟩,⟨Z1043,(R u34 Z2137 34),Z3538,Z4145⟩,⟨(R Z1283 u91 91),Z2375,Z3806,(R Z1283 u91 91)⟩⟩,⟨⟨(R u15 Z309 15),(R u34 Z1801 34),Z2776,Z3953⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R Z2008 u111 111) u119 119),(R Z3199 u61 61),Z4089⟩,⟨(R u18 Z1083 18),(R u60 Z2240 60),Z3598,(R u18 Z1083 18)⟩,⟨(R u27 (R u11 Z1355 11) 27),(R u80 Z2476 80),Z3839,(R u27 (R u11 Z1355 11) 27)⟩⟩,⟨⟨Z372,Z1854,Z2872,Z3998⟩,⟨(R u82 (R Z916 u66 66) 82),Z2041,Z3319,Z4108⟩,⟨Z1158,(R Z2302 u61 61),Z3680,Z1158⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3881,(R (R (R Z1496 u94 94) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 (R u65 Z1694 65) 98),(R u60 Z2664 60),Z3914⟩,⟨Z626,(R u34 Z1910 34),(R u123 Z2942 123),Z4025⟩,⟨(R u82 Z1007 82),Z2103,Z3462,Z4132⟩,⟨(R u96 Z1225 96),Z2345,Z3773,(R u96 Z1225 96)⟩⟩,⟨⟨(R u65 Z227 65),Z1777,(R (R Z2748 u119 119) u125 125),(R Z3935 u12 12)⟩,⟨(R Z694 u16 16),Z1962,(R u60 Z3082 60),Z4060⟩,⟨Z1051,(R u98 Z2152 98),Z3543,Z4151⟩,⟨(R u18 Z1293 18),(R u63 Z2390 63),Z3813,(R u18 Z1293 18)⟩⟩,⟨⟨(R u15 Z320 15),(R u34 Z1813 34),Z2782,Z3957⟩,⟨(R u18 (R u1 Z840 1) 18),Z2013,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4093⟩,⟨(R u82 Z1103 82),Z2254,Z3632,(R u82 Z1103 82)⟩,⟨(R u60 (R u27 Z1403 27) 60),Z2499,Z3854,(R u60 (R u27 Z1403 27) 60)⟩⟩,⟨⟨(R Z378 u16 16),Z1868,(R Z2883 u55 55),Z4005⟩,⟨(R u27 Z935 27),Z2045,Z3327,Z4113⟩,⟨(R (R Z1179 u95 95) u119 119),Z2320,Z3691,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1506,Z2598,Z3885,Z1506⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R u98 Z1730 98),Z2680,(R Z3920 u12 12)⟩,⟨(R u15 Z634 15),(R u34 Z1917 34),Z2965,Z4029⟩,⟨(R u82 Z1011 82),Z2115,Z3467,Z4136⟩,⟨Z1235,Z2358,Z3789,Z1235⟩⟩,⟨⟨(R u65 Z237 65),Z1789,Z2755,Z3941⟩,⟨(R u15 (R u11 Z735 11) 15),(R Z1983 u55 55),(R u60 (R Z3093 u59 59) 60),Z4079⟩,⟨Z1064,Z2166,Z3578,Z4155⟩,⟨(R u82 Z1316 82),(R u63 (R u15 Z2402 15) 63),Z3828,(R u82 Z1316 82)⟩⟩,⟨⟨Z336,(R u98 Z1828 98),Z2789,Z3982⟩,⟨(R u82 (R u65 Z866 65) 82),Z2021,(R u63 (R u60 Z3265 60) 63),Z4097⟩,⟨(R u82 Z1121 82),(R Z2273 u124 124),Z3639,(R u82 Z1121 82)⟩,⟨Z1447,Z2538,Z3864,Z1447⟩⟩,⟨⟨Z402,Z1880,Z2901,Z4009⟩,⟨(R Z964 u91 91),Z2053,Z3335,(R Z4117 u43 43)⟩,⟨Z1185,(R Z2327 u125 125),Z3729,Z1185⟩,⟨Z1510,(R (R Z2620 u55 55) u59 59),Z3898,Z1510⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
