import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14630568026) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288719403) (lf 52232641470535) (lf 3277107)) (node (lf 936845490254913672) (lf 1396146124410372118) (lf 16980353243) (lf 3342701)) (node (lf 7969822190145161576584) (lf 1581121) (lf 62129722712109) (lf 102264782405656)) (node (lf 417827) (lf 7315496973) (lf 136904768684216) (lf 16644333688))) (node (node (node (lf 13355786375) (lf 917610) (lf 13355786375) (lf 13355786375)) (lf 62126769446929) (lf 1777753) (lf 3408193)) (node (lf 29139004497941) (lf 35737953542169) (lf 1576312102422495262) (lf 3342709)) (node (lf 120409073885339) (lf 811075) (lf 1990771) (lf 100066027552796)) (node (lf 56628003282983) (lf 1513254010118275088) (lf 8658067521) (lf 102266795671606))) (node (node (lf 352267) (lf 102816619602099) (lf 16711885001) (lf 3244369)) (node (lf 47832446984211) (lf 136901614280857) (lf 16242204834) (lf 3359103)) (node (lf 18144022454295) (lf 1646665) (lf 68727597867123) (lf 12482723870)) (node (lf 11879653543) (lf 133605092925651) (lf 3547567) (lf 12483076154))) (node (node (lf 918828892453707914) (lf 7852171315) (lf 120960977617098) (lf 3309923)) (node (lf 1253401) (lf 102816283967642) (lf 66527500755017) (lf 9664225296)) (node (lf 35736342732825) (lf 1663051) (lf 136905641074869) (lf 12482723875)) (node (lf 58827831894059) (lf 7852466261) (lf 3227941) (lf 138551351017536)))) (node (node (node (node (lf 1204363) (lf 136354072559706) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 12617969311018801217558) (lf 3424567)) (node (lf 5570224147) (lf 101167352135846) (lf 139103053766861) (lf 3441009)) (node (lf 50029859676187) (lf 1441187618644951072) (lf 68727060930605) (lf 119856968712216)) (node (lf 1466531) (lf 13758980237) (lf 14020102025498824900700) (lf 12482723886))) (node (node (node (lf 891803995751907463) (lf 16241279088) (lf 891803995751907463) (lf 891803995751907463)) (lf 97318323159184) (lf 66526426865689) (lf 3547567)) (node (lf 117108525703317) (lf 66524816023577) (lf 14564335777) (lf 3424633)) (node (lf 981870491076804746) (lf 1745097) (lf 1666395641519816786) (lf 119857237147676)) (node (lf 56628540137479) (lf 14027399313) (lf 3162371) (lf 119858981978166))) (node (node (lf 10403029131) (lf 133603213615283) (lf 9150562459341049888920) (lf 3473751)) (node (lf 100615582834835) (lf 136901614182553) (lf 958565) (lf 3473791)) (node (lf 52228882915351) (lf 7047094345) (lf 68727597867093) (lf 14630469662)) (node (lf 12416589993) (lf 133605361377491) (lf 3227925) (lf 133053390143546))) (node (node (lf 3154370567) (lf 16443154611) (lf 990912328639266970) (lf 3424615)) (node (lf 84628054252200188107210760) (lf 16980123835) (lf 108807751488355205353373736) (lf 9664512016)) (node (lf 10805813401) (lf 14698520779) (lf 2039929) (lf 14362001443)) (node (lf 94569476931722) (lf 14832804051) (lf 3211559) (lf 917571)))) (node (node (node (node (lf 1105927) (lf 16241279077) (lf 1105927) (lf 1105927)) (lf 62125695688745) (lf 119311441748119) (lf 3359035)) (node (lf 10403111059) (lf 1515577) (lf 14832803997) (lf 3359091)) (node (lf 32437673615379) (lf 11806492703664302850080) (lf 15906472108) (lf 10201464856)) (node (lf 1417379) (lf 14832738445) (lf 16980549869) (lf 14630469678))) (node (node (node (lf 92919001391241) (lf 138554706460786) (lf 92919001391241) (lf 92919001391241)) (lf 63225878454323) (lf 14564384969) (lf 3293509)) (node (lf 47830433718291) (lf 106115288719529) (lf 14765654176) (lf 3187075)) (node (lf 10478164982626875818004) (lf 56630687899719) (lf 134706483716275) (lf 10469900316)) (node (lf 100066833784994) (lf 1728595) (lf 3285391) (lf 12214730806))) (node (node (lf 13624500363) (lf 133603213598867) (lf 12765570287955625000986) (lf 3391835)) (node (lf 118209782161559) (lf 32439015923739) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 1318945) (lf 13490512009) (lf 112434676557187076642734132) (lf 917534)) (node (lf 15637881001) (lf 1089990970954121427) (lf 3522845) (lf 117660629778496))) (node (node (lf 5435957257) (lf 2007221) (lf 68725718605901) (lf 3211625)) (node (lf 119309428007063) (lf 16980074653) (lf 59930564976683) (lf 136349106503696)) (node (lf 106113677861009) (lf 1679437) (lf 13872528070710125199416) (lf 1335398)) (node (lf 7315267629) (lf 16443449557) (lf 3309867) (lf 14362124374)))) (node (node (node (node (lf 4764917767) (lf 917606) (lf 4764917767) (lf 4764917767)) (lf 62126769446957) (lf 118761685926038) (lf 3506491)) (node (lf 14161240211) (lf 35737953558553) (lf 9298154428528259072156) (lf 3506547)) (node (lf 102814874558611) (lf 106115221553312) (lf 13577380161132188991568) (lf 10469228572)) (node (lf 1482925) (lf 1712327) (lf 1056863) (lf 917550))) (node (node (lf 900812294652502150) (lf 63225610002451) (lf 136903762043033) (lf 3342663)) (node (lf 47830433718279) (lf 136901614297257) (lf 63229100089443) (lf 3416479)) (node (lf 14832378013) (lf 13490512007) (lf 134156727763122) (lf 286750)) (node (lf 3825541159) (lf 63228026216531) (lf 3416479) (lf 105565599039546))) (node (node (lf 112711552835723) (lf 8929061900174174208146) (lf 121510733439179) (lf 3244383)) (node (lf 963853893275631750) (lf 172627285327898) (lf 1908841) (lf 9664053264)) (node (lf 18144022437905) (lf 15638143177) (lf 139104664576213) (lf 376867)) (node (lf 32438747504683) (lf 1089990970954113170) (lf 3490079) (lf 12885770304))) (node (node (lf 792721505079361672) (lf 31339772698647) (lf 68725718491165) (lf 3441003)) (node (lf 6789122479188201341064) (lf 16980123821) (lf 1630361895557480490) (lf 10200834072)) (node (lf 864779649611399312) (lf 5167996941) (lf 136905641107641) (lf 1335408)) (node (lf 11879686285) (lf 1761367) (lf 3457327) (lf 133055269191766))))) (node (node (node (node (node (lf 1138823) (lf 14630600794) (lf 1138823) (lf 1138823)) (lf 3288719399) (lf 47834326425623) (lf 3309875)) (node (lf 7674638256168252833928) (lf 101717107957911) (lf 14832853149) (lf 3285391)) (node (lf 7969822190145161560200) (lf 35737953509409) (lf 68726792478797) (lf 105563317338136)) (node (lf 811043) (lf 14027432139) (lf 1121530463204868280) (lf 16912449571))) (node (node (node (lf 11208417415) (lf 16241279082) (lf 11208417415) (lf 11208417415)) (lf 106114751766673) (lf 66526426882133) (lf 3440961)) (node (lf 10182981059645284720658) (lf 66524816023605) (lf 14832836817) (lf 3252619)) (node (lf 120409073868947) (lf 630857) (lf 64329148555315) (lf 102265050841116)) (node (lf 30239724199943) (lf 1712333) (lf 8658034801) (lf 105565330604086))) (node (node (lf 614411) (lf 100617462112403) (lf 14564270233) (lf 3359063)) (node (lf 30238650327047) (lf 106115288604825) (lf 827491) (lf 3383707)) (node (lf 2214846491) (lf 5436416071) (lf 66528306159701) (lf 12885426206)) (node (lf 12416524455) (lf 118211795902611) (lf 3383707) (lf 12483084346))) (node (node (lf 3154255883) (lf 7852204085) (lf 990912328639266970) (lf 3342691)) (node (lf 48929945346069) (lf 12953542837) (lf 66527500754985) (lf 117657408552976)) (node (lf 35736342732817) (lf 58829979623499) (lf 1117027414004367540) (lf 12483584058)) (node (lf 58827026554891) (lf 7852499029) (lf 3260709) (lf 14362001475)))) (node (node (node (node (lf 1335435) (lf 138553095848026) (lf 1335435) (lf 1335435)) (lf 35737416622125) (lf 12617996333166656798742) (lf 3473719)) (node (lf 3422773267) (lf 101167352135830) (lf 121510733389981) (lf 3457393)) (node (lf 32437539397651) (lf 1441222253865271344) (lf 110016382146554406048989228) (lf 10201374744)) (node (lf 1859747) (lf 14832771277) (lf 1711438235534524524) (lf 12885426222))) (node (node (node (lf 22541666230281) (lf 16643981424) (lf 22541666230281) (lf 22541666230281)) (lf 1466419) (lf 66526426767385) (lf 3178821)) (node (lf 954862087519248530) (lf 66524279021593) (lf 14765719760) (lf 3449251)) (node (lf 981886983818403986) (lf 1745101) (lf 1666395641519816754) (lf 10469810204)) (node (lf 88858040197222780681601030) (lf 1712273) (lf 3187075) (lf 12214640694))) (node (node (lf 13624254603) (lf 102816619585683) (lf 1794139) (lf 3490135)) (node (lf 118207768879251) (lf 7084382990303170461848) (lf 57731273482279) (lf 3506559)) (node (lf 6375596059) (lf 14027399367) (lf 68727597867061) (lf 827422)) (node (lf 11879653513) (lf 120410953375891) (lf 3490073) (lf 136351925076026))) (node (node (lf 1215997189231296518) (lf 1515701) (lf 120410617757850) (lf 3457383)) (node (lf 101715631349911) (lf 16980074677) (lf 136904835670185) (lf 9664544784)) (node (lf 106113677893777) (lf 13758980235) (lf 66528306077753) (lf 14362632278)) (node (lf 1417261) (lf 16443416787) (lf 3326247) (lf 16241279043)))) (node (node (node (node (lf 188423) (lf 16643981413) (lf 188423) (lf 188423)) (lf 35737416622097) (lf 119311441649815) (lf 3391803)) (node (lf 12013723795) (lf 35737953558581) (lf 16980353229) (lf 3391859)) (node (lf 50029859659795) (lf 12953526449) (lf 70926084186217) (lf 133051108442136)) (node (lf 1482915) (lf 8707854109071898132620) (lf 16980549853) (lf 827438))) (node (node (node (lf 110511187435657) (lf 138555109113976) (lf 110511187435657) (lf 110511187435657)) (lf 63225475784723) (lf 16711885015) (lf 3342661)) (node (lf 17044108140551) (lf 106115288719513) (lf 14497218720) (lf 3219847)) (node (lf 10478164982626875817996) (lf 56630687883271) (lf 134706483585203) (lf 133051376877596)) (node (lf 92370185240710) (lf 50033618231379) (lf 3293443) (lf 133053121708086))) (node (node (lf 909820593553113227) (lf 6863008549520194945170) (lf 12765570287955624935450) (lf 3490139)) (node (lf 118209782145171) (lf 1414162721943142426) (lf 1612345848116297766) (lf 9663922192)) (node (lf 18144022470681) (lf 14564335817) (lf 139104933028083) (lf 16241279006)) (node (lf 15637749897) (lf 981902380739747986) (lf 3359007) (lf 119859653066816))) (node (node (lf 5436219409) (lf 1499191) (lf 51133398229021) (lf 3342697)) (node (lf 119309428007061) (lf 12953493661) (lf 1630362445917470794) (lf 138548129792016)) (node (lf 10805780625) (lf 5436448843) (lf 13872528070710125068344) (lf 868387)) (node (lf 7315234829) (lf 14564368533) (lf 3359023) (lf 14362132566)))) (node (node (node (node (lf 4765048839) (lf 16241279078) (lf 4765048839) (lf 4765048839)) (lf 62125695672337) (lf 972895731106496662) (lf 3522875)) (node (lf 14161436819) (lf 66524816023607) (lf 6376087639) (lf 3539315)) (node (lf 120407060603027) (lf 581699) (lf 13577380161132188991536) (lf 10469269532)) (node (lf 98967590600866) (lf 1663175) (lf 25636634718) (lf 16241279022))) (node (node (lf 1138699) (lf 63225878437907) (lf 16711885013) (lf 3162443)) (node (lf 47832447000599) (lf 136901614297241) (lf 106993846205060452603936802) (lf 3441021)) (node (lf 121506572181645) (lf 118210990497927) (lf 1099011914909499570) (lf 1335326)) (node (lf 3825606697) (lf 50033618214931) (lf 3449251) (lf 12482797626))) (node (node (lf 112710479126669) (lf 1482805) (lf 121510733439131) (lf 3318163)) (node (lf 963870386017198226) (lf 1414162721943142426) (lf 66528037642343) (lf 100065222246416)) (node (lf 35736342749209) (lf 14564270217) (lf 139104664576181) (lf 1335342)) (node (lf 58827026571307) (lf 6241820755) (lf 3522847) (lf 12885819456))) (node (node (lf 936836693155217544) (lf 1396146674501828646) (lf 12839352759550854397980) (lf 3457387)) (node (lf 7969714099905612644488) (lf 16980123805) (lf 1941613) (lf 10939990040)) (node (lf 1335331) (lf 6241787981) (lf 136905574121688) (lf 16241279011)) (node (lf 1417357) (lf 52232775721043) (lf 3506479) (lf 136353804124246))))) (node (node (node (node (node (lf 1204359) (lf 14630649946) (lf 1204359) (lf 1204359)) (lf 3154468903) (lf 12617996333166656897094) (lf 3359031)) (node (lf 1204243) (lf 100617327796375) (lf 139103053766869) (lf 3375473)) (node (lf 1269787) (lf 70922862534705) (lf 68726792478765) (lf 10201096216)) (node (lf 1368227) (lf 14832738507) (lf 2072701) (lf 16912769148))) (node (node (node (lf 13355901063) (lf 16643981418) (lf 13355901063) (lf 13355901063)) (lf 106114751733905) (lf 66526426882121) (lf 3473729)) (node (lf 86321931657363) (lf 35737953443865) (lf 14832836769) (lf 3375481)) (node (lf 120409073868939) (lf 11953940565911115726914) (lf 64329148424243) (lf 105563585773596)) (node (lf 56628540203047) (lf 14027432081) (lf 8658034753) (lf 12214362166))) (node (node (lf 2885902347) (lf 133602945179827) (lf 16711884953) (lf 3408215)) (node (lf 47832447049751) (lf 136902151184553) (lf 860261) (lf 3408255)) (node (lf 2214846487) (lf 5973286983) (lf 68727329415253) (lf 548894)) (node (lf 11342766217) (lf 133605361361107) (lf 3244301) (lf 12483117114))) (node (node (lf 3154370577) (lf 12416622771) (lf 120960977617050) (lf 3359079)) (node (lf 84628054144109948558278664) (lf 12953542829) (lf 66528037642313) (lf 119856431841296)) (node (lf 35736342700049) (lf 58829979607051) (lf 1135041812513849524) (lf 12885426211)) (node (lf 90068884478223274941366282) (lf 7852433429) (lf 3309861) (lf 835651)))) (node (node (node (node (lf 1335443) (lf 868453) (lf 1335443) (lf 1335443)) (lf 62125695688749) (lf 12617996332616565440534) (lf 3506487)) (node (lf 10134659219) (lf 101167352037526) (lf 139103053766813) (lf 3482023)) (node (lf 32437539397643) (lf 1441222253865271328) (lf 110016824881924623227781164) (lf 10201382936)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 1711438235534524508) (lf 548910))) (node (node (node (lf 40133852274697) (lf 16912449648) (lf 40133852274697) (lf 40133852274697)) (lf 32439284441139) (lf 14564384981) (lf 3195205)) (node (lf 1237015) (lf 106115288719541) (lf 120960776274080) (lf 3473785)) (node (lf 981886983818403978) (lf 14228750536) (lf 1666395641519685682) (lf 10469818396)) (node (lf 88859811120682653817520134) (lf 14027432081) (lf 3195139) (lf 12214648886))) (node (node (lf 11476885643) (lf 133603213631667) (lf 51133398278219) (lf 3539287)) (node (lf 100615582834823) (lf 9150449853405299277976) (lf 57731273252903) (lf 3539327)) (node (lf 6375596055) (lf 14564270279) (lf 112434528969722038816768052) (lf 835614)) (node (lf 15637815465) (lf 133605092909203) (lf 3522841) (lf 138550948364346))) (node (node (lf 1187857) (lf 16443187381) (lf 1810525) (lf 3539303)) (node (lf 119307817394327) (lf 12550774941) (lf 15638003880) (lf 9664593936)) (node (lf 10805813393) (lf 14698504331) (lf 66528305946681) (lf 14631067738)) (node (lf 3288703019) (lf 14295916693) (lf 3162411) (lf 16643981379)))) (node (node (node (node (lf 319495) (lf 16912449637) (lf 319495) (lf 319495)) (lf 62126769446959) (lf 118211661586583) (lf 3440955)) (node (lf 14161207443) (lf 31339772813337) (lf 14832738461) (lf 3424627)) (node (lf 32437673615371) (lf 12953526433) (lf 62129722695729) (lf 136349643374616)) (node (lf 1417385) (lf 14027415751) (lf 16980484317) (lf 835630))) (node (node (lf 110512261177481) (lf 32439284424723) (lf 14564384921) (lf 3162439)) (node (lf 30238650343447) (lf 136902151184567) (lf 120960776274080) (lf 3375485)) (node (lf 10478164982626875768844) (lf 12027664485213765386246) (lf 134156727894226) (lf 136349911810076)) (node (lf 100066766635142) (lf 63227757764691) (lf 3326211) (lf 136351656640566))) (node (node (lf 9887797121270329483274) (lf 8929061901273753084066) (lf 12765561280206010400794) (lf 3539291)) (node (lf 118209782145159) (lf 172627285393450) (lf 1612345848116068390) (lf 9663963152)) (node (lf 18144022470673) (lf 15638077641) (lf 136905641320661) (lf 16643981342)) (node (lf 8560118009301034123400) (lf 1089988771796639890) (lf 3408159) (lf 12885729344))) (node (node (lf 44533509529617) (lf 31339772796967) (lf 68725718605853) (lf 3359083)) (node (lf 119309428072601) (lf 16980123829) (lf 1630362445917470762) (lf 85772107743256)) (node (lf 12953329817) (lf 6241755211) (lf 13872528070709319761976) (lf 1335402)) (node (lf 1417387) (lf 16443482325) (lf 3408175) (lf 14362165334)))) (node (node (node (node (lf 10134560903) (lf 16643981414) (lf 10134560903) (lf 10134560903)) (lf 35737416572945) (lf 118761685827734) (lf 3350935)) (node (lf 7748434236364146507923) (lf 31339772715033) (lf 6376087583) (lf 3277173)) (node (lf 102814874558603) (lf 614467) (lf 13577380161132188794928) (lf 10940022812)) (node (lf 1368103) (lf 13960298694) (lf 8658067577) (lf 16643981358))) (node (node (lf 106507) (lf 92487031301390908245950482) (lf 14564368537) (lf 3244363)) (node (lf 30238650327059) (lf 106115288703129) (lf 106994141352965631956762658) (lf 3473789)) (node (lf 14832345237) (lf 14430036103) (lf 133605831098546) (lf 376862)) (node (lf 7046832169) (lf 63227757748243) (lf 3482023) (lf 117660227125306))) (node (node (lf 774704907479523466) (lf 3825639475) (lf 121510733373595) (lf 3514795)) (node (lf 963870386017198214) (lf 12550824107) (lf 62129454243913) (lf 102264245534736)) (node (lf 35736342749201) (lf 15638012041) (lf 139104933028053) (lf 12214255651)) (node (lf 58827831877675) (lf 7852433491) (lf 3178789) (lf 133053792796736))) (node (node (lf 936845489248239752) (lf 1396146674501828630) (lf 14832853205) (lf 3178861)) (node (lf 7969822190145161576596) (lf 1135009372759752860) (lf 68727060930667) (lf 10200924184)) (node (lf 319523) (lf 7315529805) (lf 136905574121656) (lf 16241680498)) (node (lf 1941677) (lf 48934106587207) (lf 3522863) (lf 138552827412566))))) (node (node (node (node (node (lf 1335431) (lf 133055537627226) (lf 1335431) (lf 1335431)) (lf 1360113478899417126) (lf 12617996333166656897046) (lf 3408183)) (node (lf 3422740499) (lf 828762948696850582) (lf 121510733455517) (lf 3408241)) (node (lf 32437673631771) (lf 70922862534689) (lf 68727060930637) (lf 117657945423896)) (node (lf 1400995) (lf 15906480331) (lf 68727329366109) (lf 12214255662))) (node (node (node (lf 13356032135) (lf 16912449642) (lf 13356032135) (lf 13356032135)) (lf 105564995944616) (lf 66526426882073) (lf 3522881)) (node (lf 117108525670547) (lf 66524816023593) (lf 14832771233) (lf 3408249)) (node (lf 837755303000948874) (lf 1679561) (lf 63228563054643) (lf 117658213859356)) (node (lf 56628003266567) (lf 1712329) (lf 8657969217) (lf 117659958689846))) (node (node (lf 5033517067) (lf 102816485367955) (lf 136903761928345) (lf 3424599)) (node (lf 47832446984199) (lf 136902151184537) (lf 893029) (lf 3441023)) (node (lf 2080595991) (lf 7047028807) (lf 68727329415221) (lf 14362001438)) (node (lf 15637749927) (lf 120410819158163) (lf 3244303) (lf 12483166266))) (node (node (lf 3154370571) (lf 1482931) (lf 120960977551514) (lf 3408231)) (node (lf 84628054252200188107210772) (lf 12953542813) (lf 66528037642281) (lf 9664503824)) (node (lf 88521223381137) (lf 12175256454401242972170) (lf 1135043461982617780) (lf 12886237248)) (node (lf 90068884532266470469812234) (lf 14564368595) (lf 3326245) (lf 868419)))) (node (node (node (node (lf 89070240874630) (lf 917605) (lf 89070240874630) (lf 89070240874630)) (lf 35737416622121) (lf 119311441748167) (lf 3522871)) (node (lf 12013707411) (lf 100617260679318) (lf 16980353237) (lf 3539313)) (node (lf 50031738724379) (lf 1441222253865205792) (lf 139104127393965) (lf 10201415704)) (node (lf 1384611) (lf 14027432077) (lf 1711438235534458972) (lf 14362001454))) (node (node (node (lf 84122371432583) (lf 136355683172466) (lf 84122371432583) (lf 84122371432583)) (lf 63225610018867) (lf 136903762043093) (lf 3227973)) (node (lf 17044108140563) (lf 136901614297269) (lf 14765719712) (lf 3539321)) (node (lf 981886983751221386) (lf 1630279) (lf 1666395090623021106) (lf 10469851164)) (node (lf 100616656707719) (lf 14027399313) (lf 3227907) (lf 12214681654))) (node (node (lf 13624369291) (lf 133602945163411) (lf 12765570287955625001034) (lf 3359067)) (node (lf 118207768879239) (lf 1531963) (lf 56631493189671) (lf 83572547584016)) (node (lf 10551960966121102983190) (lf 15638012103) (lf 112434676543674628493180980) (lf 868382)) (node (lf 12416524425) (lf 133605361344659) (lf 3375389) (lf 12885450816))) (node (node (lf 3288473613) (lf 1482901) (lf 68725718605909) (lf 3178857)) (node (lf 101715094462601) (lf 16980074669) (lf 59930565173291) (lf 133050571571216)) (node (lf 12953329821) (lf 119860459298954) (lf 13872528070710125199448) (lf 835619)) (node (lf 7315234859) (lf 14832836821) (lf 3244331) (lf 119861129461846)))) (node (node (node (node (lf 581639) (lf 868454) (lf 581639) (lf 581639)) (lf 62125695688721) (lf 118761685926086) (lf 3473723)) (node (lf 12013756563) (lf 35737953558569) (lf 16980353181) (lf 3473779)) (node (lf 50031738740763) (lf 12953460897) (lf 70926084186161) (lf 138548666662936)) (node (lf 1482921) (lf 1712331) (lf 139104597410012) (lf 868398))) (node (node (lf 900812294115631238) (lf 63225878470707) (lf 136903762043081) (lf 3211591)) (node (lf 47830836387863) (lf 101717107875993) (lf 1859683) (lf 3391869)) (node (lf 10805813403) (lf 14430052551) (lf 134156727894194) (lf 138548935098396)) (node (lf 1384489) (lf 63227623530515) (lf 3350935) (lf 138550679928886))) (node (node (lf 86321394720907) (lf 8929043885775664726162) (lf 12765570287405265141786) (lf 3244381)) (node (lf 819738705199775878) (lf 172627285393434) (lf 1612345298024710182) (lf 10939924496)) (node (lf 35736342749213) (lf 14027399305) (lf 136905641320629) (lf 16912449566)) (node (lf 1400875) (lf 1089990970819895442) (lf 3440927) (lf 12885737536))) (node (node (lf 114908697043081) (lf 31339772796951) (lf 68725718556701) (lf 3391851)) (node (lf 119309428007049) (lf 12953428125) (lf 1630362445917274154) (lf 10200793112)) (node (lf 12953329809) (lf 7315497035) (lf 136905641238745) (lf 917539)) (node (lf 1450157) (lf 14832803989) (lf 3440943) (lf 14362214486)))) (node (node (node (node (lf 11208302727) (lf 16912449638) (lf 11208302727) (lf 11208302727)) (lf 62126769446953) (lf 118211594469526) (lf 3375425)) (node (lf 15944596496403) (lf 66524279136281) (lf 6376054815) (lf 3309941)) (node (lf 120407060603019) (lf 680003) (lf 13577380161131920359472) (lf 10469359644)) (node (lf 30239724216359) (lf 1712209) (lf 8658067569) (lf 16912449582))) (node (node (lf 221195) (lf 92487031319405306755432466) (lf 136903762026649) (lf 3342667)) (node (lf 47830836371475) (lf 136902151184565) (lf 1859746) (lf 3539325)) (node (lf 8117288054694580748428) (lf 117661167575174) (lf 2007157) (lf 12214255646)) (node (lf 7046897705) (lf 120410953392339) (lf 3514795) (lf 119859250413626))) (node (node (lf 918828891648401546) (lf 3557187605) (lf 120410684874907) (lf 3162467)) (node (lf 963870385950048390) (lf 12550824091) (lf 62129454243881) (lf 105562780467216)) (node (lf 18143888220177) (lf 8560262142083443769480) (lf 139104933028021) (lf 12215148598)) (node (lf 32438747488267) (lf 6241853525) (lf 3195173) (lf 136352327729216))) (node (node (lf 936845490254913676) (lf 1396146674501730326) (lf 14832853197) (lf 3244397)) (node (lf 7969822186296669536392) (lf 1135012671294636188) (lf 62129722712141) (lf 100065759117336)) (node (lf 352291) (lf 7315628109) (lf 136905573990584) (lf 16643981347)) (node (lf 26941189349415) (lf 52232775721031) (lf 3162419) (lf 14630559834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20d610b82210f15 0x20d436c82150dbd 0xc6c19084d0906f 0x5f40c184d29073) (w 0x20f61a9832c9077 0x147a41fc32f082d 0x1943744841906e 0x211636186649087)) (q (w 0x187c2e9c6c30ba5 0x2126361861e908f 0x189a425c117029d 0x1aac35446278b82) (w 0x1a22427c623109b 0x17ca428c6a90d56 0x136c2b748538d86 0x200408b87c290ab))) (q (q (w 0x170c360859a90af 0x216e36186a490b3 0x1a9242ec6c30d81 0x2154268885f908a) (w 0x1b0c308486189b6 0x18c432d85e490c7 0x19aa432c325031a 0x21a626b88678b7a)) (q (w 0x1a92421c8430e99 0x21ae2cd885d90ba 0x21242f9486d90aa 0x216e42d860490df) (w 0x3a438c3831079 0xcdc19e832d06d6 0x21d6361868490e7 0x21de2cd851f0d82)))) (q (q (q (w 0xe961d283a90659 0x81a43cc5c10bb5 0x854188487b834a 0x21fe365859a90fb) (w 0x22062cd85c10d99 0x2b414545db8bb6 0x210626d88409107 0x22160c48251001d)) (q (w 0x8f42ee86b10bfd 0xa6c13d45ff831a 0x22261368566910f 0x222e2ce854b0b15) (w 0x223610884e70a35 0x223e1a583530839 0x22462ba88510a35 0x1674449c4fd09b6))) (q (q (w 0x225e1328252912b 0xb5444cc8630c3d 0x1f4c24087e09137 0x171435185c8913b) (w 0x17261f388708b8b 0x119c23284af0962 0x2286351862e913f 0x11ee23d83250cae)) (q (w 0x3a32bc5530a71 0x16ec30448a38ed6 0x1adc35c8620914b 0x22a624d8748914f) (w 0x22ae08d811f001d 0x184a327c6c30c9d 0x22be2ea88ad8d72 0x1ad23b6c76d001d))))) (q (q (q (q (w 0x1e14007464f8c9e 0x22ce3b3800e9163 0xbf23b1c763001d 0x18ca45ac31903ee) (w 0xe9c19648b78b6e 0x12cc249848f1173 0x11fc45c48bb895e 0x1b1e363859a9173)) (q (w 0x124c45ec3a30961 0x22ec221843d065a 0x2206440860e917f 0x2306249848f0659) (w 0x1224461c36908cd 0x17e62de85f8918b 0x4aa463c29104fd 0xcb2095c12d0012))) (q (q (w 0x127c3fe412d8746 0x127c3e848c98eae 0x1b0c30248cb8e86 0x233e13f861f119b) (w 0x1832468c22b05ad 0x234e2ec827f0b7e 0x190a323c6ab0c8d 0x175a321c6a50d86)) (q (w 0xe342cb48d5914a 0x3a46bc32d0ac6 0x17042fe475f8ebe 0x1e9c14d87fa8bfb) (w 0x122419648d98fa2 0x237635c86b691b7 0x66a2dfc5bf0bb1 0x16c430045d9838e)))) (q (q (q (w 0x66a2d8c5e3047e 0x1e140cd46018ed6 0x6342db85e68ed7 0x179e2a9857e8b6f) (w 0x155c2ec4785888a 0x17660c2857f0b02 0xa3a46fc3cb0831 0x181a470c1850312)) (q (w 0xa0416b8607915a 0x23962a9853691c7 0x1914473c6b90ca1 0x23ae2a9857a91d3) (w 0x23b62d185a70fbd 0x66a477c8670c91 0x15fc2c08271039a 0xe1425848f183ee))) (q (q (w 0x6140c4828891e7 0x5d418c844511e2 0x4f405548f18566 0x1e3a47ac26f07ee) (w 0x23d247bc73d093e 0x4ac02948f9811a 0x1d1a47dc38508fe 0x12743f748a99152)) (q (w 0x1182454c8a9093e 0xee440048fd86da 0x212436048ff9036 0x2022424c59b061e) (w 0x1352480c755093a 0x127c3fd490389b6 0x1d6c00749058eaa 0x2386470800e8eb7)))))) (q (q (q (q (q (w 0x1d4c483c4b90e9d 0x242e0c281b29213 0x1a2a365c65d0d95 0x1b0c33a490d8b7a) (w 0x15d2488c6a5121f 0xb62489c51910a2 0x1aac34a491583c2 0x24662958615122f)) (q (w 0x146c33ac8750ce9 0x1a46361869090eb 0x2002014c33d0051 0x163248dc7a9034a) (w 0x243c35a491d914e 0x24863488684923f 0x166427e84db1225 0x162446e86a69227))) (q (q (w 0x226416b49238ae2 0x249e35885a8924b 0x24a60c680010bba 0x1d52495c1db03c6) (w 0x1ae4349492d8a82 0x1a4c35c8666925f 0x209414d87d88d27 0x24b649687569263)) (q (w 0x2143c22b050d 0x9f22d4c5ab0b52 0x1a9411585c30c0a 0x1a1e46e86868b57) (w 0x14b2499c53f0b15 0x216c2ba49358a82 0xa6c38a485b84fe 0x226416c49378532)))) (q (q (q (w 0x24e60c281b09133 0x24ee3e581e10f39 0x24f63c3829b0f15 0x135a2e0c5c10c35) (w 0x62c260461b834a 0x24fe43186b48983 0x15d24a0c29b0621 0x16f4312494389b6)) (q (w 0x251e0e78028928b 0xc444a2c9450d15 0x252e14d87429293 0x236e230848511b5) (w 0x11924a6c3f10ac5 0x181c16a494f8246 0x254e346867a92a3 0x9c42b149558c2e))) (q (q (w 0x8dc16b49578b2e 0x13dc4aa82d892b3 0x1ae433b495583c2 0x256e1f583d48cef) (w 0x13cc34a86ab0cf1 0x170416a46798a52 0x18ac358863a8d2b 0x22e231dc32506ce)) (q (w 0x12bc25988b988fa 0x1e6410986ec92bb 0x257a4b0c21512bf 0x16644a1495f906e) (w 0x258e27e858e9287 0xcb24b2c29f0fbd 0x107c20c8337085a 0xda400783cb12cf))))) (q (q (q (q (w 0x1d0c24e87d306da 0xdb43e949698ece 0x34c3a188b3093a 0x25b624e874292d7) (w 0x25ac4b4496f8fa6 0xcdc20e49699196 0xe5420e496b8862 0xcb41f383e90956)) (q (w 0x25ba4b8c96b12ce 0xf9c218832d06d2 0x232c013841d083e 0x4b24b4c9690046) (w 0xf9c4b4839d111e 0x232c013841d083e 0xf24235488f8046 0x25d627e851c92e7))) (q (q (w 0x4b2334c6ab0cd1 0x11fc25546ab874e 0xefc19b840f065a 0x25de1df86ab073a) (w 0x25e61ce83370659 0xcb24bdc8fd08fe 0x11f4255497d88fe 0x11fc230497f885a)) (q (w 0x25ec00780d312ce 0x5e4257497b92fe 0x11f406884631156 0xeac3558967085a) (w 0x1f4c4bb897b0746 0x25a44478743093a 0x107a447c8cb0ece 0xcb2455c023004e)))) (q (q (q (w 0x9c1ce496987de 0x8c013841c92ef 0x232c3b3842d036a 0x25dc0da497b911e) (w 0x25ec44787670d56 0xda44bf832c92f7 0xcdc3a1849d0fa6 0x25fe4bd88cb072a)) (q (w 0x6d644787670369 0x232c45585c90839 0x6d4011897f12f6 0x134c277851a8b93) (w 0x199434488ab840e 0x1aa42e185bb0be6 0x136c41b89430d4a 0x1c0c3ef807d053e))) (q (q (w 0x25c421a84330712 0x1f6c3ec84210382 0x1e2c20e87d70362 0x6743b385990b92) (w 0x25ec44787a31196 0x6d400f802312fe 0x6d61cb84aa8363 0x172621684310659)) (q (w 0xa22f9c33d083d 0xcb4459841d06b6 0x1d9c1df83cb10e6 0x6c44b3836906da) (w 0x110419641b186d2 0x25bc0d888ca8ccb 0x1aa60ca82cc8363 0xe723b3c5c90839))))))) (q (q (q (q (q (q (w 0x223e0d888738d56 0x223a4b8c1e10f71 0x223e465841f077e 0x1f441ce83a30ecd) (w 0x223c3e981b10936 0x223e1f4832c8ecf 0x15ec2c0826d0ac9 0xcb44b588ca92f7)) (q (w 0x25fe3e9847d08fe 0x146c10384cb09e9 0x16f434285f50cf6 0x184c30b85c30b72) (w 0x166427e82d90c22 0x103c46545b983c2 0x6c44bf84ab08c2 0x25f20d8c7d30ece))) (q (q (w 0x25b40d8461188fa 0x184e21385728363 0x1aac1d183bf12cd 0x1d0c465849d0fa6) (w 0x11641ce41b18362 0xcdc3b3c4170cf7 0x11f419683a712db 0xb824bfc47f0b92)) (q (w 0x12e43ec49818456 0xda41ce49838fae 0x10b42e4812d130b 0x22cc01284170862) (w 0xe5420b412d8122 0xda42e484ab072b 0x6c40968463130f 0xdb4231412d92fe)))) (q (q (q (w 0x1182231c12d12fe 0x25fc0968463009e 0x118e35584aa825b 0xefc0d8841112fe) (w 0x2334342412d825a 0x136429f857a8363 0x1ad428d858912ff 0x22aa4c4c5990d0a)) (q (w 0x16f434285f70cd6 0x182430585c30b76 0xa7c26d827f0c0a 0xb2a2ddc1a50b32) (w 0x74427645bd84ca 0x16022e1c57b0afe 0x4b44b74605839a 0x132e265851a825b))) (q (q (w 0x16e2096c12d1195 0x70c4854609842e 0x232e14788ab8516 0x105a37dc6fb001d) (w 0x262e259896f8732 0x18aa4c6c26b0631 0x18ae1928001124e 0x24a2493c26704a5)) (q (w 0x159a4c7c22d046a 0x3a4c8c59304e2 0x934147418f831e 0x12cc1c584ae9327) (w 0xc9c1958449132b 0x26662888596932f 0x23ca4cdc32d07e2 0xb82479c36f072e))))) (q (q (q (q (w 0x6cc144499d849a 0xc620d9c197055a 0xd4c257499f83ee 0xfc42cb49a18962) (w 0x1e3c24d87909347 0x269e275857a934b 0x26a62c9827105fd 0x106201ac0350659)) (q (w 0xfd429a49ab8792 0x26be1e28465135b 0x15fa492c925061d 0x1b6a0e8c57b03a2) (w 0x26ce3c389b180ca 0x1f22d8c5b10319 0x21924dac38b0722 0xa9c1f2838103e6))) (q (q (w 0x4cc2c6858f0546 0x173c35a830d0262 0xe1423241f38c3e 0xb7c093438188d6) (w 0x2dc0a743e5812e 0x93429e49b7893e 0x26ee35c85d49373 0x26f60bb83ad0961)) (q (w 0x21762cd885d0ae5 0x239c36249bf8a82 0x55c08481f29383 0x22bc16c41f38b4a) (w 0x10624e1c107136e 0x168418649c58866 0x13e4168852e938f 0x272627e84f285a3)))) (q (q (q (w 0x8601083510071 0x19024ddc9bb0ca1 0xe84320c3251142 0xeec1d9862a9143) (w 0x1b26364859a9397 0x19ae335868d8d1a 0x2736221843d0659 0x53a332c43b0cc9)) (q (w 0x55437a49cf820e 0x73c01b49d18d9e 0x2756126853693a7 0x53a440c88104f9) (w 0x235413e49d78bb6 0x2766112831891ab 0x166a4edc1c11215 0x1adc35c89dd8d8a))) (q (q (w 0x192a4f0c58b13bf 0x102c365c59b0d96 0x27962ed884a93c7 0xa324efc9df0b11) (w 0x1b124f3c1af056e 0xc9235bc6b70d72 0x3144f146338c66 0x136c33584d093c7)) (q (w 0xe7c255466b8f32 0x27ae0ba88be93d3 0x192a4f6c43b0b85 0x1adc2c7464b8cba) (w 0x5cc25946b78b36 0x27c62e086cc93df 0x183a4f9c59b05b6 0xa7c440460f8c52)))))) (q (q (q (q (q (w 0x42439e49f58176 0x105c012841893ef 0x27ee148831893f3 0x105a4fec60f0501) (w 0xae42c049ff8842 0x1a2e346868a9403 0x10cc2e1468d8a32 0x281621984aa9407)) (q (w 0x242a503c0b70e79 0xa241458a098046 0x283608b89f29417 0xa2414581971411) (w 0x283e1f585c29413 0x283a508c0c5029d 0x1cf2507c32d0cca 0x21ac2ba4a13936e))) (q (q (w 0x285626d84d090d7 0xc9250bc2b10511 0x1a1c2c4462f8c5e 0x1bf250dc5191433) (w 0x1e1c49e829f02ea 0x28762a98596927b 0x287e2cf879f1182 0x1604510c1c709d9)) (q (w 0xaec066828a9447 0x289e08b8452944b 0x159a318c6310649 0x28a629a853d04d2) (w 0x17ae19288b70bd5 0x11aa329c65d0ca5 0x27c42cd48b7824a 0x28ae436879893e3)))) (q (q (q (w 0x1e52335c66b0f29 0x1a144204a2b9456 0x1b0437e86c302ea 0x1e54515859b084e) (w 0x27c416b46c18f32 0x28b624785968d87 0x27042284a2f8ab2 0x28c608789c18b36)) (q (w 0x28ce25883ef0965 0x114251ac8c10b2d 0x1b1435c865113ee 0x125438f846d0b36) (w 0x1ae6515879c8ca3 0x1b1614580230511 0x27de50f85a30f39 0x12fa50fc2b50afd))) (q (q (w 0x62412c44bf8316 0x95e0c4825684b3 0x9520f4c18703d1 0x62412942558312) (w 0x225e0c4889684a7 0x26424afc30112bd 0x5fc0f2499187ea 0x21562d1885483cb)) (q (w 0xd9a2a7c4c90a9d 0x5fc0f34367863a 0x13a626284e883cf 0x15322a8c4c90aa1) (w 0x60411f454d8992 0x8f60c0823c847f 0x14320d5c17d0355 0x131c285450d898e))))) (q (q (q (q (w 0x6b60be81ac8a17 0x12f219ac31b0669 0x60c25d44bd8306 0x212e24e884a8977) (w 0x22324f3c0cd13cd 0x168c430488d8b46 0x249e0c4892690c3 0x6ca2ffc1810bfd)) (q (w 0x125447d41b38326 0x24ae0bf892a91f7 0x21224e5c31f1395 0x16cc0004a378b42) (w 0x16d62da80008b67 0x22d6c5ad0001 0x17740c640018b5e 0x17762ef818c8b5f))) (q (q (w 0x6322efc5e10319 0x17940c645e18bc6 0xc963168324831b 0x166a250c6590941) (w 0x19742e5459b8d9a 0x173631485cc8b97 0x197a2e8c6290ba1 0x1ac431a45e38d62)) (q (w 0x17b635885ec8bcb 0x17722d6c6b30b59 0x1acc19245dd8d66 0x63518000864b) (w 0x18ba2efc6a30bbd 0x1a0c2f046298d46 0x16ce32d85b28bc3 0x16d2316c65b0c61)))) (q (q (q (w 0x61400745b58c3a 0x64e0c9800e830b 0x3a0c5c18b001d 0x61c007417b82f6) (w 0x6260c4800e830f 0x3a0c8c191001d 0x1dc4007461d8e76 0x18c63be800e8c5f)) (q (w 0x3a31ac779001d 0x1e0400746598e3a 0x19763ba800e8cb7 0x66a007c6d7001d) (w 0x2c0cd4007800e 0x36006819a8017 0x12ea0cdc3210979 0x130c0cd44bb8642))) (q (q (w 0x12ee26184ba8337 0x284225ec5a10615 0x168c420465f893e 0x1a8e1c888fa8d07) (w 0x278a358c1531385 0x108c31646b3893e 0xeac36046cd884a 0x1e3c4d2859d073e)) (q (w 0x12bc3cf879d12de 0x15642aa83f50956 0x12fc29a853f07e2 0x13f451a879e8d83) (w 0x1e5c26d851909f6 0x1e64507879d0daf 0xcb41f586c9121a 0x168c3cc471d8f2a)))))))) (q (q (q (q (q (q (q (w 0x1cec507879c8e77 0x2694255839f0e3a 0x1b041f483c107ce 0x43c16b46c1865a) (w 0x1dc625f85348e3b 0x21643bac49d0e79 0x11d40b7871e8ef3 0x11841f881b48efb)) (q (w 0x1b041e2847d0a6a 0x242a360c4bf065a 0x1c0c44781803e 0x45c4db48418016) (w 0x5440b486fd0e7a 0xe7c36b879891f7 0x1c7c24a84b10daf 0x277448688ad0e3a))) (q (q (w 0x2d439e49c38d92 0x284614f89e39102 0x1e1a51cc7750f21 0x2846115824d1422) (w 0x28e450889c30f11 0x1e444ca84350dfa 0xcac04d83d30456 0x1b5c32884aa9387)) (q (w 0xec43ba86c9121a 0x1e1c49e89e28ca3 0x24f61b0839c8daf 0x1e2439e811708ae) (w 0x21fc32986d7049a 0x12a437e87750456 0x270c328840f086a 0x12fc29b809b07a6)))) (q (q (q (w 0x1e543c886c10656 0x19463ce87710762 0x1c7c24a88fb1179 0x27742df88ad0e3a) (w 0x232c3c346d790fe 0x21fc32584070176 0x1bf400280950136 0x11143c789a507a6)) (q (w 0xec42e184210866 0x1b0419586510ee2 0x1cec2e1879c8ca3 0x26c29b48fb8ca2) (w 0x23ec21989c387a6 0x194429a873b0f3a 0x1946360832b097e 0x124c47dc3a30955))) (q (q (w 0x1b0425f832b1452 0x2846154831093c7 0x10843c887751455 0x278c3ce853f1477) (w 0x138c43249e38ca2 0x1de435a44e389c2 0x14fc236858d0f22 0x19444f185530f3e)) (q (w 0x13ca3bcc6c111f6 0x272c0c683650a0a 0x6a426783310c5a 0x102c1d981b9052a) (w 0x2ec20388810502 0x192c307824d0f0e 0x21fc2cd87890cee 0x269437e86d713ba))))) (q (q (q (q (w 0x108421984450f1e 0x1e4c29e822b0ef2 0x1e5425f87590f1a 0x1e5c3c886c106e2) (w 0x19444f185530f3e 0x1404a88ca8353 0x1b5e0fa81e8899f 0x2404c877985c2)) (q (w 0x28f642c861e93c7 0x23ea51fc32f0739 0x290636086511322 0x290e42c86b50b19) (w 0x1e443ba846d0f3e 0x291e345851c948b 0x29042a98a4511f5 0x2906328853f0d82))) (q (q (w 0x14fc5208a3b0f39 0x133c3c34a3b8ca2 0x21fc32584070176 0x1e3c4d283d30dfa) (w 0x108451d8433088a 0x6a41d885331482 0x6a632886c10656 0x1e6239dc73b0f39)) (q (w 0x28ee3cf89a58b3e 0x180a520c73b0aa6 0x29040d44a458b66 0x16fc50941a98ca2) (w 0xda4230465190fe 0x190c2034a1388fe 0x11fc47d46438ae6 0x2906365840691f7)))) (q (q (q (w 0x2926202832f1309 0x108447b83a30d96 0xec41e4878f11f6 0x1b2e36081a91426) (w 0x27dc3cc48fb8e76 0x27da509c38d13ef 0x230a4fbc461070e 0x11fc39e89b7020a)) (q (w 0x11fc50984b102a2 0xec4524864d10f2 0x11143c786fd13ee 0x284c2558a050842) (w 0x11fc365859911f6 0x9f20d4c6c10352 0x42432f46c18c1e 0x23ee1f489ac8d97))) (q (q (w 0x26b629b83eb0a79 0x1e644e489530d91 0x1df441a49f78f2e 0x1a1435a851d0b12) (w 0x20d60fe85108efb 0x25141874a13945a 0x292604a83d2945b 0xeb4525c16d0961)) (q (w 0x1a1c2c543ad892a 0x293651e83108d0f 0x293e188884f0ae9 0x2122528c3b10a71) (w 0x7744324a5392be 0x295e08489b694ab 0x5d40b786fd0e3e 0x13f435b4a5982a2)))))) (q (q (q (q (q (w 0x291a35bc7970f32 0x26dc37e4a4789fa 0x7041444a5b8e7a 0x4141d8846494bb) (w 0x1b5c4ce4a5f880e 0x176e2ed89b68daf 0x1e6c2a0846d1485 0xcb4247879f0352)) (q (w 0xcb423e87910eea 0x2ec32147758f3a 0xee408489c08c87 0x170a530c78f0e7a) (w 0x1dd419683f507de 0x28f651e830c8eeb 0x4244db89bb08a1 0x5440ba873d0dfa))) (q (q (w 0x27ee10489fa94c7 0x163438e852508a1 0x299e3ba84ae94cb 0x1e2a52cca590e79) (w 0xeac52c8a6994a6 0x29ae43f85bf02a2 0x53c1cc80ad0839 0x5bc38f873d0212)) (q (w 0x1e52536c4ab02a2 0x1e3c1d58a6d0d06 0x1dd4255839f14d6 0x16fc42c86850f32) (w 0x29ae3ce8a6710fe 0x2902441c22b1105 0x1084520c73d016e 0x1e3c1dc843d0dfa)))) (q (q (q (w 0x6a43cd832d085a 0xa7c3214a6b94d6 0x29b605b84068c87 0x12e442a89111391) (w 0x5cc53449118a82 0x54421386fd02ea 0x27e4048875a94df 0x1184232804f0832)) (q (w 0x1dd4196875b877e 0x5440ba8a6894e3 0x166c43c8a5b14d3 0xeac0a88465020a) (w 0x29a61d58a6894b7 0xec45348a410df9 0x29c43c78a6f14b6 0x296e3ba84af0956))) (q (q (w 0x1e72534c4fd13c1 0x296e535879114b6 0x29be05b815313ad 0x26da538c39f0961) (w 0x1b6439e8a7382b2 0x166c43c84b10756 0x194253ac465020a 0x11940828a7502a2)) (q (w 0xf9c21e878f0dfa 0x29ac3c88a5b085a 0x23da328c775065a 0x23da3adca390eb6) (w 0xcb4328875b085a 0x141c43246518eea 0x82428f475b8a12 0x296e148856b0632))))) (q (q (q (q (w 0x29ae18c81f70451 0x1a143528a5b0ae9 0x299a52dc6a50ade 0x299e19686510876) (w 0x283e1cb8a0f08c1 0x27b429f88590ef9 0x12ac1d586d9073e 0x299c3c8879709fa)) (q (w 0x194421d87750f32 0x20d42cb46d9865a 0x1e7c533c55d0efb 0xcb432887750db2) (w 0x29d608284668db3 0x283c2554a7786c2 0x1b64507c32d0876 0x118236cc6510eea))) (q (q (w 0x15fa53cc3b106c2 0x29ee2c682910a7e 0x299623a810f14c9 0x251618889450a3d) (w 0x28e253ec2b50b01 0x1dd432886d9141e 0x42423a84508ca3 0x133e04d84ce8db3)) (q (w 0x1e2c41b8a110df9 0x5b40a8816f02d2 0x283e197841e8eeb 0x1a02226c44d0a51) (w 0xfbc4d146818b6e 0x23742c449a392ae 0x29fe27e85889423 0x107420b809507ad)))) (q (q (q (w 0x142e33f850a9503 0x153e2ba82630a9d 0x2a0e2ac83c10a69 0x10722a7c54f0add) (w 0x156c29b4a8581a2 0x101c1d885348ab7 0x2a26197841c950f 0xdd61bf837509e5)) (q (w 0x7a2545c54114fd 0x2822546c2e105de 0x95a504c5671112 0x2a461708a8f84ce) (w 0xc42549c33b0659 0x2641ea4a958c3e 0x4144684a9788ce 0x12f2468c4650a72))) (q (q (w 0x7ca54cc21f054e 0x26c4f141f388ea 0xa9c10f830a93c7 0x16342a585490eb6) (w 0x15045214a9b8b1e 0x40447c81029487 0xca41a58a8091f3 0x2a7e1268288953b)) (q (w 0x404081808d0155 0x177c2f781e4811b 0x4060fd807e8157 0x9622f7c0eb0afd) (w 0x996147828d04ca 0x10be21b842f0659 0x10fe223843f0659 0x20f2223c3f512f5))))))) (q (q (q (q (q (q (w 0x15fa41ec3ef0716 0x2a5c2304aa18aca 0x2a8e1638580952f 0x2a962af82af0af9) (w 0x2a9e26c85190f31 0x2aa6194835512f5 0x2aae36389170a51 0x106a556c24b051d)) (q (w 0x9c42b24aaf8762 0xca419586509563 0xe0c1c28a049567 0x13b40cb85648707) (w 0x1bf41dc8a40956b 0x290621984450f1e 0x53a55bc3cf0a79 0xe2c1964ab9816a))) (q (q (w 0x155c12485388717 0xa0c44087869577 0x14d255ec22b015a 0x93450549c39386) (w 0x1514023863a957f 0x165a31dc58909ea 0xda454b4ac1870e 0xca42ae85c29587)) (q (w 0x299e533832c958b 0x18ea563c32b1585 0x1e343c989f709fa 0x277433b88590d6a) (w 0x2a9a31dc7990f2e 0x14fc2c14aa786e6 0xca419b8a809593 0xc9619286369597)))) (q (q (q (w 0x2b3610c821f0b6d 0x17fa567c2750ae1 0x1a7c2a64ad184ba 0xe144b44ad38c5a) (w 0x2b5e29f89c295ab 0x21fc29f864b150d 0x34c20c4a879456 0x155429a4ad9879a)) (q (w 0x14ea56ec3c115b7 0x18b434f4adf8506 0x2b861f383d68d3f 0x1ae2571c64b0d31) (w 0x1e2235cc53f0aa6 0x231408282df0d86 0x14dc0fe822b0a22 0x1e2625f86b90b2e))) (q (q (w 0x1012572c3b9080d 0x136c28f44058772 0x2ba62a08a2a95cf 0x2bae19b83cd082d) (w 0xcc42a280b10c55 0x101429484070032 0x11143c786fd0772 0x1e343c984210866)) (q (w 0x11b435b40198eb2 0xd8c00c86b78956 0x27dc325891706ca 0x1e6c25c887f0d8e) (w 0x1e5c3ca8ab30d56 0x4e424c40198f3e 0x110425984ab06cb 0x1aac00c81a9064e))))) (q (q (q (q (w 0x27da00cc7911566 0x12e42a08a8b089a 0x1b1c48b87910f32 0x643ce89dd11ba) (w 0x11363cf87970f2a 0x10842188ad71455 0x643ce84bf1566 0x1d66226879b0352)) (q (w 0x12cc25587750931 0x1e6c0d483270eb2 0x1e742cd8627089a 0x1e6455986ab0032) (w 0x10cc23f8a968033 0x2ba43ce444d8cca 0x645598421089a 0x1e6c25c89f706c2))) (q (q (w 0x11363cf87970f2a 0xd044bd8aa70c75 0x11fc54586510f3a 0x243422684ab08da) (w 0x277436489f711ba 0x2acc355879b0972 0x1e643cb84fd0f2a 0x6600c844b0f3e)) (q (w 0x1e3c37e8a07150d 0x110421884430f3a 0x640d484bf0842 0xf2419b84168033) (w 0x1e7c00c86b6889b 0x290200ccab30d56 0xe1c1ce463b8842 0x1aac32888c112ae)))) (q (q (q (w 0xa22328c0191566 0x14bc3c386b78456 0x1e3c37e83b9053e 0xa4432884310886) (w 0x134c2ba832f033a 0x213425c84db0cd6 0x1e5c3ca8669122e 0x1e6431d879d0d8e)) (q (w 0x18ee21087910f36 0x11b43c88acb14c1 0x125c38f879b1182 0x2acc355863b0956) (w 0x1ae44e1463b8032 0x2acc2108431097e 0x194631d81a90032 0x14dc1488abd12d5))) (q (q (w 0x2acc2a9857f1386 0x194431d81a90032 0x24f4227466b897e 0x1d6619b84170762) (w 0x109c37e817314a5 0x270c52c86b90f16 0x21e432987590f1e 0x19ac3ce859b10fe)) (q (w 0x12ac0a8846d097e 0x2acc35586510966 0x18ec0d480190f22 0x199441a89568c77) (w 0x103c1ce46518902 0x2a5c335c461081f 0x1204255865106d2 0x2acc35580190c76)))))) (q (q (q (q (q (w 0x120425584210f12 0x2acc35580190c76 0x18ee1dc8a628033 0x12cc25884411181) (w 0x1ae62e082d88ca3 0x623bac60f04fd 0x18ec38f47899476 0x191c536463b82de)) (q (w 0x1e4e52c85d70e7a 0x20d63c585a70f31 0x1e6c25883b90f26 0x23041d1878f0dfa) (w 0x199421984450352 0x1e243c880190882 0x1e4e00c873b0842 0x1e6c565863b0f1d))) (q (q (w 0x11b43c988bb0f22 0x1d6231dc7891182 0x2d44e1814f1376 0x15fc15a8787097e) (w 0x1cf4084863b0aa6 0x5443c881750dfa 0x2304247846d1176 0x1e4c25584970e3e)) (q (w 0x1cec00c88350f12 0x299c3ce463b8032 0xe9c25387990b46 0x1e4c45d863b0746) (w 0x2b0a31dc0190f12 0x10cc21d84810352 0x26943cf84410cca 0x199237ec63b0032)))) (q (q (q (w 0x49c232471f8746 0x6437e873a8eb3 0x12ac2408a3a8dfb 0x167c533879e8f0f) (w 0x1aac1d3847d0f32 0x1bf439d87870746 0x159200cc0190c76 0x1bf62be863b87e2)) (q (w 0x1d6a39dc2710af9 0x11423c3c54b0a92 0xcf420e4789821e 0x20d621a841c8f27) (w 0x1d6a4d2c2a90f69 0x17fa4fbc4e509ce 0xa8c1864a078116 0xc34131858c9457))) (q (q (w 0x82c10785ae9477 0x226644c830e9483 0x294e24a84910659 0xa841864a598956) (w 0x82c107818c94c3 0x299e13382e094c7 0x1c006800b0ebd 0xfc41f3853494db)) (q (w 0x2a9e1f383d2950f 0x11824bec3ef12f9 0x2922559c4670132 0x1a7c2a74a4987ce) (w 0x1a7e1d584b08a9f 0x2af611282c30631 0x8256bc3ad1399 0x8603d807f0396))))) (q (q (q (q (w 0x293e10a84db149d 0x217e2ba885f09a9 0x2ba63af8885156d 0x17e09f81fb00bd) (w 0x1d42576c10f1229 0xfd42e14aef9222 0x2bce19e839c95e3 0x2bd648a893f12c5)) (q (w 0x14aa223c4470af5 0x2ad42e14af7846e 0x248428c497b92f6 0x1a4e34985289243) (w 0x146c26981ff09e9 0x1664486886712a6 0xc4235ec6bd156b 0x24c0c44af9919e))) (q (q (w 0x119c1f4838a95f7 0x9a4129438b88d6 0x14f257ec53d0a6a 0x9a429e4aff8792) (w 0x14f2580c3c90a6a 0x2c0e1e48b0104a6 0xc3a57cc29915f1 0xf9c20e4b0582c6)) (q (w 0xa2a583c33d0be6 0x242c0cb81c304b2 0x6844944b0984ca 0x12e429441a7834e) (w 0x2c3610b86dc9617 0x81c14081d71301 0x1a1e343851a9303 0x16042bf84d90a7e)))) (q (q (q (w 0x17b62f685ae961f 0xc9618d83250669 0x81a588c92f0a59 0x8dc13d4b138bfa) (w 0x21be4378206962b 0x2c5e1ac834f0839 0x2ac20ffc1ff05a9 0x10845444b198b26)) (q (w 0x2c6e109830e9513 0x22dc1ea83e908cd 0x2c7e2368466963b 0x81c16a819d0d6d) (w 0xf5235bc5fd0b82 0xaa43834b2187d2 0x2c9611682d49647 0x2c9e25984910d55))) (q (q (w 0x1942594c8cd04fd 0x1c7c2584b2b8e3e 0x162a597c4af165b 0xfd42bf4b3189fa) (w 0x2cd61a6833e9667 0x109c188884f1285 0x14aa427c5990552 0x3142034b378972)) (q (w 0x1d4408387309673 0x169c4164b3b8f8e 0x2cfe2cf8518967b 0x18c234ac6950b35) (w 0x1d8a5a0c00b000e 0x18725a1c00b000e 0x2d16006800b000e 0x22ca5a1c00d1685))))))))) (q (q (q (q (q (q (q (q (w 0x2d1e003800b001a 0x222629b89ad1111 0x165a5a4c3e907a5 0x198c0cd4b4b83fa) (w 0x74416546638b6e 0xf0e1e1832c8597 0x2d3637985410ddd 0xb825a7c541100d)) (q (w 0x265424c425784ae 0x12e43d64b51895e 0x2041c7806096a7 0x14fc5284b5580f2) (w 0xc9c194849894a3 0xc625acc9a116af 0x109c3a34b5b858a 0x2d7e27e874e96bb))) (q (q (w 0x11b45b0c421095d 0x10644fc80d696c7 0x15fc1ac8a2096cb 0xca45114b678afa) (w 0xfc65b3856507e2 0x146a511c59f0b15 0x2dae10a8b6989b6 0x1192260c5310981)) (q (w 0x1a4c26845318242 0x167c27e868c8d27 0x2db60f084f48d1b 0x190a5b7c8ad05a9) (w 0xac4324643884e 0xad4144402b805a 0x12e443486c8805b 0x1f2c213870090d3)))) (q (q (q (w 0x1ed421386fe96e3 0x2dd6158831896e7 0x9a4299809b04b1 0x2de644e84aa96ef) (w 0xa2a5bdc2690511 0xad450f841916ee 0x2dfe25f853c96fb 0xa34144809304b1)) (q (w 0x2e0e1ab80369703 0x2e1617b82f31689 0xee45728ae30a5d 0x2ae60a98ab895c7) (w 0x2e1e20b834f0b01 0x1c825c4c04b00c1 0x8945364b8b820e 0x120c44f4b8d8446))) (q (q (w 0x2e464d9873e971f 0x2e4e258842d0d55 0x25f25cac5c90965 0x10445244b978862) (w 0x2c661fa8b189493 0xc3a55ec1711579 0x12745134b998b42 0x25d62cf8974944f)) (q (w 0x258a420c00d1081 0x127c59c49638b3e 0x2b9624d8ae49673 0x2a7236cc49d0db1) (w 0x54c52b4a9d86a6 0x28ae2ce8a2a94af 0x2e1a5b5c5a316d5 0x13245694b87886e))))) (q (q (q (q (w 0x2bd62cf8af495a7 0x26fa436c5a310d9 0x167c50d49bf8b3a 0x1d6e263875a9437) (w 0x28ea4fbc4c513ed 0x131c3c34a3b8b42 0x69e0be81a68f0f 0x29ba271c4c509c5)) (q (w 0x127c2ed4a6f893e 0x296e2d18a5a8bb7 0x2c3a4f0c59d13c1 0x1406e4b0f8b3e) (w 0x126c20240db81b6 0x101621b8aca81bb 0x226221bc5a31515 0x168458d4a8b8b42))) (q (q (w 0x2e6e2d086949637 0x1aa527c5a7149d 0xdba035c0010b8e 0x14da22ec04f08ba) (w 0x49a2e3c9ad0ace 0x1ef25cec003000a 0x1c8c0828a6f066e 0x5b43a081730e02)) (q (w 0x12ac24087cc94df 0x5b40958a6f0b42 0xd341a581770f72 0x29be25c84d28697) (w 0x242a5cfc665143d 0x14f25d0c259000a 0x13f427a40998132 0x2c0c24ba38fc2)))) (q (q (q (w 0x2e9e2368a70974b 0x2ea640f84db1065 0x6aa5d5c5430c65 0x7045c041ab8bd2) (w 0x272e19889ca8bd3 0x20ba50cca190a35 0x20925d6c81b09b6 0x196a5d7c81709b6)) (q (w 0x2ec6003800b001a 0x2ece3fc85410ff9 0x16325dac53f0a75 0xa2a327c6d90c9e) (w 0x9344444bb781a2 0x2eee1dc85289773 0x2a7a5dec4950b91 0x2d0255fcabf0382))) (q (q (w 0x3432d88b10a82 0x62a5dfc0070016 0x2f06003800b001a 0x6125e1c2411081) (w 0xfac2b24bc5801a 0x20b42a08828978f 0x1cd423a88089793 0xda433284aa9797)) (q (w 0x2f3e05b8ae4979b 0x25ea5b9cb730f4d 0x136c2b84bd187ea 0x2f561e4853497a7) (w 0x2f525ebc3c913f1 0x8945a24bd98a7e 0x2f6e18c82e505c6 0xa2a5eec09105c1)))))) (q (q (q (q (q (w 0x2f7e1268a9f0046 0x8c0d78bc30515 0x107c1a6896897c3 0x109c57249698832) (w 0xd541a9858097c7 0xce619c839c97cb 0x2f9e219844501b1 0x159612682410ac9)) (q (w 0x14aa5f4c0d10ded 0x85c3694beb925e 0x2fbe2ee81aa97db 0x1632521c59d1485) (w 0x1ad4528c45114a2 0x2fc643f88590ca6 0x2fce48484db09a5 0xa3237ec6fd14f9))) (q (q (w 0x258c3a74bf581aa 0x18ec2c04bf78d6a 0x72c47c4bf98afa 0x2fee0ba8319095e) (w 0x1d6c4fb84250add 0x1af42c54bfd8b3a 0x13f42cf854109b6 0x2ffe0ba83188d7b)) (q (w 0x2ec42d4c018586 0x9f242dc29f084e 0x1444b94c03846e 0x127c37b404d809a) (w 0x17244b64c058e0e 0x11f423f832d180a 0x1c2424e86f6980f 0x3022603cc071813)))) (q (q (q (w 0x1bea603cc071172 0x302e003800b001a 0x3400580070cb9 0x340038186981b) (w 0xac45e085c6981f 0x41c3944c11856a 0x3056083872e9827 0x304a60bc5530af9)) (q (w 0x223c4fc4c13822e 0x31405a8706911f 0x1e840f087ae9833 0x43c08b87189837) (w 0x307e0848722983b 0x1c043a080b70f79 0x1bfc05b87a69843 0x2d43864c239832))) (q (q (w 0x2c0074c25834a 0x34003862e984f 0x345a04c298016 0x1b7403287409683) (w 0x1bac032874e9857 0x30be10381e1185b 0x1d4a589cb130b35 0x1d52618c6ef00ca)) (q (w 0x1192619c6f100ca 0x30d61e4838112d2 0x9fa61bc59f0d91 0x25245b54c39818a) (w 0x21bc1854949842a 0x30f610a830e9877 0x56c1864c3f8c3e 0x8d41404c418532))))) (q (q (q (q (w 0x6e4131818c9887 0x26ec36c4c458992 0x258441b87da988f 0x7260e482269893) (w 0x312e2d385a51055 0x1d32626c4fd16d9 0x2932627c70d02b6 0x16843274a4d8536)) (q (w 0x93429c464f88ea 0x1aa60cc86a898a3 0x1b8c629c0650e8d 0x1a8262bc78f18ab) (w 0x3166131854d159a 0x198a0cdc6610335 0x6b2330c5410a96 0x289a0d6c207002a))) (q (q (w 0x15ac2c5466386c2 0x254c27a456b8a36 0xb6453b84f898b7 0x16a253bc863121e) (w 0x11142bf4115822a 0x142e2ef850a98bb 0x30da2efc1070e4d 0x166a62fc4fd18b6)) (q (w 0x247c2c546b98d72 0x52416b491f89ea 0xeac25941499806 0x1b8a631c44518c3) (w 0x2b5c6304c658442 0x319e24883a495af 0x1c9a634c4b3095e 0x3182635c6e315ae)))) (q (q (q (w 0x5041864c6d82e6 0x216436188810c3e 0x2334431814898df 0x319c3934149846e) (w 0x111425784b30dc6 0x1c1c0a8815d02ae 0x31aa633cc41061a 0x1c1c0a8815d02ae)) (q (w 0x26b41e94c6b82b6 0x13c42294c718a7a 0x239c52844f18b1e 0xbdc3004a5191ba) (w 0x31d6161860098e7 0x1c9c241816f113d 0x2b0a63bc105020e 0x31ca561c32b08fe))) (q (q (w 0x31dc3f74c7385e6 0xafc2bf4c77822e 0xe8c4e64c798aae 0x12bc63ec4b118f7) (w 0x2732640c48318ff 0x5a445f438d871a 0x32161ee85509907 0x22fc0b98c650fed)) (q (w 0xb5c431861f061e 0x1fe411b8747020e 0x22a2632c7d10f4e 0x1e1446c4c878902) (w 0xe9425a47858522 0x12c421e83a49913 0x8dc3614c8b895e 0x323e4568958991b))))))) (q (q (q (q (q (q (w 0x28da648c2f90c01 0x8543fb4c93842a 0x1fd264bca37192b 0x326e1038c9983c2) (w 0x326c64ec1a50fe5 0x31ac5cc861f10a6 0x1e9c3de8747192a 0x326e3e887fd0f1e)) (q (w 0x134c26b834709d1 0x327e03286e289d3 0x4524a8c95104f5 0x258c3fb41158222) (w 0x5dc1d584b108da 0x1ad43fa80650dc6 0x31dc3c782d910c6 0x1ff43de8c9b0e8e))) (q (q (w 0x326e1d58c9e98ef 0x1ef43c78c9918ed 0x31841d6866498ef 0x328e23f86649943) (w 0x77c0d1819f131d 0x11fc4e6419f83b2 0x77e0f086948347 0x1aac34ac6650965)) (q (w 0x19924c7c491092a 0x329625884b3092a 0x32162958c850a5d 0x16dc2f186a10976) (w 0x51c3a344bb8b5e 0x1c9c08387468bc7 0x3242653c2d905f6 0x67c6534c9185ea)))) (q (q (q (w 0x67e3b487f10fc6 0x329e03480670b65 0x94a654c1d9040d 0x329c3a34cab8136) (w 0x30ec53187690fc6 0x8b411a87f503c2 0x6942d287690fe2 0x30ec64c89509877)) (q (w 0x1f4446c87f3034a 0x1ef43d3878f0ff6 0x30ee611874692a3 0x183c16c85e304fd) (w 0x178e4ee859b115a 0x53416c860704fd 0x7842f187470296 0x2774456819e829b))) (q (q (w 0x178e0bb869e833f 0x67c3a38c87193e 0x5363d387f5029a 0x5360a685a30fed) (w 0x308a0cfcca70319 0x12aa303c74713d6 0x5343fd4cad8842 0xa7c4f58706829b)) (q (w 0x1e9c3de814d195f 0x25443fd8c770f1e 0x2294303827c829b 0x32643d382d50c2a) (w 0x1e3c3de87a7195e 0x5344a887fb18ee 0x12bc1c689a2829b 0x31b21c6c4810962))))) (q (q (q (q (w 0x233c6204607888a 0x1b8c30387071846 0x32743a387a700ca 0x169c3fb48cf8f4e) (w 0x1c1a467c8cf12a3 0x1f443d382990f0a 0x319a3c2c7d1119e 0x8dc63781490c3e)) (q (w 0x227a0a4c7a70e8e 0x1c9c3f7849702d2 0x227e0828107022e 0x1c9a0a4c9510291) (w 0x22fc635816918ca 0x632467c7470fa2 0x2f41038ca703b2 0x17e42df814f04f2))) (q (q (w 0xc144ac86170c32 0x227c4678599060e 0xa5c14982990e0e 0x1d1c3c287f90292) (w 0x1ef43b487f10fc6 0x53463b878f0f4e 0xb1c62e41498fa2 0xc161d5865084f3)) (q (w 0x1d1c03286e302ee 0x31dc3c7814d0292 0x5360f082d48293 0xb6416a808b15a1) (w 0x1da625c8c5e860f 0x1e165b3826907e1 0x14ba441c88305ad 0xd642bf489f8972)))) (q (q (q (w 0x2a942af88cf89da 0x2566122855a8abf 0x1432552c859187d 0x136c43b46818d02) (w 0x277433b84f890ef 0x19cc2744ad18972 0x9ac1444c3f8b6e 0x120c5254c5f84ce)) (q (w 0x31964e684aa9497 0x2daa4bfc97f0b15 0x118a633c215145a 0x165c561855d0cca) (w 0x118a637c481143a 0x325c3c74c77958a 0x326633284ae992f 0x325e3e88c970ff9))) (q (q (w 0x1282657c0ad0519 0xdec545814b0c52 0x162c28d83e30692 0x13f44b1897503c2) (w 0x2374486878f0fea 0x1f8c5cc86210c4a 0x22a422585a10fe2 0x52c10a878e8297)) (q (w 0x1ef43fe8c970fee 0x169c424414b8fa2 0x1e3a250c7d10fee 0x12843e88a8b992a) (w 0x2e660b98c8a8943 0x12e42b881a1060d 0x218c53b884d040e 0xc3c30f862310a6)))))) (q (q (q (q (q (w 0x13ec28085970a7e 0x1fc43f984db18ce 0x7842cc814904e6 0x1fdc45484810f1e) (w 0x1f440a584a10fea 0x132c10346238f7a 0x18944298a77121a 0x13ec0f0830f0c3e)) (q (w 0x31bc3c787f30fea 0x22a431187fb0902 0x52c3e887bd0fee 0x1f4454584a10b32) (w 0x1f4463587468297 0x31ca0a5c14b0943 0x188e0a4814b0562 0x188c18c822518e5))) (q (q (w 0xac464846238296 0x3242429c1490296 0x52c4298319044a 0x1ccc2a0873690a7) (w 0x2a2e14d872094ef 0x1d5a11fca45047d 0x7d417f4a4580ca 0xc7c2064c6785c2)) (q (w 0x22c11f4c6f8636 0x235432f423f8302 0x19437648d5818a 0x325603286f29917) (w 0xda64bc0650da1 0xee436c403786ba 0x32c61fa856486bb 0x15fa659c0650de1)))) (q (q (q (w 0x269437f4cb59632 0x259438149a5926e 0x2ec37b4937926e 0x303a4b2c3f91846) (w 0x1943774c0f8016 0x32e606289b2996f 0x1d0c65dc0650dbd 0x32fe2a989c2997b)) (q (w 0x3306006800b0251 0x330e1ce832f01b9 0x3316378829b0db5 0x2012663c1850511) (w 0xb82664c7310212 0x1b92660cc0f1982 0x19436e4ccb80ca 0x333e6158018999b))) (q (q (w 0x1ae2668c22b0d85 0x334e08b8a370402 0x335626484c50add 0x4a266bc2671415) (w 0xa2266cc003000a 0xbac0054cdb85be 0x33064208cc099bb 0x309e003800d184d)) (q (w 0x4be0018005025d 0x331a66fc1170f41 0x24ec4124cc78312 0x2b4e1a48ad29277) (w 0x33862d282151499 0x1ea669c5a119a5 0x169c5524ce380ae 0x15962b2857e954b))))) (q (q (q (q (w 0x135a018c03101f1 0x32430e4ce5896e 0x155c2bf4ce7819a 0xfdc07d42c18582) (w 0x1042d9455787de 0x2a2e545873499d3 0x2c003800d0cb1 0x1c006863499d7)) (q (w 0x1fa44324ced8016 0x1e02432c777101e 0x7fc58a41c5838a 0x26c44b41ff846e) (w 0x11a23c0c5350a6e 0xed431544698762 0x1ee40f08a0c876b 0x102a44bc22b049a))) (q (q (w 0x11424e5c4071396 0x28361dc8ae50282 0x1baa677c1a514dd 0xbd45d84cf180ca) (w 0x2fb43a84cf385f2 0x33d64208c7097db 0x1d5467bc1071229 0x208267cc7cb0e6a)) (q (w 0x8a267dc7c703c2 0x1f1a67ec1970332 0x41c3684b0d961a 0x33fe59d82170dba) (w 0x1bca2efc5df0f79 0xb946604a45948a 0xb943004d0185c6 0x341664587509a07)))) (q (q (q (w 0x33d60068bc119e9 0x3400580070ed9 0x202408b87ca9a0f 0x1944db86ce9a13) (w 0x34361118cec9a17 0x1bf2071c0e30261 0x65c0e081cd153e 0x295c39b4d0f8562)) (q (w 0x2e02688c7170ffa 0xbcc5a04d1398be 0x191c52f4d1585ee 0x2dc52fc6c713ae) (w 0x1cbc17b8c0c9a2f 0x345e2368d169a33 0x341a68dc16b133d 0x239268ec2f705e6))) (q (q (w 0xd642764d1f9082 0x1b5a690cc170bce 0xa2c06c80090122 0x1d62691c24d17be) (w 0x2a1c514475991fa 0x188e0b586229a4b 0x304615688411821 0x349e3e681171015)) (q (w 0x2e9668d82f31749 0x19437281170db9 0x12fc5dc4d1b829e 0x9341458d29856a) (w 0x33e667c88249a57 0x34b641689bf1051 0x34be3e681e1104d 0x209449d87691055)))))))) (q (q (q (q (q (q (q (w 0x1da6419882f103a 0x2a82696cd2d1055 0x1bf4276832906b2 0x2a8615a8a0b0482) (w 0x34c642080071195 0x2f1600580071789 0x154c2f38a490a69 0x34d62a98b669a67)) (q (w 0x96269bc4db10d5 0xbe46984d3984d2 0xe1c17c85109a77 0x34f6209839d1346) (w 0x34fe50582451689 0x61600681850059 0x2e024f8c9f119f1 0x17a418c4cf987e2))) (q (q (w 0x282c5d08b809a83 0x1bb427e8b689743 0x1946a1c6f30dd6 0x1b740ef86ea9a8b) (w 0x352612288409a8f 0x2f2459b4d4b9416 0x2cc26a6c8291042 0x207c40d88170a82)) (q (w 0x19437b4d4f9032 0x8946754d518d9e 0x273c42587289aa7 0x355e27e89de9aab) (w 0x356617182e51761 0x354a6adc17113b1 0xb9c18c82e305ca 0x35761b68cc69aa7)))) (q (q (q (w 0x11726afc73b0df9 0x5f4622445d870a 0x25961398964988b 0x52a686c2251a19) (w 0xb0c5fd46238c46 0x21f62d3887c97f7 0x19825b4c5a316d1 0x131c28541838306)) (q (w 0x19860b38ad68a17 0x1a0256bccff17d9 0x5c46a94681898e 0x25262d3894899ff) (w 0x1af237ec2b50df9 0x126c50646bd8972 0x272e24d89ca941b 0x2a6a2a7ccd50a9d))) (q (q (w 0x15645094a9b8b4e 0xd4e1a98aa89427 0x2b8a0c1c4c90305 0x1694526449b8936) (w 0x291e2cf8a46949b 0x206244bc49d112d 0x1baa554c82b1a9a 0x1f8a571c51b09fa)) (q (w 0x353618d87eb01ba 0x119a2f4ccfd0bd1 0x8945ba4cfd9aba 0x24b40328b4c96eb) (w 0x34144368d4e9aa7 0x30c442c86b51aa6 0x109c6a84d539866 0x35466198d5318aa))))) (q (q (q (q (w 0x1d326a9c17702ea 0x34145f684fd16d2 0x1d5c42c86850e9e 0x264452f4d618eaa) (w 0xec437286dd18a2 0x21fc325840700ca 0x93418a828a94bf 0x1b3a6b1c0ad1842)) (q (w 0x1946b2c6f1084e 0x4240838d6314be 0x21fc64b85bf1a16 0x5bc0bb81751ac2) (w 0x358464f81511aa6 0x149c27c4a5f82ee 0xba43a081e113e6 0x1194230810506c2))) (q (q (w 0x101c3a483b10902 0x254c43f864b15ca 0x149e3a9874f0d92 0x37455583311755) (w 0x16d431f83670772 0x2b445b6837700c6 0x1d2c3a287391212 0x1d1c37b84270da6)) (q (w 0x1b244a9887f0c96 0x1d343a781e10ea6 0x2c40bb82e90e82 0x1d5421385270172) (w 0x1d1c0ba86f714be 0x165c24089c280c7 0x21b427d853f145e 0x1d345f6875116d2)))) (q (q (q (w 0x21643428427097e 0x5dc0ba86f700c6 0x18e52f87470eaa 0x3332293c2e914bd) (w 0x342c64b8a2f820e 0x297e43f85bf18aa 0x5bc0bb81750a4e 0x342a031c06302a2)) (q (w 0x21fc64b85bf145e 0x2eae05b89ce8a4f 0x2fb464fcb5f0a35 0x11b44f44ccd8eae) (w 0x258c346866513d3 0x1bcc3728cf11586 0x275c64b80650212 0x243435a8d05199a))) (q (q (w 0xa3405686c910b2 0x357c55084d9038e 0x5dc0b782b502a2 0x2fb435b4d5380c6) (w 0x33e26afc74f03c2 0x1d026b0cb9f04e2 0x149c6afc59b1abe 0x5bc15a81511aa6)) (q (w 0x315403188f102ee 0x7843a7452782ee 0x2e043a0819d1626 0x5dc17a8bed05d2) (w 0x297c17485269aa7 0x5bc15a81511aa6 0x149c0bb806311e2 0x348e15a8d228a4f)))))) (q (q (q (q (q (w 0x149c6918a5f1abd 0x5dc0b782b502a2 0x1baa031c06311e2 0x149e0f08cfb042e) (w 0x1a2e27e868b16d1 0x348e2598a330891 0x290a6a9cb63137d 0x1fbc639872708ea)) (q (w 0x1c8a3f7c7fd0ff6 0x28c2639c7bf08ea 0x20245e587cb0772 0x1804213885c9463) (w 0x358e6058bbf1762 0x28c639a8a311065 0x2ea26a9cd531485 0x202a6b3c86b137e))) (q (q (w 0x2f8a688c7571a22 0x295c3994d69816e 0x35ae38987f90ea6 0x33aa6b6c1590da1) (w 0x341c605860114ae 0xb8c6a88b75168a 0x21fc2df82e505ce 0x11b463e4d6f80c6)) (q (w 0x1d5263eca451486 0x1fec39a880906ba 0x2fec5228c3118fa 0x277447382b314d6) (w 0x31f60318d6f05ce 0x2d043b5835d0c01 0x2dd467f8bdb1a0e 0xacc4ee88e718fa)))) (q (q (q (w 0x18c6b782e305ca 0xa441588d6298fb 0x2d641d58d2299ff 0x34746b48c0a9ac7) (w 0x191c6b182f3170a 0xa446a94b858d8e 0x88c17b83191a22 0x2e1643f85bf170a)) (q (w 0xbcc688c2f71761 0x1fbc5c28a311a3b 0x201c68a8d6a970b 0x16fc6a88b75170a) (w 0x2e1663e806310fe 0x17a618c85e914d5 0x31f45c280630566 0x12bc4de89cc9a2b))) (q (q (w 0x1e226b4ca4308da 0x1f3439b8b9908da 0x2e626b4c3b91ad2 0x202c6b5ca4308da) (w 0x277447386611ad2 0x35a43308a309ad3 0x18c68a8b750fde 0x208a3f7cc7d170a)) (q (w 0x201c08b86b903c2 0x31f43f787530f92 0x27464e886f68fdf 0x28c63ab81530e6d) (w 0x2e163a881530e61 0x54c52184271a2d 0x302c5a2876b0c02 0xb9417382e319d6))))) (q (q (q (q (w 0x35445ba8d5916ea 0x2d0263ec7ef00c6 0x2dd468ac2e505c6 0x31f60318c7d1862) (w 0x25f42588871152d 0x21c65fd8443087a 0x29ac5d88d6b0ed5 0xacc17182e510e2)) (q (w 0x345c4388b409a2f 0x18c63e82e505c6 0x18c2f48c7d8fde 0x1c5c5188a5e8bd3) (w 0x33fc6a982f70eae 0x30cc2f48291055a 0x178a2f4c06318fa 0x273a52fca4308da))) (q (q (w 0x2dc17987371462 0x1ff438b87cd0ed6 0x16fc0fb8a5f0eae 0x28c45d54a5f90fe) (w 0x1ff438b87cd0e6e 0x33fc6a982f70eae 0x297c4c683190522 0x2dd463e887f0b7e)) (q (w 0x273a52fc0630bd2 0x347439a4bab82a6 0x1f2c3aa80b71756 0x2dd452f87fb0e2a) (w 0x21fc2df80630bd2 0x2eb452d45e998fa 0x1ccc24184b1073e 0x20a421380b71756)))) (q (q (q (w 0x1fe441787530f92 0x1fbc03185e90e26 0x31f443f85bf10b2 0x7dc43882288bd3) (w 0x12ca114c2b30632 0x11fc1d28871939a 0x8a452dcb9908fa 0x8a603185e90fde)) (q (w 0x17a64e881531ad9 0x2104003800b0309 0x6160fb82e31a1e 0x1fbe0cb81cd0df9) (w 0x2e04003800d1749 0x7dc5358cd705fa 0xad418c87ef030a 0x1472114c22900c6))) (q (q (w 0x165627d859514e2 0x18c17482f51a81 0x235c25847ef8452 0x268c25748d79182) (w 0x297a538c48114bf 0x341c1dc878908da 0x1a14473859514e2 0x33b4675885913ba)) (q (w 0x1fbc6488b431682 0xba417c82fb0412 0x18c11482f50632 0x11c0bf862a8b2b) (w 0x2c405c86b908e6 0x43c6a6878908ae 0x191c21383b917c6 0x11e4ee88e70d8e))))))) (q (q (q (q (q (q (w 0x11c683851114e1 0x217426284e50a86 0x33ac4cb842710d6 0x2d046768c0b1686) (w 0xbe417d8cf31922 0xa4415882b305d2 0x18c11482f50b2a 0x2e040e08bc4808f)) (q (w 0xad418c82e905f2 0x18c11482f5008e 0xdcc19085ea808f 0x25d462684f7035a) (w 0x11a058c4fd03c2 0x152405840b99822 0x2ea427384db09ca 0x1a14435885d19aa))) (q (q (w 0x277433b88590d4a 0x291a058c6c90bf2 0x109c2598717073e 0x3132058c0b10842) (w 0x20cc40e84fd0996 0x1a140f08b130162 0x2c64ee867710b2 0x1c3c40b84271a6d)) (q (w 0x2da2058c0b1104a 0x1fec3f987f509fa 0x216434280b10ffa 0x1f1c0ef88208163) (w 0x351c0328d5e835b 0x2dd40e08a170456 0x11c1898abf00c6 0x11c0fb83131a96)))) (q (q (q (w 0xdce63787e28453 0x1f2c14888950f85 0x2dc43e287c70f9a 0xc6469482b30f7a) (w 0x11ce02380630452 0x18b2265c29110d5 0x60c4b1818d06ea 0x1ad433b854b0a92)) (q (w 0x139442c89dd10ba 0x11cc10884cb09b6 0x2d0c3e28b7103d6 0x1f043dd87610f8e) (w 0x26343de87cb0f9a 0x34a415982b10522 0x11c03182290632 0xa4413980b08307))) (q (q (w 0x8a418c82b30306 0x2cec16c40b180c6 0x2e417b80b119f6 0x60c4ee88ad0562) (w 0x18c11483191a52 0x130c2ff40b1808e 0xb64626888b0116 0x2e627e81df03c2)) (q (w 0x27dc31684790b1d 0x1524435818d09ca 0x1c3c30984270a96 0x1dcc3f3880d1a32) (w 0x1ad435280b90fea 0x277433b88ad10b2 0x2ec417b89f088e7 0x281a265cd290562))))) (q (q (q (q (w 0x184c0ef82d904c2 0x1ff44138d2f0e2e 0x8342658473102a 0x263429082730422) (w 0x1a9415982b10522 0x34a44ee88ad10b2 0x11ce02380630632 0x22c43581bd0bfd)) (q (w 0xb640f584270a96 0x6b467687110c26 0x20b43fb880f19f6 0x22b405884731056) (w 0x60c42c89dd0d4a 0xa444c6852104e6 0xc6469482b30562 0x22e02380630452))) (q (q (w 0x270a058c10f15e9 0xcb44d084811322 0x27ac45d8997150e 0x18c0458047097e) (w 0x18e24084b0808f 0x22e5b4885110a9 0x1fcc27e84b9123d 0x1ff43fc87f70fea)) (q (w 0x92c0c441839766 0x21ac6b38bac835b 0x11ce2a087168453 0x1d42265c107136d) (w 0x1fdc3888b3b136e 0x162c23a8a7689cb 0x139e2c58b4f0b1e 0x16562598b830205)))) (q (q (q (w 0x258a114c2291a59 0x14622f5c68d13d2 0x23744868963174e 0x13f42ba86a70d5a) (w 0x11c00c457589b6 0x1f8e5c287108c57 0x146c66684fd19e1 0x1d3a3f7c8590d0a)) (q (w 0x350c03287570d16 0x1a146198d051086 0x64345c17710b2 0x2dd4606480d8412) (w 0x136c5b487ef09fa 0x34123f7c8590d0a 0x2dd46a248439a1a 0x210c3f7876b0eae))) (q (q (w 0x353c42c86850412 0x216435a82e505c6 0x35645ba8c328fdf 0x1a1a3f7c80d0fde) (w 0x1e5c26d84fd0a82 0x1e743cf87950f36 0x2a7419646878f32 0x12cc25784910906)) (q (w 0x1fbc3434491932a 0x2cc437546878412 0x322c10b86f3169a 0x1ad4345817717da) (w 0x85c378479590b2 0x1a2c3ca882b02ee 0x134c00d83248d17 0x30345df8a688f2b)))))) (q (q (q (q (q (w 0xb941588ced0ed6 0x1a1c345898d0632 0x136c66646878032 0x1e5e3a887550e9a) (w 0x93425f82e30b8d 0x206410b86e88f3b 0x1a1e3ce86868fdf 0x13f44b18b1f09cd)) (q (w 0x1d445f9874c89cf 0x15c426d8c28901b 0x62421cced177e 0x2e82345c3190d16) (w 0x335a428cb810382 0x1a2e3458851032e 0x1a2a31cc6390669 0x283c26a468b8d0e))) (q (q (w 0x9640ce82850136 0x124212cc2671702 0x17ac411449182de 0x8a421086b50a82) (w 0x222e42c86a50ae2 0x10740568bab1259 0x2854248832f14ee 0x209c38b87cd0972)) (q (w 0x136c2b8888b1062 0x166c43c82b30c56 0x1b1c33488590d4a 0xa4434382290842) (w 0x1ad46a7488b8d16 0x11e44ef491f90b2 0x124427187310a06 0x1f1c2b884290462)))) (q (q (q (w 0x2f2441087111552 0x20a43bb87e9105a 0x210c0f5891f1116 0x8a4352892f0842) (w 0x1a1c315885913ba 0xac415982ad0522 0x8a634387690d16 0x163c29f8bd518e5)) (q (w 0x5ac58644918b16 0x83418c80b90922 0x13f45b4888d0412 0x5dc37940b98a42) (w 0x5ae10482170632 0x12463e68d2f0d6e 0xbf2271c1771859 0x12c40fb85c9092a))) (q (q (w 0x147c1cf84e30966 0x65c6a5468b8412 0x138c18c81f70d16 0x12fc13984910172) (w 0x1a142cd85c109b6 0x277433b88590d6a 0x8a4343862b0032 0x12460f086b68173)) (q (w 0x1cb2271c2090032 0x2f54400847502de 0xc644b1858b0a7e 0x166c42c86b509c6) (w 0x207c3e1881709fa 0x1a1c25f862b0172 0x2f6440040b98452 0x1a2e2c784750b16))))) (q (q (q (q (w 0x20823b4c8831755 0x210e3e3859b09c6 0x1c443a88b3b0ed1 0x170443c873102ea) (w 0xc640b787c70b36 0x2e634380b91086 0x16223b4cadf0831 0x17aa23bc54908ee)) (q (w 0x216469b86b50842 0x152626d80b90522 0x30746aa847501c5 0x5440b7874f0e5e) (w 0x8ac29d40e39006 0x126439783c10e3a 0x38c4ca84af05ee 0x15c429f8bd51006))) (q (q (w 0x17442e086a50842 0x166c42c8d3710f2 0x15243e2870f181a 0x8a434384bf0c56) (w 0xac415982ad0522 0x1e7a071c4db0172 0x17ae0bb8549948a 0xbdc24c83c10ed1)) (q (w 0x2f542f58995095e 0x1a9421085710a7e 0x38c3b588591a6e 0x8a425f862b09b6) (w 0x2e415882ad0522 0x1cb417b8c2881c7 0x13f442c86b50d16 0x18ac071881f102e)))) (q (q (q (w 0xac41568229097e 0x2bfc40240e38172 0x1e640ef8aed0456 0x17ae2cd85c11042) (w 0x33b42f582f70e61 0xab415880e30f8e 0x1a1c25f862b0172 0x2f645e540b98452)) (q (w 0xc62071c58f0b16 0x1f2c2cd816f09c6 0xab41588d1089c7 0x216435a80e309c6) (w 0x20ac41284fd0c56 0x12fc11480b91066 0x1d6c51140b98d0e 0x8a61e4846081c7))) (q (q (w 0x2c2156c10705ad 0x1d3c38c874908ea 0x54c39940b18e82 0x2c43a844e38e26) (w 0x208c67b87528bd7 0x208a315c7330f92 0x1a1e39987c919ee 0x2142345c2e90171)) (q (w 0x1a2c05c82f50626 0x131c27f83248e3b 0x2854214842b0166 0x12e469b8bab16da) (w 0x302c5a08b4519d6 0x33b46068c291762 0x19dc43f85bf1686 0x2ce363866913ba)))))))))) (q (q (q (q (q (w 0xc9620b83990955 0x25342b183eb091e 0x78456b86b88ac7 0x333c6af8cf10922) (w 0xc5417d859b02ee 0x1da634580190172 0xa4415982b10165 0xbd418c82fb05f2)) (q (w 0xfe405c871d0ed2 0x2ce3458019008e 0x282a345c8510631 0x1641c9471d94ba) (w 0x2304470839b0a1e 0x17cc20f89670d56 0x93c299884112d6 0x230425840598506))) (q (q (w 0x2a0c45d86ab0862 0x2cc00c8047097e 0x1b4a023c0b90ed2 0x17a44e8871902be) (w 0x33ac0a98b448167 0xe6e05982231816 0x17a6146819d1019 0x1da660e8c130e91)) (q (w 0x1e7e3a689cf0e59 0x293a406c0d311bd 0x22ac4c948438552 0xe7c51f4851849a) (w 0x92c06988ca9107 0x49425f8c709117 0x22ae4558aac911b 0x2754638859308cd)))) (q (q (q (w 0x237e17084bf00a2 0x237a48fc2ef19b9 0xc3a46fc009049a 0x92c546486f90de) (w 0x26362908b08929b 0x11924e8c3c10a71 0x4c67449d5891a 0x123439a49df831a)) (q (w 0x27c61278ab693d3 0x227a455c24b1155 0x21a43ec489f8772 0x14f24fbc7d70fba) (w 0x2c22503c24f099e 0x7b42ff4a0f899e 0x26604b8098942f 0x2cba1dac3bd0769))) (q (q (w 0xef65ce8483026e 0x26b422f86ab12ed 0x297625f853d051e 0x21ca492c5991249) (w 0x29744d6845f004a 0xef425f824d1372 0x23744bf8ab494bb 0x13f418786210c4a)) (q (w 0x31da310c2150b32 0x24243104625990e 0x25fe3a6874f0ea2 0x1fd43fc84b90c41) (w 0x25fc24f87f30fee 0xb8c1f88cda8c43 0x544310812d056a 0x199431288c912ba))))) (w 0xef447b8a5d1586 0x77b 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(12,770094),(16,7674741838960152158348),(20,968365189417205895),(21,16617053857904990317674203731435069449),(22,1121502422369714342),(24,55616823422429918951276689),(26,954875282531164297),(27,1049431081818857606),(35,1116998822741934174),(38,1094495120404078731),(44,42041805158754705817588619078354231464),(47,544755278406032920444406988938),(49,139102919458976),(53,19948973277228446670471174),(69,36574286196933771584536624),(70,534854176828936409132123234440),(76,133605830647955),(85,2150183021712667094620374800023562),(88,65893320060422978904907806),(89,85772108693537),(92,9298276011972355948638),(109,117659959230615),(110,12618090910408166268998),(113,63140865388220204789723465664258441250),(128,936845491127451793),(138,117570471193471488694116358),(149,119859250954395),(150,12885680192),(151,119859250946183),(164,117660227911766),(165,117660630597718),(166,1414189110826254383),(181,76169447907664598634209327),(189,80273610948643),(193,76171255823694010551812138),(194,9298280515572252205233),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,92918531571846),(200,95117554827398),(201,99515601338502),(205,222109000056931),(207,2028404384168122559704495900844050),(209,121510733488281),(211,2089335797133173826439968242941962),(212,16309092398),(213,14462490573459618586630),(214,842273747645841542),(216,3023159),(217,869295345544609926),(218,14765719755),(226,1368201),(228,105565532856492),(232,136905573990569),(239,4722848419710780194863),(242,10994736874783114616842),(243,10994736881380184383498),(244,11544125578),(249,560806112327559904653583697038207839625245),(255,777520040665255826518918438959),(276,1094495670428688586),(286,11289920813158069854226),(287,282270278373146871828672757766),(297,837769598330101906),(298,1089973376620331187),(299,73146911988722732079726738),(300,7261701866072937957670853993627751),(306,8929061901822569136274),(316,136905573802137),(323,828762947891413043),(342,1414162721943052317),(352,1121529912375025817),(357,616567892008974101967443230872),(360,7505387856700126030729720984199195),(386,139104932331665),(387,6368958896100904042723409526079528),(402,120960776331474),(410,1468220762355195910),(412,114362766925959),(421,60755865077534504210538554),(425,1135044011537080521),(430,104576695600647841765384221),(434,9298154428528259072161),(435,1486237360156401674),(441,1540348726613663766),(442,1630361895557636173),(448,120410617782426),(449,136903627743435),(453,986403230916870298),(454,9335169527060226113689),(458,972895731106586827),(461,58337312421501896609693729),(466,14228791441),(470,13758603409),(474,19109680895795185690677187267669344262),(478,75263712908785886883274847),(481,968389932053233811),(498,98416760938634),(504,9298280542510085734567),(514,1121529362753708233),(519,977399330801057994),(535,136903762043084),(539,114852565094406983399596124),(543,136903761952921),(547,9298280542513307295960),(550,1094495120471548105),(558,14832722075),(561,14765719764),(564,990912328102002771),(569,9297843626821280489496),(571,114852675792889122365546525),(573,247616118703174372530829410332),(584,130873009199320292917641263),(589,34760233285634986286137366),(592,117660629778465),(605,4125806661722910743014263376384913609589063714),(606,1441220604597829680),(607,227),(608,16443531443),(613,86441406101644783734988825),(615,14161469587),(625,8928926776787827171359),(626,86446092146664836478926880),(627,517271073310536988327690548119700826366059),(628,891425031574052344718489354278),(632,63145347830456800377844449370605707290),(645,277331515939561726010775109666),(646,13429788193594314162220),(659,6862837346205176291371),(664,990912328639144093),(676,16912613500),(678,13724918087124272185396),(679,511805950012342414503419243233543486767170),(680,13724936103172250435636),(683,8154420235271450837128),(685,1139544311555596466),(687,9335173998771600531624),(689,9335169528711037509812),(690,623997043402050974995499638963),(693,7708226811946787259666526789640240),(698,3245502487017720809170522480508984),(714,534845713757813220527819587718),(717,28992077918),(724,14351864145614343323654),(725,1697955469567909910),(726,14499438098204019736582),(727,14315123789751604543522),(728,2312442300355490579888528234397714),(729,14942159955973048975366),(730,15089733908562725388294),(731,15089887040847405711394),(732,2535581007247903430780451618676762),(733,20106865613482366968483541731550371862),(734,7084382990303103352984),(735,3514655),(736,3547451),(737,136905573990600),(738,2269453),(739,9298276039463032750258),(740,14564384972),(741,3514649),(742,3547417),(744,3547421),(745,3383583),(748,9187573042176412975271),(749,4722758313631493079065),(750,14499591230488700059682),(751,7896044218846057586715),(752,14794739135668052885538),(753,14765531281),(754,3187015),(755,1139547611231617208),(756,108207789908403933376618526),(757,8043618171438351376414),(758,11031603344631304355874),(759,9187577545774496686231),(761,118211594076295),(764,3481903),(766,3547439),(767,282280554095039643588122443794),(768,963869287847886934),(770,1121515066820534441),(771,16711360657),(772,2535581007247903430780451551395857),(775,3547447),(776,14832853192),(777,113643749955257344492765209),(781,13208332681418425950255),(782,80273610948638),(784,5050919219578170088271624454660128),(785,963872585375948886),(786,1139547609419661407),(787,3547457),(788,14647165200672710262850),(789,11585645251664473374767),(790,14942313105852063088706),(791,80273610948710),(792,1089951383434608754),(793,15052993570294320398402),(794,80273610948720),(796,1837515931799576582),(797,1135041812513890484),(800,12433555911827564068930),(801,316949224343168704206558650393),(803,3449175),(805,3514711),(807,37783211917454912755327005),(808,139104932724896),(809,3514715),(811,1139547611231568050),(812,702641815480746012),(813,1116972981198831736),(814,80273610948714),(815,10551929453568162258970),(816,10537345169),(817,12766061180315008196639),(818,16711885004),(820,3449191),(821,8117553800062038573258),(826,3023211),(827,3416427),(828,35063092006408789468790858),(829,995415928333795526),(832,307042983687456028022492430370),(833,111228259602855062919766096),(835,94909605901635365886091295),(837,73147133367668214999711904),(838,4612194984016132948048),(840,3383667),(841,35063091988392191936053318),(842,136903157973152),(847,14765260945),(849,995408230074368139),(852,1116998273120706712),(853,1736913),(856,3209999204295301636121),(857,4722762847470307696671),(859,130873009199293903900368938),(860,576512433309696026),(862,309521584070648513799190732847),(864,1950089428668399638),(865,576512433309761562),(866,101167352135815),(867,28186771550),(868,28455207006),(869,86441553801710807428620317),(870,122408203798455938494070850),(875,1094477526070411402),(876,12765709898993713274909),(893,684627416971264024),(894,76171514204269011489185972),(910,101167352135857),(911,16711885009),(925,136904768422069),(940,8117553796211801292946),(941,2535581007851665260734022372622370),(943,819735405792378934),(945,837749804301860922),(947,8154447287659701862598),(948,119857236893723),(949,1135006073687965820),(950,981864992377716826),(952,16376553682),(954,1950089428668301334),(956,102816283836554),(958,139104597278924),(960,9003105606937009922230),(962,9298280542510085726375),(963,2535600817311215543840439949131810),(964,104575551798932480008347677),(969,118761685434503),(970,59485062437019639940397353019881619527),(971,111230473680530914702385182),(974,9298276039460818215095),(975,86443951946015826369576982),(1009,85772108431393),(1015,79171682705455),(1030,986407080079843475),(1050,118210788794518),(1051,105562780868657),(1052,196819561537603),(1053,196819561537571),(1054,14832836817),(1055,118761685925959),(1056,98968060395688),(1057,299615645461891771488432029721),(1058,3383655),(1059,2629919),(1060,576512433712398368),(1061,10551947470165694996502),(1062,3449209),(1063,2454451367624075745539355601797145),(1064,1094477526070378630),(1065,9335016373882610393174),(1066,13872496542763753201752),(1067,981886980193509403),(1068,27717009502),(1069,38690090808156164995727385),(1070,4722911482202540408888),(1071,316949223900487379383126261798),(1072,36574286196931022469922886),(1073,3383611),(1074,33853022344527157685223464),(1075,3481959),(1076,38689869460746878073749542),(1077,4722911475605470642232),(1078,4464634545523806421080),(1079,38688024520596339288227872),(1080,114362900807833),(1081,14228734150),(1082,13392912720395093475376),(1083,38690090848697360352673840),(1084,3547423),(1085,11142297321521979711530),(1086,11806425149669892284448),(1087,28723642462),(1088,4722789852024635015190),(1089,13556654151),(1090,1094477525801844870),(1091,11437526296992653131814),(1092,9298276039463032791218),(1093,968376736503980166),(1094,73450139590323267307716747),(1095,8154433776310325674119),(1096,316949224232551299505336025136),(1097,2596457950851410648778954722705456),(1098,309521583996834513706558095408),(1099,40379195047750879291899890658758221855),(1100,38688024570136484945068058),(1101,176475576090666),(1102,995401079087382592),(1103,111829881547431942942285874),(1104,30226244908203468663570448),(1105,963850593868234838),(1106,3449143),(1107,3121473),(1108,14631485535),(1109,842273745699758214),(1110,3416379),(1111,2580767),(1112,1134987379708313724),(1113,864771402066083904),(1114,76169447916704787734986908),(1115,986403780672577675),(1116,14832853201),(1117,16980312224),(1118,14765629600),(1119,16979853465),(1120,16980353224),(1121,120960977576090),(1122,139102919434394),(1123,1396217593001721878),(1124,138552827412575),(1125,100617260548230),(1126,3383607),(1127,1121530463271714984),(1128,94909679945352030904270907),(1129,1292563883072208918),(1130,26296202859679909463449626),(1131,76473708765673526717218976),(1132,9150548936445525671993),(1133,1139531116342493384),(1134,3416445),(1135,76473524172118255018918027),(1136,824241204979908742),(1137,2176963526167573512214),(1138,1139547611231699122),(1139,3416411),(1140,2842967),(1141,1139547611231748312),(1142,136352327802993),(1143,2941271),(1144,136902151168153),(1145,119860391837834),(1146,14832279698),(1147,14362075182),(1148,8154433759264942268552),(1149,133605831188693),(1150,120960977617035),(1151,1089990963436904531),(1152,136354072559711),(1153,13208413754460270542886),(1154,136353804124255),(1155,63228831621150),(1156,133047819984926),(1157,11275657350),(1158,3481969),(1159,3383659),(1160,309521584070648513799190675530),(1161,2535600816102068336287974356025400),(1162,1414189110826229786),(1163,3449203),(1164,1418697662014439474),(1165,981884780365078567),(1166,1445725857519665244),(1167,139100771647627),(1168,13688060625574446301264),(1169,316950433453554850310979813432),(1170,28714386558316894168023066),(1171,102266796662930),(1172,2028404384168011861222355525255174),(1173,2170465435547780508135207559380998),(1174,1135043453391888414),(1175,3416435),(1176,1116998267818156087),(1177,1711502557166149740),(1178,13651153631026661179442),(1179,1116998270905163831),(1180,12215189671),(1181,136351925076011),(1182,13960265803),(1183,3121467),(1184,96718788480624496352821280),(1185,113643491664804369251631160),(1186,316946806048744554688024018976),(1187,7932933210546044584071),(1188,299615645646426766220542205984),(1189,864757652734271518),(1190,9334894775043001311370),(1191,990912328639144083),(1192,117656401920065),(1193,3481963),(1194,3984978645767281827866),(1195,9335169527061367455956),(1196,1139544311555612853),(1197,1103514963975757970),(1198,14698610848),(1199,9664208945),(1200,79169199677487),(1201,1711436585461702748),(1202,83568722632727),(1203,118211594518678),(1204,995413729243398294),(1205,14430052502),(1206,8154447287659701862601),(1207,118761685926097),(1208,7084387452663326171179),(1209,1094495120404332698),(1210,13577366650333239574576),(1211,114362766647431),(1212,968390482077515978),(1213,9298280542512233480392),(1214,121510733488328),(1216,6288294749438710112992674367979542),(1217,105560834596928),(1218,120410483564742),(1219,990912328974876875),(1220,8356969316130658788217708012601392),(1221,118761685926048),(1222,6863013036624933077107),(1223,136904030027933),(1224,16645005533),(1225,1094477526070509718),(1226,14497194144),(1227,1117010369090683032),(1228,1139544860908945580),(1229,9335043412525758087340),(1230,1094477526070542490),(1231,106115221528736),(1232,14765596832),(1233,9335169527061367455961),(1234,1116992773347090489),(1235,1121530462131003561),(1236,1103503417626951836),(1237,1094495120471548054),(1238,133605831123122),(1239,1094498968963555482),(1240,819734300642893855),(1241,100065222246431),(1242,995408229403074696),(1243,10551929440923711389721),(1244,1094498968359362743),(1245,2842911),(1246,120960037953681),(1247,4612231017210527285304),(1248,4722789871818260496410),(1249,9003105606939157643476),(1250,136903627784342),(1251,1441220604597829664),(1252,13356005721448725102666),(1253,465523393786755840861655188370248951742470),(1254,14564294809),(1255,86441664356061815668711446),(1256,1099011914171326642),(1257,900821639964467334),(1258,1139531116342124698),(1259,4722789838828884672534),(1260,869295894494970001),(1261,11879637126),(1262,27918336094),(1263,2028404384168011874736454016098322),(1264,563016481660305502),(1265,14161502355),(1266,38689094625413994817773590),(1267,100616656593031),(1268,9335169515515353694236),(1269,16980123801),(1270,136905573966024),(1271,118761215697041),(1272,1094498968963309715),(1273,4722789853673566847002),(1274,38690090763120168722120729),(1275,73147096212921803585617958),(1276,118761685926023),(1277,106113609965617),(1278,1950088878576943126),(1279,118211594469465),(1280,1121523865061089449),(1281,136905573982408),(1282,136903963369680),(1283,133605830877331),(1284,9298276040561604878514),(1285,101167352135848),(1286,7018560508610361091499881717309471),(1287,8929174493463661691014),(1288,15385161086953331720284),(1289,139104530112716),(1290,13208413754460270772294),(1291,2312442299146564760276648040136722),(1292,316950433269073898775002185776),(1293,37783212016548400826384464),(1294,1139547611231781084),(1295,1121530462130938039),(1296,15638003879),(1297,1711436585663078508),(1298,1121496924475826311),(1299,12765561280205473407007),(1300,9298276039463033012434),(1301,11806479223652350337056),(1302,1661898635606360096),(1303,6862837339606898417691),(1304,1134992876326101017),(1305,14295892128),(1306,139104597409992),(1307,563001634830286880),(1308,14630510638),(1309,114859759342597481028821024),(1310,576512433712463904),(1311,13960298567),(1312,117269494144196338226946082),(1313,563016481593081948),(1314,138548129792047),(1315,4612194984015461744688),(1316,119861331779735),(1317,120410483171473),(1318,4464535439940503601184),(1319,299615645461891771489036132384),(1320,8458366497383761163935109322858522),(1321,14832697501),(1322,145657470096019569166547312004427082432546),(1323,10551947485558790660121),(1324,118761216082077),(1325,120407261913233),(1328,11806492703664101392409),(1329,122105197422654854925770786),(1330,63145348290971402350547985950191345693),(1331,102816485294234),(1333,869295894427861136),(1334,819754099772031030),(1335,13208386729564038815782),(1336,9335169527061367447712),(1337,10551929440373620023313),(1338,120960977551387),(1340,120960976576587),(1341,114857140314786375599358009),(1342,1121523865061171383),(1343,114852675792886373922201692),(1344,8929206035155875692742),(1345,1139544311555875029),(1346,972895730301067417),(1347,133605831155925),(1348,118207567044679),(1349,9150404801458388541468),(1350,1139513522008572042),(1351,133053122240658),(1352,8929066404872709161106),(1353,968390481809039495),(1354,15200693613226860347424),(1355,8929215044004330766538),(1356,11806479223655571660841),(1357,517282369375258677201055587897399556186146),(1359,1094477526137757862),(1360,76171514204247570609791144),(1361,1121523865061171353),(1362,508958439301832736),(1363,981904030141407378),(1364,13651725658006848667698),(1365,4722888963654916227154),(1367,972895730300797011),(1368,138554908754132),(1369,120960977551507),(1370,8620303888645783627377463232553007),(1372,86441664338046867269173273),(1373,1121529911972421813),(1374,106114214731921),(1376,1139544860908953803),(1377,133055605555405),(1378,139104932790485),(1379,1089992070801309901),(1380,1121523865061097589),(1381,1089990971088363721),(1382,123616834470152191827386402),(1383,930969599633468175430514532391),(1384,38689869460746878073782314),(1385,2434178864865653283477311055216692),(1386,121510599155912),(1387,6862891436129948917787),(1388,1094493471136735379),(1389,1121529913046376658),(1390,1121529913046393045),(1392,1089990971155439762),(1393,911167394966475503928498061328),(1394,12618090910408166268950),(1395,111225898316026437949849648),(1396,601707171482019217629267410998),(1397,1094493471136882835),(1398,11585037213481465929757),(1399,309521584070621490001396449310),(1400,1121517817747382472),(1401,118211460284551),(1402,37783101309053561691562010),(1403,13651113095330338922551),(1404,316932297130984129881297854486),(1405,98416425255046),(1406,8966135548799832473746),(1407,1094498968963571890),(1408,1094498968963571893),(1409,73450582456316567458594962),(1410,11806492703663765823505),(1411,118211795402887),(1412,8929061901821495361670),(1413,13651113095330943262802),(1414,837748699420827695),(1415,75263602093181567148851248),(1416,1878064824006098994),(1417,4722789847626051567654),(1418,11437499272096421175334),(1419,128107534688406),(1420,16443654365),(1421,11806479192864816627729),(1422,599229175598864247485581377675),(1423,120410080493661),(1424,1089992620221554834),(1425,7895891077217273782329),(1426,1414162722278776874),(1427,121510531694749),(1428,1860017436120891414),(1429,139104932798624),(1430,136903963386016),(1431,16711909536),(1433,1121517817747382456),(1434,119311374540934),(1435,13651113095330943262770),(1436,12617969311018801094687),(1437,102265051283483),(1438,138547123159105),(1439,13577366650333306880080),(1440,1089970077414260850),(1442,98967590600734),(1443,864790096045736000),(1444,995415378779332754),(1445,139104597278893),(1448,9298140916629864972444),(1449,819718361281486902),(1450,53199082463666751790989448),(1451,1135028616763613340),(1452,1135026966354985116),(1453,1121502421899878560),(1454,963836846683701273),(1455,68727060930590),(1456,14765260889),(1457,10738180185),(1458,7969961829223346929810),(1459,136905573728423),(1460,13577348635934797389872),(1461,111225640025577860217970735),(1462,13355929156955920621615),(1463,229252134223914),(1465,9150548930945954291766),(1466,869295344739156113),(1467,134704335896755),(1468,7969930294126457864256),(1469,1103483076057931942),(1470,75263602232830543892242582),(1471,16309174450),(1472,8929061902373466046630),(1475,1121514518809747640),(1476,918845935957803149),(1477,6715317436811363737627),(1478,7121262966551994310710),(1479,120407261946010),(1480,12214992950),(1481,120960843440288),(1482,118211460300960),(1483,121510733488343),(1484,14765203601),(1485,4612109392530448465962),(1486,102265051635847),(1487,1121530461325631671),(1488,8929061902373466046632),(1489,896344757853309730557782392874),(1492,1135043453861634153),(1495,136347026014313),(1496,1116991675178483832),(1497,9298249001915302977622),(1498,1094498968359288949),(1499,968375087236792473),(1500,76171477315281164759933111),(1501,13651113095330339184727),(1502,121510599254173),(1504,124806650757288),(1505,842273747646120104),(1507,1135041812513841332),(1508,1135040155125457008),(1510,1121517268192854219),(1511,103367400738063698075312153),(1512,76171514217785309808754888),(1513,113643749955257346237980728),(1514,1099011914909573335),(1515,1094495120471548039),(1516,1094498968963571829),(1517,7121285486748013568030),(1518,842270998262898835),(1519,1094477526137757831),(1520,6899911046515666509959),(1522,136903225057464),(1523,1121515614361501830),(1524,968374535332282392),(1525,1878064824006230066),(1526,79168125919262),(1527,2028374673607142817089751238328326),(1528,601692661014597149105536589850),(1530,968375087236694151),(1531,1855551773537435678),(1532,9298280542513306992820),(1533,118760209195161),(1534,4192710258614144095408718211193115768867061794),(1535,106115221553305),(1536,106114684625049),(1537,11437499272096421175318),(1538,117657945497624),(1539,121506236194840),(1540,119856968753176),(1543,98967590625448),(1545,981870484633411611),(1546,702619819945746459),(1547,1139547611231748280),(1548,963853886832238615),(1549,837769589873303595),(1550,85768014356507),(1551,6862891406993494630427),(1552,963872585039691799),(1553,963870386016215063),(1554,5608057922228349820951),(1555,810742502202146832),(1557,102264245534767),(1558,9664544815),(1559,11142481971305725157414),(1560,133050571571247),(1561,136349106503727),(1562,1094495120403939478),(1563,233104854622302),(1564,11437373169657520111647),(1565,963870386016665623),(1566,11806492730053185888288),(1567,487304290122605574901487157182466651111458),(1568,11806492703664235601945),(1569,11437247068317056942099),(1570,1819518574713471015),(1571,10588994098295986184221),(1572,105562780344367),(1573,16644055105),(1574,109412398870107956040917039),(1575,83569729347617),(1576,1099011913835569335),(1577,117653515919377),(1578,117657408553007),(1579,14362476630),(1580,19940793260981850140194676532354359330),(1581,1914089222441812010),(1582,136905573728409),(1583,12282405030),(1584,14496825489),(1585,136899936329873),(1586,120960239370393),(1587,76169411027718040785748122),(1588,118757994504337),(1589,963817603619627039),(1590,14496768145),(1592,8966135553199758000274),(1594,64684652625860011387723862),(1596,1121529912375124149),(1597,14564335769),(1599,14765260953),(1600,120407261946009),(1601,16979828889),(1602,921139219441970303187357696050),(1603,139103053725791),(1604,990910679505698961),(1605,79172353777695),(1606,4722884448507799199770),(1607,1878064270491967514),(1609,4612194976866689736736),(1610,1134986279256449055),(1611,702640709861367836),(1612,136903963279520),(1613,963885224994136095),(1614,963817602948653095),(1615,111225898334040836526178334),(1616,136899936362641),(1617,136904030511321),(1618,136903157612701),(1619,14942159963120948469778),(1620,11142099159290017587238),(1621,950361788171845811),(1622,14765654105),(1623,101167352037399),(1624,9298262516566905512115),(1625,1116971880478531615),(1626,1121529362955043000),(1627,1089950282311655455),(1628,819734302857355287),(1629,864770297587687455),(1630,105562780467247),(1631,76473745663672971553325268),(1632,8043622688235273388188),(1633,103370832332375810365915223),(1634,9150404794861318774800),(1635,828762946549137542),(1636,981870488190181403),(1637,981863889644150815),(1640,806214708352213018),(1641,309513422935706200340051525663),(1644,119857237680263),(1647,6863008500583537827867),(1648,36574175430877293685628960),(1649,7674566196924947456136),(1650,1612413468081176614),(1651,824242854582894622),(1654,98967590600816),(1655,108203104088588605979025455),(1658,8966099522201434030248),(1660,76171514204243722117767348),(1661,102262097961003),(1662,66499000581471836478521478),(1664,981890834189582492),(1665,7896075761092188766294),(1666,9664593967),(1667,981883686357368922),(1668,9150566947541339070491),(1669,708147646965437005387540979738),(1670,869293696008462448),(1673,1089973376754573478),(1674,1089977225246474354),(1677,5801308944721869864786460504481814),(1679,76473745663672969002844328),(1680,1139547611231355048),(1681,9150548945242827260056),(1682,9298276039463033053394),(1683,9298140900131283918875),(1685,9298253493974487982230),(1687,1135009369000632363),(1688,824257699399401622),(1689,76473745663672971553079447),(1690,1139547611231355047),(1691,38690090848697360352739384),(1692,1103514962096447634),(1693,9334921796642510536854),(1694,5132063721131487797351832413020311),(1695,8965946382771136299038),(1700,1094475326778867880),(1706,708167594684214036332414230550),(1707,38690238436166247341867100),(1709,869295894494912657),(1710,8080588236176491692166),(1712,623997044361245641330046468279),(1713,623996741244392039987012632721),(1714,9150269686874108518416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3a4bfc00504c9 0x1074013897f05be 0xef406a843317ae 0x15e45608976877b) (w 0x22a24bfc28b051e 0xfac5014a5d877a 0xcec097899307ae 0x10cc20c841d004e)) (q (w 0x141de8a5d01aa 0x218c115814c825f 0xc3c0ce861f051e 0xef60f0859910de) (w 0x1fd63a7849f0fe9 0x119a437c3690cc9 0x2bd43fb4a5d979a 0x177e24f85df0f7a))) (q (q (w 0xd9c12f83790269 0x18f40a684f7047a 0x17442e0890f0c06 0x1afc35a85b30002) (w 0x13f44b1810b021a 0x1d043a88af503c2 0x177c3a287390e32 0x2324332895d02a2)) (q (w 0x11b4240847f0906 0x14844d786ab14ba 0x3582000c44b0022 0x6d4233410b856a) (w 0x42c310812c821b 0x257446481510217 0x456186650c4a 0x4bc13984bf0fea)))) (q (q (q (w 0x13f443a400191ee 0x23da09ac599189a 0x25740a888c90216 0x2a84096410b8cca) (w 0x111c196862109d6 0x544464810d08fa 0x2b0c332895d0c4a 0xc00088f70dae)) (q (w 0x11fc2334001825e 0xefc19d832d0706 0x3542198419083a 0x6454812f0002) (w 0x4be06a84330f25 0x213c37b40018002 0x6d624f815102d2 0x25742588a870d55))) (q (q (w 0x120c10a81b5047b 0x213c06686f684bf 0xcee10a849f077a 0x20403d81f9044d) (w 0x1b4c37b802f13ce 0xcec0a8816302c2 0x1fd425f89af0d56 0x44828b9d0e32)) (q (w 0x1d443a0812d11ee 0xde60a5849f0e9a 0x1d341bc84bf04bd 0x127c3a88001120a) (w 0x97e09688f70296 0x1bda1bcc1351191 0x1d5c0a88161071a 0x448286bd0676))))) (q (q (q (q (w 0x224219dc49f0ea6 0x1bdc21084fb0552 0x6d41c688bb14e2 0xcec09a87190eae) (w 0x12e43a8821509b6 0x448285990e9a 0x97c3fa849f0ea6 0x4b40a5849f0e82)) (q (w 0xa4435b413591ee 0x23243cb88950d1e 0x1d343a889050b32 0x1a0dacbed03c2) (w 0x34fa12fc1af05f2 0xc5c18a82f903aa 0xcb41ac835b04be 0x321c4ac88c5021a))) (q (q (w 0x5dc37b8427036a 0x127c000890502ea 0x12fc4d787f511ee 0x28a422c833884bf) (w 0x257411e848112fa 0x2e744d786ab04be 0x1d0409a84bf0002 0x5bc11e425f893e)) (q (w 0x177c464433b8906 0x5dc2f1885308da 0x97c3a38c530dc6 0x1fd447b84bf0676) (w 0xf9c1ea425f826a 0x321c086833b88ca 0xe3635e88c8821b 0x1fd40028b9d021a)))) (q (q (q (w 0x2fb41bc43bd8ea6 0xef424185e305f6 0x1d343a984db0972 0x448287410ea2) (w 0x4340c143798fea 0x4360028599173a 0xe7c46482911225 0x12c417d868b0842)) (q (w 0x120c0b782f312ba 0x1ef43fb81e1021a 0x24141bc849f0fe6 0x4d43fa88f70002) (w 0x5bc258410d84be 0xffc34941358906 0x1ab42b7818387f6 0x232449684fd156a))) (q (q (w 0x16643a9890905d2 0x1d3426d88f70fea 0x97e24f8751120a 0x43400082e90f39) (w 0x1fe435e87f686f3 0xba412f88c90fe6 0x448288f706f2 0x112212fc10d0fea)) (q (w 0x8f419c84ab01ea 0x26b422d845f0d56 0x2f7c12689b90dae 0x3d608680010006) (w 0x1a1414888450bd1 0x12ac1cf8683128a 0x1bdc0668173139a 0x4b42cc8151109e)))))) (q (q (q (q (q (w 0x127c3a8874d09b6 0x2684177899a8673 0x2414643833912ba 0x1d4410a8ac30002) (w 0x4b447b810d093e 0x60c045410d84be 0x434464892d09fa 0x85426d87531212)) (q (w 0x241424f87510e9a 0x97c09687f50002 0x2c8c527408b91ee 0x12aa086c421139a) (w 0x31ac0868c871936 0x4b447b8ac30e8e 0x1fdc1c68001120a 0x3d404587f30ff2))) (q (q (w 0x97c3fa8001120a 0x2f7a045c4bf11ee 0x24b40c140f59772 0x1aac4c2832c821b) (w 0x3544b5833d160e 0x210c37b408b8116 0x2fb4449425f8ea2 0x1d443a7873d0eae)) (q (w 0xbdc69843398b32 0x22c454437985e6 0x10741e08a92871b 0x16e21dec5c913f2) (w 0x202c37282171826 0x127440288030f7e 0x12743a643fb8672 0x23cc57943ff9002)))) (q (q (q (w 0xde417c83fb02ee 0x91414882b11a62 0x2404001828f051a 0xe8c04583ff0002) (w 0x6a419e841d0842 0xe3406a83bd064e 0x17464ac8d3a8b73 0x17a6405849d0ead)) (q (w 0x1b9460986091009 0x17ac24e88030f7e 0x23cc0bb85d10bd2 0x16e40d7897706f2) (w 0x22c1ff84bf0006 0xef419381a90746 0xb321bcc38d01aa 0xa3c1468245128e))) (q (q (w 0x35419e88350002 0x210c38445b9871a 0x54412f849d100a 0x4b42dc897711e6) (w 0x240400181a906f2 0xc9c04583ff0002 0x108441a83bd0746 0xe3406a833d083a)) (q (w 0x33640b782cc8353 0x2a3446081af0962 0x93407a89930ab6 0x400181a917be) (w 0xcf441a896b097e 0x1aac00285f307ae 0xe3406a808b160e 0x2c1c1eb85f28003))))) (q (q (q (q (w 0x3b411e408b800a 0x2c120d4c44312fa 0x1d0438c81e11136 0x52c624849f0da6) (w 0x5a40ba8173025a 0x6a44ae423d8b32 0x2a7c144822b047a 0x222211ec00101b2)) (q (w 0xa0c07880eb1176 0x12042e340f18576 0x1aac0d485810956 0xa140cb81c7135a) (w 0x364078823d1216 0x1fd447b8001140e 0xdb41ce40f1897e 0x22c453f865c8353))) (q (q (w 0x12aa11ec5990c6a 0xf14355839d166a 0xb5212fc36d11fa 0x13f40f0858f127e) (w 0x23242ef87510e82 0x97c23684810906 0x281c465822b0312 0x42cc88f710a2)) (q (w 0x3c607884bf0fea 0x11f45148b870659 0x3574230848108fe 0x14f44f880010506) (w 0x11fc47e43798792 0x41bc89670312 0x12fc1e4853d13e2 0x12743b640f181e2)))) (q (q (q (w 0x264425543798c3a 0xe0c1b2438d91ca 0x282450284b3073a 0x292420a86ab071a) (w 0x22a429b853d135a 0x1d421b2c4bf01e2 0xe721c1c805093a 0x12ac20985c906d6)) (q (w 0x11521c6ca830d56 0x2fb460e84910caa 0x1d243a787410e7a 0x11566658790877b) (w 0x24f41de455b893a 0x1aac45d81770ab6 0xe8441c8640877b 0x187c263837d108a))) (q (q (w 0x21f44a489450852 0xaa410a806d149e 0xec41de812d02f2 0xcdc45d841702a2) (w 0x301c46085c90682 0xe3423684970926 0xa0c699890109b6 0xd9451c8a83049a)) (q (w 0xffc0688599097e 0xe0c00080d306f2 0x27421c6c0f11152 0x292451443a18ab2) (w 0x118a1dec433085a 0x304c49244298782 0x17a4058849d0f7e 0x10a41924559842a))))))) (q (q (q (q (q (q (w 0xe3407888a9077a 0x156c0584325897e 0x2c651c816f02ee 0x200c3e2884b0e9d) (w 0x252430f84fd0ba6 0x4b410a82a90622 0x14cc2bf89010162 0xd940a8824d0506)) (q (w 0x2b42cc84b31472 0x344604838307fe 0x1aac1c683bd0bd2 0x3c4454832511f6) (w 0xd962ac812c8623 0x12cc51c81510162 0x105c115833714b2 0x1aac188853d1372))) (q (q (w 0x17a41c183bd11f6 0xc9407888a9071a 0x15545014311897e 0xcbc4308900864b) (w 0x1084219853f096e 0x2b6429c853d083e 0x22d21c6c24f079a 0x12c424a83fb0522)) (q (w 0x17a451c83830162 0xcb41b5840e877b 0xe341bc896b0782 0x22a418883ff0706) (w 0x12aa1c6c00101e2 0x34ac05843fb9182 0x8ac2ac440f8bd2 0x442888cb1472)))) (q (q (q (w 0x29640a8840f025a 0xe0c1e0832d132a 0xc444b5838d07f6 0x4b21c6c0f11152) (w 0xa4402c8a4f0562 0x9142b3828d1472 0x2114481819d085a 0x14fc21088550d4a)) (q (w 0x10cc480841f065e 0x230425881510832 0x914219842d0ace 0xe3429e85350832) (w 0xc441ff838312d6 0x259a02cc0f11152 0x9161d186ab0782 0xc4412284bf00b1))) (q (q (w 0x1d0202cc0f11152 0x3c646485df036a 0x6d617082e503d1 0xc463a68aef0ea5) (w 0x1fdc1c6c9110ff1 0x103e188849f0fe6 0x11941b084811192 0x2414048809508d6)) (q (w 0x10844e6866501b2 0x1872214c8a91586 0x3c2299c8a3093e 0x5dc0da85df16ba) (w 0x301c241846d15f6 0x119424088c90192 0x25742998091012a 0x1643fa84291152))))) (q (q (q (q (w 0x3c648288f70002 0x15663f9849f0e99 0x1d422dcc4fd1291 0x16e22e8c7f7093e) (w 0x3c4301c12d0552 0x301c2e88559120a 0x119424088c90192 0x5442998091012a)) (q (w 0x1fd421488a912ba 0x4b2078c00100b2 0x3c40858621036a 0x2bec561895d02a2) (w 0x232402c87f50852 0x24404a84650902 0x23dc45480010a66 0xc4426d810c81e3))) (q (q (w 0x24143a387531212 0xd84464810b0bbe 0x11ac23684810906 0x133c455809708ca) (w 0x2b0c00088f71196 0x17442ac88a900b2 0x1a44585410d8fea 0x215443086a50802)) (q (w 0x1d4c484892d0306 0x60e482849f09b6 0x288a0dac1231299 0x13f44e4890f0d6a) (w 0x3c408643118972 0x1df2078c0010a66 0x2b0c64388fd12b6 0x2c72086c0091152)))) (q (q (q (w 0x2572200c009024a 0x10a406c85df82ea 0x24000814b1612 0x22a4078836d0802) (w 0x60c3fa442980b2 0x434214810b0307 0x17442ac8ac30fea 0x164454836d0802)) (q (w 0x49c46240f181e2 0x158c2cb851105f6 0x12040c8819305d2 0xb34663410b8002) (w 0x40c7819301a2 0x3c402c810b11c2 0x1aac502410b8002 0x3c40858433158a))) (q (q (w 0xda44b3410b8902 0x42c06983cb1566 0x19b2085c0f10902 0x1d045f682590922) (w 0x342ad82b10e9e 0x22ac2cb89670a1e 0x158c51c88cb099e 0x16400085e305ea)) (q (w 0x3c4069896b1182 0xffc1c1890109b6 0xaa40a88948801b 0x268c60488d709f6) (w 0x90c20c8435085a 0x451c88cb099e 0x34c4b588c107fe 0xf0c4b3410d9202)))))) (q (q (q (q (q (w 0x434096419392d6 0x3c41c18059001a 0x23040c983a3140a 0x42c1bc80d312d6) (w 0x118a006c0f10002 0x42e23083bf0822 0x15bc19783b113fd 0x1a444268a151616)) (q (w 0x166435a86bb108a 0xc42086c4db0972 0x23842a0810b06c2 0x1504086823d08da) (w 0x432e86351162 0x9661ca8460847b 0x10cc50286ab077e 0xd3c1d387668623))) (q (q (w 0xc4423e844712f6 0x18bc11e865b0866 0x3c402c80010c62 0xda40c9423d801a) (w 0xc445cb8ab28623 0x3c411e80d3101a 0x34c04d88ca847b 0x22ac05886028623)) (q (w 0x5441ff80011472 0x12c425584351812 0x17a406981930746 0x1d3a1cac38301e2) (w 0xd921e1c803093a 0x8ac12183bd0166 0x28e446588ab0042 0xe4424a838307fe)))) (q (q (q (w 0x107c25284350842 0xe8c1e183950622 0x3c406980010326 0x90c26784188487) (w 0x41bc80d3001a 0x25ea121c0f1047a 0xcac12189010866 0xde4069896b0326)) (q (w 0x164000800d047a 0x1274372400d81e2 0x119c0928b088327 0x3c402c80010216) (w 0x42e006836d0012 0x8f607886ab12f1 0x8f2086c10d086d 0x11f423f800d06da))) (q (q (w 0xec4585410b8216 0x4362a0810c847b 0x2c22121c5991431 0x210c09682e91a7a) (w 0x302435584b102a2 0x42108435085a 0xffc006800900b2 0x24040788a390706)) (q (w 0xbe44cc43118216 0xd9602c82f50ac6 0x4b441b8a2d0d05 0xe7c1d583a306ca) (w 0xc4445d84ab02a2 0x3c41c183ff0b32 0x2b2a188c10b1202 0x230418843658862))))) (q (q (q (q (w 0x164078810b06ca 0xce410b81928623 0x17a41e18383112a 0x237427343399472) (w 0x674481866705be 0x232c19c8291051a 0x2c41ce832f0826 0x210c09685e302de)) (q (w 0xdac2588a3902a2 0x10b42e48c090d56 0x42cc8421086a 0xffc00680f100b2) (w 0x17a448083c30706 0x105a000c10b0622 0x30c41cc8541047a 0x1a1434883ab1472))) (q (q (w 0x1664255839f0a32 0x3c400084fd09b6 0x17a41ff890100b2 0x42c1e183830622) (w 0x201c24e87528003 0x17a4236810c801b 0x3c448083110002 0x164006838307fe)) (q (w 0xfea000c10b0786 0x2812058cac50d56 0x25ec1fa83eb12de 0x42198a030162) (w 0x16408580f106ca 0x13cc33a85188003 0x248458540598b32 0x2fb2078c59909fa)))) (q (q (q (w 0x42e1c182170326 0x144424081fd1345 0x64e56184811346 0x1aaa11ec2a910f9) (w 0x127c3714311877e 0xce62e8821717da 0x4b21bcc1770259 0xda42e4439582ea)) (q (w 0x1e9a1dec4ab0cd6 0xf2e000873f093e 0xe321fdc49f0ea5 0x10842e885590306) (w 0x23245618665120a 0x11841b083bd0fea 0x2a5c1b0840e871b 0x2414210838d07ce))) (q (q (w 0x1fd44648ac30cca 0x2b0c3328193077a 0x1620c9c4ab077a 0x96202cc4fd0972) (w 0xc440c983a30b92 0x15041fd43118326 0x10021c6c8c91766 0x29e407843bd86da)) (q (w 0x60c26d87f900b2 0x23240c985d1073e 0xc443fa8905071a 0x1b4a02cc3110ab2) (w 0x1182078c6e3093e 0xfee0c98183872e 0xfec1e3895b0b85 0x64c38f86ab074e)))))))) (q (q (q (q (q (q (q (w 0x2d1202cc0590622 0xfac0c1431180ca 0x64c35583a30efa 0x12743d4405980b2) (w 0x28e20c9c0010e7e 0x150442a86ad156a 0x12e41c184db09fa 0x2404656800d07fe)) (q (w 0x2cda1e3c0590786 0x1a4442684d3159e 0x14643428689108a 0x13f41ff84db0972) (w 0xf0c1e3839f0706 0x24042a081930b32 0x1642f48059001a 0xa6c1ca8c08878f))) (q (q (w 0x25ba1cac193053e 0x1aac1a985c307d6 0xf1c50288a90866 0x28e21a9c0591152) (w 0x1a9442284d3034a 0x12e41c1894309b6 0x12c4210839507fe 0xf0c0c9800d0956)) (q (w 0x22a450280591202 0x20fc50a43c780b2 0xfac2b886a5108a 0x1aac2cc877d0a7e) (w 0xe8c2e488bb072a 0x341e184b906a6 0x240445483ff09b6 0x2c402c83c70706)))) (q (q (q (w 0xf1c1d383a30b92 0x16602c83531152 0x1641e4898708c1 0x4b40ba8c0486a7) (w 0xf1e1e5829f0536 0x54419c894906f1 0x23dc1fdc5d1078e 0x15642e884fd112a)) (q (w 0x24143fa84b1078e 0x100621083531192 0x60e35583c50305 0x12aa200c0590802) (w 0x60e20080590306 0x217a200c1e109f1 0x23dc26d81a5147e 0xf1c1e585990ab2))) (q (q (w 0x259461d440f8ba2 0x23dc0d2827f083f 0x1abc30785590853 0x27343be853f0ae6) (w 0x42cc840f06d2 0xf1c25584210796 0xd4c48281830962 0xf9609b83e486a7)) (q (w 0x103e1d18a130d55 0x60e02c818306a6 0xf2421982591409 0x964001825e84b3) (w 0x147212fc0590306 0x2434072807180e2 0x1934324809f0b9a 0xa5414e84091256))))) (q (q (q (q (w 0x1d1c38c86f712ca 0x81c032874b0e8a 0x15f204fc3cb0b32 0x19a426a84d91266) (w 0x27c2fa85f711ba 0xec40a8859902de 0x441e588f7034a 0xa443fa84fd0a66)) (q (w 0x5dc0788339147e 0xf2c47b8299025a 0x1c204fc5d1180a 0x4b40bb80f10672) (w 0x172c30f80e910fa 0x182c30688cd121a 0x166427e809f04fe 0x6942e881510fea))) (q (q (w 0xf2c20f8c0511ee 0xf9447240718002 0x12fc12f80711192 0x111455984610ab2) (w 0x12ac52e842110de 0x60c02c8259165e 0x1c7c2aa85c280e3 0x60c03883a70d56)) (q (w 0x13bc103407180b2 0x2d40bb8bed16d2 0x210c13f84d3025a 0x21144868a39034a) (w 0x1a9435685fd0c1e 0xffc4a184db0d5e 0xf0c25881510706 0x10d4604829f0842)))) (q (q (q (w 0x64c4548a051202 0x2ed204fc4ab00e2 0x166413e85710456 0x3941ca84ae81cb) (w 0x1a3c344860f109a 0x13f448084db0a32 0x17a41ff84bf064a 0x17241e08a13015a)) (q (w 0xe8c35582450706 0xf0c04f839f074e 0x1c445481930b32 0x25b4196405980b2) (w 0x27e5cb805880e3 0x27c23e847f00e1 0x22e402c407180b2 0x13f42e8407180e2))) (q (q (w 0x15cc35388dd0b12 0x2734603829f0fea 0xf2c23685990842 0x16423f84811192) (w 0xf1c259409f80e2 0x39603880591172 0x1fd435384fd1421 0x16642ac84db0ae2)) (q (w 0x12041c688c908da 0x39403885d100b2 0x164240838d013e 0x2ac42bf40f180e2) (w 0x11fc07889050cca 0x164240807108fa 0x107c59489888307 0x4b40bb81750672)))))) (q (q (q (q (q (w 0xa4447b8621034a 0x15643fa84fd0306 0x199425985d102a2 0x11b400080f1120a) (w 0x22e424088c90796 0x3c6038805908fe 0xa7c07289cd180d 0x1c41e5805908fe)) (q (w 0x250c2d5853681cb 0x14fc2e88559097e 0x10844e6809f083e 0x16423f83cb0002) (w 0x1c448280e501e2 0x12cc1fd8b68813f 0x69448188450d0a 0x22e41e5832f11ee))) (q (q (w 0x1c42e8855900b2 0x12fc5148459073a 0x232423e87f509fa 0x3c402c88b90902) (w 0x1c42e8809f120a 0x4b45518428813f 0x1afc313860f138e 0x15ec148853f0b12)) (q (w 0x11b400085990b02 0x54424088c90796 0x27c33285590966 0x1c402c88b908fe) (w 0xce410a837881cb 0x174445c86650966 0x23dc02c847f013e 0x19ec29a409f80e2)))) (q (q (q (w 0xd3c04f82430a7e 0x13f425f80e509b2 0x232423687f50ba2 0x11fc19680f10902) (w 0x1c402c88b908fa 0xe0c08683fe80e3 0x34480846d0786 0x22a41b288c10bd2)) (q (w 0x1652006c07100b2 0xa6c603812d17f6 0x64c02c8291053e 0xcdc460409f80e2) (w 0x3c62cc892281cb 0x8ac28d81b104f5 0x14fc0bb85370216 0xe542dc80f1025a))) (q (q (w 0x164236859902a2 0x69448084db001a 0x1c41c184fd0326 0x301c14f857481e3) (w 0x3c42598421086a 0x64c45480590b32 0x3c603889010706 0x5dc603810b0b75)) (q (w 0x187c43e812d13d6 0x5441ca827f119a 0x10c44b588bb015a 0x69407885e91182) (w 0xe0c1ff84bf1472 0x22a4480819300b2 0x1b02078c0710786 0x1464115868f013e))))) (q (q (q (q (w 0xffc25f84db0a76 0xfd405685e909fa 0x22ec1c183c107ee 0xe9c3558245111e) (w 0xe8c25384a30756 0x16641e180f1073e 0x34480819300b2 0x170a006c0711152)) (q (w 0xc54096409f97a2 0x13642c0829110fa 0x21141ce832f09aa 0x1afc35a83850c4e) (w 0xfd40d28589065a 0xffc51c84fd0a7e 0x16641e183830b86 0x12cc0a8819308da))) (q (q (w 0x17a400688a90866 0x3c603880591182 0x5a407585e716ad 0x4361b7839c8217) (w 0x25ac08580d70006 0xc9c19b8acb15d6 0x16400084b301e2 0x1c4454800d0866)) (q (w 0xe9c57886aa8003 0x22a400684330002 0x182000c05900e2 0x3603d808103f2) (w 0xaa02cc67b0955 0xae07380e90142 0x15fc0e885bd0a6d 0x1ebc48a87a080e3)))) (q (q (q (w 0x39e00088588143 0x20b2074c9370f45 0x1c3a078c5a30b3a 0x167c415412d853e) (w 0x55c36841838b3a 0x45c228419382ba 0x212c4dd81b18002 0x90e000887e83f3)) (q (w 0x1ca212cc001146d 0x1d0a12fc74902ae 0xa56392870302a6 0x2fc214ec15b0de9) (w 0xc56087800119a2 0x1f6a192c3af0965 0x1d4219cc59f0b42 0x5bc652435396be))) (q (q (w 0xb143028b5a86f3 0x3c607888328707 0x324a14ec1570539 0xebc4f7438d8002) (w 0x23b462587da872b 0x2bf4049853c8787 0x234c0a743c78832 0x85418543cb8002)) (q (w 0x14dc141807087cb 0x2c5c25f86510216 0x15ec2f388c106aa 0x22bc16d40718aa6) (w 0x20942d1882086ab 0x20242d1880487f7 0x1d542d1875087ff 0xc960bb83248813))))))) (q (q (q (q (q (q (w 0x10a640e85a31031 0x212221bc22516b5 0x58438c44478002 0xa5614a829d0dee) (w 0x124639b81570fc1 0x2ae2078c18301e1 0x1cd43aa87b50212 0x30f224ec0010e2a)) (q (w 0x69436d449f914e 0x247461e44a38dd2 0x129e19c864f0ea2 0x258a267c4350965) (w 0x2cf43f0449f893e 0x30943a643398672 0x6943d844d5834a 0x436344e79032))) (q (q (w 0x14ce0008a4c89df 0x64c38c81630da5 0x14ee00089c08327 0x53a2accbc11a3d) (w 0x4229414f8002 0x1146000845088a7 0x102a227c001089d 0x4206440b8002)) (q (w 0x101e0008406881b 0x26fa22bc00108ad 0x44e7455b8002 0x15ce00088808ac7) (w 0x21722bac00113e9 0x44f045898002 0x1666000859a8b2b 0x1b222cdc00113b9)))) (q (q (q (w 0x432145ab8002 0x16ee00089f28b73 0x29922dec00113ad 0x400c45cd8002) (w 0x17460008b9a8033 0x1a322f4c0010f11 0x443445f78002 0x18160008aaa8c07)) (q (w 0x2ae2304c00110d9 0x4521460b8002 0x188600086c28c1b 0x13c2312c001186d) (w 0x40ef44f18002 0x18f60008a4683bf 0x2b42320c00114a1 0x458946438002))) (q (q (w 0x199e00086b88cb7 0x3382335c00119a5 0x4552466d8002 0x19ee0008c8c8ceb) (w 0x355a341c0011a6d 0x46aa46898002 0x1a360008d1a8d17 0xdca347c00110d5)) (q (w 0x402343738002 0x2e600080b8808f 0x21da348c00113ed 0x44f246938002) (w 0x1ab6000879e8d4f 0x1e6a000c0011479 0x1bbc357c75300ca 0x138e27187528d6f))))) (q (q (q (q (w 0x107e611841f0e7d 0x1ee235cc55503a1 0x193235dc7d9029a 0x184425546bd8eea) (w 0x175447384508d7f 0x1b0e65a84aa8d83 0x1b1e0a7884b183d 0x1daa364c0650031)) (q (w 0xafc39ecced0b3e 0x2dec2bf42bf858a 0xba40c24767855e 0x1db606a87928ed7) (w 0x13b2134c26916cd 0x1e43774789962e 0xc00480d880f3 0xb0c15e8b408f23))) (q (q (w 0x1e5e4ec8b408f27 0x1e7607d883d0105 0x1e7e257832514a5 0x16623dec6831035) (w 0xa7c3de47f590f2 0x20a42d180470f66 0x1e7c2108665105e 0x1e7e3898151075a)) (q (w 0x1d4a3deca7d008d 0x1c4c3cf86ef02b2 0x20bc18288308f3f 0xc160a885a30b3e) (w 0x1ad2271c79f09c5 0x1fe62c7879f81ce 0x554399813d1179 0x72c37789cd01f2)))) (q (q (q (w 0x1d4c271822517f6 0x18c209ec1510632 0x199c04e81d70d46 0xbc23f83d10256) (w 0x273421e86ef1732 0x41c0aa859f086a 0x1ccc41880fd01f2 0xbd4133826f0f92)) (q (w 0x4f45a08d1505e6 0x138c0a8831903ee 0x2e6207cc7531052 0x1ccc0aa86ef0f3a) (w 0x3dc18981fb05ee 0x1e4c3a9815101e6 0x14a079c4e301f2 0xbc31886530cc6))) (q (q (w 0x4ac07d809d0486 0x18441fb83e9100e 0x55437783af074a 0xbdc3e482550e66) (w 0x54417281fb03ea 0x12bc259846d0ea6 0x1e4c41785a301e6 0x3e415982c7057a)) (q (w 0x3ce41484e302a2 0x1d4c1118cb70f35 0x1e207bc4e30f26 0x7ec17b873302aa) (w 0x5443c980ef01ee 0x1e6079875309c6 0x34542cc85c10d0d 0x1bbc18282250f36)))))) (q (q (q (q (q (w 0x1d4c414873302aa 0x3ce0a880790632 0x3de4e684951179 0x3cc1798b4117f6) (w 0x54403c831903ee 0x1ad454d407989c6 0x16842cc80e70c4e 0x1f740ae875281e7)) (q (w 0x1cca07cc6ef00f2 0x1f743a981570cc2 0x1d4a07cc0f900f2 0x1f7407c871302b6) (w 0xe9403f407980f2 0x4ae0f085ba81f3 0x12d209ec5a50001 0x23c405c426f939a))) (q (q (w 0xace115849a8173 0xb32182cae50fa5 0x92c5ee42cd84d6 0xbfc09c84668627) (w 0x93425f88df18e2 0xebe2a086128273 0x14ea21ec45d0739 0x295c392445d8772)) (q (w 0x115e4dd84568937 0x12ac24080711501 0x39419c83c30d56 0x1c619c86ab0956) (w 0x3961e18ac50671 0x1c61e1843300e2 0x138e41485a70fb9 0x16963e883b91139)))) (q (q (q (w 0x169c3fb83b91009 0x184e19c85850b4a 0x1b0a318c26b181d 0x198e19c83c30bce) (w 0x1a1e67685a7168d 0x12cc1e182c902f1 0x12ac19c8663092e 0x1a8e13586868593)) (q (w 0x5e2164c6630592 0x125c25986630576 0x1e761e183390956 0xec42d2865709c5) (w 0x2354473822b08a2 0x1d0c36581090baa 0x1f4c392879d0f46 0xf0c03885850fa2))) (q (q (w 0xce4255849708da 0x198c14884b302a2 0x195431383088b4b 0x17a417787c68cab) (w 0x270c27186130caa 0x123c236807112be 0xce424b8731100a 0x12cc0a884bf0b4e)) (q (w 0x169416486630522 0xce425585930956 0xb2407286aa8593 0x15fc5a586a281cb) (w 0xce42ae848503a2 0xb2424084628593 0x3961e180e50672 0x394164c4410785))))) (q (q (q (q (w 0xda433283c2890b 0x4dc0bc45a581ca 0x10ec23386ab0962 0x3941e184450902) (w 0x101a09bc5a50672 0x1e8c0d280bb0d7a 0xa4413586870572 0x23bc20345a58786)) (q (w 0x17a60d280bb09a6 0xa3414480ad0565 0x15f426c85e90f46 0x165c28785a516ce) (w 0x1f5c19c84930786 0x192c66142b38772 0xacc29f85290d32 0x32fc27183b90972))) (q (q (w 0x1f5c3c587d9097e 0xcb419c86ab0842 0x1c43e884850876 0x169c38181370fa6) (w 0xace1e180e5088a 0x694115897f0f61 0x219c49784d70a5e 0x37401286490c8a)) (q (w 0x2064210832f166a 0x12e41ce87f70772 0x208400c8cbf09c6 0xacc4028819097e) (w 0x10ec355832d0926 0x39403883390786 0x1a02159c137090a 0x13e415282a103b6)))) (q (q (q (w 0x1a5c31389530612 0x12e433c85290d36 0x1c4440c88210772 0x169c3fb8777100a) (w 0x2b940ce8cae8543 0x219c32587a309a6 0x144c34b86990bd2 0xee425c86790a52)) (q (w 0x1f4c38187d70fb2 0x15e415087d10fb6 0x19442cb81510a7e 0x138c1b88387070a) (w 0x10ec2228cbf065a 0x641e184bf1892 0x1c419c8585072e 0x4dc24280e50842))) (q (q (w 0x1ee2072c2b306c2 0x1c9209bc7c70b4e 0x2012150c7310b4e 0x1d0a152c7d30b4e) (w 0x1c0a159c7510b4e 0xa92184c7110b4e 0xce40828109118a 0x143e4a887d0890b)) (q (w 0xa9465f83b909c5 0x1182289c50f0672 0x101c1d8851310de 0x26dc25f85d70c8e) (w 0xc242878485016e 0x10ec19682a10566 0x5cc1e184330882 0x12c4210815102da))))))))) (q (q (q (q (q (q (q (q (w 0x392242c0e50956 0x314416545138756 0x138c2a985e71576 0x239c22883b10c26) (w 0xce428789b70baa 0xc2415283c308da 0x16962a987708597 0x7e41d8861309c6)) (q (w 0x143c16580b7026e 0xc24159810900e2 0xb24328839502a2 0xf0c19682a1054a) (w 0x12042478493092e 0x39419c848508da 0x7bc16c40718a26 0x3a64d280e881cb))) (q (q (w 0x4de004805104ad 0x11420fcc0e71529 0x4142de42578772 0x1a2c36387be8543) (w 0x14ac48b84ee854b 0x2d40ad8af88567 0xb2e07386848593 0x101a184c1770631)) (q (w 0xc5219cc427016e 0x11d4320431588ea 0x12160ad89b68787 0x1662271c64b0819) (w 0x1e7c2c5450f8c1e 0x175e03882428a27 0x7e22f4c53f0c09 0x2c442cd4613842a)))) (q (q (q (w 0x182e084860a8c83 0xb0c38381530e8d 0x2e438346458e4e 0x167c393814902a6) (w 0x214c3a387f70ffa 0xb8c05cc1510c46 0xc6417386448c47 0xb943118601044a)) (q (w 0x315c25081510172 0x128643e87f68173 0x1cea300c847029d 0xb8c681462384d6) (w 0x19264a985aa8c8b 0x144a32aca870d71 0xb22289c4fd0b3e 0x183c4c042c9842a))) (q (q (w 0x89432246578bfa 0x1e3c62a81770632 0x1fec46c8a4e8c8b 0x5cc2598421088a) (w 0x1d1c16487070756 0x191403887d118aa 0x1e9c0d280b90292 0xe52164c7f30f1e)) (q (w 0x2e6446083958886 0x19e62d386128cc7 0xb24148878f0172 0x1a1c17487d08d0f) (w 0xaf463a46878292 0x107c287827e857b 0x1ff42cf82910f4e 0x52417282bd0d0e))))) (q (q (q (q (w 0x1e3c3d38c9d0592 0x52430987d08293 0xa4434387fd0b3e 0x52605c878f0592) (w 0x13a215ec07101cd 0xa7c2c442c984ea 0x5260a487f68a1f 0x3c22c4c0710001)) (q (w 0x12ba309c07105f6 0x77449446878c22 0x16f416c80410026 0x111a345c59b115a) (w 0xc040b1869780e2 0x1bb4032879882c7 0x5dc34dc7510d33 0xe4422280208d47))) (q (q (w 0xd34460832d01e2 0x1ec17c8b888043 0x19941ad80f10c26 0x841ce838515aa) (w 0x12c43cc80650dda 0x1c43518a330966 0x125c65280f08043 0x267c03846138962)) (q (w 0x1af625c88188d73 0x1d42363c1570619 0x1d42365c73102ae 0x56c223472782b6) (w 0x34c06a86348e77 0x1e76038859a8f1f 0x13e212fc25f0fa5 0x55c3ec44f98c92)))) (q (q (q (w 0xa6c3dc46498e5e 0x42439747a78f96 0x1c40fc87428fe7 0x6440c782268ffb) (w 0x110c56a869e831f 0x1ca45138722844f 0x89c630480d8e32 0x1f7c0ab8734844f)) (q (w 0xe740178b34906f 0x10d44e6839100f6 0x89c1d58c611732 0x201408b87c6844f) (w 0x20fe4fe85988723 0x81a421c2370b75 0xa7c3784845842a 0x61418c48498d9e))) (q (q (w 0x311c3054185856a 0x214e45782ac909f 0x153242cc59f0485 0x1ad43fc858b07c6) (w 0x167c414454d81ce 0x217e05a86a690bb 0x362430c1771861 0x1592434c43318ba)) (q (w 0x2fe4276832906b2 0xaca2b2c241049a 0x2b943a442b38972 0xf541f3857e90d7) (w 0x19d43a1486d978e 0x8544ba48758ea2 0x30c457286e490ef 0x13bc32380650c8a)))))) (q (q (q (q (q (w 0x167c01046458032 0x8600c8645192a 0x1d5c572864b10b1 0x1d4c3a387490ea2) (w 0x5dc21084a90042 0x11d41a98a1a8043 0x1d243a887570e32 0x144c3f985bc8c8b)) (q (w 0x1fce0a886a30b3e 0x1fcc40285131005 0x14fc1cf8645192a 0x64010857f0d86) (w 0x1192010c17705ce 0x136427580210c22 0x210437e886d05be 0x2b417282e90632))) (q (q (w 0x92c120828301aa 0x863b5824d035a 0x294c1d6816d1931 0x1d4464f87568c8b) (w 0x7340fb80068dfb 0xa0c1268bf9035a 0x1cec387476b8482 0x1cee03884fd0fb2)) (q (w 0x146a165c0710595 0x6239dc0710e76 0x24f427b47f3842a 0x6410a82010fb2) (w 0x14641cf879d0cee 0x1fcc3ec485980e2 0xb2c39d885909fa 0xe261c48b888597)))) (q (q (q (w 0x2041ce819502da 0x1bb41d5856500fa 0x74141879900ca 0x6239dc1ad004a) (w 0x1f840ad87998cea 0x33439d82cb0e2e 0x13640d68021004a 0x904141824d17f2)) (q (w 0x1fcc28d42cb8ed6 0x1d5c2d58353121a 0x1c416587510e86 0x9345fc84d90042) (w 0x22ea165c2410506 0x1c7c562473b9656 0x124c1b7476b8d56 0xc143e848598902))) (q (q (w 0x82422383058fba 0xbbc2bb884103aa 0xe1c27785970c8e 0x12ac210866510de) (w 0x5443b5839d10b2 0x93416580710e76 0x35414280ad0482 0x841418025003a)) (q (w 0x8543a14021835a 0x10fc06c41d58ea2 0x2cdc40142cb885e 0x2cdc3974387900e) (w 0x15de1c381090e66 0x15dc39681091001 0x1c43ce85bd125e 0x14b41dc83868aef))))) (q (q (q (q (w 0x14b61f583d6870f 0x15742c081d30119 0x54414a8c5d088a 0x157631d8868811b) (w 0x1f8231dc30f0fb5 0x15fa42cc82d042a 0x15fa296cae10a5a 0x32c4257486990d2)) (q (w 0xa0c125886917ce 0x21b60a880210006 0x21b4178808d123d 0x23614180210482) (w 0x54404682e90309 0x2f1c4b780d8811b 0x21a45f388f10d86 0x93412580210006))) (q (q (w 0x61617482410506 0x1d344848beb0f39 0x49467e46c38ea6 0x104c19f486d8006) (w 0x14c1c7839c8827 0xb2c193836b0826 0x15dc36140538006 0x15fc29f8b1910da)) (q (w 0xb7c17880ad00a6 0x614046822b05ba 0x93412582830042 0x26d4165809e80a7) (w 0x27e001855c811b 0x23404f83ab0955 0x2b8c376408d8006 0x312437e80650de6)))) (q (q (q (w 0x74c0738685011a 0x92c2b281cd09d6 0x2fe426c80710042 0x61400c82410506) (w 0xf52010c053049a 0x8ac310405387da 0x18c2046c0ad0516 0xd844e4409f8386)) (q (w 0xbc60b68ca0830b 0xdae15d84450b01 0xd0e1a183470a31 0x31521c7c9770519) (w 0x16fc3468c3110d6 0x119427782430c8e 0x2f9c69a8091012a 0x5bc21984a505fa))) (q (q (w 0x5443de84210612 0x282c18c8195038e 0x11c15a81b313b6 0xa1401180ad0032) (w 0x344c0fb8d488367 0xb415a8b750632 0x2c3a142c04702ee 0x17ac1a98759094a)) (q (w 0x214c2b144138ea2 0x5442098c9709d7 0x2e7446144139856 0x21a45cf84a51492) (w 0xad42098b77143e 0x24c11580ad008e 0x53a209ca4502de 0x2c3456b852706aa))))))) (q (q (q (q (q (q (w 0x8ac056841317da 0x119a1aac16f02a2 0x21a4252886f173a 0xd542a985e71a66) (w 0x11c15a816f097e 0xb415a8d130126 0x640d98285008e 0x16342368b2c86ab)) (q (w 0x77c41344138f3e 0x305c29f84130f9a 0xe0c68981cd0afa 0xa141aa831914d6) (w 0xad40d9802d0456 0x81a0d9c019008e 0xb5430b85f902d6 0x5ae69787cd105a))) (q (q (w 0x162c62a8bd90dc9 0x13f42658475096e 0x1b443678af5189a 0x1ad403286ed0dd6) (w 0x186443189530b7e 0x149c56b82d50c2e 0x1d3a103cbed161a 0x22b40a682d7182a)) (q (w 0x30ac142cc2f0bea 0x5440bb816f040e 0xd560fb8840840f 0x5ac10383190382) (w 0x2df20b5c22b033a 0x1e12103c0470866 0xa3400c826702d6 0x11c47882b50516)))) (q (q (q (w 0x85c142416b8366 0x342a209c7f70dc6 0x2b5c16986190b7e 0x104c1428bed0a4e) (w 0x67400c82858166 0x81c478828b0456 0xbec15a81b3051a 0x2102103c04702d6)) (q (w 0x5dc5ba82f905ea 0xc640e08a6a85a7 0xb4c1038c2a8383 0xad4145801902d6) (w 0xd520b5c1b3008e 0xad418c8b7504ce 0x5dc38e83188367 0x168c5d84207856a))) (q (q (w 0x2dd417a82f919da 0x6ca169c0f102ee 0x5ac169820702ee 0x10cc1428c2a8367) (w 0x8ac0ce801902ea 0xbec14681c10516 0x6cc14681c71402 0x242420042078562)) (q (w 0x16fc34686ad185a 0xa162fa85fb0cee 0x85c28b89550dd5 0xd841428c2f15ae) (w 0x17433284650726 0x1e446158091012a 0x65421984a917ce 0x16440768151015a))))) (q (q (q (q (w 0x34d450082fb0b26 0x71c00c81c116ce 0xac40d9819d035e 0x231202ec20702d6) (w 0x19541968be7173a 0x179c1ac84bf1a66 0x2e040498c1705f6 0x81c02e8285805a)) (q (w 0xa3202ec2b1032e 0x81e1588197050a 0x34c3fb86b10ea1 0x1f1c076871117ce) (w 0x24640a640d38e62 0x12e4069828b0456 0x33ec17d853f1052 0x7045b38d351402))) (q (q (w 0x6bc0e388190032 0x1743e38821040e 0xbf202ec2b10366 0x1740cb819502de) (w 0x10ec355861281a7 0x1740698383116a 0x176158819702d6 0x168c37886c90ea9)) (q (w 0x64032840881a7 0x174069c0d30dda 0x5aa02ec1b302d6 0x29aa076c1b301a6) (w 0xad402e81b30d46 0x34845d041c181da 0x3b402e82b505ea 0x6cc0e0859f0a92)))) (q (q (q (w 0x359462a405d82d6 0x217441840ed80ca 0x23604685bc82d7 0x6ce65985a31915) (w 0x11e02382d301a5 0xb4010c0210519 0xba41f8402d856a 0x11c01682b505c6)) (q (w 0x2443bc40d380ba 0x17642198be70f22 0x9345ef82e50516 0xad4478802d01a6) (w 0x264a016c05d008e 0xc4a023c027004a 0x7d404f405d83ea 0x1740f44091933a))) (q (q (w 0xa3a02ec0090626 0x246126828b0122 0x176002805d10a1 0x31c404fc45f10e5) (w 0x3d42bc841d01a7 0x26b4048805d05de 0x9b400380471372 0xa3c14581c30a6e)) (q (w 0x24625f8851049a 0x26b4023809f19b1 0x27e25f89b9049a 0x13c07ac41510e5) (w 0xaec04f819101b2 0x282c4dc89ad1772 0x319c0ca805d097e 0x664177824d05da)))))) (q (q (q (q (q (w 0x242c62f409f805a 0xe940404191832e 0x19407580ef001e 0x26b400c818f198e) (w 0x934016861d0316 0x174446805d01b2 0x30f2077c24d0122 0x3d44dc418f8c02)) (q (w 0x13c17f83a1097e 0x64404f802d023a 0x47604880ef049a 0x1bec0ad818f0031) (w 0x47445986350c3a 0x1c408280ef01a2 0x244056805d005a 0x3d607a80d881df))) (q (q (w 0x23d424582cb0205 0x21b40e289911352 0xadc09c8c71153e 0x26b460780f501a2) (w 0x14425f89b90a6e 0xb4077899d030e 0x644048809f00ba 0x26b4069409f849a)) (q (w 0x93425f86d71372 0x354023800300ba 0x1f4a023c091013e 0x1f5c3e887dd113e) (w 0xacc3ee40918fb2 0x27e03887d90fae 0xa22069c489158d 0x240da40218042)))) (q (q (q (w 0x6bc15c802081df 0xf3c1e480d881eb 0x1d0c0aa86de8207 0x14d208ec1930e4a) (w 0xcac50941398aa6 0x63e0a984ca830f 0x30f20c8c0051115 0xafc03841998b4e)) (q (w 0x7062ce8476836b 0xeba0e1c39b0529 0x5cc11341c58b3a 0x7a63f184e4838f) (w 0x2aa0fac59f093d 0x13c09b40ab82fe 0x81e2cf8688826f 0x42a113c5a30d25))) (q (q (w 0xc7c1da410b888a 0x9b6038863a849b 0xaa142c301094d 0x1c4187402b82be) (w 0x6d4078415f8602 0xac62d18682836b 0x1fe2159c0710d21 0xabc2af42b58b42)) (q (w 0xade0388896855f 0x62142c4750509 0x252c39f42bf90b2 0xb4e20784aa8597) (w 0x1ca2176c16f095d 0x168c398431382aa 0x168c3e543558e6a 0x16fc0f443598f8e))))) (q (q (q (q (w 0x1cdc2cf873083d3 0x1d5c3cf858c8727 0x24bc1c388fe8737 0xaa43e543878c82) (w 0x94429e43a18e02 0x97411f43af879a 0x1006140827f076b 0x1e82165c2cb0ea9)) (q (w 0xa6c41544138f4e 0x1d5223bc7b10fb6 0x2872244c74d17a6 0xa6c4e341fd83fa) (w 0x1b4a24fc8090917 0x1d0c252c7510442 0x12a61d886d8894f 0x12de2338b2108d5))) (q (q (w 0x522265c5e50cdd 0x111a0a5c14b005a 0x7b405544e592be 0x2ae16b82d5008a) (w 0x145e37b82a90ea9 0x12c2293c121171d 0x2e522aec3950c22 0x2dfa2afc3ad0756)) (q (w 0x1d5a2b2c24f079a 0x318c14a4577892e 0x164e15d8c5c8b23 0x1d442cf80e717ed) (w 0x169e460875708da 0x1b4c3a18b1b0031 0x11d438c816d02de 0x1766073861f02a2)))) (q (q (q (w 0x20920d9c1b30811 0x10263ec87af1282 0x1f6c3eb8ae70fbd 0x13f459f45e580e2) (w 0x42460e87228bd7 0x1cba2fdcc130f7e 0x202300c6eb02aa 0x53a01ac225006a)) (q (w 0x154c0e846138d82 0x18c60f0866683a3 0x18ee3d1815d0db5 0x19063e9815d0dc9) (w 0x156232accdf0f51 0x66423b466f83a2 0x1bda341c071061a 0x1342344c755084e))) (q (q (w 0x32a42d746918f2a 0x1a4e14982971482 0x134a356c0c11885 0x12c20dcc1bf0372) (w 0x9ac2ac46b182a2 0x12f2135c5e703a2 0x77c32d861f04ea 0x15fa13ac1e101ce)) (q (w 0x12e43e145598f02 0x2d4c3d746c18f8a 0x1b5e0f0887a8d87 0x14fc1a08a350fc1) (w 0x1b8e27e84fb0c12 0x153c3168c4514dd 0x21343e787d50dc6 0x136c03884ef0cd2)))))))) (q (q (q (q (q (q (w 0x13f428086090562 0x22742cb454f89fe 0xf8c22787e109f6 0x239c27e854f07ba) (w 0x182429f80710b36 0xe5430843dd8fae 0x7f60fe826a889f 0x33ba135c3ab1891)) (q (w 0x74c01b454f89b6 0x1bb40ae8750806f 0x18ec39f41d38fb6 0x110c1d384ac8b2f) (w 0x78c27f824c8c5b 0x2dc32184f3080e 0xdac1ce870306c2 0x1d943ea87430756))) (q (q (w 0x90c32587d10022 0x136c3ef8603068e 0x219c0ce8a6f09b2 0x1c42d58953004e) (w 0x1f643ed87dd0972 0x17a42bd4027805a 0x1f7c013842107fa 0x29bc30184d909b6)) (q (w 0x12e43ed87d1033a 0x16ac43387dd0fb2 0x1afa013c02d00e2 0xeac012801d06be) (w 0x8ac1dc828f0fa6 0x15ec29f809f0a52 0x1f743eb87d90972 0x154200ec421005a)))) (q (q (q (w 0xd842db89c90d42 0xea45a3839d03d6 0x9841f085c3134e 0xff4302852f0a7e) (w 0x29bc26881a1065e 0x15a43b3801d09b2 0x1f6c3c587650faa 0x1f743eb87d90972)) (q (w 0x24bc2d5895310ce 0x108401680710b36 0x109c6368702803b 0xb4210801d0fbe) (w 0x34c44e877c803b 0x1f840568ae5060a 0xa4429f8541051a 0x1f6c3eb82b110aa))) (q (q (w 0x1f443ee80e70d4a 0x12da04fc02d00e2 0x24416f87e1030a 0xae45e1822b05de) (w 0x1f6c1468265051e 0x1f743eb87d90972 0x27245bc4091805a 0xc141ce836110de)) (q (w 0x244056802515ca 0x7404f87df0756 0x192c4a9892f004e 0x12e412185ab0b36) (w 0x1e2c3ec87d70fb6 0x1f4445980710fba 0x109c1ee401d805a 0x1c9427b82f10fbe))))) (q (q (q (q (w 0x1c0c1ce818f06c2 0xeac06680250e86 0x1ee43ec81e10fb6 0x254c12185bf0f16) (w 0x9e01680710b56 0x1f4c392816d171d 0x4143a182b7020e 0x9c147822b0256)) (q (w 0x1ee4038878b0fb2 0xb43e88047005a 0x5b40fd8388804f 0x196c104808100fa) (w 0x25dc00c87d903c2 0xeac013819d003e 0xb402387b900e2 0x7601688b3003a))) (q (q (w 0x7e1d5816d1465 0xb400e8cbd0031 0x4840c98446803b 0x2460168696804f) (w 0x120c232805300bd 0xda40488151023a 0x740388027096e 0x644b08047005a)) (q (w 0xcec2564027803a 0x11c0a881210906 0x2b0c017800c80a7 0xb40a88053052a) (w 0x14e01383ab008e 0x206441082010c85 0xd8433a826d1052 0x189c1868291071e)))) (q (q (q (w 0xb403880470b32 0x8ac33a8aa88123 0x24bc01180210512 0x11c01680710b36) (w 0x6418682910122 0xb403885990c4e 0x14c00e80270756 0xe74012838e8047)) (q (w 0x14001802280a7 0x199428889a28047 0xeac24082ef0956 0x9c023802301a6) (w 0x1fc2011c0050006 0x130c3ff88111776 0x19043a440278992 0x27e49684888123))) (q (q (w 0x34e4c7871f095d 0x189c1854185994a 0x1c4624818f8b32 0xc002801d005a) (w 0x166a0d0c0190522 0x227c37541eb870e 0x227c3a742658dd2 0x992146c74d0e92)) (q (w 0x315c1468ccb00ca 0x1c42cd892f0032 0x646188023005a 0x8ac3624265808e) (w 0x1c320d0c1a104ca 0x8f640e8819047a 0xb403882a90001 0x9960018005003a)))))) (q (q (q (q (w 0x202438a8bcf0ea9 0x228215bc7fb105e 0x2154198837d0a86 0x37410a822716d6) (w 0x1c14389871101bb 0xadc13287090e0e 0x1a142eb864b00da 0x24bc01380e70d4a)) (q (w 0x189c11e81a10b36 0xb403880230b32 0x9960018005003a 0x89c5b5837d1141) (w 0x1c442128423042a 0x128215bc7070e0a 0xae615b84270552 0xae4182c6751055))) (q (q (w 0x1400e823d04ca 0x1664313806d0006 0x24bc01380e70d0a 0x8c01680710b36) (w 0x56c3aa423d8342 0xac43a842658e2a 0xae60ad84270552 0x1c1438882b701b9)) (q (w 0x313c13282b90e12 0x9c11e80b900f2 0x192c34286a5125e 0x1c42eb80e70b36) (w 0xc002801d005a 0x11c00c81a100da 0x8e0d081c70046 0x1c06ec2ef0f09)))) (q (q (w 0x2f7c010828b0482 0x8c07a80cd0576 0x2f845ef80dc800f 0x8c07a8a0b0042) (w 0x3d6016858881bb 0xb40a88ca10529 0x1407a801c847b 0x684003823d0006)) (w 0x1e01180dd0522 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,70373106712608),(3,117660295028871),(5,98967590600843),(6,62871669612204502599942280),(7,657604719695413264),(12,46),(14,963870935370252352),(15,14295474321),(16,1121499123901980838),(19,1666464917665529957),(20,968365189417205895),(21,25577393810344079191474197003519500690074068238353),(22,1581239),(24,55616823422429918951276689),(26,64080743203950447631270033),(27,128102769434758),(35,16308986039),(38,1094495120404078731),(41,936859785516998791),(44,986407079811612870),(46,133603213631635),(47,544755278406032920444406988938),(49,139102919458976),(53,19948973277228446670471174),(56,1572993),(60,16241279009),(69,1089990971020722311),(70,55617339787097109776556058),(72,981890281547448353),(76,133605830647955),(79,931007081019403272903891288094),(80,11585393047879471718426),(85,6368939089060275454118814315561000),(88,139104932790472),(89,85772108693537),(92,14362001441),(105,136903224721565),(109,117659959230615),(113,63140865388220204789723465664258441250),(114,1414190210337841178),(115,3383424),(116,1116998272919207993),(118,74961296707196870690463775),(119,1139531114798833811),(120,16913465473),(121,2535600816101810032318700660989986),(123,119307750318233),(124,954859888764395660),(128,936845491127451793),(129,8966104024149914738822),(133,616567589962103741432240218263),(134,981899081667887242),(138,117570471193471488694116358),(142,105563586428961),(149,4722848400468722704410),(150,684613670927802423),(151,136903627563143),(154,120410483466397),(155,8929138465216331677835),(156,1139547611231699154),(158,66524816015392),(164,14362787926),(165,14362820694),(166,1414189110826254383),(167,1288047087694594070),(175,175926222913568),(177,35737349365777),(181,138554706501746),(189,80273610948643),(193,16644055165),(194,16711418013),(195,16980533461),(196,98416089710726),(197,124804368777350),(198,14905419600110310195234),(199,70373106712624),(200,118210050842771),(201,85771571175457),(204,1441214007527989280),(205,222109000056931),(207,2028404384168122559704495900844050),(209,121510733488281),(211,2089335797133173826439968242941962),(212,120410483507339),(213,14462490573459618586630),(214,842273747645841542),(216,12765561280206010277919),(217,136349106577455),(218,138550881648769),(220,1612345298024603689),(224,14020088512500382474269),(225,6641625096038930120737),(226,113643639274792352479641625),(227,1253521),(228,105565532856492),(232,1139547611231617193),(233,105562780860449),(234,105556404985886),(239,576519580135342127),(242,10994736874783114616842),(243,10994736881380184383498),(244,15828270287828104183920),(245,73148055443625734130294834),(249,560806112327559904653583697038207839625245),(250,37783101309053562094215200),(252,576496490189815840),(254,1139547611231650008),(255,777520040665255826518918438959),(259,563013732679901276),(275,544997684231667760),(276,1094495670428688586),(287,282270278373146871828672757766),(289,3506304),(290,133605092892822),(294,2332724718724998253256490438705158),(297,837769598330101906),(298,1089973376620331187),(299,12765664863547799822362),(300,68723839205408),(303,981890282352754721),(306,1116976278525190177),(308,1121497474433179815),(309,114911850405935),(310,1441257441391411232),(311,990906280922316953),(314,316950432936816305724792897583),(316,136905573802137),(322,309520072027790645292712591389),(323,828762947891413043),(326,13651572462491592441886),(330,105563586494497),(334,702645109115854879),(336,698128313134342166),(338,86446239720617418101612566),(342,1414162721943052317),(343,1139547607204798632),(344,544997684231733304),(345,1089976667638071334),(346,68726725247041),(350,3383488),(351,138551351017521),(352,1121529912375025817),(356,59822521210098784730594229708680224808),(357,1116998272918429726),(358,1116998273120665752),(360,7505387856700126030729720984199195),(361,139104530170072),(374,120960776151197),(376,16711393425),(386,1116958682648010784),(387,6368958896100904042723409526079528),(388,106115221553297),(392,810742502201352209),(393,8043483027159472398353),(394,8965694149300729634845),(402,118760746262673),(410,1468220762355195910),(412,12618117929806504124441),(417,13577380161132188737607),(421,60755865077534504210538554),(425,8389500958),(426,136349911883804),(428,136351925149754),(430,104576695600647841765384221),(434,133055538454729),(435,1486237360156401674),(437,136904768413849),(441,188030850195478),(442,1630361895557636173),(444,136903157883037),(448,120410617782426),(449,1121515067424448672),(453,986403230916870298),(454,563012080190742560),(455,7674755362955254218887),(456,981886980864598043),(457,138548935139356),(458,13490135185),(461,1134977482626924574),(464,9150422813657874776121),(466,14228791441),(470,13758603409),(471,1094498968694907027),(474,282270278373169389826809610246),(478,1089991520709730443),(481,1032515441575166157706720682010),(483,73450582442805770187129014),(485,16926990787607296603275286),(498,11806492730053185962031),(504,9298280542510085734567),(509,16644055146),(511,136354072633434),(512,51509897194785923004818461721001803782),(514,1121529362753708233),(515,1540279456911474710),(516,792356585627828932756778647584),(517,1540279456911376406),(518,1540278906820018198),(519,16980533457),(521,9150449853955188408377),(527,117659959230487),(532,16644055142),(535,136903762043084),(539,1121502421430042769),(542,121509995135131),(543,136903761952921),(547,70373106647072),(550,1094495120471548105),(551,121510732963985),(552,1558296054712647706),(553,1558296054712582170),(554,119856431841311),(555,1292583126337929242),(558,4722884447410435317786),(561,14765719764),(564,990912328102002771),(569,9297843626821280489496),(571,1116998272918880313),(573,247616118703174372530829410332),(578,10551929459065653248025),(580,113648177205360233921576990),(581,11806479223652350353440),(584,9298023790048297885727),(589,708159736666373045839206801433),(590,86447346507247450219020379),(591,792356586586802898517442879520),(593,819734300173066256),(594,79169199677470),(595,105562780344350),(596,12766097227253968789533),(603,8929210537655118545042),(605,4125806661722910743014263376384913609589063714),(606,1441220604597829680),(607,227),(608,16443531443),(613,2957639),(615,118211459940505),(618,684577383084515351),(625,1932092074401251350),(626,79173427666976),(627,100063074705447),(628,891425031574052344718489354278),(629,2176940998273362272278),(631,3440768),(632,7708172342585058639872490431930394),(636,576519582752784426),(645,277331515939561726010775109666),(646,13429788193594314162220),(647,4722911482202137485337),(649,68727262290027),(651,1116976274834137118),(659,120409073909917),(662,9187568539678109270162),(664,990912328639144093),(665,544971292731113504),(669,576511335945879578),(676,16912613500),(678,112434824153659314663161908),(679,886401642377635721902182293551),(680,13724936103172250435636),(683,8154420235271450837128),(684,75264635376617605148655798),(685,563016481593032760),(686,986402678342099089),(687,118208238690449),(689,10551803340134145040406),(690,133605092679827),(693,7708226811946787259666526789640240),(697,576491542320398358),(698,4722911466257004249113),(699,121506571976734),(708,105557478801440),(712,9187343327807212232737),(713,136905573720217),(714,68727597858924),(715,864791193677381665),(716,3539072),(717,3408000),(722,139104933011666),(723,14832697374),(724,14351864145614343323654),(725,3473536),(726,14499438098204019736582),(727,14315123789751604543522),(728,2312442300355490579888528234397714),(729,14942159955973048975366),(730,15089733908562725388294),(731,15089887040847405711394),(732,38690090862199362336251929),(733,576493191252230170),(734,576478346570055702),(735,3514655),(736,3547451),(737,136905573990600),(738,2269453),(739,9298276039463032750258),(740,14564384972),(741,3514649),(742,7708172398800220013494626989596701),(744,562985691509047338),(745,3383583),(747,3506368),(748,5940428121212497649694),(749,4722758313631493079065),(750,14499591230488700059682),(751,120411020337305),(752,14794739135668052885538),(753,14765531281),(754,13577920636516303372336),(755,1139547611231617208),(757,13577366650333239771216),(758,11031603344631304355874),(759,9187577545774496686231),(761,118211594076295),(763,563012083009781840),(764,3481903),(765,981886983817388059),(766,3547439),(767,282280554095039643588122443794),(768,702640713820807199),(769,4722884455657577693222),(770,576524531696156754),(771,16711360657),(772,544999334170386520),(773,10551947467966604615705),(774,68727597850716),(775,3547447),(776,14832853192),(777,27808651527870649867649046),(781,13208332681418425950255),(782,80273610948638),(784,70372704010266),(785,16712007861),(786,28455182449),(787,3547457),(788,14647165200672710262850),(789,11585645251664473374767),(790,120959769247897),(791,80273610948710),(792,576519580135317530),(793,15052993570294320398402),(794,80273610948720),(796,1837515931799576582),(798,563012083009585200),(801,4722884455657577725994),(802,136902620717201),(803,3449175),(804,864776897475911711),(805,3514711),(807,37783211917454912755327005),(808,139104932724896),(809,3514715),(810,8043618185727237677083),(811,1072112596985051201050039861270),(812,702641815480746012),(813,576487143736950822),(814,80273610948714),(815,10551929453568162258970),(816,10537345169),(817,16979796113),(818,16711885004),(819,70372703944730),(820,3449191),(821,37782289463144991374442527),(822,4464621008333423632416),(823,9335174031209408135340),(826,62126769430560),(827,3416427),(828,508942495779250208),(829,576523978181894170),(832,307042983687456028022492430370),(833,96723216019022082289819680),(835,120411020394656),(836,1116976276444995614),(837,1427393350175690775158579862549573200995631122),(838,708167595791243854139286085654),(839,576527279736946744),(840,7261360160768999016161786257309768),(841,64473683330876377718920003313610309666),(842,136903157973152),(844,9664593951),(845,1179760),(847,14765260945),(849,12953329776),(851,4722776342873476685846),(852,1116998273120706712),(853,1736913),(854,11437373171306787553299),(855,16241278993),(856,14765654049),(857,4722762847470307696671),(859,16241524850),(860,101166680899713),(861,11585420071676930310191),(862,63229435666531),(864,102262299713594),(865,100063276458038),(867,11806492703664302710813),(868,253969),(869,85769423691809),(870,122408203798455938494070850),(875,91277847448039477437923375),(876,12765709898993713274909),(893,684627416971264024),(894,13577938615732051247134),(915,61577013501977),(925,16980582560),(926,1135006073687965825),(940,8117553796211801292946),(941,2535581007851665260734022372622370),(943,819735405792378934),(945,837749804301860922),(948,119857236893723),(949,16980582609),(950,118761685704839),(952,16376553682),(954,1950089428668301334),(956,102816283836554),(958,139104597278924),(963,2535600817311215543840439949131810),(964,128107534418070),(967,968374535333167216),(968,117657945956491),(969,8929093428119875035250),(971,599221316474133020535635976306),(972,7583834144),(974,3408064),(1009,85772108431393),(1015,79171682705455),(1017,7583834161),(1018,2351232),(1022,864721918002200606),(1030,104580127014836859749089308),(1050,118210788794518),(1051,9150449837458353037343),(1052,196819561537603),(1053,196819561537571),(1054,14832836817),(1055,576490992228941846),(1056,98968060395688),(1057,4722884429266077171738),(1058,11142342363015744405542),(1059,2629919),(1060,9150269686871960772624),(1061,10551947470165694996502),(1063,37782289539703984942719001),(1066,13872496542763753201752),(1067,981886980193509403),(1069,38690090808156164995727385),(1071,38688983800832165461352473),(1072,1089977223501201455),(1073,3383611),(1074,33853022344527157685223464),(1075,3481959),(1076,9187577528181639495814),(1079,136903896277195),(1080,114362900807833),(1082,105556270645278),(1083,111225787599529898595065903),(1084,3547423),(1085,11142297321521979711530),(1089,13556654151),(1090,1094477525801844870),(1091,11437526296992653131814),(1100,38688024570136484945068058),(1102,995401079087382592),(1104,30226244908203468663570448),(1105,963850593868234838),(1106,3449143),(1110,3416379),(1113,864771402066083904),(1114,76169447916704787734986908),(1115,986403780672577675),(1116,14832853201),(1117,16980312224),(1118,14765629600),(1119,16979853465),(1120,16980353224),(1123,1396217593001721878),(1125,100617260548230),(1127,1121530463271714984),(1128,94909679945352030904270907),(1133,1139531116342493384),(1134,3416445),(1136,824241204979908742),(1137,2176963526167573512214),(1138,1139547611231699122),(1139,3416411),(1140,2842967),(1141,1139547611231748312),(1148,8154433759264942268552),(1149,133605831188693),(1150,120960977617035),(1153,13208413754460270542886),(1155,63228831621150),(1157,11275657350),(1158,3481969),(1163,3449203),(1165,981884780365078567),(1171,102266796662930),(1173,2170465435547780508135207559380998),(1174,1135043453391888414),(1175,3416435),(1176,1116998267818156087),(1178,13651153631026661179442),(1180,12215189671),(1181,136351925076011),(1182,13960265803),(1191,990912328639144083),(1193,3481963),(1195,9335169527061367455956),(1198,14698610848),(1199,9664208945),(1200,79169199677487),(1201,1711436585461702748),(1204,995413729243398294),(1205,14430052502),(1208,7084387452663326171179),(1209,1094495120404332698),(1210,13577366650333239574576),(1217,105560834596928),(1221,118761685926048),(1222,6863013036624933077107),(1223,136904030027933),(1224,16645005533),(1226,14497194144),(1227,1117010369090683032),(1229,9335043412525758087340),(1232,14765596832),(1237,1094495120471548054),(1239,1094498968963555482),(1240,819734300642893855),(1241,100065222246431),(1243,10551929440923711389721),(1246,120960037953681),(1250,136903627784342),(1251,1441220604597829664),(1252,13356005721448725102666),(1253,465523393786755840861655188370248951742470),(1254,14564294809),(1257,900821639964467334),(1258,1139531116342124698),(1263,2028404384168011874736454016098322),(1265,14161502355),(1268,9335169515515353694236),(1269,16980123801),(1270,136905573966024),(1272,1094498968963309715),(1276,118761685926023),(1277,106113609965617),(1281,136905573982408),(1282,136903963369680),(1285,101167352135848),(1286,7018560508610361091499881717309471),(1287,8929174493463661691014),(1290,13208413754460270772294),(1291,2312442299146564760276648040136722),(1296,15638003879),(1298,1121496924475826311),(1300,9298276039463033012434),(1301,11806479223652350337056),(1303,6862837339606898417691),(1304,1134992876326101017),(1306,139104597409992),(1309,114859759342597481028821024),(1311,13960298567),(1312,117269494144196338226946082),(1314,138548129792047),(1317,120410483171473),(1321,14832697501),(1322,145657470096019569166547312004427082432546),(1323,10551947485558790660121),(1324,118761216082077),(1325,120407261913233),(1328,11806492703664101392409),(1329,122105197422654854925770786),(1331,102816485294234),(1333,869295894427861136),(1334,819754099772031030),(1335,13208386729564038815782),(1337,10551929440373620023313),(1338,120960977551387),(1341,114857140314786375599358009),(1344,8929206035155875692742),(1345,1139544311555875029),(1346,972895730301067417),(1347,133605831155925),(1348,118207567044679),(1349,9150404801458388541468),(1350,1139513522008572042),(1351,133053122240658),(1352,8929066404872709161106),(1356,11806479223655571660841),(1363,981904030141407378),(1364,13651725658006848667698),(1367,972895730300797011),(1368,138554908754132),(1369,120960977551507),(1374,106114214731921),(1378,139104932790485),(1380,1121523865061097589),(1382,123616834470152191827386402),(1385,2434178864865653283477311055216692),(1386,121510599155912),(1389,1121529913046376658),(1390,1121529913046393045),(1394,12618090910408166268950),(1396,601707171482019217629267410998),(1397,1094493471136882835),(1398,11585037213481465929757),(1401,118211460284551),(1403,13651113095330338922551),(1405,98416425255046),(1406,8966135548799832473746),(1407,1094498968963571890),(1408,1094498968963571893),(1409,73450582456316567458594962),(1418,11437499272096421175334),(1420,16443654365),(1423,120410080493661),(1426,1414162722278776874),(1427,121510531694749),(1430,136903963386016),(1433,1121517817747382456),(1436,12617969311018801094687),(1437,102265051283483),(1440,1089970077414260850),(1444,995415378779332754),(1448,9298140916629864972444),(1450,53199082463666751790989448),(1451,1135028616763613340),(1452,1135026966354985116),(1453,1121502421899878560),(1456,14765260889),(1457,10738180185),(1458,7969961829223346929810),(1460,13577348635934797389872),(1461,111225640025577860217970735),(1462,13355929156955920621615),(1463,229252134223914),(1465,9150548930945954291766),(1467,134704335896755),(1471,16309174450),(1472,8929061902373466046630),(1477,6715317436811363737627),(1478,7121262966551994310710),(1479,120407261946010),(1480,12214992950),(1481,120960843440288),(1482,118211460300960),(1483,121510733488343),(1484,14765203601),(1488,8929061902373466046632),(1489,896344757853309730557782392874),(1492,1135043453861634153),(1495,136347026014313),(1499,968375087236792473),(1502,121510599254173),(1508,1135040155125457008),(1514,1099011914909573335),(1515,1094495120471548039),(1517,7121285486748013568030),(1522,136903225057464),(1524,968374535332282392),(1526,79168125919262),(1527,2028374673607142817089751238328326),(1530,968375087236694151),(1533,118760209195161),(1534,4192710258614144095408718211193115768867061794),(1535,106115221553305),(1536,106114684625049),(1537,11437499272096421175318),(1543,98967590625448),(1548,963853886832238615),(1549,837769589873303595),(1552,963872585039691799),(1555,810742502202146832),(1557,102264245534767),(1558,9664544815),(1561,136349106503727),(1562,1094495120403939478),(1564,11437373169657520111647),(1567,487304290122605574901487157182466651111458),(1568,11806492703664235601945),(1572,105562780344367),(1574,109412398870107956040917039),(1575,83569729347617),(1580,19940793260981850140194676532354359330),(1581,1914089222441812010),(1582,136905573728409),(1584,14496825489),(1586,120960239370393),(1588,118757994504337),(1590,14496768145),(1596,1121529912375124149),(1597,14564335769),(1599,14765260953),(1600,120407261946009),(1601,16979828889),(1602,921139219441970303187357696050),(1604,990910679505698961),(1607,1878064270491967514),(1611,702640709861367836),(1616,136899936362641),(1617,136904030511321),(1619,14942159963120948469778),(1621,950361788171845811),(1628,819734302857355287),(1629,864770297587687455),(1631,76473745663672971553325268),(1632,8043622688235273388188),(1634,9150404794861318774800),(1635,828762946549137542),(1636,981870488190181403),(1649,7674566196924947456136),(1650,1612413468081176614),(1651,824242854582894622),(1654,98967590600816),(1655,108203104088588605979025455),(1658,8966099522201434030248),(1660,76171514204243722117767348),(1661,102262097961003),(1664,981890834189582492),(1666,9664593967),(1667,981883686357368922),(1668,9150566947541339070491),(1670,869293696008462448),(1674,1089977225246474354),(1681,9150548945242827260056),(1682,9298276039463033053394),(1683,9298140900131283918875),(1687,1135009369000632363),(1692,1103514962096447634),(1709,869295894494912657),(1713,623996741244392039987012632721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202c3ab81170b75 0x1d02011c2591a5e 0x121206ecc210b7a 0x29845208751022a) (w 0x1fa440787770f8e 0x16fc31382150e22 0x1c42eb859903f2 0x4600c8011005a)) (q (w 0x121438840f58522 0x101a08ac7510722 0xe1424c41a18c96 0xe3c25984ab02d2) (w 0x34e409c8adb0d56 0x111451284c116ee 0x1406682bb18ba 0x12ac1c2836e847b))) (q (q (w 0xa2e35580030483 0xb4038864509c9 0x37631080dc856f 0x1d243ab85d90735) (w 0x54415b80dd0bf6 0xa2c2208ad50962 0x7401680710456 0x1411e853f0006)) (q (w 0x154c5bf86ab00a6 0x376002855507a6 0x15e425981510021 0x155435580dd0522) (w 0xc002801d047a 0xf4c3b880dd8296 0xca44f6428b800a 0x1a3206ec0dd0516)))) (q (q (q (w 0x16f42df85fb05e2 0x8a145c0710bae 0x8540cb82af0456 0xa4408a8b810512) (w 0x1c42eb80110b7e 0xc002801d005a 0x2e82011c0190296 0x6bc1488a0b04d2)) (q (w 0x7411e80230022 0x3740a58003000a 0x308414587408023 0x6411e802d0022) (w 0x5440c282948023 0x8f401680110047 0x157414a4011825e 0xeac038830f02a2))) (q (q (w 0x14a06ec3ab1496 0x12ac0fc829110de 0x1c00880710d62 0xc002812f003a) (w 0xa4467c4185805a 0x5442aa856103f2 0xcb43b584af0b86 0xe9c01680710cca)) (q (w 0xc3a0d7c8b90746 0x6bc0c284830326 0x742cc862701ba 0x1c40088003000a) (w 0x3760978007005a 0x15fc29f858d057d 0x12cc0a880010522 0xb403880e70d6a))))) (q (q (q (q (w 0x74240846d01ba 0x1c0088003000a 0x4423f8665025e 0x14a0c2c12f000e) (w 0x544222886f01ea 0x52c0c284b10956 0x440018005003a 0x257a008c12f000e)) (q (w 0x7406e80110756 0x460018005025e 0x472029c0d50be5 0xb406ec295038e) (w 0x22cc0ab865881eb 0x6161ca8686825f 0x162a0c9cd2513f1 0x38a0d7c30b0a2a))) (q (q (w 0x12ca071c2a3054e 0x144c397423d8d56 0x1142134c7350a82 0x329c0cd428b91d2) (w 0x67a0cdc1e110f6 0x31340cd820d0422 0x10ec25f8cbe8337 0x1eac3d2868a833f)) (q (w 0x9740bf808704ee 0x199c31085bd043a 0x8362d082590002 0x153201bc0370b05) (w 0x174456685230d42 0x254c27e8b2509ea 0x144c2cc85c10c4a 0x18840a0827c8423)))) (q (q (q (w 0x189c149822d138e 0x146a0a0c5990c1e 0x1744108852315a6 0x254c4868b2509ea) (w 0xf8c2cc85c10c4a 0x13f415a837b0a26 0x8441a48a548423 0x18f428d829706f6)) (q (w 0x189c312890d097a 0xad428983e30b32 0x1fb43bf87f309fa 0x1f2c41281831026) (w 0x8440a087548423 0x157a0a0c7cb0306 0xb943cb418382da 0x73c1738b548423))) (q (q (w 0x8441728b41044a 0x2412386b702ee 0x3452108c02d151e 0x1bbc17287931ab6) (w 0x8763a9879b00ca 0x9f625789bd0cc9 0x21e430582e70e65 0x1d4c01687b30b32)) (q (w 0xabe403821d0e26 0x167c417873b1061 0x2c7c2c742b58b46 0x166c27e813711ba) (w 0xa8417188230ef2 0xad415782e91062 0x1ecc05a88290422 0x1c4c3a98079005a)))))) (q (q (q (q (q (w 0x1943778177043a 0x2fea09bc79b0ea6 0x218415a4211888a 0x1d4a10ec79b1052) (w 0x1f244038631022e 0x87409b879b1046 0xa860bb82b4843b 0xbec4188b250335)) (q (w 0x22b408381110e66 0x166c2de85f912a6 0x1d4c05a82a10b56 0x20443f5877b1052) (w 0x78403c802d0f66 0x12042f141119046 0x444377416b82d6 0x4dc3e4879b0d5e))) (q (q (w 0x1e4c17b862a8223 0x206c43d82090632 0x16640f085fd0b82 0x1e6c0b8816b1046) (w 0x4dc3e4802d0f66 0x1adc0888713043a 0x1f7403c86748223 0x1e6414879b0222)) (q (w 0x31fa088c29f04fd 0x98c000413782ea 0x1622000cacd0a26 0x5d4438416b8602) (w 0xa86154813c843b 0x14ba157c36105a1 0x16a43148233076e 0x1434340867d0cfe)))) (q (q (q (w 0x5c0f881bd0a2a 0x29bc32d83470086 0x166c49785ab10ce 0x6f625c84f906ee) (w 0x53438182e90e01 0x8ac28d8019042a 0x170451a853709f6 0x39c2cc853f0d0a)) (q (w 0x1c3c25f84210c12 0x1c4426d85a30862 0x53638684330e2a 0x85c38183090d9d) (w 0xa441048019042a 0x136c27e82b10a36 0x167407386850e22 0x1c3c210814d0e2e))) (q (q (w 0x53621987150e1a 0x23041a184fb12ad 0x219c38b8691142a 0x16ac2a085430d0a) (w 0x168c26d860901ce 0x10c421083f90e16 0x1c5421685c906e2 0x12e438880790866)) (q (w 0x1c3c386814d00f2 0x8ce5b58018829b 0xad603c83c911a1 0x144a15bc1830d9d) (w 0x125c25742b98a82 0x8840ae82588577 0x15c4181851e857f 0xa540ae82b685df))))) (q (q (q (q (w 0x66215bc6f70e06 0xadc38182bd0c3e 0x29ec4e342b78e22 0xade15b8018857b) (w 0xadc0a6817718c1 0x1b3c36486f6861f 0xbe4337430f861e 0x8d40cd433b98f2)) (q (w 0x17f44a98237045a 0x66e2cc85ab03be 0x1ec2116caff00f1 0x16f211ac7110176) (w 0xfea1a4cc97145e 0x1bac1d581770ca2 0x167c413874f00ca 0xd621afc0711042))) (q (q (w 0xba439d835f03c2 0x10cc078437780e2 0xb8c038437d86ee 0x1484558857c870f) (w 0x1ec442787508713 0xe3e038802d0b3e 0x193420580171395 0xec429e82df0cae)) (q (w 0x139c1c48079071e 0x78c0bf84bf1032 0xb9c1c9814906be 0x1c401687b1101e) (w 0x167c402832d06e2 0x167c38882350c22 0xfbc01681490842 0xdf40788441088a)))) (q (q (q (w 0x1c418c820906ee 0x1cf40e68225148a 0xddc03883190d72 0x8d6172873c839b) (w 0x3c403881cd058a 0x73603882e306ee 0xddc0e68b2d01e1 0xe1c1c18234839b)) (q (w 0x1bb211ac0f100e2 0x8d21bec6f30b3e 0x1f1a0e6c377039a 0xddc0e68d2f0b3e) (w 0x1c20e6c35f03c2 0x167c3a8423585d2 0x2d418743778eae 0xdda1c3c41f0707))) (q (q (w 0x8d41c4c37d00ca 0xe3e0e6807102ee 0xb43d885a30f69 0x5dc615439380e2) (w 0xd7c0f08071071e 0x12e427441cd839a 0xe3e0ba830e86bf 0xd21cdc06506f9)) (q (w 0x1c41d284b10926 0xc640bb839a8753 0x9541cdc2e5036a 0xddc1338071005a) (w 0xddc1cd8070876f 0xdf40bb80f88737 0xde417e806503f6 0x249c04d8adb0d56))))))) (q (q (q (q (q (q (w 0xddc25f83b70736 0x99c038802d01e2 0x1b7408388e281f3 0xb403289b30da2) (w 0x16940d941fb80e2 0x99c12a817705fb 0xb417489270136 0xea40d9439b80e2)) (q (w 0x61c420839b16b6 0x3e417482f904aa 0x3e61338071005a 0x26c420822505f9) (w 0xb4174892704aa 0x3e40fb807104ce 0x1cf4112838884ab 0x1c407c81f704aa))) (q (q (w 0x4241e540f984ce 0x956240846483ef 0x229443d89fb1629 0xb5430b86150bf2) (w 0xbf60d28071046e 0x1e2188c311184d 0x54c380439b8a7a 0xede25f88e48753)) (q (w 0x6ce03881770365 0x12bc25883a31335 0x3c403889a105f2 0xec417e839a8797) (w 0x194c22884bf0852 0xffc08782d90c32 0x6cc1e5846d0902 0xe4c07c81cd06b2)))) (q (q (q (w 0x1c407882fb06aa 0xdda078c0f1046a 0x1cec1be41b38e76 0xc5c11281b300ca) (w 0x17d20d9c0f100e2 0x1cfc43d823716de 0x85c0328c2b0e9a 0x7ea10bc071005a)) (q (w 0x1b6c36e80b5046e 0x85c36984a30d9e 0xe241db82e900f2 0x3004351817702de) (w 0xb416281b30632 0x3c407c81cd00e2 0xe2417a831081f3 0x6ce07c807102ee))) (q (q (w 0x6ce0d9873b01e1 0x1cf413888cf0c45 0x3e407881b3036a 0x88c1d5810081e3) (w 0xbe4038838902ee 0x3062038c07101e2 0x2b940a440f18706 0x1e207cc4210866)) (q (w 0x1c400c41018ab2 0x197c0d9c7f500e3 0x7360388598836b 0xae43ed41fb8c1e) (w 0x1ff210bc7e10fb2 0x88e1658743094a 0x1c43ed86cb088d 0xbe621a8c60846b))))) (q (q (q (q (w 0x296a0c2c4450309 0xbf614a811d02a2 0x1f8417e83150fa5 0x1c9414a811d0cc6) (w 0x85c3ef431180e2 0x173412f8185042f 0x166c35a88ad11ce 0x1f840a8807901ce)) (q (w 0x1c9414a811d0cc6 0x4720c2c31100e2 0x1d6c2b543118b22 0x1c418582a3054e) (w 0x152185c633159a 0xf403780a30b8a 0x163c51d83b303e2 0x1b6422381330262))) (q (q (w 0x1ad42e7861f08ea 0x295c2cd88e701ce 0x16f405f82430b7e 0x1f5a01ec0710212) (w 0x1ee202ac6e902ba 0x4543ed406f830a 0x45603883e48147 0x4c6369815b0d9d)) (q (w 0x4c40b2815d0ded 0x4ce13487308263 0x18120b2cbaf1041 0x61603883b90a82) (w 0x20fa18bc11705ad 0x1c44218237040a 0xd561e480788633 0x1e2124c24900f1)))) (q (q (q (w 0x14d403c43598a6e 0xdf629c807886ef 0xf5a1c1c88500f1 0x154c03c43898a42) (w 0xede038856e8727 0x1e21e4c0710ae1 0xf1403c43c18782 0xf2e29083d0878b)) (q (w 0xf621e8c52107a9 0xf3c03c43d58a42 0xf361e68078879f 0x14621ebc0710a39) (w 0x1c42c743d980e2 0xf86038851a87bb 0x16321f2c0710b15 0x155403c43ef80e2))) (q (q (w 0x946128807887f7 0xc32127c24f00f1 0x1c428f430d80e2 0xffe4b9807887fb) (w 0x1e2205c9af00f1 0x1c42b944299452 0x10ee0388574885b 0x1e2228c0710d65)) (q (w 0x14845404187830e 0x12865418078890b 0x13ba073c07101cd 0x1c42cd44a580e2) (w 0x90e0388242895b 0x16e2260c0710b55 0x1c42dd44ef80e2 0x13de47d807889e7)))))) (q (q (q (q (q (w 0x176a27dc0710b79 0x2b7403c450d80e2 0x146654380788a23 0x1e228dcaeb00f1) (w 0x1484202444d889a 0x14760388a60880b 0x1e228fcb0300f1 0x2ba403c45239602)) (q (w 0x14d62908b188a53 0xfc229bc0710c05 0x1c430243f18a42 0x14f647280788a73) (w 0x111a2a1c5c700f1 0x2f5c03c444780e2 0x154e5ea80788a9b 0x216a2aac5211791))) (q (q (w 0x2bf403c455980e2 0x13602680788abf 0x31022b0c0710c41 0x30d403c456b80e2) (w 0x13c603884f08adf 0x1e20efc07103bd 0x1c432145718bce 0x15d6038865a8ae7)) (q (w 0x19ea2bec0710ccd 0x1484554458380e2 0x162e038868e8b13 0xaca1b2c52106c9) (w 0x27c403c42b38a42 0x163e2908a0e8b1b 0x22a2c8c0710d4d 0x91403c408b8a42)))) (q (q (q (w 0xef629083bc848b 0x1e2085c10b00f1 0xf1c03c40998132 0x8a61148078878f) (w 0xc5229dc0710a75 0x117218ac07900e2 0x33d403c445d80e2 0x7e603881f88b33)) (q (w 0x1e22cdccbf00f1 0x23ac03c41398272 0x167e03886c68b3b 0x217a2d0c0710d15) (w 0x1c427c45a380e2 0x11e023807889f3 0x14b2169c2d300f1 0x1c4046452d8a42))) (q (q (w 0xd0e0388342811b 0xf0e03c80710785 0x2a422d2c0710df9 0x17403c45ab8a42) (w 0x40e081807880bb 0x139225bc521096d 0x1c409544e580e2 0x122603884888257)) (q (w 0x1e2287c0710a1d 0x159403c41d183a2 0xebe1d780788acb 0x18c2204c0710811) (w 0x1c40f545b980e2 0x148401341eb8a42 0x27e038809e804f 0x1e20d7c071035d))))) (q (q (q (q (w 0x26ac03c41fd83fa 0x63e038818e8a43 0x1e20c9c19300f1 0x1c413a440f881e) (w 0x67e0cf807884eb 0x22ddc0711131 0x1c40de400180e2 0xbbe03882ee837b)) (q (w 0x1e215ec0710579 0x1c40cd433b8676 0x1c603883488337 0x1b7a03cc2c100f1) (w 0x113c5cc42c1998a 0x113e07386b48693 0x12b22dec53f07de 0x15041e445c591ce))) (q (q (w 0x173614c816a8b8f 0x43c23a84f105b1 0x13c629f83ee821f 0x173e26084b918b5) (w 0x17463e285370f85 0x29ba2ebc17501e1 0x33bc3d045d989b6 0x1e8a2edc7c50f86)) (q (w 0x1a7464245e799de 0x1f5c2f387d88bd3 0x4ae11b812a8bcf 0x17d63d186750f61) (w 0x1e8a301c2b90f61 0x191c252460585f6 0x1eda30bcae50c2b 0x54c39f46038c06)))) (q (q (q (w 0x186633186ff0e42 0x186439f815b0c09 0x165a302c6630dfe 0x1cfa17dc60505f6) (w 0x1b6c17d872102aa 0x2e6436d42fb8c0a 0x1cfc0a981550dfe 0x54417c45978e42)) (q (w 0x5541d586da8c0b 0x188655e8d008c33 0x1e840a4845d0629 0x11b417d87b70c42) (w 0x15743d481090c0a 0x55436d85970c32 0x1c840a881530dfe 0x55c39f42fb8e7e))) (q (q (w 0xbee39082fb0f46 0x2a6054813b1911 0x9ba09dc66105f5 0xcc529805b00ee) (w 0x1de09d8b908067 0x16c4e680a901f5 0x1e622280788153 0xc2417b81cf14d9)) (q (w 0xbec39f815b0f46 0xdf207dc0770dfe 0x56c39f413b8456 0x20217bc7a304df) (w 0x2060a880fb0756 0x1bfc0408b8d05ed 0x9bc37f408180ee 0x56439f40fb80ee)))))))) (q (q (q (q (q (q (q (w 0x1dc37f80810db6 0x2061d8837680ef 0xbec07d82f30f45 0x5b4634407780ee) (w 0xd6c671810c81f7 0x12c46918483069a 0x32841d680fb0756 0x4360b686610306)) (q (w 0xbb2137c10509f5 0x2e52176c16f1726 0xbb45298495074e 0x2c9c25742ed82de) (w 0x5bc069837885e7 0x1cfc08689b281a7 0xbde1098446821b 0x1a7433982c91909))) (q (q (w 0xa4c14b85e10b6e 0xa6c0b542c982d6 0x3f44e9855685f7 0xa2c57240fd87ee) (w 0x50c18c428b8772 0x24c2b74309828a 0x26628f822d0132 0x12fc2a9842f1321)) (q (w 0x11341aa84650702 0xd542058381065a 0xb7c1c04315897e 0xb7e11683550b92) (w 0x26409285290a9a 0xd542f9434d862a 0x4ee29f813a86f3 0x13ba1a6c4bf0699)))) (q (q (q (w 0x245c25243f78a82 0xf2e1f483ca889b 0xc3224ac4210c2d 0x138c12144ef8536) (w 0x9c613888b489c7 0x173a227c44f12c5 0x7bc0f3451f89fa 0x236148808c83cf)) (q (w 0x18f2294c4830a61 0x3540454531873e 0x47410e80b28117 0x339c008868881ab) (w 0x13342d245578c3a 0x78468288bb108a 0x155c3c8874f02d2 0x17e438c8407081a))) (q (q (w 0x13040b186850c8e 0x6410980e7094a 0x1d0c04a83b1015a 0x1d043a3874d005a) (w 0xef41ea41638da6 0x10840b1440d808e 0x1d1c2528647080e 0x25420680ad0762)) (q (w 0x191c203842118da 0xec43a38ce7094a 0x18542034163815a 0x2b40b187910aae) (w 0x58e3a380950762 0x1ad43b482bd0aed 0x544073853b0c3e 0xec4502846d0966))))) (q (q (q (q (w 0x125c3b442bd8e92 0x11b4079853b0eae 0x1d2439c87450e96 0x1d44158842b0956) (w 0x1d0415e87550a2e 0x1d0c1d880470206 0x1d345f480d1005a 0x58c208876d0d56)) (q (w 0x40c0d484848207 0x1db430e84150d56 0x40e04a81630822 0x6a614888690a2d) (w 0x129c0d4802d0ff9 0xfa425583ab0262 0xb43a1810307d6 0x58c208876d01a2))) (q (q (w 0xe941ce4103812a 0x6a61d5839c82c7 0x2884144802116ed 0x1bc42bf8be50b02) (w 0xa4403286cf0552 0x1044081813103f2 0x32ec0168c4901a2 0xb40d4839d0032)) (q (w 0xb465d41a98206 0xaf608b84568513 0x31241448131088d 0x40c068802d0032) (w 0xaf615e884a8513 0x56c00c86790f1d 0xb404a88b30df6 0x344208876d0206)))) (q (q (q (w 0xbc4152442b8522 0xa44186861f0ba6 0x73c16642a585c2 0x72635481c900fa) (w 0xa943e982bd0f71 0x73e170802d0762 0x73c152c1510965 0xd8401683970392)) (q (w 0x2b4027804b06da 0xa0c06884110206 0x1440d4842b0512 0x12aa025c1a90856) (w 0x13ea027c48507d2 0x11c07d80518bf6 0xdb41cb82a5009e 0x6a42088103015a))) (q (q (w 0x1db40258cc70512 0x19e2025c0950822 0x33466386350522 0xeac02c404f812a) (w 0x191c203842101da 0x44003814b094a 0x2b400c804f01b2 0x25400e81030762)) (q (w 0x7c346404f8096 0x90c27d85bf0bf6 0x40c05680470032 0x13c04a83d507a6) (w 0x292c553404f8096 0xa5409880fb0756 0x198400740d9812a 0x57406c80cd025e)))))) (q (q (q (q (q (w 0xb404a801d009e 0x3d2007c04b0206 0x12ba027c1511902 0x13c5538b4902a2) (w 0x640d9868c809f 0x15c137813e819b 0x103402880cd02ce 0x2b45a483d307da)) (q (w 0x12c0078791009e 0x62028c0950206 0x3361b6816300e2 0x33408f848308cd) (w 0x1e4402780ad078a 0x12c04a840d0206 0x336007805106da 0xf441f48a7509f5))) (q (q (w 0x1e4402780ad019a 0x3c028836d0206 0x138a007c04b012a 0x10340a5832f0762) (w 0x3c20a8095015a 0xeac0b984b48097 0xec427188a2809f 0x1054012804b065e)) (q (w 0x3e0568095001e 0x1942f282c103f1 0x1a141d5839f04d6 0x54427d404b81ce) (w 0x31ec1c584af020a 0x1461cb83a71172 0xe7422c836918c9 0x36c0568051019b)))) (q (q (q (w 0x3c04a80df004a 0x3341cf822680a3 0xd2400c875117da 0x36c02887550e9a) (w 0x3c04a80df004a 0x12bc1f585ee80a3 0x111406688b90d56 0x37c01280db00a2)) (q (w 0x1baa028c00f012a 0x33636d86e919de 0x194682863d0de5 0x544204822301b3) (w 0x4dc257826b0c3e 0x1df41ce839f01ce 0xca42e1801906de 0x9400180db0656))) (q (q (w 0x2d24553800f01be 0x25402883d307d6 0x1445538b49009e 0x96007809501b6) (w 0x136429c8ac90de1 0x1bac06684b90bb2 0x694252866900ca 0x73430781a5118e)) (q (w 0x128c200404f9366 0x26cc03280690dc2 0x183c167803b0032 0x170a028c1cd09f6) (w 0x66c37940cd8726 0x1b8437386d50dd6 0x1aac02c40db8dba 0x9041ce4059877e))))) (q (q (q (q (w 0x341402787ee81db 0x13e00c8c2d01b2 0x1d445f682270ea9 0x170c3be804f0e9a) (w 0xe8c1e083eb07d2 0xe7c1d383ab0d56 0x641d8805901da 0x1054208800f015a)) (q (w 0xfa4355404f804a 0x3660ba81370966 0xeac00c804b0445 0x1aac1f484af02a2) (w 0x88c02880708097 0x5a41f480590712 0x12cc255815102e6 0x6420a80ad0096))) (q (q (w 0x13c00180d701b2 0x942088095001e 0x104420a80588097 0x65417f4051804a) (w 0x42c03c857109da 0xfa42c080510712 0x12cc255816901d6 0x13c00180d701b2)) (q (w 0x942088095001e 0x3ac25740518096 0xefc1e083e90a5a 0x104402580510d56) (w 0x13c00180d7004a 0x14da012c095001e 0x1d7c317865d034a 0xc17680de8097)))) (q (q (q (w 0x8dc0ef404f805a 0x16605d811080a3 0x5ac22383e318b1 0x13e203cc513089e) (w 0xc8418e801903c2 0xc6c30d40df8f76 0xa6c0c740eb8642 0x19a407587e481db)) (q (w 0x1f9a075c78d094a 0x113429740df81be 0x3ac02387a48207 0xc8408140df81be) (w 0x1fa2081c0df063e 0xc6c2528669142a 0x42e3f687e50642 0x15ec056843306e5))) (q (q (w 0x20e40ce84d9051e 0x8ac29f866909ae 0x40c29c84a50c96 0xc8418d87e50486) (w 0x1e9408580df063e 0x260c27c40df81d6 0x53c423830c81d7 0x14bc1978aae8207)) (q (w 0x2acc093410b89a2 0xd6c006411188ce 0x30e401f83b4801b 0x21e4307865f0502) (w 0x5643a1412781be 0x4be09887030dbe 0x1bca098c9bd0b91 0x1d5c51881590306))))))) (q (q (q (q (q (q (w 0x39c30f868282cf 0x49a0cac30102e7 0x7340fc80690406 0xe7c49e41a9818a) (w 0x1fdc06286168367 0x13441a283b68393 0x14fc1ac41cf89c2 0x2340b542238456)) (q (w 0x48c09286348483 0xa0e0b587da84d7 0x1f1c11a82010af9 0xa3e25f858c8513) (w 0x8c40f681bb13bd 0x15842be8283046a 0x1d44407877709f6 0x37c3ed86cb0f8e))) (q (q (w 0x214016828f046b 0xa0e08d8123020a 0x48c3e381050b05 0x8b2147c2830f62) (w 0x1fda04bc097097e 0x1d440828097036a 0x6d614782830f62 0x1f8c0aa83490dd9)) (q (w 0x6d4141c7310ea2 0x6ec183411b8236 0x189c2e0815f061a 0xa3e2418282836b) (w 0xfd41968b970a35 0xe042b7809306fa 0xa961e7811b08ca 0x8ac46e84f106f9)))) (q (q (q (w 0x3142b184eb0baa 0x954398882d0ea2 0x46c232846d0906 0xa943fb87c7079e) (w 0x46c232828f0f62 0x16f41be428f879e 0x120441683cf049e 0xa3c08d846508da)) (q (w 0x120c06e424f879e 0xe0c25f839a851f 0x241e7824f000a 0x15cc67d8018849f) (w 0xa9612788211032 0x46c04d846b06c2 0x139c338835e857b 0x14142a385dd1032))) (q (q (w 0x6dc30683dd07de 0x1ad4407877719da 0x2084416801901ce 0x93c17284c110ce) (w 0x92c4a7846d05d2 0x91e04d82bd048e 0x111a166c5290505 0x229406282810406)) (q (w 0xbfe3ed8751094a 0xb3417f89690fed 0x2bec11582470032 0xe044a780050012) (w 0x26c15e824b0f62 0x243bc409b8236 0x241258778848f 0x8d659d8234857b))))) (q (q (q (q (w 0x11ac1b082bd0549 0x142c742a58236 0x25612789e3012a 0x1ec411b86bd0a5d) (w 0x2084256892f012a 0x93c4f187c70762 0x77c3e34095854a 0x6404a87b1046e)) (q (w 0x2563e38821049e 0x91a127c483026d 0x25604d80950236 0x2a204dc4b91041) (w 0x69402c40338066 0x1f6c0ad85cc8153 0x4ea08dc75105ce 0xce4287843b0762))) (q (q (w 0x3ec3fb882b0842 0x192c37681831942 0x1f1c2d1824302b2 0x1d4404a88050236) (w 0xf3421a841881f7 0xbca065c7f70196 0x3ec38880f781ee 0x46e0e381d281f7)) (q (w 0xe8c2e4850d0fed 0xb43ed815b0962 0x3ec3d880470722 0x40a09dc0950ea2) (w 0x20ac3fb82a9016e 0x56c09d898f177a 0x11c1c8802d0fb6 0x2543a880fb0f62)))) (q (q (q (w 0x3ee07b871105e6 0x3ee07d816d0d35 0x1732081c0ad09f5 0x5bc3ed871102a2) (w 0x5a407b413b8f62 0x1f1c1c8824081ef 0xb43ed80950ea2 0x5b4650882a848f)) (q (w 0x19430b86ed084e 0x2b40648711100a 0x1d4407d80950032 0x2741e5813e8193) (w 0xce438880a50066 0x1bb40b68ca11056 0x32412180650c96 0x6440283f90772))) (q (q (w 0x25412381190496 0x232a019c75101f6 0x92c01987f70f1e 0xce0048005048e) (w 0x56c388866103a5 0x1f6c3a88033013b 0x10d40e44033805a 0x1d4404a88050842)) (q (w 0xbcc07d80330f62 0x2ef445e40a582d2 0x20aa064c2f30b92 0x125c41683f7131e) (w 0x29438880330f62 0x3ec06487f70772 0x17a08cc095100a 0xe8c3558105014e)))))) (q (q (q (q (q (w 0x193443c84b114e6 0x464257842115ca 0x2437680c90fee 0x1c4407d8095100a) (w 0x1ec43a880a501e2 0x3c424a40a78066 0x29401987b10ea2 0x318404a880501f6)) (q (w 0x60c3fb40c9814e 0x29409d80a70192 0x332427d40338066 0x29604a87510066) (w 0x108421a828b0fed 0x198c416847518c2 0x5443f181550dda 0x33243988805014a))) (q (q (w 0x29604a87510066 0x1fdc21a8c6d0d35 0x1d4405280c501e2 0x2140168234814b) (w 0xcc05287b10322 0x1c442c9882a810b 0x193c05b853f0aaa 0x2143fb83b90c26)) (q (w 0x1cc4402882d08ea 0x1b2c04a87511992 0x2943d8802d0fb6 0x198c34c40a78066) (w 0x29c3a880b70e22 0x2543a88cc909f6 0x1ec401687db0d96 0x1fda052c033014a)))) (q (q (q (w 0x1a6a042c0a5010a 0xf441640a59732 0x20144e683710926 0x198c34d40a78e62) (w 0x39c19181f28193 0x20ac064882d007a 0x254402880f0eee 0x1f6c06587310ea2)) (q (w 0x37c019808501ba 0xa4459984988193 0x20b401e816b06e2 0xf60538731100a) (w 0xf424784bf0b35 0x1f6c06e83f90192 0xcc04280a50196 0x1aaa01ec0950ea2))) (q (q (w 0x111413c84b307f6 0x55427d40a782ea 0x31466487310dda 0x32c01e802d0f62) (w 0x2543a88033010a 0xf40ba84b30756 0x2b5451f84508193 0x3242108443107a)) (q (w 0x32c01e802d0f62 0xf605280850ea2 0x2963d880f109f5 0xa2400c40c9805a) (w 0xf43f180c900ba 0x21404a87511992 0xf43f180a50066 0xcc04a87511992))))) (q (q (q (q (w 0xf606f892a8067 0x16ca02ec0df0d99 0x37c2da408581be 0x32606f8632814b) (w 0x16b2065c0df0b51 0x37c23d40fb81be 0x4ee06f87868233 0x2ff209fc0df034d)) (q (w 0x37c65341a781be 0x74e06f823e8393 0x3ca015c0df0055 0x37c2d040f381be) (w 0x8d606f88a083e7 0x38a035c0df00d5 0x37c0cd40e381be 0x6f606f81bc8337))) (q (q (w 0x73206fc0df0615 0x1ec400c84e70eea 0xce0198634847f 0x136135804d05c1) (w 0xba441683c30959 0x1cc402688051992 0x1d440198009009e 0x1bb46868bfe809b)) (q (w 0x13ec21681550522 0x92406b87311992 0x134004804f0456 0x2b401687b10066) (w 0xd541b688b6809b 0xce3a88033009a 0x12ca026c26b0add 0x20d41c784350732)))) (q (q (q (w 0x35e019804f81c2 0x91e30582e70e61 0x20143d880d70e22 0xcc02682430b7e) (w 0x171436c4033805a 0xce0198750809b 0x4a4141810306f2 0x41401980050006)) (q (w 0x13a06bc75105ce 0x1d42027c033019e 0x1c4412185bf048e 0xb43d88805009e) (w 0x15345cb8464809f 0xcc06b804f06aa 0x55c13783148067 0x14a439880330fb6))) (q (q (w 0x13e3a880ad06aa 0x13c29084bf05bd 0x33e3938710809f 0x1c4421982a11055) (w 0xcc3ed8435019e 0x20b41428730819f 0x280c0668a590a7e 0x1aac0238019032a)) (q (w 0x201401987db12d6 0x10641e083b1009e 0x54411e404f819e 0x33c20c83c1009e) (w 0x3360ca8018809f 0x105c1cd832f19c9 0x1c4414084390456 0xa6423b88a50cd2))))))))) (q (q (q (q (q (q (q (q (w 0x6411f84e7094a 0x2b401987db1032 0x11c3d8804f004a 0x41401682888067) (w 0x19d435d404f8032 0x12b445688cb0456 0x3c0238003009e 0x64016811f01ba)) (q (w 0x227422787d8801f 0xdb4233846d0896 0x7a2027c02d0fb6 0x640e382430cea) (w 0xa3c02383ff09ca 0x119c0278483005a 0xd2c0bc404f86da 0xd3c34a836b0ac2))) (q (q (w 0x1aac240843d0852 0x47c3ac8105005a 0xca419380470012 0x3c25f839b0456) (w 0x7d43e240cf809e 0x35e3dc87c70f9a 0xfbc3f081991059 0xb5c431861f0d6a)) (q (w 0xe6c29f822b01ae 0x41425f801906ee 0x243ac846d01ba 0x3c1b680cf11b6) (w 0x13c08f8047005a 0x41433a8288801f 0x1f62027c02d0032 0x13c3dc802d0b72)))) (q (q (q (w 0x374082802d0032 0x147c3eb404f805a 0x35e083857c819f 0xc23580251319) (w 0x40e007836d0012 0x47c081404f809e 0x25ac308404f809e 0x119c45b80250207)) (q (w 0x13c1de812506da 0x11f4233400f801e 0x6643a1404f86da 0x1ebc4b187b68253) (w 0x1ad41368129018a 0x73407384e30c4e 0x120c081811d0292 0xec4012846d0902))) (q (q (w 0xe74197846b08ce 0xdb4624804f0d56 0x2092027c019001e 0x209c3d787d90916) (w 0x1bb406d86d28253 0x5e620f84e281b7 0xe7410e8149065e 0x9445c847f0206)) (q (w 0xdb423584670762 0x119a027c04f001e 0x12da081c36d0c22 0x40c1948163066e) (w 0x40e027836d0012 0x5241d8839502f1 0xc19f832f001e 0x11ac1e2816307fe))))) (q (q (q (q (w 0x13e1b6804f0206 0x120c45c847f01a9 0x1bac09586dc81ab 0x40e00c80651366) (w 0x2640a48cb900e1 0x47c082800f0206 0x6425f804f024a 0x82422387a28207)) (q (w 0x31403e807b02e2 0x13ec19f8351083e 0x157c1e283a502c6 0x2400180990292) (w 0x40c024810506da 0x3c0278125097e 0x18fc27f83668093 0x1e840528b6d09f2))) (q (q (w 0x1b0c3d787b11836 0x19dc06280bf0eba 0x414050407d895a 0x13c09281cd0b82) (w 0x14da050c019001e 0x69405284dd0c72 0x1f1c3e187610bb6 0x160c3e240a58256)) (q (w 0x1f405080bd014a 0x129427d86690026 0x41401d844b0092 0x3c02781250032) (w 0x1d3c2dc87408093 0x192c5b08b3880fb 0x157c12183b108b6 0x12fc00480990292)))) (q (q (q (w 0x1f4024807702a2 0x640278105024a 0xd2438040a1801e 0x1c8c03281530dba) (w 0x1dc0a480c50632 0x64082807d0092 0x494050811f001e 0x8e41404103809e)) (q (w 0x1f1403481a5014a 0x73430783190f86 0xfe40a284a50cd2 0x12403b80a10206) (w 0x64007803b00fa 0x13c007c125020a 0x306c2be87a08077 0xd5423240498032))) (q (q (w 0x1f61d78098809f 0x240a050c4bf0851 0x5aa052c2b11512 0x14940d041038522) (w 0x2ec287842d0486 0x164440440bb853e 0x20629f8080823f 0x11616a804505ad)) (q (w 0x1f6c3a8809d0d95 0x158413b84fa813b 0x39607283dc824b 0x4ae2ce81d10f11) (w 0x173a0a2c9710fb1 0x14742a84163837a 0x1f4c08b87b882f3 0x6f614f858a8343)))))) (q (q (q (q (q (w 0x746016830900ed 0x9a20f4c29f0561 0x7d62b4860d08ea 0x10c42e485a71379) (w 0x113c0b3421d98c2 0x8740a9872f1182 0x11b40c1830f02a2 0x876218832482cf)) (q (w 0x5440b38131095d 0x4c60c187e3043a 0x4c609882ed0165 0x1cda07dc0fb0c6d) (w 0x3644c541338266 0x5440988167886a 0x294056827e8263 0x6242a140a5834a))) (q (q (w 0x60c097418b8316 0x27c3a8421d852a 0x1fc0e58038813f 0x1724179403980f6) (w 0x72e248875680f7 0x8f639181570e81 0x105a0a0c1411065 0x91e4b58337004a)) (q (w 0x133a124c2650fbd 0x6bc1e4424b82a2 0x4c4070821c835f 0x38412582b681c3) (w 0x47210ec3ab0262 0xadc21a821d05e6 0x386098815101c2 0x476160815d0595)))) (q (q (q (w 0x14da089c11309f5 0x47a00ac015002e 0x18d200bc427016e 0xafc372411f812a) (w 0x1c82098c7491016 0x87608687a906ba 0x1b720dac20b0369 0x71c380424b8cc6)) (q (w 0x71c38442658dba 0x131c1f0426b8122 0x1984378426d898a 0x108c11a426f8492) (w 0x125c34f4277884a 0x79404285f084f3 0x41c092859e810b 0x20820f2c0e70c3e))) (q (q (w 0x21143bb42838cea 0x103c031417d82fa 0x14fc15a814a80c7 0xf74289865f08da) (w 0x13f43dc8725020e 0xa6c0a042858fc2 0x1a7c097414188ee 0x120c144c15101ee)) (q (w 0xa3e27787a08517 0x41408389e908cd 0xabe1d882ae854b 0x39c30f828f0f95) (w 0xad61828018851f 0xec423083690ef9 0xaf6295852f0a7e 0x202215fcbb70295))))) (q (q (q (q (w 0x7cc082811704aa 0x14ac1d8823b0462 0x245c3bf88130a72 0x7c427a42cd894a) (w 0xa9440441dd83ba 0x7cc16881b106c2 0x5e411d852507c6 0x198c3508715190a)) (q (w 0x88413186f1159a 0x204c0dc8447059a 0x39c30f88330efe 0x245c33482430ca6) (w 0x20940b584b9094a 0x1f2c415879d0cee 0x198c3684179903a 0xe84110824a8363))) (q (q (w 0x1f1c0dcc16b088e 0x1cc411081b08497 0x4c11d80848363 0x5fc10081ed0082) (w 0x16fc06b8563055a 0x2160e685c10486 0x177450a801b0355 0x12e42ec81dd042a)) (q (w 0x1c4438586f90e1a 0x16e400c40d78e1e 0x111c0d88107010a 0xaa415380d701ee) (w 0x5ac22384ef0546 0x39c30f81790496 0x1e7433b84a50cd2 0xa9c10c8bee81af)))) (q (q (q (w 0x111c27786750546 0x176450a801b02d6 0x1e0c41688270972 0x19a406b881f102a) (w 0x5e407384a50c3e 0x35e21a814a8037 0x32426e834309a1 0x144c00083750a8a)) (q (w 0x209427e84b9089e 0x964486886712a6 0x1dfc40e882b0c4a 0x67414340019026) (w 0xcbc1d88903126a 0x52c0688a850832 0x141c284818d00ba 0xa4420983a1054e))) (q (q (w 0x245c1e485951456 0x108430f86a50cd2 0x182407384a509b6 0x1f043b087c30f8e) (w 0x1740a540c98a82 0x1c3415b8855031a 0xafa0bcc7110df2 0x2ac1db822b00ba)) (q (w 0x1dbc1c68515031a 0x1760f884c71032 0xafa0c6c7770a15 0x20ec1ef822b034e) (w 0xe3426d88550156 0x4cc086805d031a 0x19a43528585010a 0x6ec0e685c1094a))))))) (q (q (q (q (q (q (w 0x5ac151829b0522 0x7c4306837f098e 0x150407386b507ca 0x219202ec2590002) (w 0x12e429c81cf07b6 0x5e402e84fd1032 0xf94263837f03e2 0x19a40dd82a30552)) (q (w 0x5ac30686a50d6a 0x150407384a504b2 0x600d80010192 0xabc08284670341) (w 0x41c392848d13aa 0x245c3dc81050342 0x6e3ce8677094a 0x8ec118813f0f15))) (q (q (w 0x1f5407584f30086 0x2db400c40438fae 0x10c0f0801880bb 0x134c00d805d0a02) (w 0x260c252866909b6 0x1ee43eb879d0cee 0x1f7c3f087db0fb2 0x161410b40438002)) (q (w 0xe42000c0010086 0x348a021cd270372 0x60c0b683a51342 0x115402ec4970cc6) (w 0x17ec0218117030e 0x1f32021c0011a4e 0x198c64b40858496 0x2a2c0b540ab8dea)))) (q (q (q (w 0x41c05580188193 0x5a436486ce8157 0xf140558b8f00ba 0x41aa814b0672) (w 0x192c08282550762 0x10c04282b50486 0xda4316832c80bb 0xce438b80ab82d2)) (q (w 0x13c1d883c50296 0x1cdc241846508ce 0xad4121864b00ba 0x40218085020e) (w 0x24ec2dd4043820a 0x10c4158019042a 0x23409e405d810a 0x334021808500ba))) (q (q (w 0x1760e387168087 0xd5404b80530ec5 0x62411640858076 0x163401d835500a6) (w 0x1ed4092816a811b 0xe440e38130812f 0x8ca066c2a90e12 0x39c34287c709fa)) (q (w 0x3ae3e587c30f8a 0x33440441318086 0x39c30f89c7022e 0x10c07582410b0a) (w 0x127a075c28f019b 0x1aa08bc655022e 0x60404380410026 0x13ec2b0857d0b72))))) (q (q (q (q (w 0x4a40758117041a 0x10c2c280e70c3e 0xe840b54041819a 0x992035c56f01a2) (w 0xec400c833900ca 0x52c25f840b0852 0x10c2c2810500d6 0x192c3e580010082)) (q (w 0x2142b7406b8486 0x7245318446810b 0x336073861f1456 0x2140a580bf0032) (w 0x10c03584fb015a 0x1d843e080410002 0x121c050406b8f96 0xa8418740858e6a))) (q (q (w 0x15bc02780d1010a 0x6d2027c10506aa 0x96413980191276 0xf92042c813039a) (w 0x462050c4c9098e 0x15b41f283ef06fe 0x138c20383450846 0x12fc20584290762)) (q (w 0x90c325844b0b0a 0x51c07386b50142 0x13c0a5816b010a 0x42c28105020e) (w 0x13e021806b0082 0x17fa042c4bf0119 0x2fc12e81ed0142 0x15842be81bb0d6a)))) (q (q (q (w 0x964073816b09f6 0x1ac02780850296 0x104021800104e6 0x16140a087b48083) (w 0x13e021804102d6 0x324027848b0219 0x4c4073861f020e 0x285a027c0430082)) (q (w 0x15f427d82a3010e 0x13c04b81250ac2 0x5ac0dd86b50142 0x104098825901ce) (w 0x7ca020c0010086 0x1c0c13182ab015e 0x108421a86090562 0x1d944b588c105a6))) (q (q (w 0x10e05687d90faa 0x1c0c3318cbb0031 0x1ee4021814b016e 0x159457988e08087) (w 0x26dc3d1836f0296 0x1c0c078805b00ae 0x1b7c0b681c700fe 0x2da41cf820900e6)) (q (w 0x43c27e85f70e4a 0x1f6c26d80430fc2 0x1ad42df86530b82 0x90c0e680ad0d0a) (w 0x6843ec859101ce 0x1f7c3dc80010fa6 0x262021c0410fae 0x163400e404f811a)))))) (q (q (q (q (q (w 0x120c392401d8f46 0x16e082810708ca 0xce423380ab0e05 0x1c941d883c50906) (w 0x16e082810700b6 0x52c02d865f0039 0x16fc325803b009e 0x1f7c02184bf0486)) (q (w 0x600080410f72 0x1543968661189d 0x108c071401d82ae 0x141c13b4041884a) (w 0x15041f2860905de 0x13e0a180008087 0x16e41b80f70491 0x54463f82890539))) (q (q (w 0x38405c845d08da 0x136c021880a80d7 0x24438488050cc6 0x13c02d801d00d6) (w 0x1a9435a8917004e 0x2e407384a50d0a 0x40ad815d01c2 0x16e1bd83d88087)) (q (w 0xac42c3830316d1 0x152c0d7406b90aa 0x7400040738546 0x3740ae826e803b) (w 0xc0c1fe40858002 0x12c4210839f0562 0x136c0a884970576 0x21c02e86f2810f)))) (q (q (q (w 0x3740ad815d013a 0x7404280e70d0a 0x46c051405d8002 0x17fa046c0e10172) (w 0x1cc198842508a2 0x2a6418b80f301ca 0x187c29d83bb04ca 0x170407386b50d4a)) (q (w 0x19a426d883b039a 0x161c1774091894a 0x1ac212823507b2 0x2e4048847108de) (w 0x1a94342815b02ba 0x28426d80e101ce 0x214027805d011a 0x39c35a801d0086))) (q (q (w 0x9ac00082430b7e 0xbf200ec00102b6 0x7600e80010516 0x17ac27e807507c1) (w 0x4bc36f88bf0fc2 0xd8c11a404382a2 0x14ec22983410766 0x90c329846d14a6)) (q (w 0x9e43f085eb0512 0x136c3ec804300da 0x68407386850fb6 0x38405c81510fa6) (w 0x403787df0faa 0x1bc145801d0fae 0x1262000c01d0002 0x12bc4ca807b07d2))))) (q (q (q (q (w 0x7605685d70832 0x5dc25783250c21 0x31fc0d185de8087 0x4b4412404f82ea) (w 0x7421a80f080bb 0x25743088b2c803b 0x1c0407b872280d7 0x1b636e815902aa)) (q (w 0x1be37280d30625 0x1d60218ca304f9 0x16e2024cb8b0091 0x3ec19a407b8286) (w 0x21606280c3017a 0xf2046c51f02c5 0x1a4048c239045e 0x25e25288a50502))) (q (q (w 0xf2051c25d03a5 0x8e4117808d0666 0x176c14085d109be 0x1f0c3b087c1034a) (w 0x19a445287c50f42 0x28c13f408d894a 0xfc0d280690502 0xfe43c860f029e)) (q (w 0x106c5ac833d01f9 0x10d44ae8b5101b2 0x27ac07b813705f2 0x31407885d70296) (w 0xb43d080a3815a 0x1c2400b81e88157 0x16441c888571a12 0x10d42ef401789f6)))) (q (q (q (w 0x2be06280f10296 0x17a05bc1550e59 0x11241f984fb020a 0x2bc4d085e3132e) (w 0x93c06982f305da 0xb4086816f0906 0x564387405f8076 0x744031807b01b6)) (q (w 0xb403b815100da 0x11fc00686108187 0x5dc1d58c610bc6 0x3602f803b00e2) (w 0x3405580af0091 0x3600c802d00be 0x120c12785e30185 0xea2024c00d0032))) (q (q (w 0x17e03687230692 0x146413885790851 0x17c0e8806306ee 0x108459c83b10092) (w 0x38405c807712ba 0x192c00c800d02a2 0x3601684bf0486 0x1f1c38081e90f95)) (q (w 0x74421440498f86 0x5bc13c801f0032 0x128c424827e803f 0x5c00f801900ca) (w 0x183c59c83b10092 0x52c12181cd0c96 0xbcc17680f10842 0x4340b780d301ee)))))))) (q (q (q (q (q (q (w 0x5e006802d097e 0x7e07880c501ad 0x6400f85b90f5d 0xb463084fb0156) (w 0x28c27d401f8bf6 0x1262fd802d1366 0x7e00b800d003e 0x5c00f81770091)) (q (w 0x54c384401f801a 0xe14229880d139a 0x1144197839d06c2 0x31842f1842108da) (w 0x342fd81510756 0x90c32980b900ee 0x62006c02d01c2 0x34300806d00f6))) (q (q (w 0x4e2006c017003e 0x6f200bc53d1956 0x27ac45d86f70842 0x7e006874d09b6) (w 0x8dc60180ad0215 0x19a40e6860f120e 0xd62024c4a5122e 0xbd41e383cd04a6)) (q (w 0x1a2429f814b0092 0xa7c15884890842 0x1a9400f81750dee 0x1d5426d84bf01ce) (w 0xb43a087510e9a 0x109c05d401f801a 0x17e26d85588093 0x91c56285a708c5)))) (q (q (q (w 0x67c19d40638866 0x5bc3b48063191e 0x8dc15e40638e76 0x120417a8017120e) (w 0x1b60068741005a 0x1b43a080630959 0x12fc25289170e9a 0x1c4200fc01f001a)) (q (w 0x2bda031c0a909b6 0x1d043a68907125a 0x1b62528917001a 0x1a2410d829f0055) (w 0x4dc36986f7083e 0x70423684790bc6 0xe7c09a871907ba 0xd4c26d85eb16d2))) (q (q (w 0x1d343ab87550e9e 0x343a587390ea2 0x1ad434282430b96 0x1b404c814b01ce) (w 0x4da015c4bf005a 0x10840f4406d8346 0x5bc07b82f30dee 0x1d3c3a4810f0e32)) (q (w 0x1d443a687570eaa 0x90c329800d0e82 0x39c35a81cd0b82 0x23e2015c01f0056) (w 0x12cc25785a706ae 0x1aa038c445058e 0xf743a4846d1342 0x1d3c0698719021e))))) (q (q (q (q (w 0x11a203dc75706a6 0x2724297810506c2 0x245c48382370b06 0x1d3c2568677094a) (w 0xec43781108133 0x11b429f80990202 0x43c1ee87490a26 0xd4c03d816f0e32)) (q (w 0x1d443a687570e9e 0x12fc006802d0e82 0x7342e082430ca6 0x1aa03dc0e70d6a) (w 0xaa035c95d0882 0x2e200fc01f00f6 0x156c412402b81c2 0x1ac210806d00ba))) (q (q (w 0x1cfa02ec82712ba 0x36016800d003e 0x7e0a882bb01b9 0x1cc09d805b01bd) (w 0x1a9410f80f30912 0x109448688dd0c3e 0x1e74073818f0846 0x1ce426d82b10c4a)) (q (w 0x16e3a1874d0e96 0x1ce26484c30a55 0x199409783ad0529 0x32a00fc01f088a) (w 0x69435682810026 0x5fc0ec84bb0b5e 0xa5c149804505aa 0x8dc039802b022a)))) (q (q (q (w 0x1ee07b812e8027 0x328436e40999942 0x5443a0823d02ba 0x2660a880988147) (w 0x1ab406380450195 0x1ee2022c6930502 0x2012051c00d0146 0x1c22055c38d0cd6)) (q (w 0x15ac38b40af81ee 0x2e6073861f0eae 0x12f205dc1a50501 0x189c30785c103fe) (w 0x32610a83e08187 0x1baa04dc09b1031 0x1d3c324815d1942 0x8e42f440cb82a2))) (q (q (w 0x1f1a068c03d0bc2 0x187c00687b90332 0x2db206bc01901ce 0x260c2f386d70a2a) (w 0x9cc3eb87db0fb2 0x6406b828301b3 0x129433484ad0cee 0x36e00681cd0bfa)) (q (w 0x6406b823703be 0x3406c87b881bf 0x129433481cd0bfa 0x36600c84ad0cee) (w 0xf429782610a71 0x31c06088450806 0x2340d2861b09be 0x1b042ed87c50f8e)))))) (q (q (q (q (q (w 0x17f413987c10f86 0x129448b8669039a 0x452046c0d90032 0x187c41080130536) (w 0x7342e0860f01ce 0x36400c84a5122e 0x37c015808d0b0a 0x37c015808d00a2)) (q (w 0xcbc0d940138032 0x3064e48877011b 0x1f143e387cd0c36 0x39c34287c30d82) (w 0x12b433b84a50cd2 0x31e00980d90032 0x30c0d280450055 0x1dcc413881701b6))) (q (q (w 0x31c11b807300a2 0x245c00c80d90026 0x12942fe860f0b82 0x28c0004013839a) (w 0x1bca022c00d0e82 0x1d5c0e5815d1942 0x99c00b405182a2 0x12fc00982730a7a)) (q (w 0x11602280d6802f 0x43a182fb0ea9 0x43a14073801a 0x30e00b80a3801a) (w 0x1c94142810f0fa5 0x1f643ed80450026 0x21e407386b50fc2 0x90c32981cd0b82)))) (q (q (q (w 0x1d0c07b80c7801a 0x118a06bc00d0186 0x119423383c510de 0x13ec3e981050906) (w 0x11406380f10b46 0x1d0c00687030026 0x28c00680c301ae 0x5e00b80728147)) (q (w 0x1cc4395871b00f1 0x79407b87370e5e 0x15a405180450026 0x1e2063c01700e6) (w 0x1d443a787390e96 0x1be403c40d78eae 0x1734050870f0e22 0x39c35a80c70172))) (q (q (w 0x5c039856901ae 0x1f82009c0130146 0x1f6c3ec87430336 0x144a00bc7650faa) (w 0xe3441340738446 0x125c14440799042 0x3400980a381ba 0x1d4402d87568173)) (q (w 0x9cc00082cb0eaa 0x16e009802b001a 0x11400680c3002d 0x2e402d40178032) (w 0x14413a80ca80b7 0x2e4022800d042a 0x16c00b80190026 0x1c441a4880480a3))))) (q (q (q (w 0x3284398816115da 0x20b4410827512c2 0x7342e0805b00a2 0x54400c80170172) (w 0x21ea009c0450026 0x30fa00bc1db0416 0x260c4e44045852e 0x1463ed87d90fc2)) (q (w 0x2c2012c0250255 0x21d202dc433080a 0x2c600c800d0002 0xa5205cc00d0289) (w 0x136c2d28087117e 0x1d543a1874d042a 0x39c34281510ea2 0x3400080190162))) (w 0x21e33a87508003 0x343d180770ce9 0x4e00980190f62 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2031802),(3,117660295028871),(5,98967590600843),(6,1581242),(7,14698111115),(8,16711606407),(9,1523894),(10,63229100089351),(11,91277847448042775972798509),(12,46),(13,5131925054918252048440466153398299),(14,76170370384517801818972183),(15,139104932593697),(16,1121499123901980838),(17,136902083805217),(18,9335174016365934305394),(19,1666451723256750181),(20,968365189417205895),(21,704545),(22,1581239),(24,55616823422429918951276689),(25,118210050277488),(26,64080743203950447631270033),(27,75264635254997320633229446),(28,62871522038249713900290182),(29,1794187),(30,264949393471234821048244518918),(31,8782565639842110285384908540207126),(32,63140865400600512946929708399694651426),(33,120411020337297),(34,32702437332454480851705718958593374329127213252642),(35,12550856818),(36,544998782669348889),(37,55011511863305574212485167),(38,562999986703556637),(39,14698422425),(40,13356577722032647127104),(41,118211594346631),(42,864770300137709599),(44,11437526309087280939033),(45,1139547609553887347),(46,76170407178908619521212471),(47,36574175471421784959795225),(49,767568768002666126775368998959),(53,16711901344),(54,120411087446169),(55,75263675920700702449737759),(56,1121502420826005534),(57,8338491333949885603891),(58,1121516716691816593),(59,12214255649),(60,1134965384576098336),(61,105563653537825),(62,8338914727844826472562),(64,124252666609747),(66,21763284438438465184653322),(67,35737282281502),(69,981902928548782195),(70,5436432455),(72,2332742053813524032056022133964806),(74,14698045552),(75,19109822904840388723010964683852341270),(76,136902083846177),(77,7718436963),(78,12885819425),(79,13873086586882840002590),(80,25502392421),(81,16980115489),(82,7261870225915882372859095769604143),(83,136902150922354),(84,93696215596118192817561625),(85,65891069147782131935871007),(87,119857304256536),(89,85772108693537),(91,702617619177660433),(92,102258876735531),(93,11437445226701466755094),(96,7464823040515358640388476471091247),(100,13577312604388730609711),(101,1121501867445592097),(102,2535600812171509643803119940001810),(103,58033051545496714509549610),(104,2268186199260011093222982293004695722995455806136694095878),(105,16711688349),(106,121510732890145),(110,12886179873),(112,1761313),(115,413),(116,1116998272919207993),(118,66524816007216),(119,1139531114798833811),(122,12282200097),(123,1286297),(124,103372345032980684209872918),(129,12415672352),(134,12215099446),(137,409845160357314579),(138,1441214007528063023),(142,74960485185565614680776737),(143,120405785362544),(147,71946777681972486200700469567958466566),(153,1135043456009134108),(155,14765531289),(156,1139547610090717298),(164,14362787926),(166,119311441264664),(175,175926222913568),(177,20605366676720917908702815054700265506),(178,16643866729),(179,118210453307545),(181,4362534944),(185,9150449851748313325600),(189,80273610948643),(190,1360122824748253219),(194,4612231017210795745367),(197,76171477031510404481728626),(200,118210050842771),(201,76171477238713925323776114),(202,1116992767508471840),(204,1441214007527989280),(208,8043645209524696244251),(212,2312410116030310727779912348074015),(214,842273747645841542),(225,6641625096038930120737),(226,113643639274792352479641625),(227,1253521),(230,432),(234,105556404985886),(243,10994750418568285085706),(245,981848498159411250),(250,5755947167478973341787),(251,225322014140726817328243908630),(252,35737886392352),(253,311),(254,1139547609688113266),(259,563013732679901276),(264,136902151053465),(270,856720400357830003531671060511),(275,544997684231667760),(276,990912328974811250),(278,1017933926738837618),(287,100063074779158),(289,428),(290,118211526967410),(291,14497276105),(292,1116998270905679905),(294,2332724718724998253256490438705158),(296,102816350888050),(299,12765664863547799822362),(303,981890282352754721),(308,9150287690829002579996),(310,202317723639856),(318,1121517266447630481),(326,13651572462491592441886),(344,544997684231733304),(345,864754355071877158),(348,563016481593237611),(352,9150449851753615007760),(356,276899572657911084732245871725231149004963929179570208),(376,16711393425),(377,14496825501),(379,35737282281489),(380,118208238657681),(382,120409409421345),(390,175926222979104),(391,14429650968),(392,1121501871070216225),(410,1468220762355195910),(420,14698094737),(422,986406528108871734),(426,120410953375858),(434,119861197480051),(448,120410617782426),(449,842271545871089778),(451,819738698756382743),(456,981886980864598043),(466,14228791441),(471,1017931725836279922),(482,120410819158130),(491,1657386792527724592),(494,208915598770268),(504,9298280510623979987059),(515,1540279456911474710),(527,117659959230487),(532,9298276030116244635762),(534,30790016974870),(535,136903762043084),(539,1121502421430042769),(541,544983387359035417),(543,136903761952921),(547,4362469408),(561,14765719764),(569,9297843626821280489496),(571,1116998272918880313),(584,9298023790048297885727),(589,708159736666373045839206801433),(590,86447346507247450219020379),(592,1139534964968824946),(593,819734300173066256),(594,420),(596,12766097227253968789533),(598,416),(607,227),(608,424),(613,2957639),(618,684577383084515351),(627,100063074705447),(628,891425031574052344718489354278),(632,208923651973212),(633,32438948806682),(635,124259646742642),(636,58830449360938),(637,17594266632214),(648,1121520566459342962),(655,4612203994514123972650),(657,1017933926738862194),(659,120409073909917),(664,941321049181347888),(665,544971292731113504),(666,16443482227),(667,517972787932479526),(668,63779392733266),(670,1139547610090455154),(673,9298276030114096889970),(676,16912613500),(679,886401642377635721902182293551),(681,1099002568590942322),(682,1134973634403524720),(698,26391433527334),(708,13651725657998325841970),(710,1017933924591100018),(716,8043744285425212391538),(723,14832697374),(725,6899902032168378056819),(728,2312442300355490579888528234397714),(732,58827831894042),(735,3514655),(739,13872514559911175979064),(743,517973337956999210),(748,108203325485551235583762470),(750,14499591230488700059682),(753,14765531281),(755,108205945224951976683896879),(758,11031603344631304355874),(762,864791187637526560),(764,3481903),(766,3547439),(769,9297978734809967321142),(771,16711360657),(772,544999334170386520),(773,10551947467966604615705),(774,68727597850716),(775,3547447),(779,517963990832963606),(781,13208332681418425950255),(787,3547457),(794,80273610948720),(803,3449175),(805,3514711),(809,3514715),(814,80273610948714),(815,10551929453568162258970),(816,10537345169),(817,16979796113),(820,3449191),(822,4464621008333423632416),(826,62126769430560),(827,3416427),(828,508942495779250208),(847,14765260945),(865,100063276458038),(876,12765709898993713274909),(950,118761685704839),(956,102816283836554),(972,7583834144),(974,3408064),(1050,118210788794518),(1054,14832836817),(1056,98968060395688),(1058,11142342363015744405542),(1075,3481959),(1082,105556270645278),(1083,111225787599529898595065903),(1089,13556654151),(1091,11437526296992653131814),(1106,3449143),(1110,3416379),(1113,864771402066083904),(1125,100617260548230),(1134,3416445),(1139,3416411),(1150,120960977617035),(1153,13208413754460270542886),(1155,63228831621150),(1157,11275657350),(1163,3449203),(1165,981884780365078567),(1174,1135043453391888414),(1175,3416435),(1176,1116998267818156087),(1180,12215189671),(1182,13960265803),(1191,990912328639144083),(1193,3481963),(1198,14698610848),(1201,1711436585461702748),(1204,995413729243398294),(1210,13577366650333239574576),(1217,105560834596928),(1227,1117010369090683032),(1240,819734300642893855),(1243,10551929440923711389721),(1250,136903627784342),(1252,13356005721448725102666),(1265,14161502355),(1282,136903963369680),(1286,7018560508610361091499881717309471),(1290,13208413754460270772294),(1314,138548129792047),(1323,10551947485558790660121),(1331,102816485294234),(1333,869295894427861136),(1335,13208386729564038815782),(1350,1139513522008572042),(1363,981904030141407378),(1374,106114214731921),(1401,118211460284551),(1444,995415378779332754),(1451,1135028616763613340),(1452,1135026966354985116),(1457,10738180185),(1458,7969961829223346929810),(1460,13577348635934797389872),(1465,9150548930945954291766),(1489,896344757853309730557782392874),(1492,1135043453861634153),(1517,7121285486748013568030),(1530,968375087236694151),(1535,106115221553305),(1543,98967590625448),(1558,9664544815),(1561,136349106503727),(1564,11437373169657520111647),(1575,83569729347617),(1582,136905573728409),(1599,14765260953),(1601,16979828889),(1629,864770297587687455),(1632,8043622688235273388188),(1636,981870488190181403),(1655,108203104088588605979025455),(1661,102262097961003),(1666,9664593967),(1667,981883686357368922),(1683,9298140900131283918875),(1713,623996741244392039987012632721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x232a058c7990f8d 0xb6c27d822b015a 0x1e743f088ad0036 0x1f6405c89830a3e) (w 0x343dc87d70e86 0x4008811f0032 0x47a00dc03b0026 0x4c00080110f32)) (q (w 0x16e200dc01b0076 0x1d0c05cc7d90342 0x6c00c800d0f72 0x33ec1c882d88187) (w 0x343ce88ad0f32 0x6c06180b10032 0x6e00c80c3010e 0x163408f86751165))) (q (q (w 0x4008800d0076 0x1ee2043c4bf0032 0x2e600c800d0172 0x19d467d839109e5) (w 0x2c425f853d0456 0x404380190172 0x349c2dc80788187 0x2e405880ab0186)) (q (w 0x6c0098019010e 0x6e00c800d10ea 0x7f203cc03b023d 0x3d2043caa71692) (w 0x4009800d0132 0x91c2d340018036 0x7f2006c433140a 0x11b42574013888a)))) (q (q (q (w 0x21e04381388037 0x20ca055c2cf0001 0x171a058c81d0a3e 0x209441381651262) (w 0x2e607386a50f5e 0x2058c0b11055 0x147c3ab40c385ce 0x35e1718000818f)) (q (w 0x206cc2eb0001 0x48c00040db8706 0x38e090800081bf 0x2072c2e10001) (w 0xb9400040eb85d2 0x3ce128800081e3 0x207ac2dd0001 0x253c00040fb93c6))) (q (q (w 0x406546800081fb 0x2083cbdb0001 0x1de4000410b8322 0x4466608000821f) (w 0x2023c0470001 0x16ac00040218042 0x46605585b0822f 0x2077c0ef0001)) (q (w 0xebc000411b8a4e 0x1e0038000823f 0x79a090ca670001 0x6b400041238156) (w 0x49e0558126824b 0x2094c0ab0351 0x2ac01f40018066 0x148c0c9818a8067))))) (q (q (q (q (w 0x23f201fc35500fa 0xd5401f856709ee 0x1eda01fc5230aa6 0x1d0a03ec7ad0a3e) (w 0x3fa055c73f0a66 0xf142324037806e 0x31c3a740ff88fa 0x147c40140c78e9a)) (q (w 0x4ae40288011016 0x10b2055c0ab0ea9 0x1ec2096c01d053e 0x1d4203ec7af00fa) (w 0x147c37440c7818e 0x4c637686eb025f 0x4d63da86030f5d 0x2ca051c0eb0145))) (q (q (w 0x46c06e8075014e 0xae43ab40a782a2 0x2e8c3ec411b8e9e 0x4f624e88088277) (w 0x4f438881f50e2d 0x2af40988a44827f 0x4ac3058065027e 0x3c4099803b0016)) (q (w 0x31c03e80c3021e 0x6407a82430b7e 0x4ba07ac0eb03ae 0x4ae6168d0500ca) (w 0x10dc607412f948a 0x3d4097817701e2 0x6407581d7018e 0xb0c0b8803081eb)))) (q (q (q (w 0xe5c0bb807e8063 0x241c0846b00c2 0x1064096814c8013 0x1fe12185bf027a) (w 0x5240f5843b08e5 0x2409e811b00fe 0x90c2df82250062 0x3ec07888410186)) (q (w 0x4d408b8093011e 0x3ac072822b0b12 0x26252891701ea 0xc615c81f51005) (w 0x207c4138ba919dd 0x183423680fc80ff 0x24619807f0062 0x3ec11581350b12))) (q (q (w 0x3ac061811701ca 0x245c260886701ea 0x1eda004c019094a 0x107c05d403180fe) (w 0x258c4b487b7103e 0x1fe04a80fd0702 0xda04ac177086d 0x1fc6164037887e)) (q (w 0xe042368535006e 0x229407386b501fa 0x160028019094a 0x87414082050255) (w 0x271420f8149051a 0x229412186530422 0x1452284a5122e 0x23c04982c5012a)))))) (q (q (q (q (q (w 0x39442080fb0456 0x2407580f1022e 0x10b2002c01901ea 0x1294452827b09aa) (w 0xde0ca87da8013 0x1d4427384771871 0xc433680ce80ff 0x2e4058807d006e)) (q (w 0x1f62047c4c110ce 0x1f5c3ef87a30a9e 0x130443381730127 0x2560028019006e) (w 0x2a436f86630e05 0x1d0c3eb87df00ca 0x2c600c84a5114a 0x45407486630239))) (q (q (w 0x39c30f80b10032 0x229403f80770056 0x2540158077094a 0x24a058c0050032) (w 0x229403f84c110ce 0x71c6194093894a 0x2ee00c8b690492 0x85405d80ed1039)) (q (w 0x39c342801909fa 0x1fc04980b90062 0x229404a802b00ee 0x2c426084a510ce) (w 0x1072018c0050032 0x31438181490872 0x58c04b80ad016a 0x179c15984df065e)))) (q (q (q (w 0x1d943ea81a50fb2 0x143a187d70f46 0x130443385850062 0x1fe00c86750032) (w 0x24e0f785ed0245 0x17e443380170591 0x20843ce84c1125e 0x1ec440c87db0136)) (q (w 0x161403f8777101e 0xc42b480050032 0x256042809680ff 0x14dc26e84df03c6) (w 0x1f642f381a50a3e 0x1f5c3b287d50fc2 0x25e33a84c110ce 0x2724102808d0a6d))) (q (q (w 0x1b0c03e87af10ee 0x25c3d687b70f46 0x39c342879d0cee 0x241c0608536811b) (w 0x1d3c3ab8743034a 0x2343a6873f0163 0x1e7407386770d0a 0x8bc149827a811b)) (q (w 0x5c022816a8177 0x2ec022c09b1042 0x12942fc8867114a 0x206427387db0982) (w 0x2343bb880f0f62 0x15a4002801900fe 0xbc4396407f8062 0x23600c81a50946))))) (q (q (q (q (w 0x137c14083330121 0x179c0d2851f0a6e 0x1f5c3ea87e10fb2 0x1a401e80ca8123) (w 0x211414082970472 0x9b40468c390176 0x24410a815702ba 0x1dc0158019018a)) (q (w 0x219c2fc80e70d0a 0x23625288a50982 0x7c04680b10e99 0x1e7407386770d0a) (w 0x1fc04e80770032 0x712002c031000a 0x75c090401f8522 0x35c33a87a28063))) (q (q (w 0xd1c042407f8f62 0x5fc26f8094813b 0x33bc1a384c503c6 0x69429b84c110ce) (w 0xde05c808f006e 0x1ddc40780450fb5 0x36401b8569012e 0x219c2fc825b034a)) (q (w 0x19d43eb40378982 0x35c01b80459032 0xa04044852e806f 0x211400a803d0472) (w 0x33bc26f80d70e86 0x1d443a78907034a 0x96c01b874b0e9a 0x229426088670bf2)))) (q (q (q (w 0x13e201bc4a5122e 0x814197839f127a 0x219c2ec8a15044e 0xdc03f403d8982) (w 0x15d201bc0050032 0xc6018807f834a 0x313c046866104d1 0x1543eb881902ae)) (q (w 0xdc06b874d103e 0xc403b4055800a 0x15400c8005006e 0xc0c04887da8063) (w 0x1dc01580c51872 0x129445284c110ce 0x1540d2803103aa 0xdc03b800501ae))) (q (q (w 0x1600280d90032 0xc640c81990fad 0xbc55e89390051 0x1c340b882f88053) (w 0x13ec05a80650dd2 0x90c2df865f0292 0x1c42017c1050032 0xde31a86ed0052)) (q (w 0x33bc29b84dd0109 0x69437586d500ab 0xa6014830e8113 0x33bc1a3817b0109) (w 0x1304433865d0096 0x3c01b80890052 0x194260886701be 0x19c27d80b5015a))))))) (q (q (q (q (q (q (w 0x90c2df865f0292 0x274269400f820a 0x219c3bb809b0c36 0x72014c1a50982) (w 0x197c0a484fb001e 0xbc08282430b7e 0x62007c019000a 0x25c014401d808a)) (q (w 0x13ec033800f003a 0x3e00c8005020a 0xd8410085310739 0x254c3a880c71392) (w 0xcbc3ab89070982 0x1d340d2874f0a6e 0xc2007c019001e 0x14da00ec01901d6))) (q (q (w 0x5f43b2402f82c6 0x69402a403182fe 0xdc33a87d8806f 0x7407580290062) (w 0x187c08284fb00ce 0x19a40e685fd01ce 0x34200ec019094a 0x80429981f9037e)) (q (w 0x19a46778917002a 0x2ec01781db094a 0x560e6860f034a 0x241c00a80eb0e85) (w 0x1d3439c874b0e9e 0x140078585003a 0x17d400c400f8032 0x135a00ac0eb001e)))) (q (q (q (w 0x8041eb83611106 0x1f427e89c9040a 0x19a407386850f62 0x1b0c2568677094a) (w 0x543db87af0f5a 0x1bda007c019001e 0x5dc0e38107003e 0x76151830c802b)) (q (w 0x13a41a384cb0669 0x1a4101853714de 0x1294334820f0972 0x804101802e803f) (w 0x67408180208053 0x151c2ee867109d2 0x82c25286690ad2 0x22ca017c447041e))) (q (q (w 0xde016803b01de 0xbc43e8849b0e05 0xdc3e9805b0cc6 0xb400c80650dbe) (w 0x3c12185bf0022 0x131c064880e806f 0xa42234045898a 0x19d440c88210097)) (q (w 0x16140188037008a 0x7342fe802d0032 0xde00780e70d0a 0x22cc09280df021d) (w 0x25d202ac02d0076 0x81410082b31106 0x1443eb83610a3e 0x39c34280190fb6))))) (q (q (q (q (w 0x1f643f084ad0cee 0x14601b800f005a 0x20b202dc0bf0225 0x65c1f8407d8cea) (w 0x19e414880211216 0x140c12640218032 0x14e429b85cf0662 0xbc1018201003e)) (q (w 0x208440c809b088e 0x19c034807d0042 0xb400c8031008a 0x7342fe80110ad2) (w 0xdc02880e70d0a 0x4940874011801e 0x1e6403c401f8076 0xa401e402180aa))) (q (q (w 0x7342fe80310b0a 0x1f6c3ec87df0faa 0x81409d402f805a 0x1f6c4c185d9005e) (w 0xb43ef87d90fae 0x12b433b84a50cd2 0x15c0e38038805f 0xba01bc3ab02da)) (q (w 0x12a01cc0190cea 0x232c11585890b0a 0xdc66484fb015a 0x206441086ed0c6a) (w 0x11403283650072 0x39c342810b005e 0xb401884a5122e 0x7342fe80210032)))) (q (q (q (w 0x440178018806f 0xa4410402f801e 0x16140af86751032 0x7342fe80310c4e) (w 0x6144164029805a 0x20ac3fb88050136 0x9c01780290f32 0x129448b8021006e)) (q (w 0x8600780110032 0xac40ce829117e9 0x1f643eb87db0bb2 0x402013c02d0fbe) (w 0x2bcc2aa822b08be 0x26c1d285390a5e 0x19433a882b0dda 0xec41f38421004e))) (q (q (w 0x1c029876d0116 0x19a448b80210006 0x440078019094a 0xc01688748007) (w 0x29aa001c00f0032 0x1d40598211058e 0xbf4001400f82a2 0x14003801e8023)) (q (w 0xc070801101c6 0x1c540318cee800f 0x4cc03681530e1a 0x19a4035895d00ba) (w 0x38c0e684a50c1e 0xb40758077000a 0xac0a88019000e 0x26418840078006)))))) (q (q (q (q (q (w 0xee4026401182a2 0xac12f84910266 0xc00880a3000e 0x860788d06803f) (w 0x2af4010402781ae 0x8638486e501ae 0xa63e9815b015d 0x1084506846d0d3d)) (q (w 0x194c325815105e6 0xa403d802b0486 0x7e0038003003e 0x5440378437004d) (w 0x95c07c801a804f 0x1dc0628151004e 0x8200dc02b005a 0xac48d880900b2))) (q (q (w 0x95a010c02d00ee 0x6c010861716c6 0x14062810500ca 0x183c00f802d00ee) (w 0x90c0e6864b0ca6 0xac0a88019000e 0x10430440058006 0x1d5c496809f0eaa)) (q (w 0x1ad43a680a30022 0xac3a880e70d4a 0x143a187390006 0x2d642d3827c800f) (w 0x3ac038800f0166 0xc0a88005000e 0x169a007c0070186 0x3dc06a801196ae)))) (q (q (q (w 0x1a9437b8015026e 0x1dc01580e70092 0xc0758757005a 0x140078755000e) (w 0x732002c0470007 0x3e05a80078066 0x1f5c3ef81a500bd 0x5638187a30fb6)) (q (w 0x1c0c3d1800f0fad 0xc02380190e86 0xe7441e8228801f 0x36c217833d06d2) (w 0xd5408f822d16ca 0x6e01d8003008e 0x1ec43888299047d 0x200fc41f0f32))) (q (q (w 0x3c00f80218f32 0x62007c003008e 0xc023802b002a 0x30e200ac00f0046) (w 0x6462781a503f6 0x8c07480770056 0x540018047001e 0x9e0fd80a8803f)) (q (w 0x5400f86f7189e 0xac03b80230492 0xc0238019001e 0x560bb8074801f) (w 0x200200fc0eb001d 0x1cb43748109002a 0xe1c27d803300ca 0x3c0e6802d0032))))) (q (q (q (q (w 0x1cc14040238006 0x91400640298006 0x69401480ad083e 0x1d343a787570ea2) (w 0x6425288a50046 0x34c00184bf003e 0x1ea2006c00f005a 0x6c2198b650952)) (q (w 0x1c8439f8003023e 0x6e007802d021a 0x295c3d480151361 0x434390801b0292) (w 0x12b412188e70b7e 0x1bfc39f84bf0032 0x3c016800d0f6e 0x1c00c400d803e))) (q (q (w 0x8ac2a140078006 0xa7c25f800901ae 0xe1c003870d103a 0x3400f80030032) (w 0x2004c00f005a 0x22943348747014a 0x1d542528027053e 0x6400486f70e9a)) (q (w 0x81a004c00d0006 0x423a86d90102 0x6016834d0f52 0x4143d480ff0851) (w 0x101c4db8a570762 0x40a4841f16e6 0x43439084bf0f5e 0x90c32388e70b7e)))) (q (q (q (w 0x1bfc3db84a5095a 0x7c00680090e7e 0x6007802d0006 0x35c07884370b31) (w 0x2406180b28013 0x40708151014e 0x20a004c003001e 0xd6c00581c300c2)) (q (w 0x265c1d2832d006a 0x3c402180e10012 0x40a880c30166 0x178c23e80d7001e) (w 0x3c00080c30166 0x5446b180b28017 0x2c06180e101d6 0x600780010012))) (q (q (w 0x1e8c3eb80c5000d 0xb040fb86d08013 0x92005c6e50946 0x4e407980870872) (w 0x3600080030a7a 0x2072007c0030041 0x5600381290536 0x118a00dcc830001)) (q (w 0x4a00fc001086a 0x4a2009c0010006 0x32010c0650582 0x82006c0130902) (w 0x32ec4d880190006 0x7a009c0190292 0x83c08c401f8902 0x7400b80bd110e)))))))) (q (q (q (q (w 0x1b5437386eb0a66 0x1bc4374800b0946 0x2294073861f0006 0x32ec26085f9094a) (w 0x26c400c80650032 0x3400984a1003e 0x198c0018019097e 0x32005c01b0002)) (q (w 0x1b4c10980ab097e 0x64331800b0e86 0x181c000400b8002 0x5e00c8cbb001b) (w 0x4e00983490001 0x11b414884f118b9 0x64231816b148a 0x1e7446e8001088a))) (q (q (w 0x144400b800d0016 0x49a00bc4bf0006 0x26c403484a3018a 0x5c00dc14900ca) (w 0x64001800d039a 0xc01f8012801b 0x4e00684bf0016 0x20d419789030fb5)) (q (w 0x6940038149015a 0x1e8c3eb87df0012 0x3c003c0010032 0x2600684a50cd2) (w 0xc00c80c50029 0x1edc02d80cc801f 0x1d743d587b50f52 0x1c0048149001e)))) (q (q (q (w 0x3425286690026 0x1b4a003c00b0032 0x1c3a181c705ee 0x372003c0010032) (w 0x14000800701ee 0x3c406b8110800b 0x1e0008005157a 0x2004c0b70dd1)) (q (w 0x1a005c005009e 0x1e00580010cc2 0x59c00c801b0399 0x40168175000e) (w 0x42001c003000a 0x3ac0058c7f01ee 0x2e002800102ea 0x341403384fd0125))) (q (q (w 0x6dc03f80a107ba 0x6045ff8a6b0412 0x30e4140829104ba 0x3dc2368009034a) (w 0x1dc062854918fe 0x183c46e800b0006 0x3ac0a481cd095a 0xb400c800702ce)) (w 0x2800102ea 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h7 h31 h55 h59 h61 h79 h94 h95 h97 h103 h111 h112 h114 h123 h125 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4127 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u7 Z1132 7),Z2181,Z3559⟩,⟨(R Z404 u71 71),(R (R Z1367 u31 31) u59 59),(R u112 Z2358 112),Z3817⟩,⟨Z616,Z1606,Z2757,Z3924⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1924 34),(R (R Z3122 u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4158 u117 117) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1202,Z2223,Z3615⟩,⟨Z471,Z1406,(R (R Z2404 u39 39) u48 48),Z3849⟩,⟨Z654,(R u34 (R u1 Z1669 1) 34),Z2912,Z3944⟩,⟨Z924,(R (R Z2033 u39 39) u48 48),(R u63 Z3268 63),Z4034⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1262,(R u112 Z2266 112),Z3691⟩,⟨Z528,Z1436,(R (R (R Z2538 u97 97) u114 114) u115 115),Z3880⟩,⟨Z725,Z1799,Z2966,(R Z3965 u79 79)⟩,⟨(R u82 Z997 82),Z2093,Z3339,Z4057⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3773⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),Z2655,Z3904⟩,⟨Z789,Z1852,Z3007,Z3985⟩,⟨Z1038,(R u34 Z2131 34),Z3491,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4131,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,(R Z2194 u59 59),Z3575⟩,⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),Z2363,Z3828⟩,⟨Z622,(R (R Z1627 u30 30) u31 31),Z2768,Z3930⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1938 98),(R Z3198 u61 61),(R Z4018 u87 87)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4162 u120 120),(R Z139 u71 71),(R Z139 u71 71)⟩,(R (R Z1231 u87 87) u120 120),Z2239,Z3620⟩,⟨Z498,Z1413,(R u112 Z2479 112),Z3860⟩,⟨(R Z666 u79 79),(R u98 Z1736 98),(R (R Z2933 u59 59) u61 61),Z3951⟩,⟨Z937,(R u103 Z2044 103),Z3317,Z4040⟩⟩,⟨⟨(R u65 Z225 65),Z1268,Z2273,Z3721⟩,⟨Z541,Z1440,(R u34 (R u18 Z2561 18) 34),Z3884⟩,⟨Z737,(R u34 Z1811 34),Z2977,(R Z3971 u79 79)⟩,⟨(R u82 Z1007 82),Z2102,Z3415,Z4062⟩⟩,⟨⟨(R u7 Z317 7),(R u82 Z1323 82),(R Z2327 u125 125),Z3787⟩,⟨Z590,(R u94 Z1530 94),Z2673,(R Z3912 u115 115)⟩,⟨(R u112 Z816 112),(R u103 Z1880 103),Z3071,Z3995⟩,⟨(R (R Z1072 u87 87) u117 117),(R u98 Z2148 98),Z3500,(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4147,Z88,Z88⟩,Z1189,Z2200,Z3589⟩,⟨(R u65 Z443 65),Z1394,(R u112 Z2368 112),Z3833⟩,⟨Z630,(R Z1631 u31 31),(R (R (R Z2802 u114 114) u117 117) u120 120),(R Z3936 u120 120)⟩,⟨(R u82 Z902 82),(R u98 Z1949 98),(R u94 Z3221 94),(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z184,Z4166,Z184,Z184⟩,Z1242,(R u112 Z2254 112),Z3639⟩,⟨Z516,Z1425,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3866⟩,⟨(R Z694 u30 30),Z1754,Z2947,(R Z3957 u120 120)⟩,⟨(R (R Z965 u87 87) u115 115),Z2064,Z3324,(R Z4046 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z1280,(R Z2299 u61 61),Z3735⟩,⟨Z548,Z1464,(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨Z777,(R u98 Z1829 98),Z2991,(R (R Z3977 u79 79) u120 120)⟩,⟨(R u82 Z1011 82),(R Z2111 u97 97),Z3458,Z4068⟩⟩,⟨⟨(R u7 Z360 7),(R u94 (R u82 Z1332 82) 94),Z2337,Z3794⟩,⟨Z601,(R u94 Z1536 94),Z2710,Z3916⟩,⟨Z820,Z1905,(R Z3093 u59 59),(R Z4006 u115 115)⟩,⟨(R u18 Z1089 18),(R u98 Z2157 98),Z3524,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z4154 u115 115) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1197,(R (R Z2219 u111 111) u123 123),Z3595⟩,⟨(R u65 Z450 65),Z1400,Z2380,Z3840⟩,⟨Z650,(R (R Z1657 u95 95) u128 128),(R Z2880 u55 55),(R Z3940 u79 79)⟩,⟨(R u82 Z910 82),(R u119 (R u103 Z1990 103) 119),(R u63 Z3235 63),(R (R Z4030 u87 87) u120 120)⟩⟩,⟨⟨(R Z191 u66 66),Z1251,Z2259,Z3651⟩,⟨Z521,Z1429,Z2499,Z3875⟩,⟨(R u94 Z713 94),(R u103 Z1779 103),(R (R Z2961 u123 123) u125 125),(R Z3961 u79 79)⟩,⟨(R u18 Z972 18),Z2076,Z3331,Z4050⟩⟩,⟨⟨Z283,Z1286,Z2307,Z3753⟩,⟨(R Z560 u79 79),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2647,(R Z3900 u87 87)⟩,⟨Z782,(R u98 Z1839 98),Z2997,(R Z3981 u87 87)⟩,⟨Z1025,(R Z2116 u97 97),Z3465,(R Z4074 u117 117)⟩⟩,⟨⟨(R Z400 u71 71),Z1349,Z2349,Z3805⟩,⟨Z612,(R u94 Z1541 94),(R (R Z2726 u55 55) u61 61),Z3920⟩,⟨(R Z824 u79 79),(R u34 Z1912 34),Z3113,(R Z4010 u120 120)⟩,⟨(R u82 Z1114 82),Z2170,Z3540,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4128 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u7 Z1135 7),Z2185,Z3560⟩,⟨Z405,Z1370,(R u112 Z2359 112),Z3823⟩,⟨Z617,Z1623,Z2761,Z3925⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),(R Z3123 u128 128),Z4015⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4159 u117 117),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1222,Z2226,Z3616⟩,⟨(R Z483 u2 2),Z1407,(R u112 Z2472 112),Z3854⟩,⟨Z663,(R u34 Z1719 34),Z2921,Z3945⟩,⟨Z934,(R u112 (R u103 Z2039 103) 112),(R u63 Z3269 63),Z4035⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1264,(R u112 Z2267 112),Z3716⟩,⟨Z529,Z1437,(R u34 (R u18 Z2551 18) 34),Z3881⟩,⟨(R u7 Z726 7),(R u34 Z1800 34),Z2968,(R Z3966 u79 79)⟩,⟨(R u82 Z998 82),Z2094,Z3341,(R Z4059 u115 115)⟩⟩,⟨⟨(R u7 Z303 7),(R u18 Z1303 18),(R Z2324 u111 111),Z3774⟩,⟨Z569,(R u94 Z1527 94),Z2656,Z3907⟩,⟨Z791,Z1860,(R Z3015 u114 114),Z3986⟩,⟨Z1039,(R u34 Z2134 34),Z3493,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4132,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1184,(R Z2195 u59 59),Z3577⟩,⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),Z2364,Z3829⟩,⟨Z624,(R (R Z1628 u30 30) u31 31),Z2776,Z3932⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1942 98),(R (R Z3199 u30 30) u61 61),(R Z4019 u87 87)⟩⟩,⟨⟨⟨Z158,(R Z4163 u120 120),Z158,Z158⟩,Z1235,Z2243,Z3632⟩,⟨(R Z510 u66 66),Z1414,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3861⟩,⟨(R Z667 u79 79),(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z3953⟩,⟨Z938,(R u112 (R u103 Z2046 103) 112),Z3318,Z4042⟩⟩,⟨⟨(R u65 Z227 65),Z1273,Z2276,Z3722⟩,⟨Z542,Z1441,Z2598,Z3885⟩,⟨(R u7 Z739 7),(R u98 Z1826 98),Z2978,(R Z3973 u79 79)⟩,⟨(R u82 Z1008 82),Z2103,Z3437,Z4063⟩⟩,⟨⟨(R (R u7 Z323 7) u39 39),(R u94 (R u82 Z1325 82) 94),(R (R Z2328 u111 111) u125 125),Z3789⟩,⟨Z597,(R u94 Z1533 94),Z2693,(R Z3913 u117 117)⟩,⟨Z817,(R u103 Z1882 103),Z3086,Z3996⟩,⟨Z1076,(R u98 Z2151 98),Z3506,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4149,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1190,Z2205,Z3591⟩,⟨(R u65 Z446 65),Z1395,(R u112 Z2369 112),Z3835⟩,⟨Z631,(R u94 Z1643 94),Z2870,Z3937⟩,⟨(R u82 Z903 82),Z1955,(R u94 Z3222 94),(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z185,Z4167,Z185,Z185⟩,Z1245,(R u112 Z2255 112),Z3641⟩,⟨Z517,Z1426,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3868⟩,⟨(R Z695 u30 30),Z1766,Z2948,Z3958⟩,⟨(R (R Z966 u87 87) u115 115),Z2065,Z3325,Z4047⟩⟩,⟨⟨(R Z244 u71 71),Z1282,(R Z2300 u61 61),Z3739⟩,⟨Z554,(R (R Z1468 u30 30) u31 31),(R (R Z2616 u55 55) u59 59),(R Z3897 u79 79)⟩,⟨Z778,(R u98 Z1836 98),Z2992,(R Z3978 u79 79)⟩,⟨(R u82 Z1012 82),(R Z2112 u97 97),Z3460,Z4069⟩⟩,⟨⟨(R u7 Z363 7),Z1341,Z2338,Z3800⟩,⟨Z607,(R u94 Z1538 94),(R (R Z2721 u55 55) u61 61),Z3917⟩,⟨(R u112 Z821 112),(R u34 Z1906 34),(R Z3094 u59 59),(R Z4007 u117 117)⟩,⟨(R u18 Z1095 18),(R u98 Z2158 98),Z3536,(R Z4118 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4155 u115 115),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1198,(R Z2220 u123 123),Z3596⟩,⟨(R u65 Z452 65),Z1401,(R u63 Z2394 63),Z3841⟩,⟨Z651,(R u34 (R u1 Z1663 1) 34),(R Z2881 u55 55),Z3941⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u119 (R u103 Z1996 103) 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4031 u87 87)⟩⟩,⟨⟨Z194,Z1254,(R u112 Z2261 112),Z3661⟩,⟨Z522,Z1430,Z2511,Z3876⟩,⟨Z715,Z1781,(R Z2962 u123 123),(R Z3962 u79 79)⟩,⟨(R u18 Z981 18),Z2077,Z3333,Z4051⟩⟩,⟨⟨Z288,Z1288,Z2309,Z3756⟩,⟨(R Z561 u79 79),(R (R Z1473 u31 31) u61 61),Z2652,Z3901⟩,⟨Z783,(R u98 Z1840 98),Z2998,(R Z3982 u87 87)⟩,⟨Z1027,(R u34 Z2122 34),Z3467,(R Z4075 u120 120)⟩⟩,⟨⟨(R Z401 u71 71),(R (R Z1363 u31 31) u59 59),(R Z2351 u48 48),Z3806⟩,⟨Z613,(R u94 Z1542 94),Z2753,Z3921⟩,⟨Z830,(R u34 Z1916 34),(R (R Z3118 u123 123) u128 128),Z4011⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2171,Z3542,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4129 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1141 7),(R Z2191 u59 59),Z3572⟩,⟨Z406,Z1381,Z2361,Z3826⟩,⟨Z618,Z1624,Z2762,Z3926⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1936 98),Z3177,Z4016⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4160 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1225,Z2231,Z3617⟩,⟨Z486,Z1411,(R u112 Z2474 112),Z3858⟩,⟨Z664,(R u34 (R Z1729 u2 2) 34),Z2922,Z3946⟩,⟨Z935,(R u103 Z2041 103),(R u63 Z3271 63),Z4036⟩⟩,⟨⟨(R u1 Z211 1),Z1265,(R u112 Z2268 112),Z3718⟩,⟨Z531,Z1438,(R u34 (R u18 Z2557 18) 34),Z3882⟩,⟨(R u7 Z729 7),(R u34 Z1801 34),Z2971,(R Z3967 u79 79)⟩,⟨(R u82 Z999 82),Z2096,Z3375,(R Z4060 u117 117)⟩⟩,⟨⟨(R u7 Z308 7),(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3784⟩,⟨Z587,(R u94 Z1528 94),Z2664,Z3908⟩,⟨Z794,Z1872,(R Z3016 u114 114),Z3987⟩,⟨Z1046,(R u34 Z2137 34),Z3495,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4143 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1186,(R Z2196 u59 59),Z3578⟩,⟨(R u65 Z434 65),(R (R Z1392 u95 95) u123 123),Z2365,Z3830⟩,⟨Z626,(R (R Z1629 u30 30) u31 31),Z2779,(R Z3934 u115 115)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),(R (R Z3200 u30 30) u61 61),(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z159,(R Z4164 u120 120),Z159,Z159⟩,Z1236,(R u112 Z2250 112),Z3633⟩,⟨Z512,Z1421,(R u112 (R Z2483 u111 111) 112),Z3862⟩,⟨(R Z668 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2935 u59 59) u61 61),(R Z3955 u115 115)⟩,⟨Z941,(R u112 Z2052 112),Z3319,(R Z4044 u115 115)⟩⟩,⟨⟨(R u65 Z237 65),Z1274,Z2281,Z3724⟩,⟨Z546,Z1446,Z2604,Z3886⟩,⟨(R u7 Z742 7),(R u98 Z1827 98),Z2989,(R (R Z3975 u79 79) u115 115)⟩,⟨(R u82 Z1009 82),Z2106,Z3439,Z4064⟩⟩,⟨⟨Z353,(R u82 Z1329 82),Z2329,Z3792⟩,⟨Z598,(R u94 Z1534 94),(R (R (R Z2696 u114 114) u115 115) u120 120),(R Z3914 u120 120)⟩,⟨(R u112 Z818 112),(R u103 Z1893 103),Z3087,Z3998⟩,⟨(R u18 Z1077 18),(R u98 Z2152 98),Z3517,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4151,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1191,Z2211,Z3593⟩,⟨(R u65 Z447 65),Z1397,(R u112 Z2370 112),Z3837⟩,⟨Z632,(R u94 Z1644 94),Z2872,Z3938⟩,⟨(R u82 Z906 82),(R u103 Z1985 103),(R u94 Z3223 94),(R (R Z4028 u87 87) u115 115)⟩⟩,⟨⟨Z186,Z1247,(R u112 Z2256 112),Z3642⟩,⟨Z518,Z1427,(R (R u112 Z2487 112) u128 128),Z3873⟩,⟨(R Z697 u30 30),(R Z1768 u39 39),(R (R Z2959 u123 123) u125 125),Z3959⟩,⟨(R (R Z969 u87 87) u115 115),Z2067,Z3327,Z4048⟩⟩,⟨⟨(R Z270 u2 2),Z1283,(R Z2301 u61 61),Z3741⟩,⟨Z558,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3898⟩,⟨Z779,(R u98 Z1837 98),Z2994,(R Z3979 u79 79)⟩,⟨Z1021,(R Z2114 u97 97),Z3462,Z4071⟩⟩,⟨⟨Z373,Z1343,Z2339,Z3801⟩,⟨Z610,(R u94 Z1539 94),(R (R Z2722 u55 55) u61 61),Z3918⟩,⟨(R u112 Z822 112),(R u34 Z1910 34),(R Z3096 u59 59),(R Z4008 u117 117)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u98 Z2160 98),Z3538,(R Z4119 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4156 u115 115),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1199,(R (R Z2221 u111 111) u123 123),Z3613⟩,⟨Z455,Z1402,(R u63 Z2398 63),Z3847⟩,⟨Z652,(R u34 (R u1 Z1666 1) 34),(R Z2883 u55 55),Z3942⟩,⟨Z917,(R (R u103 (R Z2006 u71 71) 103) u111 111),(R u63 Z3265 63),(R Z4032 u87 87)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1259,(R u112 Z2262 112),Z3665⟩,⟨Z524,Z1432,Z2512,Z3877⟩,⟨(R u94 Z716 94),(R u103 Z1790 103),(R (R Z2964 u123 123) u125 125),(R (R Z3963 u79 79) u87 87)⟩,⟨(R u18 Z983 18),Z2080,Z3335,Z4054⟩⟩,⟨⟨(R Z294 u66 66),(R u18 Z1290 18),Z2311,Z3763⟩,⟨(R Z563 u79 79),(R u94 Z1478 94),Z2653,Z3902⟩,⟨Z785,(R u98 Z1841 98),Z3003,Z3983⟩,⟨Z1032,(R u34 Z2125 34),Z3488,Z4076⟩⟩,⟨⟨(R Z402 u71 71),(R (R Z1364 u31 31) u59 59),(R u112 Z2356 112),Z3810⟩,⟨Z614,(R u94 Z1551 94),Z2755,(R Z3922 u87 87)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),(R (R Z3119 u123 123) u128 128),Z4012⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2172,Z3543,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2193 u59 59),Z3574⟩,⟨(R u1 Z420 1),(R Z1388 u95 95),Z2362,Z3827⟩,⟨Z621,Z1625,Z2767,Z3929⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),Z3194,(R Z4017 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4161 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1230 u87 87) u120 120),Z2233,Z3619⟩,⟨Z492,Z1412,(R u112 Z2476 112),Z3859⟩,⟨(R Z665 u79 79),(R u98 Z1735 98),Z2932,Z3950⟩,⟨Z936,(R u112 (R u103 Z2042 103) 112),(R u63 Z3273 63),Z4039⟩⟩,⟨⟨(R u1 Z213 1),Z1267,Z2269,Z3719⟩,⟨Z532,Z1439,(R u34 (R u18 Z2560 18) 34),Z3883⟩,⟨(R u7 Z735 7),(R u34 Z1802 34),Z2972,(R Z3970 u79 79)⟩,⟨(R u82 Z1000 82),Z2097,Z3385,(R Z4061 u120 120)⟩⟩,⟨⟨(R u7 Z314 7),(R u94 (R u82 Z1319 82) 94),(R (R Z2326 u111 111) u125 125),Z3786⟩,⟨Z588,(R u94 Z1529 94),Z2665,Z3910⟩,⟨Z814,(R Z1874 u39 39),(R Z3017 u114 114),Z3988⟩,⟨Z1048,(R u98 Z2145 98),Z3496,(R Z4093 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4145 u120 120),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1187,Z2198,Z3579⟩,⟨(R u65 Z440 65),(R (R Z1393 u95 95) u123 123),(R u112 Z2367 112),Z3832⟩,⟨Z628,(R (R Z1630 u30 30) u31 31),Z2799,(R Z3935 u117 117)⟩,⟨(R u82 Z901 82),(R u98 Z1944 98),(R (R Z3201 u30 30) u61 61),(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z172,Z4165,Z172,Z172⟩,Z1239,Z2252,Z3635⟩,⟨Z513,Z1424,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3864⟩,⟨(R Z670 u79 79),Z1746,(R (R Z2938 u59 59) u61 61),(R Z3956 u117 117)⟩,⟨Z951,(R u112 Z2055 112),Z3321,(R Z4045 u117 117)⟩⟩,⟨⟨(R u65 Z238 65),Z1277,(R Z2297 u61 61),Z3733⟩,⟨Z547,Z1447,Z2610,Z3895⟩,⟨(R Z747 u31 31),(R u98 Z1828 98),Z2990,(R (R Z3976 u79 79) u117 117)⟩,⟨(R u82 Z1010 82),Z2109,Z3451,Z4065⟩⟩,⟨⟨(R u7 Z356 7),(R u94 (R u82 Z1331 82) 94),Z2335,Z3793⟩,⟨Z599,(R u94 Z1535 94),Z2707,Z3915⟩,⟨(R u112 Z819 112),(R (R Z1903 u97 97) u117 117),(R Z3092 u59 59),(R Z4005 u115 115)⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3521,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4153 u115 115) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1192,(R (R Z2217 u111 111) u123 123),Z3594⟩,⟨(R u65 Z449 65),Z1399,(R u112 Z2371 112),Z3839⟩,⟨Z634,(R u94 Z1646 94),Z2874,Z3939⟩,⟨(R u82 Z907 82),(R u119 (R u103 Z1987 103) 119),(R (R Z3224 u125 125) u128 128),(R (R Z4029 u87 87) u117 117)⟩⟩,⟨⟨(R Z190 u66 66),Z1248,Z2257,Z3644⟩,⟨Z519,Z1428,Z2488,Z3874⟩,⟨(R u94 Z700 94),(R u103 Z1777 103),(R (R Z2960 u123 123) u125 125),Z3960⟩,⟨Z970,Z2074,Z3328,Z4049⟩⟩,⟨⟨Z275,Z1285,(R Z2302 u61 61),Z3745⟩,⟨(R Z559 u79 79),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3899⟩,⟨Z780,(R u98 Z1838 98),Z2995,(R Z3980 u79 79)⟩,⟨Z1023,(R Z2115 u97 97),Z3463,(R Z4073 u115 115)⟩⟩,⟨⟨Z392,Z1344,Z2348,Z3803⟩,⟨Z611,(R u94 Z1540 94),(R (R Z2724 u55 55) u61 61),(R Z3919 u79 79)⟩,⟨(R u112 Z823 112),(R u34 Z1911 34),Z3111,(R Z4009 u120 120)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u98 Z2161 98),Z3539,(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4157 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1200,(R (R Z2222 u111 111) u123 123),Z3614⟩,⟨Z460,Z1404,(R u63 Z2401 63),Z3848⟩,⟨Z653,(R u34 (R u1 Z1668 1) 34),(R Z2884 u55 55),(R Z3943 u87 87)⟩,⟨Z922,Z2011,(R u63 Z3266 63),(R Z4033 u87 87)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1260,Z2265,Z3670⟩,⟨Z525,Z1433,(R (R (R (R Z2537 u97 97) u114 114) u115 115) u117 117),Z3879⟩,⟨Z719,(R (R Z1796 u97 97) u115 115),Z2965,(R Z3964 u79 79)⟩,⟨(R u18 Z985 18),Z2091,Z3337,Z4055⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1296 18),Z2320,Z3765⟩,⟨(R Z564 u79 79),(R u94 Z1479 94),Z2654,Z3903⟩,⟨Z788,Z1850,Z3004,Z3984⟩,⟨Z1037,(R u34 Z2128 34),Z3489,Z4077⟩⟩,⟨⟨(R Z403 u71 71),(R (R Z1366 u31 31) u59 59),(R u112 Z2357 112),Z3813⟩,⟨Z615,(R u94 Z1552 94),Z2756,Z3923⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1922 34),(R (R Z3120 u123 123) u128 128),Z4013⟩,⟨Z1130,Z2175,Z3553,Z4125⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
