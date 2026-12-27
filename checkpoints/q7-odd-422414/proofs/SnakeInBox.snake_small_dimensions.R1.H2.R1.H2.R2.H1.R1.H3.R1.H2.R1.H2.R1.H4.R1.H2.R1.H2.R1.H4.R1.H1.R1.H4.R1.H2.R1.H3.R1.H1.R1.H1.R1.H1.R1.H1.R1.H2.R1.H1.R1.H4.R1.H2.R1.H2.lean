import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2456429 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133051376877596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 114912858300559) (lf 1666395641519816786)) (node (node (lf 5301723143) (lf 14362001475) (lf 5301723143) (lf 5301723143)) (lf 6863008549520194945170) (lf 16443449557) (lf 3293443)) (node (lf 819738705199775878) (lf 1414162721943142426) (lf 6241869853) (lf 3359055)) (node (lf 8117414157133615939724) (lf 7047094345) (lf 62129454243881) (lf 3473785))) (node (node (node (lf 9597689991) (lf 1876131) (lf 9597689991) (lf 9597689991)) (lf 10994736873683535806474) (lf 12396716465226540220488) (lf 7852679221)) (node (node (lf 114908697043081) (lf 136353267253326) (lf 114908697043081) (lf 114908697043081)) (lf 16443187381) (lf 118211661586583) (lf 3359007)) (node (lf 101715094462601) (lf 12685107357) (lf 778327) (lf 3490135)) (node (lf 18143888220177) (lf 58829979623499) (lf 8855486620552901755048) (lf 3539327))) (node (node (node (lf 900812294652502150) (lf 14631157850) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 63227757764691) (lf 136905641238745)) (node (node (lf 10403111059) (lf 15436914790) (lf 10403111059) (lf 10403111059)) (lf 101167352135846) (lf 14564384981) (lf 3326251)) (node (lf 50031738724379) (lf 11953940565911115726914) (lf 133606435250403) (lf 3408231)) (node (lf 1400995) (lf 981897982156300426) (lf 15772246187) (lf 136349106503696))) (node (node (node (lf 13624500363) (lf 128655075131446) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 133605092909203) (lf 7852630109)) (node (node (lf 954862087519248530) (lf 136355548954736) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416639129) (lf 52233044189267) (lf 3522875)) (node (lf 1286173) (lf 98531217821732469624815622) (lf 1612345848116297766) (lf 3441009)) (node (lf 10846928731713944436742) (lf 15906513101) (lf 1080994217999302828) (lf 133051108442136)))) (node (node (node (node (lf 1204363) (lf 12214255651) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 936862535504150670) (lf 16443662563)) (node (node (lf 113811198697611) (lf 15704342595) (lf 113811198697611) (lf 113811198697611)) (lf 1482805) (lf 9003002018649834406036) (lf 3482023)) (node (lf 963870385950048390) (lf 12550824107) (lf 14832853205) (lf 3539279)) (node (lf 6375612443) (lf 15638012103) (lf 66528037642281) (lf 3375485))) (node (node (node (lf 13355835527) (lf 15704809578) (lf 13355835527) (lf 13355835527)) (lf 102816082649227) (lf 14027448521) (lf 136905641320661)) (node (node (lf 936836693155217544) (lf 126458199326806) (lf 936836693155217544) (lf 936836693155217544)) (lf 1499191) (lf 972895731106496662) (lf 3490079)) (node (lf 119309428072601) (lf 851282596235411612) (lf 14832771233) (lf 3391835)) (node (lf 10805813393) (lf 58829979607051) (lf 59930565173323) (lf 11678122000))) (node (node (node (lf 2885902347) (lf 15704899690) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 63227757748243) (lf 136905574121656)) (node (node (lf 14161240211) (lf 16241279077) (lf 14161240211) (lf 14161240211)) (lf 1515577) (lf 16711885015) (lf 3359031)) (node (lf 6107127819) (lf 1745101) (lf 1876069) (lf 3539303)) (node (lf 1417379) (lf 5436448843) (lf 62129722712109) (lf 11678187544))) (node (node (node (lf 86321394720907) (lf 12482797626) (lf 86321394720907) (lf 86321394720907)) (lf 63225878470707) (lf 1089990970819895442) (lf 1711438234930348092)) (node (lf 5838675991) (lf 12416622745) (lf 12765570287955625000986) (lf 3178821)) (node (lf 85837127537679366701088780) (lf 127008023060679) (lf 128108608643239) (lf 3359091)) (node (lf 127005338443943) (lf 15906480269) (lf 13577380161132188794928) (lf 11678220316)))) (node (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 12416524425) (lf 113813011087502) (lf 16309313747)) (node (node (lf 44533509398543) (lf 117661569302606) (lf 44533509398543) (lf 44533509398543)) (lf 7852171315) (lf 47834326425623) (lf 3424519)) (node (lf 84626873552489231146975240) (lf 4094124085) (lf 121510733389981) (lf 3162451)) (node (lf 1288081172622163990) (lf 14027399305) (lf 132506789404873) (lf 3473789))) (node (node (node (lf 7305658333200028598407) (lf 16241680498) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8633859947400709554314) (lf 16174948557) (lf 1117027414004498644)) (node (node (lf 3422740499) (lf 136353804124246) (lf 3422740499) (lf 3422740499)) (lf 1396146674501828630) (lf 66526426882133) (lf 3227941)) (node (lf 7969822190145161576584) (lf 12617973920) (lf 14765654176) (lf 3244381)) (node (lf 10805780625) (lf 120410416455883) (lf 1630362445917470762) (lf 113259361976336))) (node (node (node (lf 10403029131) (lf 102266795671606) (lf 10403029131) (lf 10403029131)) (lf 11745444006) (lf 102158438020455122562727954) (lf 1990891)) (node (node (lf 29139004497941) (lf 128658296356966) (lf 29139004497941) (lf 29139004497941)) (lf 66524279136281) (lf 136903762043033) (lf 3506487)) (node (lf 120407060603027) (lf 1630279) (lf 958565) (lf 3391851)) (node (lf 1876137) (lf 7315529805) (lf 7584194605) (lf 113259898847256))) (node (node (node (lf 774704907479523466) (lf 12483076154) (lf 774704907479523466) (lf 774704907479523466)) (lf 92487031319405306755432466) (lf 6241820755) (lf 25636634718)) (node (lf 3691175943) (lf 16711622809) (lf 14832853203) (lf 3293509)) (node (lf 103914386186381) (lf 127008023044231) (lf 127558852821158) (lf 3506547)) (node (lf 127005875364007) (lf 44535523106831) (lf 16175169768) (lf 113260167282716)))) (node (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 44535523123217) (lf 2007157)) (node (node (lf 114908697059469) (lf 126457662455886) (lf 114908697059469) (lf 114908697059469)) (lf 12685058227) (lf 12617996332616565440534) (lf 3424537)) (node (lf 88520954929301) (lf 4094009373) (lf 6376087639) (lf 3359063)) (node (lf 1318945) (lf 8560262142083443769480) (lf 136905372803273) (lf 3408255))) (node (node (node (lf 84122371432583) (lf 12483674170) (lf 84122371432583) (lf 84122371432583)) (lf 4094009387) (lf 16174948497) (lf 13872528070710125199448)) (node (node (lf 5570453523) (lf 128657491050586) (lf 5570453523) (lf 5570453523)) (lf 101717107957911) (lf 66526426882073) (lf 3309863)) (node (lf 1946378251) (lf 614467) (lf 63229100089443) (lf 3228003)) (node (lf 352291) (lf 129207314800843) (lf 15906726059) (lf 126453501706256))) (node (node (node (lf 11476787339) (lf 119858981978166) (lf 11476787339) (lf 11476787339)) (lf 96218677297294) (lf 133605361361107) (lf 1925307)) (node (node (lf 99516339626131) (lf 131957099724906) (lf 99516339626131) (lf 99516339626131)) (lf 12416639157) (lf 14564270233) (lf 3391803)) (node (lf 120409073868939) (lf 47834057990151) (lf 2007269) (lf 3309933)) (node (lf 1026919682631073954) (lf 14832738507) (lf 130307900154029) (lf 15369175064))) (node (node (node (lf 1171471) (lf 131953878499386) (lf 1171471) (lf 1171471)) (lf 102816485367955) (lf 14564368595) (lf 3162371)) (node (lf 118207768879239) (lf 33539064422427) (lf 1810525) (lf 3342663)) (node (lf 121508719730829) (lf 1646665) (lf 127008761233574) (lf 3375481)) (node (lf 8486285992611741450374) (lf 12322848423588720623630) (lf 1990771) (lf 15369207836))))) (node (node (node (node (node (lf 1138823) (lf 136349911810076) (lf 1138823) (lf 1138823)) (lf 2751782921) (lf 114912858267791) (lf 1666395641519816754)) (node (node (lf 96216999387275) (lf 14630469699) (lf 96216999387275) (lf 96216999387275)) (lf 8929061901273753084066) (lf 14564368533) (lf 3326211)) (node (lf 963853893275631750) (lf 103916399648939) (lf 6241820701) (lf 3408207)) (node (lf 8117414155484147122316) (lf 5436416009) (lf 66527500755017) (lf 3539321))) (node (node (node (lf 13355786375) (lf 15435874339) (lf 13355786375) (lf 13355786375)) (lf 102816082665643) (lf 14027448525) (lf 8121131093)) (node (node (lf 720655664502898824) (lf 119861129461846) (lf 720655664502898824) (lf 720655664502898824)) (lf 12685058197) (lf 118761685926086) (lf 3408159)) (node (lf 119309428007063) (lf 103916399665309) (lf 778319) (lf 3539287)) (node (lf 88521223381137) (lf 58829979639883) (lf 9150634525732254580904) (lf 83572547584016))) (node (node (node (lf 1812062219) (lf 1425509) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 63228026200147) (lf 136905641107641)) (node (node (lf 12013723795) (lf 15705350250) (lf 12013723795) (lf 12013723795)) (lf 101167352135830) (lf 136903762043093) (lf 3244337)) (node (lf 3959644179) (lf 1679561) (lf 1053968771944571042) (lf 3424615)) (node (lf 1466531) (lf 1053955576194228362) (lf 1062978719843958954) (lf 85772107743256))) (node (node (node (lf 7453250302387237781643) (lf 131953610063926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284441139) (lf 1089990970954121427) (lf 7852499005)) (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 16711622839) (lf 51133398278171) (lf 3326269)) (node (lf 33537319477275) (lf 118211393167559) (lf 1612345848116068390) (lf 3457393)) (node (lf 10847144904496058220550) (lf 14027432077) (lf 1974385) (lf 136349643374616)))) (node (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 936862535504150670) (lf 16443662547)) (node (node (lf 113811198697607) (lf 16107044931) (lf 113811198697607) (lf 113811198697607)) (lf 3825639475) (lf 1761367) (lf 3514795)) (node (lf 1253401) (lf 12550758555) (lf 14832853197) (lf 3178833)) (node (lf 1812127759) (lf 13490512009) (lf 108807751456828358694338600) (lf 3391869))) (node (node (node (lf 11208417415) (lf 16107044899) (lf 11208417415) (lf 11208417415)) (lf 129205167055019) (lf 132505178595529) (lf 136905641320629)) (node (node (lf 1204243) (lf 128657222615126) (lf 1204243) (lf 1204243)) (lf 31339772796967) (lf 118761685827734) (lf 3522847)) (node (lf 119309428007049) (lf 12685090977) (lf 14564335777) (lf 3473755)) (node (lf 10805813393) (lf 99739700883462732043010058) (lf 59930564976683) (lf 100065222246416))) (node (node (node (lf 5033385995) (lf 16107552880) (lf 5033385995) (lf 5033385995)) (lf 1062952877763674252) (lf 63228026183699) (lf 136905573990584)) (node (node (lf 14161436819) (lf 16242221170) (lf 14161436819) (lf 14161436819)) (lf 66524279136309) (lf 14564384921) (lf 3408183)) (node (lf 6107389979) (lf 1876173) (lf 827491) (lf 3211625)) (node (lf 1482915) (lf 6241755211) (lf 7315742797) (lf 100065759117336))) (node (node (node (lf 95118293049483) (lf 113262180548666) (lf 95118293049483) (lf 95118293049483)) (lf 63225610002451) (lf 1089990970954113170) (lf 1711438234393477180)) (node (lf 47832447000599) (lf 16711622837) (lf 12765570287955624935450) (lf 3195205)) (node (lf 85837127663781805736280084) (lf 118210990497927) (lf 128108608413863) (lf 3391859)) (node (lf 100616656707719) (lf 8707854109071898132620) (lf 13577380161131920359472) (lf 100066027552796)))) (node (node (node (node (lf 1543626759) (lf 13825064995) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 1712209) (lf 16309313715)) (node (node (lf 44531361882121) (lf 119860592590926) (lf 44531361882121) (lf 44531361882121)) (lf 4094107701) (lf 12617996333166656897094) (lf 3391755)) (node (lf 84628054144109948558278664) (lf 4094124077) (lf 14832803997) (lf 3227987)) (node (lf 1288081172622163982) (lf 15638143177) (lf 132506789404841) (lf 3539325))) (node (node (node (lf 13745036271623) (lf 16643981347) (lf 13745036271623) (lf 13745036271623)) (lf 8633913990596238000266) (lf 14027432081) (lf 1103514964915290292)) (node (node (lf 5570224147) (lf 14630559834) (lf 5570224147) (lf 5570224147)) (lf 1396146674501730326) (lf 48934106603545) (lf 3309861)) (node (lf 7969822190145161560200) (lf 1540256) (lf 14497218720) (lf 3318163)) (node (lf 1319065) (lf 129206509478091) (lf 1630362445917274154) (lf 117657408552976))) (node (node (node (lf 11476770955) (lf 12214362166) (lf 11476770955) (lf 11476770955)) (lf 96218677297294) (lf 120410953392339) (lf 1990875)) (node (node (lf 46731190542357) (lf 131956831289446) (lf 46731190542357) (lf 46731190542357)) (lf 66524279119897) (lf 16711885013) (lf 3522871)) (node (lf 102814874558603) (lf 47834058006599) (lf 1876195) (lf 3441003)) (node (lf 1482925) (lf 5436448781) (lf 110016382146554406048989228) (lf 117657945423896))) (node (node (node (lf 918820095555379338) (lf 15369453626) (lf 918820095555379338) (lf 918820095555379338)) (lf 102816619602099) (lf 7852433491) (lf 1056889)) (node (lf 5838659591) (lf 9150418326558640242840) (lf 14832853195) (lf 3342661)) (node (lf 103914654638229) (lf 963883583378350214) (lf 1044962122311188646) (lf 3539315)) (node (lf 127005338427527) (lf 52232104534087) (lf 16175169744) (lf 117658213859356)))) (node (node (node (node (lf 4764917767) (lf 14630469667) (lf 4764917767) (lf 4764917767)) (lf 58827831877675) (lf 62127843434513) (lf 8121131123)) (node (node (lf 88520417992841) (lf 128656685744206) (lf 88520417992841) (lf 88520417992841)) (lf 16443154611) (lf 119311441748167) (lf 3244315)) (node (lf 101715094462613) (lf 11658617006051033448476) (lf 6376087631) (lf 3408215)) (node (lf 2214830105) (lf 1663051) (lf 136905372803241) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 1425475) (lf 110511187435657) (lf 110511187435657)) (lf 3020251149) (lf 8855378520966094717072) (lf 13872528070710125199416)) (node (node (lf 10134659219) (lf 131956025983066) (lf 10134659219) (lf 10134659219)) (lf 101717107859607) (lf 66526426865689) (lf 3162411)) (node (lf 3959660571) (lf 680003) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 417827) (lf 120410416439435) (lf 130307900137643) (lf 128652524994576))) (node (node (node (lf 13624270987) (lf 12214640694) (lf 13624270987) (lf 13624270987)) (lf 62125695672337) (lf 120410819158163) (lf 1794235)) (node (node (lf 117108525670547) (lf 133056611369066) (lf 117108525670547) (lf 117108525670547)) (lf 101717107974297) (lf 16711884953) (lf 3440955)) (node (lf 837755303000948874) (lf 56630151012359) (lf 1892455) (lf 3285391)) (node (lf 1368103) (lf 15906480331) (lf 132507057627309) (lf 126454038577176))) (node (node (node (lf 1140973575) (lf 133053390143546) (lf 1140973575) (lf 1140973575)) (lf 102816619585683) (lf 14832804051) (lf 3187075)) (node (lf 118209782161559) (lf 1414163272303001642) (lf 6241869909) (lf 3162443)) (node (lf 6936696433977169445004) (lf 5436416071) (lf 1908841) (lf 3408249)) (node (lf 8486322021408760414342) (lf 12322848423588720590862) (lf 64329148555347) (lf 126454307012636))))) (node (node (node (node (node (lf 1204359) (lf 1425443) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 113813078204559) (lf 1666395641519685682)) (node (node (lf 96216999387271) (lf 1876035) (lf 96216999387271) (lf 96216999387271)) (lf 8929043885775664726162) (lf 16443482325) (lf 3350935)) (node (lf 963870386017198226) (lf 12685107379) (lf 6241755165) (lf 3457359)) (node (lf 8117414157133615890572) (lf 14027399367) (lf 66527500754985) (lf 3187075))) (node (node (node (lf 10134610055) (lf 15436374118) (lf 10134610055) (lf 10134610055)) (lf 96218878664843) (lf 132505178595533) (lf 8121131061)) (node (node (lf 936836693155233932) (lf 14362124374) (lf 936836693155233932) (lf 936836693155233932)) (lf 16443220149) (lf 972895731106496662) (lf 3440927)) (node (lf 119309428007061) (lf 12685058205) (lf 14832836817) (lf 3277145)) (node (lf 10805813401) (lf 50033081278475) (lf 9150666052578913616040) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 1876142) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 63228026216531) (lf 136904835801273)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 101167352037526) (lf 119311441764505) (lf 3277107)) (node (lf 6107127827) (lf 1745097) (lf 1089997568963535010) (lf 3457383)) (node (lf 1859747) (lf 1053962173263995018) (lf 1941613) (lf 10200834072))) (node (node (node (lf 15944059559947) (lf 133053121708086) (lf 15944059559947) (lf 15944059559947)) (lf 63225610018867) (lf 981902380739747986) (lf 1711438234930479196)) (node (lf 1677910023) (lf 101717107875993) (lf 50033349713947) (lf 3350935)) (node (lf 51129505521691) (lf 127007486189767) (lf 1612345298024710182) (lf 3482023)) (node (lf 100617059377319) (lf 15906611405) (lf 13577380161132188991568) (lf 10469269532)))) (node (node (node (node (lf 1335443) (lf 12482723875) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 114363102478478) (lf 16443662515)) (node (node (lf 783705509597364358) (lf 16241279043) (lf 783705509597364358) (lf 783705509597364358)) (lf 4094074931) (lf 48934106587207) (lf 3547567)) (node (lf 48929945346069) (lf 846779546229620890) (lf 14832853149) (lf 3211601)) (node (lf 1288047087359016974) (lf 14564335817) (lf 108807751488355205353373736) (lf 3416479))) (node (node (node (lf 13355901063) (lf 16107462768) (lf 13355901063) (lf 13355901063)) (lf 129204361715851) (lf 16174948559) (lf 134706483601589)) (node (node (lf 5570207763) (lf 131955757547606) (lf 5570207763) (lf 5570207763)) (lf 30239992635415) (lf 118211594469526) (lf 3178789)) (node (lf 7969714099905612644488) (lf 12617973920) (lf 14765719760) (lf 3490139)) (node (lf 1319069) (lf 99740291179273090748661770) (lf 58830516477995) (lf 102264245534736))) (node (node (node (lf 5033517067) (lf 16241770610) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 102157552558725185994768402) (lf 136904768684216)) (node (node (lf 7748434236364146507923) (lf 16643981413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 31339772715033) (lf 136903762043081) (lf 3424567)) (node (lf 85232590957988797898440714) (lf 1876181) (lf 860261) (lf 3342697)) (node (lf 1417385) (lf 7315497035) (lf 7315742765) (lf 102264782405656))) (node (node (node (lf 112710479126669) (lf 117660227125306) (lf 112710479126669) (lf 112710479126669)) (lf 63225878437907) (lf 1744981) (lf 1711431637323710524)) (node (lf 3691175955) (lf 12416524441) (lf 12765570287405265141786) (lf 3227973)) (node (lf 85837127663781805736280076) (lf 127008023109831) (lf 127008828350631) (lf 3424627)) (node (lf 127005875314855) (lf 1695823) (lf 132507057856721) (lf 102265050841116)))) (node (node (node (node (lf 2617368583) (lf 13825761358) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 62127843434573) (lf 16309182643)) (node (node (lf 82208726765350394861289480) (lf 13825253454) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7852204085) (lf 12617996333166656897046) (lf 3457297)) (node (lf 84628054252200188107210772) (lf 4094124061) (lf 14832738461) (lf 3277139)) (node (lf 1288081172622131214) (lf 14564270217) (lf 136904835915977) (lf 3359103))) (node (node (node (lf 22541666230281) (lf 16644333688) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 16174948553) (lf 1117027413064843444)) (node (node (lf 3422773267) (lf 15369715802) (lf 3422773267) (lf 3422773267)) (lf 1396146124410372118) (lf 66526426882121) (lf 3326245)) (node (lf 1269787) (lf 1507488) (lf 120960776274080) (lf 3514795)) (node (lf 1319057) (lf 113813212455051) (lf 1630361895557480490) (lf 119856431841296))) (node (node (node (lf 13624254603) (lf 113261912113206) (lf 13624254603) (lf 13624254603)) (lf 11745443982) (lf 133605092925651) (lf 1990843)) (node (node (lf 86321931657363) (lf 133056342933606) (lf 86321931657363) (lf 86321931657363)) (lf 66524279021593) (lf 14564368537) (lf 3211577)) (node (lf 120407060603019) (lf 56630151028807) (lf 1908965) (lf 3457387)) (node (lf 1876141) (lf 7315628109) (lf 132507057873101) (lf 119856968712216))) (node (node (node (lf 918828891648401546) (lf 126456320278586) (lf 918828891648401546) (lf 918828891648401546)) (lf 100617462112403) (lf 5973385237) (lf 1056881)) (node (lf 5838921751) (lf 1531963) (lf 14698569931) (lf 3211591)) (node (lf 121506572181645) (lf 1035941177416278150) (lf 1044962122311188646) (lf 3309941)) (node (lf 127005875298439) (lf 43435743043599) (lf 16175136976) (lf 119857237147676)))) (node (node (node (node (lf 4765048839) (lf 14631067738) (lf 4765048839) (lf 4765048839)) (lf 58827831861259) (lf 62127843418129) (lf 66528306159669)) (node (node (lf 114908697059465) (lf 131955220676686) (lf 114908697059465) (lf 114908697059465)) (lf 12685090997) (lf 119311441748119) (lf 3391773)) (node (lf 101715631349911) (lf 12685107381) (lf 778331) (lf 3424599)) (node (lf 2214830097) (lf 50033081294923) (lf 132506789159081) (lf 3473791))) (node (node (node (lf 756688309946753158) (lf 13825851470) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094042157) (lf 1728595) (lf 13872528070710125068344)) (node (node (lf 10403094675) (lf 133055537627226) (lf 10403094675) (lf 10403094675)) (lf 100617327796375) (lf 66526426767385) (lf 3244331)) (node (lf 6107144219) (lf 811075) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 811043) (lf 129206509461643) (lf 15772442827) (lf 131951059927056))) (node (node (node (lf 11476885643) (lf 15369420854) (lf 11476885643) (lf 11476885643)) (lf 62125695639569) (lf 133605361377491) (lf 133056612221114)) (node (node (lf 117108525703317) (lf 136355146301546) (lf 117108525703317) (lf 117108525703317)) (lf 136901614297269) (lf 9150562459341049888920) (lf 3473723)) (node (lf 981886983818403986) (lf 98530627489893313900199942) (lf 57731273252903) (lf 3375473)) (node (lf 56628540153895) (lf 13758980237) (lf 1080994218402152620) (lf 128653061865496))) (node (node (node (lf 5301739535) (lf 136351925076026) (lf 5301739535) (lf 5301739535)) (lf 133603213631667) (lf 16443416787) (lf 3227907)) (node (lf 118209782145171) (lf 1414163272303001626) (lf 6241869901) (lf 3244363)) (node (lf 8117288054694580748428) (lf 7047028807) (lf 66528037642343) (lf 3424633)) (node (lf 1384489) (lf 12322848423038629232654) (lf 64329148424243) (lf 128653330300956))))) (node (node (node (node (node (lf 1335431) (lf 1425571) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 114363102478534) (lf 1666395090623021106)) (node (node (lf 113811198713999) (lf 15435874371) (lf 113811198713999) (lf 113811198713999)) (lf 8929061900174174208146) (lf 14832803989) (lf 3449251)) (node (lf 963870386017198214) (lf 12685107371) (lf 12839352759550854397980) (lf 3490127)) (node (lf 2214813711) (lf 14564270279) (lf 66528037642313) (lf 3219847))) (node (node (node (lf 11208351879) (lf 15704342563) (lf 11208351879) (lf 11208351879)) (lf 129204361732267) (lf 114912858316945) (lf 112434528969722038816768052)) (node (node (lf 936836693155233928) (lf 15369683030) (lf 936836693155233928) (lf 936836693155233928)) (lf 9002857885867424759956) (lf 118761685926038) (lf 3473695)) (node (lf 101715631349897) (lf 12684992669) (lf 14832836769) (lf 3359067)) (node (lf 10805813401) (lf 58829174300683) (lf 1925227) (lf 10939924496))) (node (node (node (lf 5033287691) (lf 15436464230) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 50033618214931) (lf 136905574121688)) (node (node (lf 12013756563) (lf 16108003440) (lf 12013756563) (lf 12013756563)) (lf 100617260679318) (lf 14564384969) (lf 3309875)) (node (lf 3959644171) (lf 1876169) (lf 1089999767986790562) (lf 3506535)) (node (lf 10773348927599370633250) (lf 1679437) (lf 7584194667) (lf 10939990040))) (node (node (node (lf 24740957921293) (lf 136351656640566) (lf 24740957921293) (lf 24740957921293)) (lf 63225878454323) (lf 1089988771796639890) (lf 1711438234930479164)) (node (lf 3691192343) (lf 136901614297257) (lf 12765570287955625001034) (lf 3547567)) (node (lf 85835946946058649289785356) (lf 113812943986823) (lf 128108608643271) (lf 3539313)) (node (lf 96218610196615) (lf 14832738445) (lf 13577380161132188991536) (lf 10940022812)))) (node (node (node (node (lf 89070240874630) (lf 12483584058) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 114363102445710) (lf 134706483585203)) (node (node (lf 927820697673220230) (lf 16643981379) (lf 927820697673220230) (lf 927820697673220230)) (lf 3557187605) (lf 48934106488855) (lf 3383707)) (node (lf 48932092846101) (lf 1548349) (lf 121510733455517) (lf 3244369)) (node (lf 10551960966120767406094) (lf 15638077641) (lf 136905372803303) (lf 3441021))) (node (node (node (lf 13356032135) (lf 16241279011) (lf 13356032135) (lf 13356032135)) (lf 8633913991695816810658) (lf 14027448465) (lf 136905641074869)) (node (node (lf 1812127763) (lf 133055269191766) (lf 1812127763) (lf 1812127763)) (lf 1396146674501828646) (lf 1777753) (lf 3195173)) (node (lf 7969822190145161576596) (lf 1540280) (lf 14765719712) (lf 3539291)) (node (lf 10805780625) (lf 99740291233316286277107722) (lf 1630362445917470794) (lf 9664225296))) (node (node (node (lf 80396297311661228071944203) (lf 16644423800) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 96218677297294) (lf 102158438002440724053245970) (lf 1121530463204868280)) (node (node (lf 15944596496403) (lf 16644874360) (lf 15944596496403) (lf 15944596496403)) (lf 66524279136297) (lf 119311441666201) (lf 3473719)) (node (lf 102814874558611) (lf 125358554317000) (lf 893029) (lf 3359083)) (node (lf 1482921) (lf 6241787981) (lf 7584194637) (lf 10201096216))) (node (node (node (lf 112711552966797) (lf 119859250413626) (lf 112711552966797) (lf 112711552966797)) (lf 92484965266054652776169490) (lf 5973385299) (lf 1056863)) (node (lf 5838659603) (lf 16711622825) (lf 121510733439179) (lf 3260741)) (node (lf 88521223397517) (lf 118211393151111) (lf 127558852821190) (lf 3473779)) (node (lf 100617059360903) (lf 44535523139655) (lf 132506990739664) (lf 10469531676)))) (node (node (node (node (lf 4764852231) (lf 14362001443) (lf 4764852231) (lf 4764852231)) (lf 1044936279962468488) (lf 44535523155985) (lf 1099011914909499570)) (node (node (lf 88520417992845) (lf 15369617486) (lf 88520417992845) (lf 88520417992845)) (lf 12416622771) (lf 12617996333166656798742) (lf 3375385)) (node (lf 84628054252200188107210760) (lf 4094074909) (lf 995415378645057692) (lf 3342675)) (node (lf 1288081172219478030) (lf 15638012041) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 12215238710) (lf 40133852274697) (lf 40133852274697)) (lf 3288703019) (lf 14027399313) (lf 2039929)) (node (node (lf 5570256915) (lf 126458467762266) (lf 5570256915) (lf 5570256915)) (lf 101717107957927) (lf 48934106505241) (lf 3260711)) (node (lf 1946378259) (lf 581699) (lf 1859683) (lf 3162467)) (node (lf 319523) (lf 120410282221707) (lf 130307900334251) (lf 15369109520))) (node (node (node (lf 10403045515) (lf 117659958689846) (lf 10403045515) (lf 10403045515)) (lf 11745411214) (lf 118211795902611) (lf 1925339)) (node (node (lf 99516071190675) (lf 136354877866086) (lf 99516071190675) (lf 99516071190675)) (lf 11511025036863824265240) (lf 16711885001) (lf 3359035)) (node (lf 120409073868947) (lf 56630687948871) (lf 1941733) (lf 3539307)) (node (lf 1876149) (lf 14027432139) (lf 132507057873069) (lf 10201374744))) (node (node (node (lf 918828892453707914) (lf 128655343566906) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602945179827) (lf 7852499029) (lf 8658034801)) (node (lf 118207768879251) (lf 33539064487963) (lf 990912328639266970) (lf 3293511)) (node (lf 121508719730837) (lf 1035945575462789254) (lf 127558852591782) (lf 3252619)) (node (lf 6715398561535624495238) (lf 12322848423588720623686) (lf 132506990739664) (lf 10469810204)))) (node (node (node (node (lf 79187223900077411688054791) (lf 1876003) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10994520700901422022666) (lf 62127843385361) (lf 7852679253)) (node (node (lf 114909770817679) (lf 133054732320846) (lf 114909770817679) (lf 114909770817679)) (lf 12416622741) (lf 119311441649815) (lf 3522845)) (node (lf 119307817394327) (lf 12685107373) (lf 6376054863) (lf 3473751)) (node (lf 2214797329) (lf 58829174317131) (lf 136904835670185) (lf 3506559))) (node (node (node (lf 900812294115631238) (lf 14362722390) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 50033618231379) (lf 13872528070709319761976)) (node (node (lf 12013707411) (lf 136354072559706) (lf 12013707411) (lf 12013707411)) (lf 828762948696850582) (lf 12691900403601495457864) (lf 3309867)) (node (lf 50029725442067) (lf 696393) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 1368227) (lf 1053962173398221003) (lf 15772442795) (lf 133050571571216))) (node (node (node (lf 13624369291) (lf 126456051843126) (lf 13624369291) (lf 13624369291)) (lf 1369121227708629008) (lf 120410953375891) (lf 8657805373)) (node (node (lf 954862087250813074) (lf 133057014022256) (lf 954862087250813074) (lf 954862087250813074)) (lf 12416639145) (lf 1794139) (lf 3506491)) (node (lf 981886983818403978) (lf 98531217785703672605851654) (lf 1612345848116297798) (lf 3408241)) (node (lf 56628540137479) (lf 14832771277) (lf 1067481769849749676) (lf 131951596797976))) (node (node (node (lf 5301723147) (lf 13825065027) (lf 5301723147) (lf 5301723147)) (lf 133602945163411) (lf 14832836821) (lf 3260675)) (node (lf 118209782145159) (lf 1414163272302936090) (lf 51133398229021) (lf 3342667)) (node (lf 8117414157133615939732) (lf 5973352521) (lf 62129454243913) (lf 3449251)) (node (lf 3288670247) (lf 114912858300615) (lf 63228563054643) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x157a472c45d0945 0x1582473c337067a 0xd3a474c1b7037a 0xe1420648eb871a) (w 0x1e5c39f48ed8822 0x23c63cb86a091df 0x1032479c0590119 0x1a92213c087084e)) (q (w 0x1df247ac7430efe 0x1dfc3b048f78efe 0x1a343c148f98efa 0x15ba47dc6ab0c7a) (w 0x133c1a748fd8a82 0x23fe2be8638899f 0x240645b814b10e9 0x240e34787950ce1))) (q (q (w 0x18f2482c7970ef1 0x1e523bec6870efa 0x23bc3bc49078f2e 0x15f447f855f1213) (w 0x1b5e3cb86d69217 0x71c37887330d65 0x1a243a2490d8682 0x1e04488c565121f)) (q (w 0x241e48387789227 0x245e47f89158ce2 0x1b2248cc7790c75 0x83c2d246c9920a) (w 0x246e012840e920b 0x103c48ec3d711d5 0x24863cb875c923f 0x1a3435547958f2a)))) (q (q (q (w 0x24963cf86709247 0x249e338868d0f41 0x38c16146ab8d56 0x24ae07c84aa9253) (w 0x1042496c14b0325 0xdb445b491f923e 0x15ac2d1492f9146 0xed420349318712)) (q (w 0x24d615086349267 0x19cc31283110ccd 0x17d41f085f0926f 0xe141c684aa9273) (w 0x1794490873e9277 0x18fc47c85e68e7f 0x24f633985c70afa 0x14ba49fc2970501))) (q (q (w 0x163c2f849418366 0x247623c891c9287 0xd0439887770dd9 0x7c42b845078a0e) (w 0x251621685328e63 0x1e224a3c819001d 0x1d94382468f8d1e 0xbc426d864e9293)) (q (w 0x193e2aa8559119e 0x1c1a4a5c4350a65 0x1a1c36647078e6a 0x1a8634786a08d0f) (w 0x1b7a366c7970e4d 0x1e3436c47278d16 0x1cb24a6c6a30db3 0x207400747278e4e))))) (q (q (q (q (w 0x253e3668788903b 0xd3a407c80f001d 0xdb420349518852 0x2546285895092a7) (w 0x1b4a3cdc79b0ce1 0x13142674927924e 0x25560f88250899f 0x5760af800902b9)) (q (w 0x22420afc423069d 0x3a4abc5230a42 0x632410c34f1042 0x1a2c36848fb91f6) (w 0x256635482b30da3 0x1a9438ec77f0e39 0x1c624aec49712b7 0x257e3bc87198f2e))) (q (q (w 0x3a4b0c6870d49 0x1d943ce480b9016 0x896112825492c7 0x1e2a4b2c1f1058d) (w 0x1a2c35449678f1a 0x1aa64ae818e8d17 0x2066453881903b1 0x1ad24b4c6e90681)) (q (w 0x129a342c1c70d0a 0x70c16346b588be 0x8ac128496b837e 0x25be36c86ca92db) (w 0x1e5c380497185fa 0x25d63c6872892e7 0x25840c649778e36 0x25ee4a486a692f3)))) (q (q (q (w 0x164c2bb497d87f6 0x19d43ef497f83d2 0x260e0d983349303 0x5dc070498585c2) (w 0x20fa4c3c2a3090e 0x16c04649898a42 0x229a4c5c40f080e 0xf641a7498d8a42)) (q (w 0x6524c7c531080e 0x264e41f899192ba 0x261a4c7c423131d 0x57403140bb8176) (w 0x20f24c3c3d90a16 0x147445149958a46 0x7c42bb49978a42 0x17cc12282509333))) (q (q (w 0x147445f499b885a 0x267e2be8562933b 0x22c24d0c5231141 0x201c00749a38a42) (w 0x25ae4b5800e900f 0x95240ac815001d 0x269e04489a58452 0xecc11385d90b85)) (q (w 0x26a622b84a68bb3 0x6fc0fc44c5898a 0x17c41c785a283f3 0x79412b49ab8be6) (w 0x21d409d87fa935b 0x1e7e39a879e935f 0x19224d8c6ab0329 0x17d24d9c5550ab2)))))) (q (q (q (q (q (w 0x26de1c689b58726 0x17823b1c6890ec5 0x1d3a4dcc55707c2 0x26ee3bc874f8f2e) (w 0x26f62f288f90c7d 0x26fe0e681d305e5 0xf123b6c77f0ed9 0x2706207841107ae)) (q (w 0x270e02980590145 0x17c23cbc7970ed1 0x1e5c3ae49c58b8a 0x27263c686ca938f) (w 0xca2347c68f0ed1 0x155c2ef4769853a 0x171c2be89bc9397 0x259c3bd49bd8cde))) (q (q (w 0x273e31d8665139b 0x1ab44e8c7850cf1 0x1daa4e9c1c70002 0x1e5c3bc49d58f1a) (w 0x1dac3c6874093af 0x27661cd85ae8ed7 0x19e633d86790001 0x1e3a33dc38506ed)) (q (w 0xc7c197477d8efa 0x1d7e4b3875e93b7 0xad24eec61b0c09 0x18fa4efc2fb12de) (w 0x10324f0c2b30d92 0x26f233dc4110cf6 0xca419749bd85a2 0x27960e681cf13c7)))) (q (q (q (w 0x1b824f3c42b069d 0x186c334468d8d1a 0x27a618a87f48dc3 0x15124f5c3150cd1) (w 0x1e222a2c1c50aa6 0x1a2436749ed8dae 0x1b3e2be863e8d13 0x952380c9210e01)) (q (w 0x25bc15749218456 0x27be134860692df 0xb4407389790561 0x133c07b84a493e3) (w 0x1d563b2875493e7 0x90412a46dd8dba 0x1a26344874493eb 0x1d424fbc26905f9))) (q (q (w 0x1b742d847518f1a 0xb7c19746dd85fe 0x27ee2e285ee93f3 0x1ba4388c7850e21) (w 0x1bea226c341089a 0x14244a846fb8f0a 0x27f6297853312a3 0x2a24ffc42d0a59)) (q (w 0xe2410b4a01872a 0x19bc36742178716 0x280e2e3866a8d9f 0xd3a502c2610585) (w 0x12b425383630982 0x129c1c38374940f 0xd8c2554a09895a 0xffc2554a0b898e))))) (q (q (q (q (w 0xd3c23c847b0a5a 0x17a2506ca0b140e 0x1dfc3a14a0f8b8e 0x28461b684108e87) (w 0x12b2509c50b069d 0xd3a50ac02b005e 0x24ec2538a1788fe 0xd8c2034a1987be)) (q (w 0x247648e84aa9437 0x287626084c7069d 0x17ca50fc36f0959 0x135c1a74a21885a) (w 0x27264e487289447 0xf642778a1d0949 0x289e23d834e944b 0x191c32682a10c65))) (q (q (w 0x28ae2848a129453 0x1682516c4b90c79 0x28be323864b0426 0x57a518c7550b65) (w 0x924199415f8852 0x101a4dcc9b91467 0x8340fc4a35885a 0x3a51bc2c70586)) (q (w 0xa7419947c78f8e 0x27443744a39866a 0xcc374c3410002 0x45c06980cf006e) (w 0xcc24e8c1a1022a 0x28ee49f82810532 0x1ae035832702f5 0x14ba51ec3210a2d)))) (q (q (q (w 0x20f251fc4a708f6 0x10d41a74a418a36 0x191c2ac8a289487 0x14cc1ef852e948b) (w 0xd0c1a484dd148f 0x14c41c6852e9493 0x228c0a087f29497 0x20fc28c8840949b)) (q (w 0x85e10b8376949f 0x19bc2e385010cd5 0x150e2a9854294a3 0x24aa529c45d094d) (w 0xee420344cf899e 0x148407481909257 0x295e2b6854494ab 0x14c252cc78d0d45))) (q (q (w 0x18f252dc1b50866 0x186c483c671120e 0x297e4ba879894bb 0xac2530c67109ce) (w 0x111413484e91392 0xe741d286e89393 0x29544a682fe94c7 0x13242534a658276)) (q (w 0xac44b0819494cf 0x14bc0d5843a94d3 0x29ae1a483450a5a 0x16ba2efc3e50bbd) (w 0xe2c0204a6d8b8e 0x17d21c5c2110046 0x52c0c84a6f8b1e 0x29ce0d2833094e3))))))) (q (q (q (q (q (q (w 0x29c4394ca590e51 0x1ba252cc14b09d6 0xd3a53ac447087e 0x17d253bc4d909aa) (w 0x134c5114a798af6 0x290e2188a429447 0x29ee1d1813d09d5 0x29f632b865108d1)) (q (w 0x1f0a53fc13b0321 0x102540c7a3033a 0x10605480a50042 0x262a052c36d0959) (w 0x1032541c40f004e 0x1dc202fc05f00ae 0x2a1639686010e6a 0xac2543c211007d))) (q (q (w 0x1b443904927924e 0x2a263ce86708da3 0xff4545c7050eca 0x2a3e3558190951b) (w 0x6444b0c9610561 0x2a4e03e89b09523 0x2a5624a895b0329 0x3d44aec95d0321)) (q (w 0x7b42c98570952f 0x19c43cf87209533 0x19c254dc4970f3f 0xc845394a9d8f32) (w 0x1e2c3c68798953f 0x19943ccc6710f17 0x1bce37983409543 0x1d1254dc0f51535)))) (q (q (q (w 0x157c3a2c67112c6 0x2a8e209852c92c7 0x191a39fc73f0abd 0x1cd43904aa58bda) (w 0x19c43c5866a8e43 0x2a9e34687a08f17 0x1792554c6710602 0x15f4555c8ff11f2)) (q (w 0x1b4a556c8471096 0xb4449346d38dce 0xc543f44aaf81d6 0x2ace20985e49563) (w 0x129a55ac3150f15 0x101a55bc4a3005a 0x18ea55cc40d0052 0xc5417e4abb8592))) (q (q (w 0x2afe1648334957b 0x2ae2560c2130669 0x6cc1984ac3885a 0x2adc1ba84a2958b) (w 0x2b2625784a2958f 0x2b2e2038ab906ed 0x14b2566c4c9145d 0x12bc2964acf8992)) (q (w 0x2b4e253883e95a3 0xb04161802b03f1 0x2b5e23e8a2e95ab 0x14b256cc0f50321) (w 0x2b5a56dc3e507c2 0x19c256bc34f1446 0x15f42af47958f2a 0x2b7e06282c295bb))))) (q (q (q (q (w 0x165c2b8820d0c99 0x1bb6376834095c3 0x2b8e2f2875f0cc9 0x15bc2b8802f06e5) (w 0x15e2573c57b15cb 0x191a482c56f120a 0x6cc3e44ae98b1e 0x2bb641b82d115d7)) (q (w 0xb12577c39b1595 0xbc419a4af185c6 0x2bd610785a095e7 0x6ac3d44af78c9a) (w 0x104c20d853115f3 0x125c07487c895f7 0x13aa57ec4af09b6 0x2be429a4aff8296))) (q (q (w 0xd0257cc4130836 0x8142c646f18de2 0x2b1a102c55f0aca 0x1cd4396458d8992) (w 0x1cd655386708e5b 0x212a553c0f50561 0x2baa580c847122e 0x2c0e5808aeb8972)) (q (w 0xbf2582c1b50875 0x7344d547358e6a 0x2c26187832e960f 0x13a2585ca8b07ed) (w 0x14ca52fc67114be 0xfda586c53108fe 0xdb42514b0f86ae 0x2c4e2c785ee9623)))) (q (q (q (w 0x64a58ac1b50f51 0x2c6609e8b1780fa 0x12ac382835107f5 0x26c43ce80e30eca) (w 0x64a382c07d0ce2 0x29523cec07d12fa 0x1f43d4497d8336 0x2c76171864a9637)) (q (w 0xa1a2a1c1c50a85 0x6fc0fb42878386 0x18c62ac863083ef 0x151a319c5590c65) (w 0x70c1424547838a 0x8be0e0822e850b 0x8c2119c1c10465 0x6fc0fd42318382))) (q (q (w 0x24c62aa893083f7 0xa02141c1c30505 0x156449a42818386 0x18d62ac8634926b) (w 0x16922d0c5550b41 0x155c2f045a58aaa 0x17762ab85dc8bc3 0x24fa2d1c5550b45)) (q (w 0x6e4110493f8386 0x23fe33b88fe8443 0xeba1b0c33706c1 0xce41d643af8672) (w 0xeae19c83aa875b 0x189a2c5c54d0b15 0x6ec13846278aa2 0x9be0dd826e84e3)))))) (q (q (q (q (q (w 0x174a0f0c1b703c1 0xcec22845d38a9e 0x113e19d844e88a3 0x78a10fc1b9043d) (w 0xcdc1af41e3836e 0xd7619b835c86bf 0x14ea29ec1bd0a79 0x6f429f453b837a)) (q (w 0x131607b84c48a7f 0x242a538c51d14e1 0x70c51d490b8cee 0x29ae2898a6a9477) (w 0x298a4c3c515130d 0xcec53a4a638672 0x1e76291879c94eb 0x2bf24c7c343131d))) (q (q (w 0x26244c94afd8a42 0x2c7e0cf8a709327 0x2340c6810001 0x19f400046838d06) (w 0x633f80008cfb 0x13a00fc691003d 0x1ab40e3404f8d26 0x1a4635781c68cff)) (q (w 0x71a349c6b1038d 0x1bac1a041c78d66 0xd0637783408d5b 0x1a72338c7a10ce1) (w 0x1e34027469d8f1a 0x1a663bf8698809f 0x1a5200fc77f003d 0x1b9c34f46958eca)))) (q (q (q (w 0x1abe3c287368d3f 0x1a42358c7850d75 0x1e1c35646918f0e 0x1ace3bb87388d5b) (w 0x19f235dc7770e25 0x1ddc349467d8eee 0x1b9e3bb86ec8d27 0x235bc75b0d6d)) (q (w 0x1d6c1a040018eb6 0x1bae39986f68683 0x1bc2340c7330d01 0x1b9436046ed8e66) (w 0x1b8e37286e28d83 0x3a341c6e50d05 0x72c00741bf837e 0x7160e2800e8397))) (q (q (w 0x3a0e0c1c1001d 0x72400741c38386 0x1b96408800e8393 0x3a377c825001d) (w 0x20b400746f19062 0x1c4e3f3800e8def 0x3a399c835001d 0x1e9c00747379052)) (q (w 0x1e00381d8801f 0x762005c00b03b1 0xcf429e400d801a 0x14ee19e853a83b3) (w 0x76229ec33d0a7d 0x152c29d41d98a96 0x14f62a5853c8a77 0x24c229fc5530a8d))))) (q (q (q (q (w 0x148456c4547841e 0x1d6e28e8a588e73 0x29923b2c3e7130d 0x148454d47778336) (w 0x1e161a5898e8eff 0x1bb23c3c5191391 0x101a3c6c4b50962 0x62c1fe47a186a2)) (q (w 0x1c744a484ed0932 0x2a743cd8a8912ea 0x1e9e1d18b0e8317 0x21242be85c70bc9) (w 0x2b5c42787e78ca2 0x25d438148119096 0x50418a8734904b 0x20a613085130fd2))) (q (q (w 0x6b43f4814114a9 0x14c426a81990f92 0x20b63f384130a5a 0x10b4418c7a71079) (w 0x168c2fa48358826 0x17cc498c9cb039a 0x20b44258835130f 0x24944a487630d16)) (q (w 0xd3c42788291512 0x19444248841108a 0x211c41f8a4f1072 0x20b60a08abc9053) (w 0x20d429685130fd2 0x2a2454e89490db2 0x293c41484d3145e 0x21141a78847107e)))) (q (q (q (w 0x98432888491082 0x171451048299072 0x1e24528866b1096 0xbf436c86d7153a) (w 0x144c3f48141062a 0x248c58f498f89f2 0x1ea43e487e70ece 0x104c21781191096)) (q (w 0x14b4297848913fe 0x1944424884f131e 0x4660718261108e 0x46432582b9127d) (w 0x13042538ac70186 0x2104422834f1052 0x150c32a88390c2e 0x25c415841198ca2))) (q (q (w 0x1fa40758141062a 0x12242538513107e 0x24fc3e480bf0186 0xb8c17882c9106e) (w 0x19cc42784d30c96 0x195413088390232 0x21141a785430c2e 0x2c0a05fc6511082)) (q (w 0x293c5448949106a 0x211c2978841107e 0x240a08cc52d0ce6 0x17943ae88298a3a) (w 0x27fc425857d0b8e 0x19cc2098119158e 0x18a4242884f0a5a 0x211c05f86190902)))))))) (q (q (q (q (q (q (q (w 0x21244208845069e 0x20d440840bf8ca2 0x212454489490ec6 0xd3c22a883f0ca2) (w 0x4662098847108a 0x1404408c1ad0fd1 0x1c0c1d1897509ce 0x2b5c4ff8835107a)) (q (w 0x14bc08c8673109e 0x212442088470a5a 0x11e423d843d0ca2 0x2fc22a8a4f107e) (w 0x2fe3298845069e 0x46600580070385 0x69c3e4814b14a9 0x1f9c425498f8332))) (q (q (w 0x14c43f3c4130862 0x1b6441687e90a2a 0x14745448a9d0ec6 0x20b440849c984c2) (w 0x1474528ca9d0db2 0x195413088391392 0x210405f85430c2e 0x20f24e4c8470ca2)) (q (w 0x1e41cd83a30812 0x10260a5819309da 0x145427481410fd1 0xd442044a5989f2) (w 0x12bc0cc883f0926 0x299424d840894cb 0x2964298852d0332 0x1a2c390872d0fce)))) (q (q (q (w 0x212454489250ec6 0x147421e884f0ca2 0x213c4e486551072 0x102642080bf108e) (w 0x14b43f3c3e50be5 0x28bc532c4311393 0x108c4184a9b908a 0x263c29888318826)) (q (w 0x1b6441687e90a2a 0x249454e89490d16 0x132441f8a4f1512 0x195413088391536) (w 0x2fc2a188470c2e 0x102432888491082 0x2b5e4ba8a9c957b 0x2fa530c3a314c1))) (q (q (w 0x28dc41b4ad99536 0x2494390849501d6 0x1f2400280c50196 0x136c41f8a4f08ca) (w 0x10f456c84af0992 0x2fc1a48409157a 0x2af621887e68813 0x504416894d14a9)) (q (w 0x14c40cc81ad0fd2 0x136c41f87c9157a 0x213c2188a650992 0x20e433a86731096) (w 0x299630b865504c2 0x10243398a9b109d 0x248c4be4a9b817e 0x29643f4872f0282))))) (q (q (q (q (w 0xe8c41e497d8a2a 0x262c28080e90eb6 0x14c40cc81ad0fd2 0x212c218897d14b6) (w 0xddc32a88390cea 0x20fc23287c9000a 0x213c54d84c909b6 0x19bc532843d0ce6)) (q (w 0x2fc1a485430812 0x102632888491082 0x81c4bec37f1219 0x18ec31c84750476) (w 0x5b417f85e50bce 0x1a343b188f702d6 0x1e4c3c8878f0d3e 0x5042be85c70cd2))) (q (q (w 0x17d43f4884b062a 0x210c27c851507be 0x21241e388051076 0x146c581883e88eb) (w 0x10c4211883d158e 0xa242d184750a5a 0x195431a8839039e 0xd244238a470332)) (q (w 0x213c30c8651017e 0x108c5208b0088eb 0x14745804a418862 0x2432532c4af1082) (w 0x13ec54dc5830b0a 0x199c33286390626 0x2a7448189670ef2 0x29942f985c50a3a)))) (q (q (q (w 0x18d441c82891482 0x213c23a84af0caa 0x211c402883b1086 0x210405f83c70692) (w 0x1e9a23ac4090c32 0x2b1c28d883f1516 0x14b42098423107a 0x19a441487888c6b)) (q (w 0x13e428a87e9062a 0x2fc42386351082 0x186432888491082 0x18d632a88390812) (w 0x1454414cab10cd1 0x14044f54a6589f2 0x20c4298898f0fd2 0x1e244a4868b14ca))) (q (q (w 0x293c4818a89124a 0x20e431a84c9107e 0x2fc42384750caa 0x186432888491082) (w 0x31451b44758812 0x182c23a4635800a 0x1e542f444758812 0x27ae17c85b29063)) (q (w 0x2b4a532c673109d 0x19bc53f8a5501c6 0x13ac2d5866c9517 0x1b644ba896705fe) (w 0x6cc54587c895a7 0xcd2545ca470332 0x1a8c54586430a4e 0x1fa40a0831515a6)))))) (q (q (q (q (q (w 0x186442484f90a2a 0x1a8a545c8390cde 0x2954280831515a6 0x6b43e487e90296) (w 0x14c441f81990366 0x195441c8a8b159e 0x299433a884b0862 0x186405f86511092)) (q (w 0x1ca40c940bf8cde 0x1b1e34086c69517 0x102423a860b017d 0x125205fc6531082) (w 0x2b2a204c63d12be 0x19d442544758762 0xac256cc43112bf 0x4f439c4b038da6))) (q (q (w 0x2c7e4bd8192961f 0x16c1e24b2187fa 0x2c9620784071647 0x2a22593cb111079) (w 0x21244258a6d0eaa 0x128c1a88b0a9653 0x116422a8a4e9657 0x50456b84ea88b3)) (q (w 0x20e427c85130fd2 0x253c2754b2d8746 0xc5428081410cd6 0xfdc1a88904965f) (w 0x249459487070a6e 0x29ac5118b31908a 0x171c59787e915f6 0x2cb41d188391096)))) (q (q (q (w 0x19543298841107a 0x212405f8845069e 0x3a43ad4afb8ca2 0x6cc3f487c90a02) (w 0x20fc599c199035a 0x2cde3148ae8966b 0x104c59a84551655 0x1ba2595c52d0a5e)) (q (w 0xcca59cc35906a6 0x2c6c1fc4b3b864e 0x14c458dc4130872 0x20fc49287071666) (w 0x2cb457d8b2b0982 0x1944424883d0746 0x195441c8845069e 0x1e2a57dc6531082))) (q (q (w 0xc543c5c84b0b8e 0x98439a4b2b9092 0x28d42fa85670c2e 0x13e41cd8b2b085a) (w 0x50418a847b090a 0x14ca595c5130fd2 0x171c425842d1666 0x2c4441f8b2b165e)) (q (w 0x2124289847b0fd2 0x2954350866a9657 0x1f2418a85010282 0x6640d681b30fd2) (w 0x2cb622a8b108d43 0x212c2e386a1107e 0x2124595852f13fe 0xc3c27e866a9657))))) (q (q (q (q (w 0x96c34283330de6 0x17a43d485890b0e 0x14c4209842f0bca 0x1a84402883b1086) (w 0x240c4b3875d126e 0x212442585c7153a 0x210432a88390ca2 0x2bb22f4c84f0ca6)) (q (w 0x18fc2b482c90582 0x240c13087790c2e 0x210432a883914a2 0x14c42fa857b0ca6) (w 0x20fc42785e9085a 0x11fc23c8a230902 0x2bec59584af0982 0xd3c23680bf0ca2))) (q (q (w 0x210432a8839108a 0x130459345e98ca6 0x17a422c8a4f0a36 0xd3c05f86531082) (w 0x1e542f24459908a 0x1a862808a7a8bd3 0x1e561a885371209 0x2b9a49bcaf90fd1)) (q (w 0x3142324a4f8a6e 0x2b9e29b8a6c94a3 0x10cc576c1ab0a61 0x1d7c3334afb8a2a) (w 0xe8c4a9883c8ebf 0x1a0c38b4b278736 0x3400388069657 0x76c2bb48078016)))) (q (q (q (w 0x1f41fc4b338af6 0x20f449283a30e0e 0x104c21984230f52 0x2c7c1fc4b3d9092) (w 0x2cfe1688906963f 0x2c7e03e841b163d 0x1fa45a0c13d14a9 0x6640d981ad0f92)) (q (w 0x1e2e3c588489687 0xf9427c86510be6 0x14543f4831507be 0x2d1632a883908b2) (w 0x2d1e0a5819f163d 0x108c41e83a31661 0x116405f84130862 0x1372598c6511092))) (q (q (w 0x21245938b498366 0x11641a480bf0ca2 0x2d1459885310a5a 0x2d362f9884a9697) (w 0x1fa459785c50b8e 0x2cc42988b4b035a 0x20e43288849168a 0x2cf422c4b318caa)) (q (w 0x29bc3c54b3d8ca2 0x13e428a87e9062a 0x264a5a5c531168b 0x1e441f819901d2) (w 0x14b425784db0f92 0x10342038351168a 0xe6c1d18b27107a 0x2cba593cb4b1092))))))) (q (q (q (q (q (q (w 0x29bc3f4884b0b8e 0x2cd25a2c8490a2a 0x2d2c5938b45159e 0x195441c8b31167a) (w 0x116622c80bf0ca2 0x2102584c2c91611 0x116622c8b278ca6 0x12b2418c5c71061)) (q (w 0x14744204b3188c2 0x2cf61b884ac966b 0x116622c86531669 0x213c5a2c4d3166d) (w 0xd3c33a86731096 0x2d2e22c80bf108a 0x212c3398a6f109d 0x2d2c56c80bf0cea))) (q (q (w 0xc3c199445988b2 0x2d3e2258a6295b3 0x2d4628d84e909d6 0x111441a882509cd) (w 0x10b441e83a30a36 0x2d4e0738a8e906b 0x12525aac94f09d1 0x12e407484e912ee)) (q (w 0x4f42744b57888a 0x3ac2044b598d9a 0x2d6e16483308813 0x157c273872d0e8d) (w 0x201a3a3c3a306ae 0x2d7642282eb05de 0x4f452a872909d1 0x2d7e0cc81b30f92)))) (q (q (q (w 0xc540a08b550cd1 0xc543cc866896c3 0x196441c4b639072 0x106c3d44b659092) (w 0x171c5b24b67836a 0x2d963348665062a 0x213c30d884b0f32 0x2da627c8459109a)) (q (w 0x2da25b5c2d10c75 0x210428987e90a3a 0x2da6422834f0a12 0x1db42e2878f0cc9) (w 0x14e441a86010be6 0x2d8441c86591092 0x2134427861b088a 0x168a5b6c84708b2))) (q (q (w 0x17cc2fa85df039a 0x1964538883896df 0x19943c9892316de 0x17cc29985c50332) (w 0x2b1c503842d01c6 0x11fc27c8b6d107e 0x210428987e908f6 0x2134427861b0a12)) (q (w 0x2da4422834f08b2 0x1cac4a48b1a96db 0x10b441e83a309ce 0x213427c883f088a) (w 0x16a43324b6f88b2 0x1e5c4b384e70c02 0x186c3bc877b0d9a 0x2dc4575863896e3))))) (q (q (q (q (w 0x2dbc29985f50af6 0x2d8441c86591092 0x11fc27c883f088a 0x142442085130fd2) (w 0x1164426884f0c36 0x2bae5b48845069e 0x1a825b1c61b16c5 0x104c1fb870312ea)) (q (w 0x25241fe47038746 0x1a843d4872b00fa 0x1c0c29983a3036a 0xd445b186591092) (w 0x2bac58884a3107a 0x11ec23f84f916da 0x142442085130fd2 0xd3c22c884d109e))) (q (q (w 0x1424420851d108a 0x297a381c845069e 0x1114575c8390282 0x17945ac875c96c7) (w 0x2d662e384f90826 0x21245ac8b5f0a65 0x13e44258b630cb2 0x103a5acc4450fd2)) (q (w 0xf1402d800306ee 0x20d43a3883d1596 0x2bac32c88490a72 0x11145ac8ae9108e) (w 0x144c3f484f9107e 0x116442685091082 0x121438186470af6 0x1d1e422834f08fe)))) (q (q (q (w 0x19a441685fd09d1 0x1e2436c8975106b 0x50418a8903153a 0xfda5acc83915d7) (w 0x14ca380c5e50e02 0x1c04209841b162a 0x196442485c70746 0x28bc588883d16b2)) (q (w 0x116442688451096 0xd44323857b0fd2 0x175c2f947018946 0x17f43344b1596ba) (w 0x212429c896296c7 0x211c2c6842d162a 0x128c1a8870115d2 0x144c23d84f90e8e))) (q (q (w 0x116442685091082 0x1c0c323857b0c96 0x21141a7847f090a 0xd3c28488410a3a) (w 0xc841994701908a 0x1d1e09e8b568e07 0x258e24a895b031d 0x2a3a548c2691521)) (q (w 0xcba5b4c4a701c6 0x38c2554b6d8592 0x2dce572884696df 0x2ab630d85c71559) (w 0x6fa5b9c57b16e5 0x9844944b75804e 0xb2441b8605092a 0x297459f89d50e42)))))) (q (q (q (q (q (w 0x24a630d8a9d124a 0x3a449287210929 0x10261688408967f 0x2dde1ac835314c5) (w 0x2de629b86190c01 0x12e4074819f1529 0x1804527863896f7 0x1fa42808746949f)) (q (w 0x1d1e0d987c9035a 0x3a403e813d12c5 0x6b40da87e90f52 0x1bb43ac49638332) (w 0x2ab442545d38ba6 0x23fc4dd8a6c8eb3 0x2b1a4ddc61b0a72 0x1f43544aad88a6))) (q (q (w 0x1f45bd46a986ae 0x24943838b1a96f7 0x2c6c4bd8b1696fb 0x2a3a58dc4390f52) (w 0x14c25bfc0e90336 0x67c52a4b818826 0x2e1626089889707 0x6cc3e484b912c5)) (q (w 0x2c2a5c3c44512c7 0x4f45b44b0b8746 0x20fc0cc81ad0fd2 0x14ba5b4c52f0e8e) (w 0x1c143d44b898e8e 0x104c2978199036a 0x213c5c4883f0a5a 0x20f422c884d0e02)))) (q (q (q (w 0x14045aa8b648e0b 0x6b43f4813d0c36 0x10f438289ff1096 0x1164426884f16d2) (w 0x2c5a382c7010a5e 0x6b43d487e90276 0x248c5aac199036a 0x199a5c4c67116d3)) (q (w 0x240c3c481ad1562 0x20f44ff884b0b8e 0x212441c861b1712 0x1c1442086570cb6) (w 0x213442787010a5e 0x14045b0470588b2 0x17442e7890c9563 0x1de455f863e96c3))) (q (q (w 0x2134494884e9717 0x2e3618783309253 0x116442684451251 0x1f24260883f095e) (w 0x21141a7870509aa 0x172c2e6890c9253 0xc3c42386670b06 0x18e42bd833115ca)) (q (w 0x1e2416482d305aa 0x210c48189070ef2 0x213430d88051076 0x2a3a2c1c84f08b2) (w 0x13dc09a80e9033e 0x1ea43ac890507fe 0x14fc2c1842f085a 0x24a442086571092))))) (q (q (q (q (w 0x1c0423685310826 0x12bc22c884d109e 0x1f24260883f08f2 0x21141a7870509aa) (w 0x1d6609d8b7e8b07 0x196c41c81ad0fd2 0x1f242c187471082 0x1c1426084d5107e)) (q (w 0x21344278845069e 0x1c1659a858388b2 0x171c2be85390e7d 0x27fc588884b108e) (w 0x114c2518351132a 0x2e1429684131312 0x160c38286571092 0xd3c22c884d109e))) (q (q (w 0xcca2c1c701108a 0x14045af4705863e 0x14b23a3c1ad0fd2 0xd3c2698701160a) (w 0x2b92494c583108a 0x10f42534b058b1e 0x140432c8b5896ff 0x134c494852e96b3)) (q (w 0x160c3808845069e 0x14bc5c4883c9253 0x1c04422834f09a6 0x19645c2c8390b06) (w 0xb2430c864a971f 0x2e4e15d84a69723 0x2e3c42483a316f9 0x134c296883d1252)))) (q (q (q (w 0x160c3808845069e 0x15ec30c8ae29253 0x1fa4326864b0a02 0x2baa571c1ad05c6) (w 0x2df60d687e90a02 0x20d628081411069 0x1fa441b813d16a5 0x6cc0d68ae30f92)) (q (w 0x196442485c70332 0x212c2098b7d1072 0x9a44934ae389a6 0xb8c3e4883701ce) (w 0x2b8a5a9c2c90366 0x1164426892913fe 0x134c380852d0a5e 0x24a62c18845069e))) (q (q (w 0x24a4420865b1709 0x1d7e3af85e495c7 0x192c18a857b0c32 0x6b45a987e90c9a) (w 0x2b8c4ff884b0b8e 0x195c32d88491072 0x14b420989291082 0x1c0422c884d0a5e)) (q (w 0x21141a7858309a6 0x2b8e171864c9253 0x1cfc060857b0202 0xd441ff853909ee) (w 0x129c55b81b3108e 0x171c2298b110946 0x14bc32b88491312 0x27fc425852d0826))))))))) (q (q (q (q (q (q (q (q (w 0x24a44ca8b3509a6 0x21141a787010b06 0x13a2380c459109a 0x1c02494c13d0a02) (w 0x32c31a4b53948e 0x248c58c87a88c6b 0x2c660cc8671036a 0x69c3d48b7b0f91)) (q (w 0x2c644084b7b8356 0x2046420883d16a6 0x37a542ca8509cd 0x2c660c28181017a) (w 0x2a1431c853916e5 0x212429f83a316e2 0x111455888390cb2 0x213430d883d107e))) (q (q (w 0x2d4e1a884ac950b 0xcc405e829f01bd 0xa425640bd8302 0x6062bd85ee81bf) (w 0x259c1648b8d0cd1 0x2dc630d8a9d14ba 0x290441f8445149d 0x1e6c47b876d095e)) (q (w 0x290622c884d0e02 0x13e428a8a850fd1 0x12bc3808a410a62 0x290622c884d0c36) (w 0x2432527c4f916e1 0x19a433384fb0ba2 0xb4c2c38331061e 0x2e2c4b382c905aa)))) (q (q (q (w 0x212c54e890314ba 0x1f2452785310862 0x210c30d8a410996 0x1c041e388051076) (w 0x12bc22c884d109e 0x201a520c8111082 0x76c2b84807908a 0x104c2f94a4f8af6)) (q (w 0x17ac103863a950b 0x171c3324b718b12 0x128c062846896e7 0x15ec4fd4b7d8956) (w 0x15ba4fdc6390cca 0xe3c2f84b858a7e 0xf2c1fb4b8f8be6 0x4c3414b95879e))) (q (q (w 0x4e1fd83f7008e 0x125c05984510e2e 0xf6c1e140478926 0x2e5e32b88488e2f) (w 0xcd25ccc3250015 0x6a419a4b9b8332 0x2cf607f8b3c973b 0x16ba5cfc1a50665)) (q (w 0x2e321eac3d50796 0x195c4204ba18592 0x2e960cc83329747 0x15c25d3c61b16e5) (w 0x157a5d4c5790712 0xdc425541818302 0x2eb614c82849757 0x14c21b5c36b069d))))) (q (q (q (q (w 0xbdc3344baf9486 0x25d44b3860509d2 0xbde3cd8a9d0eda 0x21141a48b89175d) (w 0x13e428688289713 0x10d44da852c9053 0xcca2c1cb890b06 0xc543f48b89835a)) (q (w 0x212c2e38667061e 0x213c426861b0b06 0x195c4248a9d12ce 0x186c54e89671052) (w 0xbda2c1c84f109a 0x2dec5208a4b09f2 0x21042228ab10fd2 0xfb4426861b0b06))) (q (q (w 0xbde41c883f109e 0xd144228b55175d 0x20a632982f68b07 0x14ca5bdc65105ed) (w 0x160c28b898f136a 0x21041a18839107e 0xd144228a431052 0x19c449182f708b2)) (q (w 0x171c4f584ea8b07 0x2dec424878b0746 0x25d441488411072 0x160c4258a9d0ea2) (w 0x160c27c8a4a8b07 0x1164338892316aa 0x14b217bc83905ee 0xd244228baf1692)))) (q (q (q (w 0x29822c1c7010862 0x13e42858841088a 0x1c0432c88490b06 0xbda2c1c84d107e) (w 0x196c17b48298cb2 0x13e45c38bae931f 0x263c420844514c2 0x160c1a288291092)) (q (w 0xbdc41f884f108a 0x258c4274583909a 0x124a414c83f088a 0x195417b496386ae) (w 0x26c22c1c583131f 0x20a452049eb81d2 0xbdc1f6865b1082 0x19644244b7b909a))) (q (q (w 0x20a452584f9174e 0xbdc5bd865b1082 0x160c4258a9d12ce 0xbde4c7884f109a) (w 0xcc409880bb0265 0x10542e785e48177 0x2ebc260852e882b 0x10d421887008b07)) (q (w 0xe145be48298a5a 0x131c4a5498f868a 0xda45be4b7b9482 0x16442fa4b87868a) (w 0x2ec60718b7e8b23 0x1c04408850b1051 0x2ed632d88389767 0x24943458bb796aa)))))) (q (q (q (q (q (w 0x211417b85831773 0x259c47b89fa9777 0x4f458b86a30d4a 0x1fa45dd88410a02) (w 0x296c0cc81ad0f52 0x213430d88450b06 0x12bc3808431109e 0x27ee1f682f71766)) (q (w 0x27ec285852716f5 0xbdc1f687011766 0x6b45dc851693f7 0xd1426388291296) (w 0x27ee17b89fb0686 0xc3c33385c7172d 0x12bc52e82c90662 0x259c425861b0a5e))) (q (q (w 0x24943458bb7153a 0x2dee4fd884d109e 0x6b43f4850116c9 0xfb45bd88411482) (w 0x212c54e89670c36 0x2d96426884f13f6 0x142c52085271021 0x20461f6870116ca)) (q (w 0x2c5c5bd813d1081 0x6b40da87e90f52 0x24943458a4b0332 0x14ec3004a419022) (w 0x13e45d38b9696cb 0x212c54e89671482 0x27ee426884f13f6 0x145c0d6898f0a65)))) (q (q (q (w 0xd142638a4113f6 0x204617b88110686 0x52c41c8a3d0665 0x13e454e897509d2) (w 0x128c21e845d1082 0xd0c2978533070a 0x204422c84c7068a 0x25d449449fb85ee)) (q (w 0x2c5c21e86a3147b 0x21041c2813d0946 0x116426386530a5a 0x290432985169483) (w 0x6b40da87e90f52 0xd0c1a289fb0332 0xbde17b881108b2 0xfe2408c07f032d))) (q (q (w 0x143c1a749fb92f6 0xb8c197450f8a22 0x15bc01781f68a23 0xa5c14341f78ae2) (w 0xd3a520c2c7058a 0x130c1a74b7b8b32 0x16542b74b97899a 0x2ede07f8baa9767)) (q (w 0x2ee62b7838715c9 0x2ba45ddc4851451 0xf7c4754bbd8b1e 0x166451448eb88fe) (w 0x17542f74bbf868a 0x2f0e178864c9783 0x15c40fb84531725 0x2b845148ae50c9a))))) (q (q (q (q (w 0xb125c9c58f177e 0x1a0435c4bc58ad6 0x179442541e183c2 0x28a25e3c57b0b32) (w 0x1d9a5e4c345071e 0x28a42bd85e516d2 0x2f2441c87010692 0x2e8c42485c70cb6)) (q (w 0x20a4296884b0826 0x210417b88450a5e 0x2e8e34186fe96d3 0x1ac633f86b1043d) (w 0x2f1a5e5c57b1451 0x14cc4258b670b8e 0x21245e48a29177e 0x142c38089030eba))) (q (q (w 0xbdc4208b690a12 0x2d9e4208657108a 0x2da63cd876d0c01 0x25a433c81471021) (w 0xd641a984410892 0x20e40748afd092a 0x201441d88430cb6 0x136c3e483c7095e)) (q (w 0x288c49287210d16 0x132441f8841108a 0x51e42682f716ce 0x112607e827b058d) (w 0x18ca408c2dd0c95 0x29644144afd854a 0x249439686591072 0xbdc4228bbf0e02)))) (q (q (q (w 0x20a60a3884d088a 0x2d9e1a283490e01 0xd4c24c80b10025 0x4e39d873d0dda) (w 0x6415683a503c1 0x158c1fb80b103fe 0x4c29d83570932 0x179433086010c0a)) (q (w 0x14043f48af90bd6 0x20ec42184f909f6 0x4e20a8445100a 0x13a432c814b1071) (w 0x1cb43a1876d0026 0x1e6c3ae87070e42 0x212c2bd8903124a 0x169c42288291452))) (q (q (w 0x21342228b6705ee 0xf645674013828e 0x2d5441c401987ae 0x291c492868b0cb2) (w 0x211451483890e02 0x20fc5b384df16fa 0x4e0a382f70026 0x2c62d081cf0c65)) (q (w 0x78627c8501126d 0x78453085fb0cc9 0x2ca43ae87890bca 0x51c1d1884d1206) (w 0x4c424884b0b8e 0x2114514857b0b1e 0x20fa0f0cb6705ee 0x6041a8835716fa))))))) (q (q (q (q (q (q (w 0x1d4452185af0b8a 0x1e6c54e8b290e86 0x21140f088470a72 0x21241d1884d09be) (w 0x4e5b381470026 0x12b20c0c443169d 0x17542f941e1978a 0x1056222896283ff)) (q (w 0x2cfa2fdca431781 0x111426d87c9095e 0x4c17b84c9107e 0x1052009c147109a) (w 0x18ac40841478f3e 0x204657081f68f3f 0x642414c49d0585 0x38c256493781ce))) (q (q (w 0x2b86328801292c7 0x6ac3e48b470f51 0x212428b83a3034e 0x1944299852d1072) (w 0x137c22c83430caa 0x116426b838f16ce 0x4c59382f70026 0x171c570884895f3)) (q (w 0x186448187890cca 0x116426b8af90c8e 0x17d2570c2f70026 0x2c9e5218af98b32) (w 0x2d9c4228ae11096 0x2b8617b801308b2 0x1fa4594c1ad0a5d 0x2b8427c88410a02)))) (q (q (q (w 0xbdc009845909ae 0x1e82009c0130ca6 0xc5441a42f78736 0x2b862ea834e906b) (w 0x2b2a59fc36d0add 0x64a5a3c407070e 0x14e42af4b4f80f2 0x254c1a888471783)) (q (w 0x52c2744bc5880e 0x2f36317864a978f 0x246e1b7891b0955 0x7e25e7c47d069d) (w 0x17ca5e8c59b0b1e 0x4d45a74bd38b8a 0xd141b18b7c969f 0x2f5e02c840c97ab))) (q (q (w 0x12b25ecc0fd0149 0x1ab437a4bdb887a 0x16140ee85608deb 0xaae155863a8b0b) (w 0x10325eec0f50329 0x1dd43134bdf8736 0xf6450b46278dda 0x2f862bd85768eeb)) (q (w 0x101a599cb330c7d 0x3f42534be38712 0x126c2034be588c2 0x2fa61d9840697cf) (w 0x185a4f3c42513cd 0x10ac57c4beb8572 0x10ac50d4bed869e 0x1954061893e9437))))) (q (q (q (q (w 0x2fbe253864b0c2e 0xdb44a98b23081d 0x2cce59982b29647 0x2c925f8c0f514e1) (w 0x2fd61a18bf386c6 0xa02498c3db1261 0xf6c2f942818532 0x176c2f94bf7880e)) (q (w 0x2fee51985f297f3 0x17ca5fecbf71649 0x164c2f849319262 0x2c941c485f497ff) (w 0x10ac1a186530ca2 0x30061ec8a268857 0x9ba601c9150c7d 0x101427b426f8d8a))) (q (q (w 0xe042af4c05895a 0x302623c8468980f 0xdb425580c51621 0x15bc1c989049817) (w 0x2ece1b28bb2981b 0x124a607c4450929 0x19544264493888a 0x25d42738c11888a)) (q (w 0x1d6c0ca88390d46 0x2c02609c83f01d2 0x30344268c158c36 0x213c25786510b7a) (w 0x20f45b3815f080e 0x2c942fa88450026 0x288c2868393070e 0x14cc57d85310e02)))) (q (q (q (w 0x4c41e8b6702be 0x128a60bc1ab108a 0x2a5260cc36308c2 0x20fa54ac0e9088a) (w 0xd444c949eb93d6 0xec441f840701d2 0x12bc4228a230992 0x57c0d685309837)) (q (w 0x2114009883d16ce 0x210427c8c12983b 0x143450e8a770f92 0x101c1cd840f00f2) (w 0x14543808533070e 0x20f45b3815f183a 0x1f240cf88450026 0x2d9c0af853314ee))) (q (q (w 0x1ea44228013107a 0x307e60e8515182e 0x304427389770931 0x20fc074875b1072) (w 0x103c1cd835106c6 0x20f45b3815f081a 0x1f2438088450026 0xd8c48d898a92ef)) (q (w 0x1f244bb807913d6 0x307c0cc8527034e 0x145428687011082 0x2d9c0af8c1d09f2) (w 0x305c4228013107a 0x101c1d9853e92ef 0x30524c5c343120a 0x13241b6884f0be6)))))) (q (q (q (q (q (w 0x4c41e8b6702be 0x1c6a4f5c4af108a 0x20fc2228493147a 0x1e141f2835113d6) (w 0x14cc29884af0a2e 0x4c41e8b6702be 0x25dc3f48841108a 0x2c041b6898a947b)) (q (w 0x4c41e8b6702be 0x2a824c5c84f108a 0x262c5fb89eb0b8a 0x132450e884f0c36) (w 0x4c41e8b6702be 0x210428085f9108a 0x262e25789770fd2 0x27ae41f844516bd))) (q (q (w 0x1fa442085011316 0x213a4c5ca3d12ee 0x21245d38bc51796 0x20e43a189670cb2) (w 0x212c575879b153a 0x17e43f488410a02 0x14b44bb851707b2 0x21145b3815f1316)) (q (w 0x2f12575c013107a 0x15ec5ac88490e8a 0x21043f48aeb0bde 0x25dc28b83d915b6) (w 0x2d9c0af898b0a5a 0x1d16009883d108a 0x27aa393c72705fd 0x21042808a3d0e8a)))) (q (q (q (w 0x2d3a3a2c9770fd2 0x66424d84f70d56 0xec42988407081a 0x2d9c0af8a1d0a16) (w 0x262e4228013107a 0xe1c51ec4f3080d 0x2d9c0af850b0e02 0x1d144228013107a)) (q (w 0x103403c8c1a95d7 0x288c26d83b10f92 0x4c41e8b6702be 0x2d225a7c199108a) (w 0x2e125a4cb670686 0xe4c1c384070772 0x186c5808b490e02 0x2bac2988b4f109e))) (q (q (w 0x4c41e8b6702be 0x262c25785f9108a 0x26d43804aeb8e8a 0x2c064228b6702be) (w 0x66426d8c1b0f91 0x103403c850b0a62 0x119c27b4b498762 0x6c4046800900be)) (q (w 0x2ae42068b4909ba 0xd0c28583b10a62 0x57c4c58aeb1602 0x2114009883d16ce) (w 0x2ed24c5c7450bf2 0x1fa432b878b062a 0x57c29684f912ee 0x4c41e884516ce))))) (q (q (q (q (w 0x28f23c5c7451316 0x38c4d84a3d86ca 0x101c512807915d7 0x2d9c0af8363081e) (w 0x6644228013107a 0x2efa512c50b0e02 0x18e2580c5f9108a 0x23dc2af8601091a)) (q (w 0x14e43cd87430eda 0x16442fa88470af6 0x213c30d86571092 0x1e2c512883f1602) (w 0x14cc296850b0e02 0x2d9c0af87451316 0x1d164228013107a 0x101c03c839b1825))) (q (q (w 0xe1c0cc87c9081e 0x14b429884c709b2 0x57c42085170a02 0x2114009883d16ce) (w 0x11641a189770fd2 0x2fb2009c745109a 0x4a3c5c343108a 0x4e3a2884d0ca6)) (q (w 0x2c923a2c3630945 0xc7441c4977870e 0x2d0c298833114b2 0x1c8c38d892312ea) (w 0x132441f8445082a 0x211c42284af1446 0x16642c780bf109a 0x213c2cd880716ba)))) (q (q (q (w 0x4c33a884b0ce6 0x4c33a8b4c882b 0x288c2ed84148e37 0x213c33a884b108a) (w 0x27aa20ac0130ce6 0xd3c3f4847b0b1a 0x14b456d81ad09f2 0x213438d84150a66)) (q (w 0x21142c78599017e 0x19d4425883d1082 0x17d40098673109e 0x105600986751096) (w 0xd6c1aa897516a1 0x4f458b879d0d46 0x6640d687e90a02 0x1e1a38dc8051086))) (q (q (w 0x20fc41c80eb0282 0x1f242c6831f106e 0x2bcc1648b5d05c6 0x11ec3f48333066a) (w 0x1c6c29784f90a26 0x20f4420858f108e 0x290c269846d0826 0x1ea4339884f108a)) (q (w 0x10c45a5884d0872 0x19d44258415086a 0x14fc408498b8026 0x17c438d85d7108e) (w 0x2d7417184850a5e 0x19d4425864d0c8e 0x19cc42784d308da 0x1ea44c5884d0026)))))))) (q (q (q (q (q (q (q (w 0x10c421c84351696 0x212c20a84131486 0x20f442088450cea 0xd5c3ce44158026) (w 0x20460738a688e37 0xbfa4c5ca8b0d41 0xf942f749eb8d1a 0x11143a34a25869e)) (q (w 0x116442684c9107e 0x4c339884f09ae 0xf945898b468e8f 0x1d1c29883d914b3) (w 0x21044228a230992 0x212c2168673109e 0x1d1e20a80130cea 0x39c2af88f50321))) (q (q (w 0x2c9441b853906a2 0x192c58a82e31092 0x17cc56d8517090a 0x166442380bf109a) (w 0x19cc427857b0b1e 0x6cc3e4819913fe 0x6b43f48841027a 0x212c21687470a66)) (q (w 0x17d400984150cea 0x105433a884b085a 0x163c2b740bf8026 0x264c1a88357108e) (w 0x1ea40cc807d01d2 0x195c3e48baf0a7e 0x11642858a5b107e 0x288c26484db09a6)))) (q (q (q (w 0x19cc425884f09ae 0x20f425788450cea 0x288a20ac0bf0026 0x105405f88451692) (w 0x21062118a228e8f 0x299420a88450e8e 0x194c51444158026 0x212c42785990e8f)) (q (w 0x142c1a786750ce6 0x4c422852d0a12 0x19e24c9c415017e 0xe7c17e896904da) (w 0x1b641aa835b074e 0x1a8c3ce8b1b108e 0xc545aa813b1726 0x195c41c88490a7e))) (q (q (w 0x201441d88430cb6 0x1ea42368413107a 0x10d422c884d0872 0x14bc0d687e90332) (w 0x19d44258a430a12 0x105405f8993108a 0xbbc326426d8026 0x4c1368a6486ab)) (q (w 0x19d43c5884a84db 0x14b4284850b069e 0x10b44af478b908a 0x10541368a650f16) (w 0x2bf2009c013017e 0x2fe3258331090a 0x18ca136c6450669 0x1e2e32484158902))))) (q (q (q (q (w 0x1ea6312862316c1 0x4ba1eec3dd00e9 0x50427442a38546 0x201618282c08fd3) (w 0x20e601580c5037d 0x19aa41ec4cb0955 0x86412a4843862a 0x161c2c48b60908b)) (q (w 0x2126044840c908f 0x257e0a281490d01 0x264e28a8513069d 0xecc2134a658a5a) (w 0x34005880a884f 0x186c300480b90ba 0x202e003880a9517 0x2142580c08504ad))) (q (q (w 0x2242084b158cb2 0x2d0e23c84649637 0x942509c47f1425 0x3a44c84b498466) (w 0x134c2fd8a229323 0x2d2e0f485708bf7 0x9445a6c5b90be5 0x294623c8a50969f)) (q (w 0x14c2405c85d1015 0xbb419a4b51885e 0xc94174833096ab 0x2d760a7817e96b3) (w 0x202a5afc3250661 0x2d725c2c327064a 0x24242b14b5d81b2 0x83c0fd49098c7e)))) (q (q (q (w 0x2ed60f482509727 0x5f40bf824700e9 0x2f2e2c78576978b 0x202a3bec2c90ef9) (w 0x64a5f6c2e905da 0x9625fbc13d0a3a 0x26d44984c1183b6 0x2eee5dd86469827)) (q (w 0x2c651480b1145d 0x12aa4e3c9c70bc9 0x14fa60ac4a31072 0x278260bc5790cae) (w 0x15bc2bc857b03b6 0xacc344856493c3 0x306e11982548d13 0x18023b5c76b0c05))) (q (q (w 0x12aa4ebc8ff13ae 0x30c0e14c1d9812 0x7ec0e682328387 0x95402e825704aa) (w 0x247648e840e983f 0x2822610c5cd0ccd 0x23dc31d4c2388be 0x309e12d81c6984b)) (q (w 0xb12614c3c309ed 0x18412a4c2b83e2 0x11e42554c2d881a 0xbf2617c36f143e) (w 0xdb42bc496f92de 0x83414382c29863 0x30ce52081f9039e 0x2c261ac5390c01)))))) (q (q (q (q (q (w 0x26cc4674c3786c6 0xcdc37a835c9873 0x1bd64ea860486bb 0x230261dc269055d) (w 0x30f62a98555167e 0xdb4508891d0149 0x11e424d891e923b 0xcf42a589d2987f)) (q (w 0x2e8e5d183aa9883 0x12aa621c36d0aed 0x192a622c3930712 0x2e443024c478656) (w 0x1816343876d0562 0x2e4661980271481 0x312601380290af1 0x15c24e6c9cd0ccd))) (q (q (w 0x144c0af4c4b8b1e 0x1082627c533189b 0x2b82628c6ad0e1a 0xf641e24ae1936e) (w 0x31561c4837698a7 0x274a62bc5c70ccd 0x5aa4e9c06500ce 0x180a09fc13f019e)) (q (w 0x26540094c598a72 0x3176264895698b7 0x125262fc0e71361 0x4ec3f84c6181ea) (w 0x4ec3ff4c6390d6 0x3d45344c6590f2 0x234c1ab83fc94d3 0x1a0435f4c67913a)))) (q (q (q (w 0x1c37846bf843e 0x8ca634c8cb0016 0x942635c2510482 0x6fc00580070382) (w 0x203a636c00b000e 0x31be439800b000e 0x2dd2638c82507f1 0x2dd612a825100ae)) (q (w 0xa12637c00d18dd 0x702639c30d0caa 0x346364c758452 0x31de4e6863a98db) (w 0x30963c7857d1849 0x17c42fa83e11395 0x31ee183825098f3 0x2ac263ec45f0949))) (q (q (w 0x2ea41b94c7f8c36 0x320e2a085789903 0x942558c4451561 0x12ac2324c85841a) (w 0x7542eb89aa990f 0x322e1d18b2e9913 0x17d2646cc450b45 0x8340fd4c8f9486)) (q (w 0x309e3768c269923 0x324e342873d03b1 0xfe21fbc3a307ed 0xf8c0c24c958746) (w 0x282264bc5150a62 0x83412b4c9988c2 0xbac17780069937 0x302c3228b3e993b))))) (q (q (q (q (w 0x328622b834e993f 0x236a651c3db1439 0x186c3df4ca58c36 0x14bc5238516994f) (w 0xc340618c729953 0x32b629c885e9957 0x28c05383e300ed 0x32be18e833080ef)) (q (w 0xe761d2839d14e9 0x1d2658c3071909 0x15545724cb387ce 0x14c265ac553068e) (w 0xd1428b4cb787c6 0x32ee5258cb98686 0x216265ec2ef0669 0x2adc0804cbf8cb6))) (q (q (w 0x7cc12b4cc1894e 0x2c02662cc491987 0x14fc2b841e783ce 0xd3a580c6590caa) (w 0x95a663c433086e 0x70c664c0250056 0x170c32885449997 0x192c1c98af4999b)) (q (w 0xd1457b4ccf8c92 0x2bde66786330902 0x81c14983cf12f9 0x199c33285e5047a) (w 0x8ca11ec6750bce 0x734642825700b2 0x15f42f3497d841a 0x334e256895699a3)))) (q (q (q (w 0x33561a28a430b21 0xfe266bc56904a1 0x146c1d189250e0e 0x336e03c825499b3) (w 0x14b266ec59b0be9 0xa5c1974cdf9486 0x338e1d184ea99c3 0xb14044808b0385)) (q (w 0x32a2672c2570582 0x1cfa673c52f090a 0x141ba4ce98b8e 0x17a2675c46916fa) (w 0x16922f4c6750b8e 0x33b632282130726 0x23f61c9838711f9 0x1022677c5970ae1))) (q (q (w 0xb0c5c944098972 0x2432678c005018a 0x1032679c037006a 0x276a67ac42f010e) (w 0xf645924cf785c6 0xb0267ccacb06ee 0x24445444cfb85c6 0x12e43e649118a72)) (q (w 0x12e43e54cfd90fa 0xbc60a4cff90ce 0xe3c2d24d018006 0x1f1c25c87329a07) (w 0x75412489aa9a0b 0x342627884a29a0f 0xcd2685c2e30669 0x32c1434d0d85be))))))) (q (q (q (q (q (q (w 0x10ea307c29b0c1e 0xb0a687c3450692 0x15c12a460f8c1e 0x1a3c3334d1180ba) (w 0x142c1db84f69a27 0x128c1c48ac6876f 0x17cc1248c6c9a2b 0x346602c82509a2f)) (q (w 0xb1416080c3050d 0x3476152832e9a37 0x92412881f11355 0xfa68fc1cd0482) (w 0x7344f14d218722 0x30b60448c2c93c7 0x252a68ccd1904ad 0x2b82691c34314ee))) (q (q (w 0x193463c86490902 0x20164028d1a95c3 0x23b2692c20f04ad 0x31e2693c343078a) (w 0x66c49b4d298b36 0x34ae1788ac4926f 0x34b625183890c99 0x2962360c6c10dfd)) (q (w 0x13040af46ff8eea 0x28742994a598a62 0x34c62638a129a5f 0xf72528c49d14a1) (w 0x155c2ef405580aa 0x177e2aa8af487bb 0x2d6257ac2e117d9 0x147457f4b59834a)))) (q (q (q (w 0x283e33a8a0e95ff 0x4625aec32316b9 0x19cc3704119801a 0x280e33a8a028dc3) (w 0x303a5f6c52118c1 0x146c53d4c0f8a32 0x1e9e28d87a694f7 0x2c5a494c51d1251)) (q (w 0x146c3504b178a46 0x263e1c6898e8d43 0x2efa496c51d1259 0x66c5a04bbf868e) (w 0x2f762908bdc9683 0x34b2620c1bd1881 0xd243c244cd899a 0x2d5e28c8b568f0b))) (q (q (w 0x51a313c5510c4d 0x6e435f41478a36 0x31864d98cce8d7f 0x34a2644c1cd1911) (w 0x19dc48b4ccf839a 0x29763398a5c922f 0x2c7a23ac34308e9 0x19dc5b84b1f8a46)) (q (w 0x2d862a78b6096e3 0x1ea2423c54d108d 0x147454a47a98a9e 0x2a6e2a68a9a952b) (w 0x1aa24c8c5211321 0x148c0c546a98a3e 0x2e2e33b8b8a8317 0x4160828005020d))))) (q (q (q (q (w 0x2e9a083c5190925 0x75458344938cee 0x2e9e14c8ce0960f 0x2982381c1a90e05) (w 0x21cc6374a618a36 0x37e01280de98df 0x56a694c1ef1481 0x1582696c003000a)) (q (w 0x26fc1974d338a72 0xbc2b58b929a6b 0x346412282329a6f 0xb641974d3984a2) (w 0x34f62dc82509a77 0x2c7269fcc55080d 0x32e466f4d419446 0xb0a6a2c92b1a87))) (q (q (w 0xd0c4e54d478206 0x352e0ed82569a93 0x201a6a6c5c104a9 0x7e2403c2df05b2) (w 0x17c20fcc287000a 0x31226a7c5550aae 0x25545834d518c26 0x26aa6a9c2490482)) (q (w 0xb126aac1f103ca 0x16e469c4d57804a 0x35242d14d5984a2 0x356e0f88c609a93) (w 0x19ea693cd2706ed 0x356c1624d5d80c2 0x35862df853e9abf 0x2ea62b88ba90b49)))) (q (q (q (w 0x358e34886d505ad 0x14b25c0c4f91701 0xd141a4847b0876 0x359e043840e9acb) (w 0x238a6b4c3150dc1 0x1cca6b5c8d50afa 0x233c003800b001a 0x320664085789adb)) (q (w 0x22ba6b7c6510a85 0xe8c2da4d718c36 0x18b631686169ae7 0xafa6bac6190c2d) (w 0x31b40f282510606 0x35de19789db063a 0x31e26bccc7b065d 0x3040804d7b8cb2))) (q (q (w 0x35fe0f282c09afb 0x63e0c783a313f5 0x31e46a78d491355 0xc7c18e8c6c93f7) (w 0x101c27989fe9a93 0x19242408afc9b03 0x2bf62cd851115c6 0xb0a6c1c6590a7d)) (q (w 0x11143004d8581f6 0x362628a8a1c9b0f 0x2d5a6c5c20f1009 0x363609e8b578a02) (w 0x71a6c7c41f16c1 0x186c4654d918632 0x186c6344d93919e 0x1c005800d0e66)))))) (q (q (q (q (q (w 0x129c67c4d959b26 0x340e24d978a5a 0x36662a980070016 0x4626cdc1f11751) (w 0x340df4d9d84e6 0x18ca6d0c00b1b3f 0x186c46f4da388fa 0x200c28088be9b4b)) (q (w 0x200428088bc9b4f 0x1ac611c86b09b53 0xcba6d5c61b10cd 0x33fc42b4dad85de) (w 0x36be29c8adc99ff 0x2c26d8c08904a9 0xe3c5f14db3890a 0x14ac5a34be38b42))) (q (q (w 0x36de2be863a9b6b 0x36e609c81370d05 0xb0a6ddc4c90c99 0x7ae01581eb1b3a) (w 0x285a6dec22304a1 0x285e25384ad070e 0x355a6dfc4b9181d 0xe343264d57804e)) (q (w 0xd9c2054dc1871e 0x132426d810286cf 0x1dae3b585609b87 0x9426e2c1f11a31) (w 0x3041614dc783ca 0xb0a6e4c27b061a 0x7b46ce4dcb81fa 0x1b826e6c2c3058a)))) (q (q (q (w 0x17d26e7c6730f32 0x1e2c5714dd1885a 0x375630c8b1c9ba7 0x1932023c357008d) (w 0x165c6ebc649082a 0xbb44c14dd985de 0x377613482b09bb7 0x103c48d805b0f8d)) (q (w 0x12ac25180c5080e 0x344e68986029bbf 0x101a6f0c5210fa5 0x377a6f1c4a309de) (w 0xd3c6f08363143a 0x377e28587d90a12 0x377c6f0c51d0fa9 0x377c4a88de09bbf))) (q (q (w 0x148c3e84ddf8fb2 0x1f1a6efcddf1bcb 0x1c3ec800b001a 0x1c39b4de78fb2) (w 0x37a6461800d0016 0x37ae00680070381 0x3400580071029 0x4ec3fa4ded912e)) (q (w 0x37c60c9892d1bdf 0x37ba6f9c539116d 0xe8c3ad4def8296 0x37de6a78c6c9beb) (w 0x76c6fcc21904a1 0x289e5138ab69bf7 0x37f607a80e70fa5 0x6140bf805100e9))))) (q (q (q (q (w 0xc0138c1a80a3 0x306e09e87ec80eb 0x21b26ffc07503f5 0x215a700c7cd01d2) (w 0x380e6fe87cb01d2 0x32564308c9510a9 0x1bba702c00b001d 0x381e005800d000e)) (q (w 0x346344e099182 0xe141c688e498d3 0x2c862918b209c17 0xaca706c6751511) (w 0x4ec49b4e0f81ea 0xc61a880309c23 0x24a2709c59706a9 0x12043184e158e52))) (q (q (w 0xe4404e803e8c63 0x15642aa8646813b 0xd5c1d188d09c2f 0x29da70cc3fb07f2) (w 0x30c2534e1b8a2a 0x387e1ab83fa9c3b 0x1a5a393c72709d5 0x380c548469791e2)) (q (w 0x3245ba48f190ae 0x90e12182328193 0x2a4630d86251925 0x2dd62b88d251751) (w 0x324e16782cb0d09 0x1132710c39b15fd 0x2f7a226c4e108e2 0x8b412a44e180f2)))) (q (q (q (w 0x269604189a497bf 0x95a711c7550b61 0xeec41c4e258116 0x38a62c786489c4f) (w 0x33ba715c4db0c95 0x4ec3f94cef83d2 0x250c1228c789c5b 0x38c621c85f29c5f)) (q (w 0x15824f5c9eb0ce1 0x15ec4e24e339536 0x255c1dc8996938b 0x38de21785329c6b) (w 0x14cc2978513198d 0x38ee57d8a771c73 0x228c4cb814b0e69 0x38fe0ed82b49c7b))) (q (q (w 0x16ac2754e4181c6 0xc9c40c45ab8cd6 0x211603c88449c87 0x2062722c19305fe) (w 0xccc19a832705da 0x11d2723c1a516b2 0x76c1284e498846 0x248c3468e449c97)) (q (w 0x39362168a6e9c8b 0xccc51c8cbd1c85 0x10b45774e4f835a 0x224457f8e4d0856) (w 0x393c3f986a10a02 0x19cc33a88b1115a 0x22ac722872f0ce2 0x194432988a30296)))))))))) (q (q (w 0x2bbe5c487f28857 0x265c215830f062a 0x1da2215c86d0ca6 0xccc723833513ea) (w 0x380c0d98af29c8b 0x1b7c458868b14e2 0x52c71e82fd0ce6 0x2db44784e3d9146)) (q (w 0xc3c18a87f31c8e 0x228c4cb814b1c7a 0x632478c85704d2 0x76c4ef4e3d80f2) (w 0x277e12a82570432 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425502),(12,136903627743435),(15,127242025229758921382625287),(24,6124994650490130194503),(32,62871522074282909435568268),(35,31243321877582079523831428445331070963849705832482),(39,126033247002113479417102347),(40,544755279439118145865691332752),(42,111611974123661),(47,114363102093451),(53,6383294111765882896523),(58,8633913992245572591751),(59,51989713904173907562283144),(78,941344690694856838),(82,1040449725517127830),(88,616567288431679170618536394952),(93,8154433759264942268552),(94,544757697290703330278909321356),(95,9187568541327712256160),(100,116010222174363),(111,118211594018951),(130,117659959230615),(131,12618090910408166268998),(140,1026919683100868776),(159,703177750965524787600633831443),(163,38689869442725882091987023),(174,119859250954395),(175,125358554357967),(192,2332724719933924086383570313297926),(197,38688983926947801589170246),(199,2170450587824128617940608669106190),(223,91819019944070),(224,94018043199622),(225,98416425255046),(226,124804368777350),(227,14905419600110310195234),(228,95117554827398),(229,99515601338502),(236,194621209362531),(240,70428452356703584194584726),(241,1324114368224616454),(243,96218610016391),(245,68915671629080378624761991),(251,8560329705972183711912),(252,599232499111751435999570624679),(253,1035927981128999046),(255,132506923434189),(258,7302553858654636807934968194465862),(267,69521130730622217492938886),(271,1342104577746755594),(272,1342130966025822218),(274,96218878427275),(279,1053944579064430763),(280,1053937981860438154),(281,1053944578930204810),(286,4237642502641024136902981601790237691821367330),(289,1053944578862850186),(310,136904835801248),(311,14757656497436332810258),(312,11289920815357093109778),(320,851282596369686674),(321,1089973376620331187),(322,1089971177462849682),(323,1089973376486105234),(337,65288967957211685621801110),(341,930969599633468175430514532391),(379,114363101438023),(416,14794739153262386675778),(426,136904768684201),(430,247614002861602096447494873094),(431,12027736546106405347334),(432,12027736550504451858438),(435,7674777890850203615367),(437,8412683688093364576391),(453,109413823348873),(462,2028466291749516073564784185065478),(469,12175256455500821782538),(470,12175328513094859710474),(471,12175328519691929477130),(475,986403780873633931),(490,1630361895557636173),(494,130307833176236),(507,100949253964441708053258310),(516,316949224343168704206558650393),(522,134706416525492),(531,1058459725644292241),(533,8966081492409425510432),(548,968376736504135827),(550,2028476197083329784508317662986258),(551,12470512451469814947858),(552,12470512453668838203410),(556,16309092526),(570,8486488679886492393677),(585,14020070494803673833564),(610,118211795427475),(614,1121514518809747640),(615,8412683683694915035271),(624,114363101437967),(643,247616118703174372530829410332),(647,1026942225773822109),(648,16711647415),(669,194620672491619),(670,194621209395299),(671,16242262243),(673,15705358563),(674,16242229475),(675,136355079839911),(705,1085492869287567520),(706,13208413748962376736809),(709,13282196222757367775272),(710,9187514494833246453960),(712,132506654998729),(720,1080992019110232232),(721,1117020816129196200),(722,1117024664621220008),(725,63145347830451359732031829871780257818),(745,2271899778577775247328590166507564),(748,8670987641972487217325),(750,131957302050988),(751,1080992019110232231),(752,131957301805228),(756,508965588745044048),(765,9187564045425740382425),(770,1042420776680072601014530097174),(775,9039854957905986379926),(787,297140974714950986839901093940),(790,8966135550450710519986),(792,136355885498585),(793,134706416484532),(794,1035943925054292115),(807,15369183352),(824,28992077918),(828,14351864145614343323654),(829,8486466158039661658246),(830,14647012050793696149510),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,3449143),(836,31133455732197912253612054),(837,3514655),(838,3547451),(839,3121523),(840,14499591230488700059682),(841,14647165183078376472610),(842,3481873),(843,2351385),(844,3449113),(846,3416349),(847,3547421),(848,1558304301049831453),(852,255042247670909129261018431505),(853,19261292638),(854,14499591248083033849922),(855,3187043),(856,247606446115881701447854997514),(857,3252579),(858,986407080079573139),(859,3285287),(861,3252563),(863,19949416044135956002979846),(864,2711851),(867,11326598117525976858630),(868,3088695),(870,3383643),(871,113643491664804369251631160),(872,2810167),(873,3547447),(875,3383611),(876,3416379),(878,32644945174212514352021530),(880,1711434386572542012),(881,3350845),(882,80273610948675),(883,14647165200672710262850),(884,2028448957264014187361744988487686),(885,3318087),(886,14942313105852063088706),(887,1035908187906162790),(888,1089951383434608754),(889,15052993570294320398402),(890,1878064824006098994),(891,1080944184179867760),(893,3187019),(895,41377109994087445669221092327994007752),(896,112163609231488),(897,12550643857),(898,12550774944),(899,3514703),(904,3187027),(905,702641815480746012),(907,1067481768373346442),(908,3383639),(909,31133049948876929757298705),(910,3449175),(912,3514711),(915,232760536037143348928926007322),(916,2842911),(918,3514715),(920,1044962122311065775),(921,1116972981198831736),(922,4722789854223926706202),(923,1053922586415644778),(924,1288077325875019802),(927,316946806196426614562297086022),(929,3449191),(930,972895731106570441),(931,9187523509179930837204),(935,3383659),(936,3416427),(938,3481963),(940,4722789869067333509145),(941,3394610777814538125334),(943,38689906381259372707315772),(945,3481969),(946,8154384220769223819403),(948,851282596570955932),(949,35063091988392191935791142),(950,3449203),(954,1026942225639629000),(955,3210003717241516040217),(958,14057252220474607173720),(959,576509136654090295),(962,113813212414112),(963,2332704912893443004169322554933270),(965,9187568547375093317812),(966,122408203798455938494070850),(970,74962256293719261087293511),(971,3383667),(972,25569525854),(973,28186771550),(974,2951834874649145196561),(975,1121529912375042229),(976,114363102478407),(979,100949254004974105169363023),(980,299616854756740847033538379810),(995,684627416971264024),(1011,132505983910093),(1012,104575551798932480008347677),(1026,8929075413172348158118),(1027,101717107916972),(1029,819754099772031030),(1031,837749804301860922),(1032,28411823044005510519136270),(1034,927821796849270862),(1036,963869287847886934),(1038,981864992377716826),(1040,7822338331537795268742),(1042,2842959),(1044,8006855317920656318642),(1046,1414180314733232157),(1048,4722875448457719054384),(1050,7708172398800219968447085843800093),(1052,116009685147786),(1054,118210788794518),(1056,1121521666105155791),(1057,14020102016151365050397),(1058,11744403471),(1059,299615645683329272013247643682),(1060,936862535503962251),(1138,1094495120471548102),(1139,196819561537603),(1140,196819561537571),(1141,125359158403281),(1142,113813011112078),(1143,3383655),(1144,65894353195179197581451296),(1145,783720353071489158),(1146,2941215),(1147,3449209),(1148,3088753),(1149,2596448045819016524292165764038670),(1150,1094503917571219657),(1151,13872496542763753201752),(1152,1035947773545725979),(1153,27717009502),(1154,74962256293719262832951494),(1155,4722911482202540408888),(1156,316949223900487379383126261798),(1157,36574286196931022469922886),(1158,2028448957264014187371642338213922),(1159,3481959),(1160,38689869460746878073749542),(1161,1697913690944749606),(1162,25301090398),(1163,4464634545523806421080),(1164,15200693644017212915768),(1165,972895730972352647),(1166,8523422700980246069390),(1167,8412692695292820635790),(1168,129205167054990),(1169,3547423),(1170,28723642462),(1171,4722789852024635015190),(1172,190221619183645),(1173,1058466322915647686),(1174,1288079525166710798),(1175,8043712770668483002454),(1176,74962293200719307437859016),(1177,936862535705477259),(1178,136355885252793),(1179,10551960978765352484889),(1180,16175136973),(1181,118211527385238),(1182,36574175489444981777039408),(1183,837771247731761298),(1184,14765719705),(1185,136905372827879),(1186,132505648357536),(1187,963850593868234838),(1188,3481935),(1189,132505648308384),(1190,2580767),(1191,3121499),(1192,1026942225773895887),(1193,1040449725382910154),(1194,127005875364010),(1195,14362984543),(1196,1292563883072208918),(1197,2810143),(1198,28413003779752411122581526),(1199,14942272563556993163270),(1200,1292563883072307222),(1201,118211594469399),(1202,1040432131183337622),(1203,3416445),(1204,14315123807345938333762),(1205,824241204979908742),(1206,129205167055014),(1207,18136064262251954405949466),(1208,1400652473420890138),(1209,3383631),(1210,3416411),(1211,70730204205267426326708425),(1212,1400637078043279374),(1213,2744607),(1214,1053944579802652841),(1215,1085494517078286505),(1216,131951596937240),(1217,1507481),(1218,1499289),(1219,74962293200719307437867208),(1220,14362722399),(1221,264947581521495545993851256846),(1222,15369683039),(1223,1089990971021205705),(1224,3247018808625516978190),(1225,125359158263965),(1226,13825851487),(1227,14631485535),(1228,1044962120432017583),(1229,1085481321395232934),(1230,136354072559711),(1231,13208413754460270542886),(1232,136353267253343),(1233,136353804124255),(1234,102816082436235),(1235,113812004266123),(1236,972895731307430035),(1237,9150670557827942875304),(1238,100617059377294),(1239,1035930179346415643),(1240,576512431497592846),(1241,16711983288),(1242,132505715474633),(1243,16175014089),(1244,131957301846176),(1245,36574249303445074409619530),(1246,2454451368833296749100607679684633),(1247,1116994424628682904),(1248,8634058125027579117706),(1249,770203506942501000),(1250,16174129257),(1251,13688060625574446301264),(1252,132505648365773),(1253,130307833036972),(1254,1697927436048367676),(1255,38690090862210908685041720),(1256,3122240455364105195389349438561857214248787978),(1257,16616688715103144019930474951534026758),(1258,3416435),(1259,299616552599090951114170499154),(1260,1630414672786972770),(1261,12550865069),(1262,1666398390298755122),(1263,52895743753705376832700438),(1264,4685796227187843842207020426387478),(1265,837770697841647772),(1266,102266930798748),(1267,1085492868750647503),(1268,981870486714032187),(1269,4722789854223926640666),(1270,3121467),(1271,13651108582383788974135),(1272,36572035410388215885144078),(1273,68916704763853643288092819),(1274,103915594293390),(1275,11585073225236054728730),(1276,12617965737),(1277,9150670556728430788776),(1278,1026941126060925088),(1279,132505916866767),(1280,8006823787224095662220),(1281,1711429987989159996),(1282,101167351906355),(1283,8412683686994054316182),(1284,8486470663288824971398),(1285,118211393167510),(1286,8412683685344585539734),(1287,1657386792460615728),(1288,1040449725315760270),(1289,1026942225773961416),(1290,118211594215559),(1291,8412710711340798935190),(1292,8412710711340798976150),(1293,1085485721589465289),(1294,125358889951436),(1295,968389382498336903),(1296,16175169743),(1297,136904500256972),(1298,72846340947973834312122568),(1299,68916926151810173283926151),(1300,9187568547375831777492),(1301,125359158419656),(1302,113643749955257344492765209),(1303,75264635363109006095352008),(1304,1914089222441615402),(1305,15906218144),(1306,132505044336838),(1307,8486326530506415587462),(1308,1482912),(1309,837769598262837394),(1310,8523391177981945307337),(1311,972895731307511958),(1312,8929061901822569136274),(1313,132506453704913),(1314,1121529363693240532),(1315,14497194144),(1316,1117010369090683032),(1317,14765596832),(1318,8043744272225300602907),(1319,127008760471591),(1320,119861331779735),(1321,1094495120471548054),(1322,1288077324331466777),(1323,133056142303399),(1324,8412706208841018761376),(1325,14765629585),(1326,544998783139381304),(1327,4722789871818260496410),(1328,4722848418613416312911),(1329,2028466290842674116885172300431366),(1330,1026939476256555165),(1331,136903627784342),(1332,28412966746644430125793294),(1333,1080982672120594589),(1334,1630365194696540234),(1335,136905372786896),(1336,1288079525166710806),(1337,103366442328217),(1338,2028466291749516060052333485178886),(1339,125358889861273),(1340,16174940265),(1341,12765628834750780792861),(1342,129206845071506),(1343,10551960980964577091606),(1344,702645114417455128),(1345,7674777888649368625296),(1346,16175169617),(1347,900821639964467334),(1348,28455207006),(1349,1666398390298886226),(1350,4722789864670293966862),(1351,576512431497625622),(1352,299616854350871959857212489762),(1353,4722789864667475001361),(1354,34759975017706602023297038),(1355,28413003779752412666134554),(1356,1085494518957400233),(1357,2454431560583041301546289728946210),(1358,27918336094),(1359,102816686514329),(1360,576524531226361948),(1361,14765719633),(1362,9187577559523492823249),(1363,1396163716999209010),(1364,4722789853673566847002),(1365,2596448045819939095722619451408464),(1366,69521315274641193637101768),(1367,38690090763120168722120729),(1368,316947713149000699972029997085),(1369,13577744960948678787176),(1370,4722852923312622231581),(1371,118761685926023),(1372,114363102478471),(1373,13872784779737511657576),(1374,16175046861),(1375,1310777),(1376,15637749920),(1377,132505044336775),(1378,12617973913),(1379,8486475169637500305608),(1380,118211594469465),(1381,8486466158589753508040),(1382,75264635363109006095343816),(1383,136903963369680),(1384,14765654105),(1385,8458052039154094851968165726347290),(1386,8486331036855090659496),(1387,23287824478),(1388,1310781),(1389,15906570445),(1390,13208413754460270772294),(1391,950360688727310483),(1392,75264524669134864467296428),(1393,136904768684215),(1394,8560329705974331457736),(1395,1630427867262050378),(1396,1121530463808970968),(1397,680113918785617934),(1398,120960238985361),(1399,117660361343004),(1400,136901479940246),(1401,16711418009),(1402,101716369547318),(1403,616567288431679170616388649127),(1404,136905372598473),(1405,13758603409),(1406,9187568552320681042089),(1407,1558296054712582203),(1408,127558852501670),(1409,1950089428668399638),(1410,75264524642109967228846280),(1411,1117025214578606253),(1412,499769),(1413,38689574254288305555890246),(1414,14295892128),(1415,10551947485560401297437),(1416,1040450275608510671),(1417,1121528814205984976),(1418,129204830552118),(1419,1288072926284955665),(1420,544757697290793403921059741836),(1421,932356186829086859),(1422,136905573990583),(1423,4169319985712998858769),(1424,2914918868503589240846),(1425,70730683825120790760251596),(1426,8634058125577939419334),(1427,1121528813668958409),(1428,14765719709),(1429,12507189738243388162054),(1430,8966158070098450620623),(1431,38689611147776452572176413),(1432,1094492920239800467),(1433,62480003920856322745138433435445420054),(1434,14631157855),(1435,9187573055923462799573),(1436,16617114724944771795730637837180223498),(1437,11611144349),(1438,1040449725516931207),(1439,1044962122311327951),(1440,1288079527045734425),(1441,981904030141407378),(1442,1121529914053157077),(1443,8486479672687237652682),(1444,8633913992245572583562),(1445,1044962122311000233),(1446,132506923434155),(1447,1085496716772630694),(1448,120960171901073),(1449,118211594076231),(1450,11342708889),(1451,36574249204354882524626969),(1452,12147990681),(1453,12617777209),(1454,8117409665079062012051),(1455,101167217770653),(1456,279807395206457740615961870370),(1457,114852675747837181495312435),(1458,111838699131638170830815314),(1459,14295613568),(1460,4722888963654916227154),(1461,113643749955257345633607705),(1462,1540153),(1463,118761685827607),(1464,113652604392412726822567977),(1465,14020102020550821240924),(1466,74962256293718159898493070),(1467,2028466291749552967052931537059858),(1468,1666466567536140370),(1469,9187564044325960188108),(1470,8929206035155875692742),(1471,118761685434451),(1472,10738180177),(1473,1288077323928805393),(1474,851280396406726710),(1475,8929264583050610270409),(1476,1540253),(1477,15200837759205087445080),(1478,12349341757),(1479,16175169737),(1480,599232499111764944048062873743),(1481,1049465169229701254),(1482,12322848430735546228806),(1483,1121521666105204940),(1484,8412566572510404124811),(1485,1507361),(1486,12349317265),(1487,12617752729),(1488,10737918009),(1489,1825610005947136739023415943446534),(1490,1540129),(1491,1482931),(1492,9150666051479267508390),(1493,1040450275608019079),(1494,1089975025887764626),(1495,1085492869287542944),(1496,118761684885527),(1497,1121523315976560841),(1498,127005338452137),(1499,1040450275608289415),(1500,8560329705974532849870),(1501,9187568547375831818456),(1502,75264561580636860640370904),(1503,1121529364297220297),(1504,13208386729564038815814),(1505,136904768684185),(1506,544755278406032920444406988938),(1507,12765570287955625001019),(1508,9187568545176003158217),(1509,1121528813870170278),(1510,1121515068766748853),(1511,1103507267192979656),(1512,9187564044322335940742),(1513,16174940269),(1514,8929206035155875651785),(1515,936862535503929483),(1516,8523364151436311453843),(1517,118210788769875),(1518,1288077325875019790),(1519,129204361478283),(1520,127006881923177),(1521,8855486620551492485288),(1522,1094493471136735379),(1523,8006855317922267128010),(1524,1058460275534569670),(1525,73753441132041179422449815),(1526,1540279456911474743),(1527,616567893005251421379734683830),(1528,10551947485560669921312),(1529,70730204196260227071967433),(1530,8634058129426297249993),(1531,1288079523354746894),(1532,132505111470253),(1533,132505111208096),(1534,8892384605701536342214),(1535,132506990731433),(1536,1026942225236975816),(1537,4722911475605470642232),(1538,544759813907237043329574289551),(1539,13208332681419164295238),(1540,1089990971155439762),(1541,1040450275608486035),(1542,74962256293719262833090758),(1543,12618090910408166268950),(1544,96218677100583),(1545,74962293200719308041879755),(1546,972895730300936330),(1547,1089998118115131558),(1548,8966090515553747280019),(1549,837755298705260571),(1550,73148055835491134084399250),(1551,579425458483194356600140841094),(1552,14020102020550418202669),(1553,69521315270132641979064454),(1554,115154907229775632706363448),(1555,153824246902122092289668271055942659096593),(1556,579422437386256546727319519370),(1557,1040432681274695830),(1558,114363102257291),(1559,968391031765778567),(1560,1040455773166624934),(1561,599232499111764944048062873734),(1562,13651113095330943262802),(1563,41377130306210330752672156457958498503),(1564,15369437304),(1565,11437499272096421175334),(1566,125908511481958),(1567,8412692696942356586638),(1568,29922832695026112912244742),(1569,1044962121573064870),(1570,128107534688406),(1571,1121530462130905249),(1572,127008760782983),(1573,1121528813870399654),(1574,1026942225102790813),(1575,8412710711890353062045),(1576,277328795044833386145847509058),(1577,1053963823470960778),(1578,1049465171377447046),(1579,14020102020550821240892),(1580,13651113095330943262770),(1581,1687726),(1582,136903761969247),(1583,4722789851473335492622),(1584,9187577558973266985127),(1585,927843788289327131),(1586,1080966175620202523),(1587,6774919088359350094984720541106190),(1588,8929251051358054056050),(1589,8633927509091969974410),(1590,1026919682832433320),(1591,837768498281513018),(1592,12802463769505168965646),(1593,56826413423925238221193362),(1594,842269349062525062),(1595,38690090862210908684779576),(1596,132506856521900),(1597,103916399616166),(1598,8080646800015084404883),(1599,316949224306275218258162835485),(1600,8523413693231168536710),(1601,1094503917571063974),(1602,101716571013289),(1603,65894427117316265315844242),(1604,1117025214511497389),(1605,316945295002213565533790887965),(1606,9150634525731381903510),(1607,132506722271444),(1608,1035929631335964806),(1609,123617129618052973334986786),(1610,6774904225824438227951665614864398),(1611,923341288442667156),(1612,73450730012249808406995078),(1613,101716571005070),(1614,1121521663957368967),(1615,75264155684704447117074579),(1616,8412683687543608770707),(1617,1067478470576758987),(1618,1089999760805240938),(1619,1089950282781990928),(1620,981903480250957980),(1621,56826413423925238221193367),(1622,8486321992267675230262),(1623,102816686710944),(1624,851283146326794409),(1625,995390085313699978),(1626,127008962691278),(1627,120960037683341),(1628,121510666248348),(1629,119860257620124),(1630,16711491744),(1631,102816551747638),(1632,7969961829223346929810),(1633,127005338222727),(1634,127008761045127),(1635,125358554357905),(1636,11745288327),(1637,98418035974282),(1638,1062978720112394410),(1639,136905372811433),(1640,111225898316026438285582384),(1641,945869184734249055),(1642,132506655162569),(1643,1049465722005479594),(1644,4722848418062922276878),(1645,11745443855),(1646,136905372598441),(1647,1085492869287575764),(1648,12617949363),(1649,104576031423286146071388186),(1650,932346290217803942),(1651,1103501769970024604),(1652,316946806159533126414877982790),(1653,4908912642396202648349303235002568),(1654,131957033476281),(1655,1121523315976298665),(1656,70428415445186744212054163),(1657,16617053857904990317674203731435069449),(1658,113813010899089),(1659,136901748514989),(1660,4746653366473757432139193024839814),(1661,136901480038566),(1662,9150422813659485626426),(1663,9150548930945954291766),(1664,118761685573767),(1665,1117024664621293736),(1666,74959009283906837427200087),(1667,9150670554526656077992),(1668,995415928669397190),(1669,16711606432),(1670,12282306720),(1671,1080981022584717456),(1672,11745321099),(1673,38689906390266571559239730),(1674,8597218685024632193230),(1675,72846193283931657754501288),(1676,11745411211),(1677,8929061902373466046630),(1678,16443179189),(1679,74962293173675168007315629),(1680,941344690761965702),(1681,1085492868012048537),(1682,128104850071694),(1683,4746653365566915461945481910894726),(1684,73146875099735434166681735),(1685,16711647385),(1686,102265051635847),(1687,1026938926500774048),(1688,1026942225773961431),(1689,13208386729564038815782),(1690,1116996073896124568),(1691,128106460790951),(1692,1067481767030939814),(1693,12617965749),(1694,130307899908262),(1695,70428415458710739180142726),(1696,1121530462936334519),(1697,72846193328982499582877852),(1698,40047760303843396544525760412719300764),(1699,64684320575458384507191430),(1700,1026924631440089256),(1701,11745214503),(1702,129206240796814),(1703,1974501),(1704,1094501715057696903),(1705,9150670531986265071789),(1706,74962293209725405503021223),(1707,101167351849095),(1708,130304611573926),(1709,75264635363083714307678375),(1710,69521130766643865874161798),(1711,75264635363083714307678358),(1712,16242204843),(1713,247605237042488134778759692312),(1714,8855410050012246818960),(1715,936862535235526801),(1716,14020070494802264154141),(1717,9150675058121249792105),(1718,1116991675178483832),(1719,16309338339),(1720,1089988765688963158),(1721,13355924648408021327914),(1722,1094498968359288949),(1723,8412557571909225930902),(1724,102816686661798),(1725,132506721935532),(1726,819740354534367366),(1727,828762948696924329),(1728,8892317050607614156998),(1729,16242204859),(1730,968375087236792473),(1731,13651113095330339184727),(1732,1026942225639727261),(1733,73148609120704910645952681),(1734,4464630029828476870681),(1735,2292182181531633852519286414000145),(1736,122105197404640455812202525),(1737,136355684065397),(1738,9150675030637351862389),(1739,38884584370724776037888227705829376134),(1740,124806650757288),(1741,74962256293718160435437736),(1742,8412557571359201657000),(1743,68915413320611904489603206),(1744,8412526040113757872262),(1745,134706416476340),(1746,1090003059340124272),(1747,1117012564825276509),(1748,1089990967061004381),(1749,1116992770998689846),(1750,16711647401),(1751,108203325485551235583762502),(1752,113811198918795),(1753,5050926655077383331691285249196232),(1754,8486479672687170502817),(1755,113643749955257346237980728),(1756,15089733908563463725062),(1757,136904768676024),(1758,102816082665638),(1759,103367622207080622914215958),(1760,136903225057464),(1761,1121515614361501830),(1762,127005875363979),(1763,100617059385513),(1764,6936818046012461760659),(1765,968375087236792467),(1766,69823878640316744065187990),(1767,544998783139414076),(1768,16175136975),(1769,9187568547372878717108),(1770,136903694671989),(1771,1121529363692978356),(1772,1121529363625836713),(1773,1384601),(1774,11437499272096421175318),(1775,121506236194840),(1776,119856968753176),(1777,66801232180508277658476742),(1778,113259898986520),(1779,810742502202212376),(1780,1053941280395296874),(1781,8412526040113959207050),(1782,927840490828922958),(1783,119857236893723),(1784,86446239585475346231984142),(1785,8486484121854260568154),(1786,32342160285471893740584982),(1787,1085466477988249768),(1788,11745411115),(1789,11744403495),(1790,117657945169943),(1791,579425458483194356601281904807),(1792,963872585039691799),(1793,117659959230487),(1794,564555065922452710034360025104),(1795,8486529193589024817254),(1796,1035926881885814886),(1797,1094495120404390089),(1798,28455084126),(1799,1396163716999208998),(1800,10551960980966120595481),(1801,136904701575337),(1802,157786026164253),(1803,16711983320),(1804,6774904233074746505169469876854798),(1805,1026942225639252121),(1806,972895731106341011),(1807,100949106390486919353589774),(1808,1558357077675171899),(1809,1914089222441812010),(1810,113811198886023),(1811,8080624277619236724887),(1812,1121530463808970936),(1813,136905573728409),(1814,963856087936098331),(1815,9187564044875984593067),(1816,16175169681),(1817,487304456093550977346198510397108112375842),(1818,129206979223647),(1819,118761148645521),(1820,1026939473034977425),(1821,1026908686508040337),(1822,1288108110657044502),(1823,1396207697397170198),(1824,1396207703839662130),(1825,7896057742844583190614),(1826,64684394326395986788859990),(1827,117658281517142),(1828,1035948325181448397),(1829,11745443879),(1830,136905372786895),(1831,136903560241238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456429,get4 s2456429 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456429 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc2721c3251c85 0x394e1648e51835a 0xccc19a897d1c85 0x9047254e55835a) (w 0xcd41648769055e 0x38f44ef4e578666 0x1a1c72b81b31c06 0xbf436f86db0d16)) (q (w 0x9a472a87f30276 0x1b6e4368857115e 0x1b6c18a8e550fe5 0x10ac45788f10cae) (w 0x25340cb442b90da 0x4ec4b846db85fe 0xc3c43687f31cae 0x1cb453d48f18666))) (q (q (w 0x21c28089251122 0x391445189971156 0x19cc3d986530ca2 0x2bcc3f988b1033a) (w 0x25c621581991c8e 0x66c3f986511ca9 0x25c621589710fa6 0x249a478ce4711e1)) (q (w 0x22c417e86730312 0x1fcc3658e4f0db2 0x1f4c701819b1bba 0x25c4457826911e2) (w 0xccc19a830f0592 0x21b442b842b0332 0x18ac175864a8313 0x1b2e66385328857)))) (q (q (q (w 0x29da478c0f10cf1 0x194c4cb49718846 0x38f653b852e93bf 0x391658b872914f5) (w 0x14b2727c0271725 0x331c29a4e5582be 0x3966269852e9caf 0x13546634e5b975e)) (q (w 0x2b1272ec52f0a62 0x19dc6db4e5f85d2 0x1aae3558b169cc3 0xd3a731c6d913ed) (w 0x39962f989b707ca 0xcc2076c0ed11e1 0x288c4a548f185d6 0x39a651185329ccf))) (q (q (w 0x39ae289851502be 0x14c429985151445 0x6260c4883e9cdb 0x71c29d861d0c05) (w 0x10e4576461d8e76 0x2d460da8b509cdf 0x38aa732c47f1cc9 0x176c5bd4e7185e2)) (q (w 0x332a5bdc5f30bea 0x7c461582c11a32 0x318414d8af69997 0x39d668c8b489ce7) (w 0xa741604e7783ca 0x14345764e798532 0x39ee2ce834e95db 0x16ca73ec1e51a35))))) (q (q (q (q (w 0x288c29744e189c2 0x39760d88e5c9cff 0xcca570cae10be1 0xcd40c482df1c86) (w 0x3a0630d88009c87 0x532363c6c704e1 0x23720a6c67d0d36 0x126234dc3571222)) (q (w 0x4a741c3370676 0x1e40ed8e8584ae 0x6ec05a86c69d0f 0x330e0458cc28d8f) (w 0x258607a89610e71 0x532029c0530305 0x250a0a6c07f0102 0x22c12c4e898492))) (q (q (w 0x3a3603c8bdc9d17 0x24a2747cd49065d 0x165c2bb4e91888a 0x3a4e11182548b2f) (w 0x31a26f5c00b1bd5 0x16ec38b4c699196 0x1a6c46b471780c2 0x4f445d469b91c6)) (q (w 0x248c5fb4e958ffe 0x3a660a58a8e9d2f 0x3a6e44981410fe1 0x18e274ec1ed1a35) (w 0x193274fc5510a9a 0x3d442c4ea18b1e 0x5143744ea39146 0x3a9e3458bf69d4b)))) (q (q (q (w 0x3812754cd9d15a9 0x2142702c007001a 0x83c68d4eab8296 0x5540a888149d5b) (w 0x3ac613487349d5f 0x1ff2759c1db1901 0x13a275ac7f10746 0x4b20c0c4eb0302)) (q (w 0x227275bc47f090e 0x1c4a75cc89b0b8e 0x3aee0058007001a 0x2c003800d0ded) (w 0x2314445890c9d7b 0x92463c4ebf9056 0x18ac3244ec18be2 0x3b1612485f09d87))) (q (q (w 0x3b1e0a483a909d9 0x1cba34dc69b1141 0x4f458f4e979d2e 0x36dc43e4b1f8746) (w 0xcca764c87510f2 0x3a5c3504ecb835e 0x3b3e09d8b169d9b 0x113a731ce630d45)) (q (w 0x4ec3d247118e22 0x38b44364ed18f5a 0x1c6e09d871a9c5b 0x3400580071039) (w 0x3af64638ebc9da7 0x3b5645f814b10f9 0xbf2769c8b51da5 0x3812526c86d149a)))))) (q (q (q (q (q (w 0x318c52a4e058f6e 0x4340b54ed78fa2 0x3b6652e8c68821b 0x19aa76dce791a35) (w 0x35c43344edd9d72 0x30e408c4edf9162 0x120624084a69dc3 0xcba721c1a91c85)) (q (w 0xe6c3ad4ee3848e 0x18544148b1c9dcb 0x15a430b48298c16 0x19042b74ee78c92) (w 0x15ac5714ee98946 0x3b9c3048ee9093e 0x3b9e41482c319f6 0x78415e849f0af1))) (q (q (w 0x184c3068b1d0c92 0x15e20f0c8291dce 0x12aa414c2bb0942 0x3fc0e24ee7981a) (w 0x3b646b64ee981fa 0x2e661938b989db3 0x227a775ca5d11bd 0x30f47734eed94ba)) (q (w 0x23fc3fd4ee786da 0x389c4a94eef9d02 0x24146818b11170e 0xdb461e8b3f181a) (w 0x3b9a681cba90ab6 0x73c74e4e278ab6 0x26cc67b8ea89d3b 0x3bb44504ea985c6)))) (q (q (q (w 0x3bb62aa856e9dcf 0x2bf2775ceeb11c1 0x11f45be4afd85be 0x12aa778c36d1622) (w 0x1c51b4ef386da 0x1c6cf4ef58232 0x15f46014d9f8016 0x3be60d4817e9def)) (q (w 0x3bee0e6859318f1 0x254c2f983db1649 0x2e641964b2586da 0x4f4437432d834a) (w 0x163c5714efd8fda 0x3c0615285109dff 0x3c0e4d98af71a35 0x7e656a81f91a35))) (q (q (w 0x3162782c57d0bd1 0x3c1e46f88d91b4a 0x315a652c5c71949 0x234c46a88d10c36) (w 0x29fc53887f49e13 0x3c3650187dc9e17 0x3aea787c5c71541 0x280c45d4ebb8ff2)) (q (w 0x3b1676283329e23 0x1bbc3998ef70ded 0x238c41a88be9e27 0x27278ac87d1006) (w 0x385c3a3409d8042 0x33561a38cd48e8f 0xfda70fc51f1c3d 0x147476343f78a36))))) (q (q (q (q (w 0x37660e78dd89d8f 0x26aa668c67719a1 0xd1c5e449ab9a9e 0x359623c8d649793) (w 0x174a358c1b90d61 0x6f4548454f8a9e 0x29a62908a688ba7 0x1132548c345164d)) (q (w 0x68c71d444d8676 0x2a5e2908a968347 0x78258fc19d163d 0x146470c41e185c6) (w 0x2c9e3398c768a33 0x374a5bdc1d516f5 0x26cc57b4c7785c6 0x2a3628d8a8c95ef))) (q (q (w 0x1aaa6e9c9b31ce5 0x353c57046ab8a46 0x348e1a38d2295c3 0x2f22671c51b19c5) (w 0x32c6784bc9871a 0x174e2a885d299e3 0x3992418c6751061 0x146c0c04e199a9e)) (q (w 0x11e28f80468303 0x146e4708f0711a5 0x23844568da51459 0xa460e451f8fbe) (w 0x9146f540df81be 0x73c16f8eac983b 0x211c3334e3b991a 0x23dc4b385030c72)))) (q (q (q (w 0x1e6c54e8dcf05a6 0x399630d831514ba 0x189431182d51b1d 0x18e431f85e70bd6) (w 0x1fec5ab87da85ab 0x1f525abc9af116e 0x3a453f4ab19562 0x39ce18a87769b1f)) (q (w 0x1372756c4f91545 0x21b2783c533161a 0x2ac43e14f1799fa 0x2ac630d84b919fa) (w 0x1fb278cc8351175 0x241a78dc86f0a02 0x36546b688190972 0x34147894f1d9bce))) (q (q (w 0x3c4e02d84f69a0b 0x3c7e3da819f0fa9 0x1f844578b411001 0x3c8e0cf87a49e43) (w 0x3c72792c19d17ed 0x1ffa78ec2c905be 0x12e440c4f278336 0x35b276cced91bce)) (q (w 0x31a2794c31f063a 0x29fa795c31f063a 0x29dc2994f2d8336 0xb6476c8d6c9e5f) (w 0x66c7914ed98592 0x13545d74a819502 0xd5c45b4f238a5e 0x3cce24b8c0f1e63))))))) (q (q (q (q (q (q (w 0x25de29989771e0d 0x387a79ac5c719a1 0x29244bb4f378836 0x2926282884292ef) (w 0x1062998a010081 0x28060e385050dd9 0x3ce645584b90fb9 0x1c005800d1a09)) (q (w 0x355c08140079032 0xb1418180c3049e 0xca400981e50582 0x7340e78ddb035a) (w 0x23fa682c2df065e 0x23fa47cccd111f2 0x7944b649cd939a 0x171c30d88f892db))) (q (q (w 0x275e29c89d691f3 0x7c45d485bf04a1 0x6000826e8b7f 0x9be45684b90fbd) (w 0x3cee6018a5d1ad5 0x3cf645484b90fb5 0x3c8630d8f211179 0x35c425c861b0fc1)) (q (w 0x3cf42be863b1e7f 0xcbc164851f1e76 0x6cc28fc9030ef2 0x26c41118cda9e83) (w 0x1f8c074832f1db2 0x6640098f411162 0x23e276cc1b31a0a 0x21ec43c88750972)))) (q (q (q (w 0x23e643b87cd10da 0x245a7a0c3151e11 0x3bbc7a08cd1194a 0x3ce479a8f3c9e87) (w 0x319452a4f359e86 0x1a2c79a88ad0fbe 0x24943ae87790f12 0x2a3a47cc8f91206)) (q (w 0x200c0748a558276 0x22c43f1887d1e6b 0x6b40cc8ed90a3e 0x195c437451f8366) (w 0x23fc3bc8719181e 0x21d470084b90c36 0x1f34436887b10f2 0x195c790471990fa))) (q (q (w 0x3b6648b89250d16 0x2354454865716ad 0x195c78c4b579db2 0x1a8c36c897512ce) (w 0x1f7c63287ff1706 0x2d5c46f88ad0f7a 0x1f0c6b487e096af 0x1fcc18a8ede9db3)) (q (w 0x14b427c8ed90972 0x1d743c485eb0826 0x9bc257857d1206 0x9be38c8b571e7a) (w 0x17ae4588f350fc5 0x2d5e29f8d9b0025 0x16fe5ab85bf0025 0x18ea28fcd050a3e))))) (q (q (q (q (w 0x39e4402423d847a 0x23fc7044b5783e2 0x12e4333878f11ee 0x365475e8de70b8e) (w 0xc7418f8de91032 0x186c4e64f19861e 0x21e443a85c719fa 0x273643b886d10f6)) (q (w 0x1a4436a8d8f05ad 0x35c4653829504b6 0x245c74f8eef040e 0x1a2c48187791e76) (w 0x1d0c2be88e9124a 0x123c56e42d78f36 0x1f0c3f08a7f0a72 0x35c462b448f8972))) (q (q (w 0x1e2416b8f39091e 0x1a2c3cd87431206 0x363c3ff448f924a 0x123c45686918fbe) (w 0x24943c4868b1e12 0x3c6447c89cd1206 0x295443e448f861e 0x200c3f180e91e52)) (q (w 0x1f6a247c48f1162 0x208c44388d51cca 0x240c3bc8eef05ae 0x1f8432b8ab085af) (w 0x12f45b046d58972 0x18ec12e82d30976 0x35c43d987d30cce 0x15f436a88e911ce)))) (q (q (q (w 0x1e243a182d71e7a 0x1c64481879b0ef2 0x1b5632b88ba85af 0x22b43ef87ff1b1a) (w 0x17ac13782d711be 0xc3c24786590e32 0xb5e665801284df 0x6b40d981b504de)) (q (w 0xaa4682851f0656 0x1a6c458426f8332 0x28d42a385f4891f 0x15c04783c5085a) (w 0xadc32d85db061a 0x95432c8d5503de 0x34ec636822304a2 0x353c0da89f9065e))) (q (q (w 0x28d421689308a3f 0xafc6648217011e 0x94468c859d0606 0x25b40f289ad18f2) (w 0xcac18f8d4916ae 0x85e6a781b50a3e 0x23c583853f1891 0x34644cd8245044e)) (q (w 0x337a2cec25104ae 0xd144db8a3509e6 0x10b42fa89870a8e 0x15ec60145eb9a9e) (w 0x11c46a469b8bea 0x2524417888d115e 0x2a2452e8ee70e3a 0x104c521846d0f36)))))) (q (q (q (q (q (w 0x1f0a023cd4f0d36 0x1a6e67e84b9062a 0x1a6c3f9831510d9 0x1a6c79f86668d37) (w 0x123c02389030f12 0x175c32e84df0bd6 0x35540f885c50bb6 0xb24636859d03b6)) (q (w 0x6b44fc832f1a76 0x85c6a781b50366 0x17d2023c26f0026 0x23c51a842d18aa) (w 0x95c68c85bb1aae 0x26dc6a1448f84a2 0x151c2d1892b068a 0x16766a7842d0bea))) (q (q (w 0x95404780091a8d 0x123c0f7859d0b72 0x92419489fb174e 0xcac5ab89e51356) (w 0x6d40098217008e 0x11e13781ad0366 0x2ea210bc2e10669 0x7c429f8b011582)) (q (w 0xb8478e426f8cb2 0x9bc32c8f18891f 0xb8416f88071ada 0x28e41998335063e) (w 0x3484099426f808e 0x3cec775459d8a66 0x33f425c8ed88b77 0x14bc27c87991dbe)))) (q (q (q (w 0x1c6618785bb095e 0x1f8c43e87591005 0x123c19387191162 0xb241998a3904de) (w 0x9be023833505c2 0x366c0f88d6104a1 0x4c19a82df04de 0x28e46fb426f808e)) (q (w 0x4a247cd0d0026 0x123c0ea83331a3e 0x280a023c04704de 0x1a6c137c5e91d5a) (w 0x15f434dcf39095e 0x363c3fd47199dee 0x1d6645488750fb6 0x1a46456869110f1))) (q (q (w 0x1f8c43e8d8f1005 0x107c37648079162 0x25b604885e891f3 0x17a416a80910329) (w 0x1f3443b87ad1c02 0x1ff44b682d4939b 0x3a46c789b10f4a 0x1a2c48187790eba)) (q (w 0x2440c9496d924a 0x1ecc71685e905aa 0x1de43ae896d1156 0xb56492868b1206) (w 0x17a40c9809119a1 0x1f0c3ee813b0b8e 0x1d744e682d50f46 0x249434589030ef2))))) (q (q (q (q (w 0x1d0c2be88e911ce 0x201c2be869b0f36 0x6b40da87590d22 0x240c49287890d16) (w 0x11c0cc86550ca2 0x2bac16342d58366 0x332c16f8d9b0c26 0xb540f8825700f2)) (q (w 0xb5602380130332 0x1792348cad91405 0x1d8c1878a031702 0x1dec3c0833312ce) (w 0x1a6e2be85c70c7e 0x1a3acc2d50669 0x2736460896d9676 0x1c42182351401))) (q (q (w 0x230443a87fb0f52 0x18943118823110e 0x18f477b85890b0e 0xb2416c82df0c7e) (w 0x1e243bc8e9f0eb2 0x1ea602386551206 0x208e42186531b4d 0x21f446e88030b8e)) (q (w 0xb2438c8f3c9403 0x194450087590f52 0x11c32a89030f12 0xb6416489cc8e33) (w 0x104c2f447a985be 0x3bdc2578f390a66 0xcd416487a90afa 0xb6416f896c8f53)))) (q (q (q (w 0x233c4b6c3350592 0x11c32887190f52 0x172c524471985aa 0x189431182351536) (w 0xb7c51680070c7e 0x1ffc3ac82c905b2 0x20ac48187890ef2 0x21e446988c71116)) (q (w 0x11c32a865111b2 0x22b447087df0972 0x1c64463896d0e32 0x3c9c3ef400785aa) (w 0xccc68c8c6a8e33 0x85c003475983e2 0x4c32882d50eb2 0x27ea003c0470caa))) (q (q (w 0x85e19789e51a0e 0x37c44368e010929 0x241c30c8617087a 0x2494345879b0e3a) (w 0xb546f88f1685ab 0x664492868b100e 0xadc51980790a86 0x26ac1228d3904aa)) (q (w 0xb2416c82df18da 0x39d216acd4f042e 0x31e44fd8759841e 0x201e0d68b3a8f53) (w 0x4c32987a905aa 0x11c00386510caa 0x33246a882c685ab 0x23a4b6c1f104ae)))))))) (q (q (q (q (q (q (q (w 0xccc04f896d1336 0x95c2f982330482 0x7c469c82511a32 0x194416a86550026) (w 0x1ea216ac047000e 0x4c1978217064e 0xb5c4e6c6510caa 0x11c00382d505c2)) (q (w 0x231c78788c2800f 0x14344c7834f1b26 0x14cc29784f90a26 0x14e46894047948e) (w 0x4f40c742d58c36 0x3af46ca8c56831f 0xc7440281e51bd2 0x240c3c4832f061e))) (q (q (w 0x382216bc01313b6 0x3af46ca863b0afa 0x129c064830c900b 0x1c12882bb056e) (w 0x88c18f85bb095e 0xb2416c82df100a 0x4c481877905ae 0x28061a88b6e8193)) (q (w 0x65405780e50cf9 0x87c03c86bd0326 0x16c412a8199009a 0x8d4111833314da) (w 0x35b479485390b8e 0x238446b87e311ba 0x3244718833111e 0x1d4416b82d905be)))) (q (q (q (w 0xbd43388a9d1246 0x32632c86550026 0x23042be85390ed5 0x31a475e8d951b3a) (w 0x276c0f28d6d1bd2 0x76c13982610026 0x361413e80fb058a 0x196400380c905c2)) (q (w 0x21d47a087fa8193 0x32c5a9856285af 0x346c14381db057a 0xc9c3fe467d8532) (w 0x1dae43b8de914fe 0xfc41bd862306b9 0x280c2f48667079e 0x1ff21aec0170b8e))) (q (q (w 0x21dc3b58a7f064a 0x158c4d8854b06ba 0x38c0ed81e50ac2 0x15f433e82c30582) (w 0x1e2433889230916 0xc3c3cd87431206 0x11c40ed8e3286bb 0x9841338b690582)) (q (w 0x199c2e585cd0a72 0x236428d88791b9e 0x237c415888b1b4a 0x27543a18f0906ba) (w 0x240c54e879b0f12 0x15fc486435d861e 0x3b6c0ed85610b02 0x188430f83d50436))))) (q (q (q (q (w 0x1d54333866b0b62 0x171c29c8789121e 0x21f446e89031c1a 0x223c46688e111ae) (w 0xc3c1ae88e31066 0x4c19a832f0332 0x11a1aec0070192 0xc547404047835a)) (q (w 0x104c29981ad04de 0x329446d887b0bca 0x12bc3c4875d0c36 0x240c3bc863b0b76) (w 0xd7416480c90afa 0x1e2402382d687e3 0x2a8230fc4af1206 0x2a6c3ff85cb0a0a))) (q (q (w 0x18ec25d8267008e 0x23643ef851b10f2 0x237c415888b1b4a 0x201411a861f07e2) (w 0x16ec3bc89d5095e 0x3240038903153a 0xb7c17082d90592 0x1884486404786ba)) (q (w 0x210c33383d508ee 0x201c40143f1862a 0x20cc2c0857f07e2 0x14e42e388cd111e) (w 0x1d544818789046a 0x392c2b043f19c1a 0x1d542d8821907e2 0x38342e38539121e)))) (q (q (q (w 0x21f446e884f1ada 0x11c47188e111ae 0x3241ae82d905be 0x19ac3298f1a808f) (w 0x1bb420f825e86bb 0x81c34981c70d86 0x8d413784af1dee 0x15f42f483cf0652)) (q (w 0x18942a88a0308ee 0x6b42e3830f0cce 0x185c528826e84bf 0x194c12f82770586) (w 0xcbc18786670c32 0x15f42e38cd1066a 0x38c50282fc84bf 0x248c796813b07e3))) (q (q (w 0x1f7228dc6710d1a 0x1ff228dc51b0366 0xcbc187851b035a 0x23a412f8877066a) (w 0x1d743c4874311ce 0x150c2be89030f36 0x1fea12fc0470192 0x194c45b8501035a)) (q (w 0xcd4197830f1406 0x97c46889030f12 0x194c45b425f808e 0x3cb228dc8430a02) (w 0x1f6c4d783f187e2 0x16063fd88750366 0x6cc3ef8c6507e1 0x19c434689230ffe)))))) (q (q (q (q (q (w 0xcbc18781ad10f2 0x97e064825f066a 0x24a421e8beb094d 0x18ec30c865310de) (w 0x1d743b086cd11ee 0xb2449e8cd1095e 0x19921f8c5c70afa 0x23e230fc6230a06)) (q (w 0xe84275441d883a 0x194c379886f027a 0x18ec31f8663097a 0x1d743b086cd11ee) (w 0x71c342841d0bca 0x21a443885c7062e 0xd741f8825d101a 0x6b43d687ed0c3e))) (q (q (w 0x171c2be82c9036a 0x31bc11a82e10f9a 0xd721d0c2df05b2 0xe84199830f064e) (w 0x171c0238543000e 0x97c16f82d918de 0x10740e3435d8192 0x14cc0da87ad04ba)) (q (w 0x104c3118625095e 0x179c2f2863b0c7e 0x1e443c7876311ee 0x2034637823506ba) (w 0xb24064887110d2 0x15f412f82df05b2 0x244496425d8b8e 0x6b418a87f50f4a)))) (q (q (q (w 0x17a40cc826f036a 0x179c3298533095e 0x248c3c484af0826 0x240c77b85e90ec6) (w 0x171c12e8e0d0ce2 0x15f412f82c9008e 0xc54280810c8123 0x6b43fe814b1e16)) (q (w 0x185a086c8b90332 0x1ff422a882d04c2 0x291c29783270a2e 0x194c45c810d0666) (w 0x1de4257863b0c32 0x3bdc491869f0d1a 0x1f746f486711206 0x150c003809110ee))) (q (q (w 0xb6416480470192 0x15f412f82df05c2 0xccc1938e068123 0x1e2428d87fb035a) (w 0x21d446885c71206 0x11c06480911182 0x24612f82df05b2 0x14040a085ab13d5)) (q (w 0x236418a86531176 0x2a744ba89030f12 0x43440387fe821b 0xb7c04888791d7a) (w 0x11c064825f05b2 0x43641188028123 0x35b212ec1ad0669 0x97416c82df100e))))) (q (q (q (q (w 0x240c3c4810d04bf 0x238446e85c710fa 0x11e06480470122 0x5ac764810f11fd) (w 0x1e4c3c7869f11ee 0x4f4197830f0dc2 0x1f3432b886f1e36 0x1fb402381990366)) (q (w 0x21d443c887b0c36 0x3c2a048c3350192 0xcbc33e82c301c6 0x243c0cc857d0cae) (w 0x43633889231c1a 0x4343fd83150b01 0x1c33889230d1a 0x43604880c9008e))) (q (q (w 0x43e6328b170f79 0x1ffc6e785010da9 0x237c137c7ff062a 0x11c0488335021a) (w 0x3b22048c0470ca2 0xb2443d861b122a 0x22da086c0910192 0x267c46a87fb18fe)) (q (w 0x129c255843d06a2 0x94432b81db0576 0x1de44028013044e 0x3cec481890f095e) (w 0x11c003810d1c1a 0x24416f82d90592 0x237c13788788123 0x24606480470122)))) (q (q (q (w 0x4360cc81b5021d 0x242087c2611059 0x39f2048c0470ca2 0xc9c197426f839e) (w 0xe8612e809086bb 0xd3a1f8cb3b18dd 0x143428981d5131e 0x291c299852f100a)) (q (w 0x3cec48184af0ef2 0xb240038091035a 0xe861d082df05b2 0xb6416f88071d79) (w 0x194404883a104ba 0x195c78a4091808e 0x1e24338868d008e 0x32454e89751206))) (q (q (w 0x1944048825f0122 0x83c6814047808e 0x24659f8c311c4e 0x366c064c2df1995) (w 0x11c32c853f0026 0xe8616f8e9c84bf 0x97e023825f0b7e 0x146e18a813b05f9)) (q (w 0x34643098ee9058d 0x7c466582df1b36 0x11c003825f0026 0x1f840cd8800808f) (w 0x331c50e8a3e84bf 0x66c0c744338866 0x21dc3e6886b10de 0xfec76e418f8fda))))))) (q (q (q (q (q (q (w 0x1a8c35389671292 0x27e46c585f48b03 0x1c1424745bf839e 0x188616c8b5e8c27) (w 0x35a2335c453191d 0x33541a7467d8a02 0x278a349c5090a16 0x35fa34fc1cf05be)) (q (w 0x147c1958d49060a 0x184c02380131a9e 0x19ac504432b808e 0x7bc15d85eb1c76) (w 0x1ea410b8d390bb6 0x1a7c4d58d4f0cba 0x1e457582c28a3f 0x31b412a8ba705b2))) (q (q (w 0x26ac28f8c890b72 0x11c0098d4f0d3e 0x17ae0cc832b000e 0x17aa137c2df04dd) (w 0x28cc24745eb835a 0xcac13789ab0bd6 0x185a137c0470026 0x24ec1a784550902)) (q (w 0xaec15b8c8d0bea 0xb7c58385db1a72 0x19544e685430f52 0x353c003826f0ca2) (w 0x23a137c0470026 0xcae6b08c311892 0x704047846117b1 0xccc04f832b12da)))) (q (q (q (w 0x31b460e82410be6 0x34640648ccb05b2 0x9bc0f8825104ae 0x1c02380131a9e) (w 0x11e0d6810c800f 0x372a04fc1e51a31 0x20c5ef40c984fe 0x9be07e86b4821b)) (q (w 0x2902116c22d1b61 0x224a195c2c70196 0xfda240c86b1d32 0xd5c44f45eb904a) (w 0x19ae0308bd68c27 0x303c24b861311a9 0x1ad60658ade8c27 0xf02361c9e7080d))) (q (q (w 0xec427b43c18802 0x290401282568dab 0x7bc00286530cb6 0x22aa3c8c9890ed7) (w 0xec451148058a42 0x147429188929047 0xec45c8840a904b 0x1c06337870091cf)) (q (w 0x14380842311cd 0x3fc1b78a0b0ca6 0x7bc71247018f22 0x148c44b47018e02) (w 0x23a6291889891cf 0x143808d291329 0x196c329879101fe 0x23e6291889c8e03))))) (q (q (q (q (w 0xdc422e853f0af1 0x1e4438081f5167a 0xdc64cb81f58cae 0x2adc255845506d5) (w 0x147445b436b943a 0xdac1a184588e03 0x30fa1b5c37101fe 0x287c255836b0116)) (q (w 0x11a41b880ff06de 0x20946178005143e 0xdae1b880ff03ea 0xdac1b8c51d1169) (w 0x1406f41f583ea 0xdae291881481bf 0x20723c8c5e11999 0x32e42ef490d8a3a))) (q (q (w 0x24560d68ae319f6 0x101a49ec51d1175 0x130424f896d82be 0x27e602d840e939b) (w 0x25b622a84a112d9 0x25b2502c22d1669 0x11540af84a113f2 0x127c4998a1c92db)) (q (w 0x287e0448b349413 0x96459a4a33904a 0x145c2428617057a 0xd8c5328a330eca) (w 0x19ac50484a30a5a 0x24341b8896d0caa 0xaf641281f501fa 0x18b2112c2250015)))) (q (q (q (w 0x26b4112462d84ee 0x2b32112c371166a 0x18b41124a098c52 0x57c50e84a30806) (w 0x150c4b682bd0846 0x209448683710ca2 0x194c4cb81f501fa 0xed450f840c844b)) (q (w 0x57c22a8a06857b 0x130449a462d8846 0x2f9406486170992 0x2122064c27f08c2) (w 0x18541a78a37076a 0xaf4503427f88aa 0x150c064890d04fe 0x7d41b8862d0ca2))) (q (q (w 0x194c4cb82251416 0x251a112c653104a 0x1484454427f8a42 0x212629088ac857b) (w 0x23dc3ae87890479 0x29b425d87530e9e 0x171c2be866f1376 0x12bc551423d8a72)) (q (w 0x282c6508a069153 0xd4421e8ac8928f 0x23dc56e8c350c72 0x1e243c788ef0f2e) (w 0x25b62be85390cde 0x26ec50fc51d1179 0x22e2519c93d0e02 0x25b42494a3f8a3a)))))) (q (q (q (q (q (w 0x230c6c988cf1493 0x230452ac8c71196 0x233c4b686649547 0x171c465866f1b26) (w 0x2b062648e169563 0x226a564c523113d 0x10f461a4adf8a46 0x2cf655680b095d7)) (q (w 0x13244d0861b13ad 0x186c52449d7895e 0x19943478c349493 0x131c5ea468f8cde) (w 0x2bae57584a296a7 0x1e045a387631565 0x12bc4dd88ff0736 0x2ace2be85c70cde))) (q (q (w 0x1e416180e30319 0x19ec13082c90d46 0xb543338b2712ce 0x1fcc11e83150736) (w 0x6cc0d687d31c5a 0x21b455989fd0332 0x205c44088a5115e 0x14842e3857d1ae2)) (q (w 0xaf442488051346 0x7d4337898d12ae 0x8f632b865b044a 0xb1c16481db1211) (w 0x15c4b580c70586 0x101c1a8849b09ee 0x28741d8840d139a 0xaf625781f50cde)))) (q (q (q (w 0x26ec16ac2f71215 0x232c4618d930a72 0x12bc32b82bd05ef 0x171c55542bd8afa) (w 0x15f433788c31b26 0xaf4209815f100b 0xaf626084af0cae 0x63453680e51745)) (q (w 0x1d243a089230ea2 0x76c36e8565043a 0x31c40182c7062a 0x15c39980ab02a2) (w 0xd4424d84f7026a 0x10344e6840700f2 0x14c41e383b10332 0x171c0af8a1d0a72))) (q (q (w 0x223c47187e310fa 0xaf446788dd1066 0x195c32d84df03ea 0xaf626084cb07da) (w 0x149450982f7119d 0x131c2578657057a 0x76c489863c857b 0x31c16182c70592)) (q (w 0x126c602805712d6 0x103420389cd06a2 0x7d43378a1d0762 0x14e4509815f095e) (w 0x238446c8da511be 0x130432b82bd118e 0x1df416142bd898e 0x25ac0a880c705ae))))) (q (q (q (q (w 0x273424d8c0500ae 0x28741d8840d080e 0x195c32d81f50cde 0x235430d88c1095e) (w 0x2304509815f044a 0x130426382bd11ae 0x56a15ec23d044a 0x9545b3415b835a)) (q (w 0x1b76337875e85af 0xb5e02e866f05ad 0xffc20184f702b6 0x9bc32d84530946) (w 0xaf4297852d047a 0xc540d687f882b7 0x364c2be85c70dba 0x1b7646388c310e6))) (q (q (w 0x104c36e815b02bd 0x195c15e852f0a5a 0xd3a0adc2250cb6 0x13c4251836314aa) (w 0x195c27c850b0a12 0x13dc20182d68e83 0xeec16bc4530946 0x56c467873302be)) (q (w 0x8940fa87410a5a 0x56e11e82bd04de 0x230429682d702bd 0x1d141a742d78776) (w 0xb5c285850909e2 0x9bc0ad88c10dde 0x56e11e81f5057a 0x21ac75783150fe1)))) (q (q (q (w 0x10f41f9839b09ee 0x12bc4eb890b1376 0x2baa15ec61b0a72 0x1cfc3ae83510f2e) (w 0xaf429684130bca 0x171c4b684f90cce 0x15f429c861b1492 0x23e456f8ac91342)) (q (w 0x19bc11e815b11d2 0x195c32d822503ea 0x18bc1718f0282b7 0x10a40af8a2f047b) (w 0x26347248a230a5a 0xaf60ad865b044a 0x10a40af823d1599 0xaf42648acf1c2e))) (q (q (w 0x8f60ad865b044a 0x57c5118d3f1451 0x385c61b42bd931a 0x13cc15e84c90946) (w 0x8f4285850909e2 0x8f60ad822503ea 0x14b415ec4f11a29 0x2cf41a28bc91452)) (q (w 0x8f44ab88e718ba 0x24320adc22502b6 0x7d449984ad01fa 0x28fa11ec825132e) (w 0x10f424d8c3517d2 0x3216bc825132e 0x7d404685d905be 0x33d459a408d8012))))))))) (q (q (q (q (q (q (q (q (w 0xa5c520840d011a 0xb1416386590766 0x267c29c81db147e 0x8f41a8849f1216) (w 0x1de4477879705ae 0x28740af861b0c72 0x151433784af0982 0x287c1b88825132e)) (q (w 0x2cd211ec7010afa 0x23dc55d42d79636 0x74c0e6876103f2 0x33342e285e10bca) (w 0xef4116841111e6 0x15f40fa866f0cba 0x108c21784130e02 0x209449e823d0a5a))) (q (q (w 0x8940ad8a1f0c36 0x171c4e38c3487e7 0x128461944ad8cde 0x28fc32c822d07e6) (w 0x10f422b890d095a 0x104c380857d132e 0x24f411e852d02be 0x186c1b881f5104a)) (q (w 0xfce112815b143e 0x2094256ca050cb9 0x129c0fa80fd121a 0x89449e823d07e6) (w 0x33a22f0c15b132e 0x178432c8a3f0a72 0x104c1f984a306a2 0x265c337823d0a5a)))) (q (q (q (w 0x24f42be8225143e 0x23211ec15b0e02 0xb1c1c582970152 0x7044cf81db058a) (w 0xd4466688ef00b2 0xf9c20689cd0ef2 0x1dd431c878507ca 0x132c2928527143a)) (q (w 0x15f40fa866f095e 0x934666408d8c36 0x3f431a8adb0656 0x11ec53e840d069e) (w 0x2432195c6591802 0xe2e25380fd140a 0x28fc046832b8656 0x7d411e84f91492))) (q (q (w 0x24f41b88a1f16a6 0x56c4cb8701104a 0xe2a1f9c2250a8a 0x2341f9815f08f6) (w 0x8f427c8a49147e 0xdc449e87010a8a 0x265c4128b53143e 0x2360fa815b044a)) (q (w 0x129c07e84ad1219 0x2d4c56680b108fa 0x13241b88225104a 0x56c4cb808d133a) (w 0x15ec63b423d83ea 0x28fc29c85c70e7e 0x104c1a8823d0cb2 0x11f43178acf0946))))) (q (q (q (q (w 0x132456680b1090a 0x287c5a9808d133a 0x1c04412893d06e2 0x894337815b132e) (w 0x56e5e4843a811b 0x288c6da8e351825 0x265c2168475131a 0x14c44da8a12844b)) (q (w 0x265c216898d128a 0x31541128d80847b 0x7d44cb85f5047a 0x17d2112c08d085a) (w 0xf944c3423d8aaa 0xe2e5fe83630be6 0x25ac06387a9146d 0x126c2ed8c0500ae))) (q (q (w 0x28d420689cd0be6 0x261c498834b0a16 0x10b40fa84c9098e 0x195c32d8225011a) (w 0x286c2aa834e87e7 0x142c28484f30bea 0x10b41f989ff095b 0x3bd21f9c225011a)) (q (w 0x178632a82770d3e 0x36742dfc2df0b7d 0x178651b85e10cba 0x24344fd80c90b7d) (w 0x176c0d685e10112 0xf9429885d50a86 0x17cc1ed89cd081a 0x23450e84c9085a)))) (q (q (q (w 0x8940fa83f306e2 0x145c2428d408193 0x27fc2fa859914ca 0xe2c4e48371085a) (w 0x27fc1f98225085a 0xcaa2dfc08d0192 0x27fc2df865116a6 0x8941f983710192)) (q (w 0x326046842d03ea 0x255a112c3dd0be5 0x3f4611432b8192 0x12743d48c3287e7) (w 0x147c4ca43b7876e 0x287404683b702aa 0x7d41f9836b11ce 0xcac06488250ca6))) (q (q (w 0x17cc2ea85db0cb6 0x234567852d143a 0x324195882511ce 0x13c468a85f482ab) (w 0x20940aa850b143a 0xcac064808d11ce 0x21ac280884282ab 0x2ab21dbc8930fe2)) (q (w 0x239c4128a43143a 0x10c421a832b0192 0x2622046c08d02aa 0x32604683a11b36) (w 0x119c26e81290d69 0x17c27b415588f2 0x14fc064405f8776 0x265c32d86570ca6)))))) (q (q (q (q (q (w 0xb1c0f889888193 0x119c06280cb0657 0xfce04689970ca6 0x9fc06080c70655) (w 0x7d41f9805f09ee 0x263451183b109a6 0x255c04689970a5a 0x28f41a740c78192)) (q (w 0x265c063850b0a12 0x31e0468957131a 0x26240f8899b1691 0x194c2c8815500be) (w 0x265c046865b0cae 0x31c298895713fe 0x1a4c063808d14de 0x2344cb898d018e))) (q (q (w 0x3267768c0c818f 0x302c60a81c51861 0x3ba4598415586da 0x241213fc53f038a) (w 0xec45f4827f164a 0x55426484c7143a 0x254c1b6840f00b6 0x2342ad81f5187a)) (q (w 0x366c62d427f818e 0x194c29f865b0742 0x21aa195c27f011a 0x195c19543a18a46) (w 0x16544728bba8657 0x142c284834f06d2 0xcac2648e17159e 0xeda195c0c7011a)))) (q (q (q (w 0xcac41243b79d72 0x146c435432b84fe 0x7c44ca43f38fe2 0x196c0048a4108cf) (w 0x1376046827f104a 0xb1c13a8bf90019 0x117c66985f50ad6 0x14b450e84dd06d6)) (q (w 0x2a64063823d03ea 0x9fc41286570a7e 0x15e213ac32b011a 0x14fc13a849f08ce) (w 0x2094046852d0cae 0x2094329827f018e 0x8f4412869304fe 0x31e046827f0656))) (q (q (w 0x31c21684670119 0x9d468c899484eb 0x10c450e826f06d6 0x2094473895703ea) (w 0x316a13ac0c7085a 0x9bc1b5808d1b8a 0x20944ab80c70a56 0x33b4615426f83ea)) (q (w 0x32424f8c5b0e62 0x14fc137852f0992 0x255c13a808d0cae 0x9be4128653104a) (w 0xda41c789991329 0x9bc2858509069e 0x2344ab88e7104a 0x114c0af426f818e))))) (q (q (q (q (w 0x2442648b1104ff 0x9d406386570a7e 0x9bc046855b187a 0x244414864a8657) (w 0x16f416b436b9622 0x554255836b0a7e 0xdb41958a1d1de2 0x9d42ad81f5187a)) (q (w 0x31c1378423011a 0x15e4201825683eb 0x9bc063898903e2 0x265c32b853f011a) (w 0xef416b41f583ea 0x57c50e8b2c84eb 0x108c046855b187a 0x277c0fa80c704de))) (q (q (w 0x148c42a408d83ea 0x39c6ee40c7811a 0xb4431e87830da6 0x12bc265861b1bca) (w 0x19bc567852d1342 0x7d61d080c712ae 0x9be00480c11851 0x129c13781b30201)) (q (w 0x14ac66f8453156e 0x10c44738957011a 0xb5e47389570b06 0x30413783d709ed) (w 0x255c04684a71982 0xabc52785e48657 0x1dcc3b786d30ec6 0xdae33782d113ba)))) (q (q (q (w 0x17943b080e70c09 0xdac4d087470af6 0x343c6f2832b087a 0x9a433781b50366) (w 0x23e42e38413018e 0x14ac56f83a105ae 0x196c32b853f03ea 0x161c22644679592)) (q (w 0x124c2f280b30a96 0x259c3b18ddd0c06 0x1dec3c086d30f2e 0xdac31e87830ef2) (w 0x37941e3861b05a2 0x13242658a1d1342 0x19bc233852f095e 0x9a44ab848b11ce))) (q (q (w 0x23e42e38413018e 0xe8429f81f505ae 0x195c56f8ac90cb6 0x1a3429183f286d7) (w 0xcac21e86070ee6 0x31c13481ad0366 0x14ac56f85390742 0x26f46f2432b91d2)) (q (w 0x12bc26484cb1342 0xdac474832b0a5e 0x7d420982d711f2 0x255c32d865715be) (w 0x15d20fac0c71592 0x379216bc57b03b6 0xcae06382d10366 0x20da1b5c3b11439))))))) (q (q (q (q (q (q (w 0x195c32d808d0f52 0xfce4f887da8743 0x85e16481ad042d 0x377462c80e70fb9) (w 0x1e0c3bc86d30f2e 0x9a41f982170c7a 0x196c337861b0742 0x4d403c81990cae)) (q (w 0x39c4bc8ddc8743 0xe8443387e3042e 0x66432b865b011a 0x2a6a1d0c13500f2) (w 0xbfc30f863f0436 0xc5436c896711ee 0x98c40086a30d4a 0x39c4f88151031a))) (q (q (w 0x219447186f105a2 0x1f84446882f11b6 0x23433783a111aa 0x4d403c81990cae) (w 0x186c07388fa8743 0x21ec43e87cd042e 0x23433783a110a2 0x1e40cc86570cb6)) (q (w 0x14c402f84f7026a 0x126c0fa840d1586 0x261c2e285db078e 0xdac4a984070be6) (w 0x12bc32b81f5047a 0x85e26384cb0992 0x2342ee82491a69 0x1c44df8ee28743)))) (q (q (q (w 0x28741f5816f012e 0x2341b5840d09ee 0x17c26584c90a62 0x230417b88c680bf) (w 0x132c25783a100be 0x14fc0fa82170122 0x213a04bc4c90cae 0x17740e681fb1a72)) (q (w 0x233c1b5805f1572 0x24432d808d012e 0x195c29f81f5042e 0x13d45f3405f8992) (w 0x62202fc1f500be 0x23402f80978a42 0x2014467405f8cb6 0x2440af88c1118e))) (q (q (w 0x12bc29f84c90982 0x17c04b842d0826 0x195c32d81f5011a 0x13dc60f8b6680bf) (w 0x5be251840307fe 0x2343378453156e 0x7d429686570cb6 0x1b74460421780be)) (q (w 0x14bc32d821702be 0x14fc048852d0826 0x7d402f89ff0cae 0xbde06084f6842f) (w 0x128c0d983ff1982 0x233c0af8453094e 0x7d4296808d042e 0x5ba10bc05f0a5e))))) (q (q (q (q (w 0x57c2298ab71622 0x23433782171c2e 0x7d429686570cb6 0x23432d809700be) (w 0x25e046809680bf 0x5be046851d10b1 0x16bc026854d0d61 0x9a4132855f0cce)) (q (w 0xd442e285850b62 0x2ff42f9853918b2 0x1e5c4b38b250e02 0x1de43bd88ef0e9e) (w 0x132c6f082d10c7a 0x265c33789ff095e 0x267430d816f104a 0x7d602f8a3f143e))) (q (q (w 0x186c41282d51465 0x287c3808539127a 0x265c0fa809115a2 0x17c51f899d104a) (w 0xaac62c41f58a7e 0x23bc3cb88f70ac2 0x14e42f2875d0ec2 0x2442e387010afa)) (q (w 0x7d4209842d127a 0x265c3378a3f0a7e 0x267430d816f104a 0x28720fac05f143e) (w 0x175450e42178766 0xb564ff82ab8be6 0xef410b891b02a9 0x34f41f5436b92a6)))) (q (q (q (w 0x76c29881ad00e2 0x23bc2038351133e 0x176421388ff0ef2 0x287459a840d0112) (w 0xdc44cb84af042e 0x14744374071904a 0x1514038852c842f 0xb5449e836b0e02)) (q (w 0x186c1b88825132e 0x17c0fa8a1f133a 0xdc450e899680e3 0x37842bd8b6a8743) (w 0x243460a84cf0aee 0xdb40b783710cde 0xe844cb88251816 0x18043cb877904ea))) (q (q (w 0xdb45888537087a 0x267450f89970122 0x9d602f83a1104a 0x5bc16881b31bc1) (w 0xacc2018d4a87e7 0x251c22b80e30946 0x30ba213c15f0846 0x57c21381c11992)) (q (w 0x3532116cccd045a 0x171459a822d0802 0x1e0436987630bca 0x14bc1f9863b0f06) (w 0x5bc1b889970cde 0x9d4380857d0742 0x186c0fa84130846 0x10b449e899d143e)))))) (q (q (q (q (q (w 0x1c602f882500e2 0x192c015811d0201 0x3bc46058c310956 0x1324412808d06da) (w 0x95c59a41f5932e 0x1934164868903b6 0xd44201873f0af6 0x11f450384a301c6)) (q (w 0x7d43808a2f0a72 0x19bc51f853f0b8e 0x104c5e4816f143e 0x13240af893d0846) (w 0x8b64128371132e 0x40401285bd1421 0x7d4255864b023a 0x2341b68ef11816))) (q (q (w 0x47641289970992 0x20945f18d251669 0x89c64d8dea83eb 0x7d43268b3504aa) (w 0xffc4cb84c906e2 0x11f431784a30806 0x57c116811d145e 0x2b3c5e4852f13fe)) (q (w 0x20944cb80710992 0x194c02fc05f06e2 0x265c592882480e3 0x1ea459a411d80e2) (w 0x287408e85f30bb6 0x19544cb8acf06e2 0x2cca08ec07100be 0x1d4c07186d311ee)))) (q (q (q (w 0x184453680a50eae 0xdb4064839b0a6e 0x7d6257866f12a6 0x34e4128824307d5) (w 0x267c0ed8459185a 0xaca116c40706a2 0x24340ed846112c6 0x9540458251080a)) (q (w 0xed42d9821908b2 0x23bc3a7822d0736 0x1b3c3c187790da6 0x24f42e381f50e02) (w 0x17c4128655023a 0x287426384af147e 0x132c6f082d106e2 0x5bc4cb8acf133a))) (q (q (w 0xed40aa411d80e2 0x14b20fac9531646 0x9846ba411d823a 0x8b633782b10c76) (w 0x23dc11683f30a5d 0x17943b387610da6 0x28242e3899d0afa 0x38c58887010a86)) (q (w 0x18b449e8a1d08aa 0x10b4214842302be 0x19bc51f811d0826 0x265c0b78371104a) (w 0x552038c05f00e2 0x47648d8953077a 0x17e02f865100e1 0x16542e3868f11d1))))) (q (q (q (q (w 0x193447c843d0c32 0x26845df84cd0c96 0x17c27c85330656 0x18ea038c2c91592) (w 0x1b4c47b82b305ae 0x124c07187930f1e 0x33541b488f90956 0x31c02f84f90cde)) (q (w 0x1992063c61b15be 0x18ec3bd896717a6 0x13e433785f50af6 0x3094249422d80be) (w 0x31c474822d11f2 0xd3c27c866f0c36 0x239c50e8adf0a12 0xaf2063c05f0a16))) (q (q (w 0x31c4d08a290b2a 0x2b7c038853f1592 0x239c50e8509069e 0x1c632b805f0a16) (w 0x2302063c23d1a61 0xd3a116c8c31562 0x90e26484c7119e 0x9d61a783631bc5)) (q (w 0x2444a983b90a7d 0x13e45518a1c857b 0x195c264805f0a16 0x1c426480c7057a) (w 0xdb46f140c780be 0x231c70b822c857b 0x12b415e865704ea 0x31c284850b09f2)))) (q (q (q (w 0x1c6329805f00e2 0xd3c1c285251a11 0x239c02f85090a16 0x2ac46f440c780e2) (w 0x231c70b8c3d0cae 0x25440eb81d103aa 0x31c216852509f2 0x1c6329807100be)) (q (w 0x1c6038865b012d 0x25e4a983d91645 0x265c02f842d0716 0x1c02063c071104a) (w 0x31c49e80911492 0x267427c8a3f0a7e 0x17c4cb8825143e 0x196410b422d80e2))) (q (q (w 0x19943c986d31bba 0xfcc2f980e30b8a 0xd3c23d8b0d142e 0x13e4337842d0fce) (w 0xdc430d816f132e 0x1c4412899d00be 0x1b4c07382b084eb 0x23fc6ef878305a2)) (q (w 0x265c02f84af0996 0x277215ec07102de 0x1b4c3cb82b11762 0xfcc31d87830ef2) (w 0x85c13482bd0a66 0x5bc4cb866f0cb2 0x24f4380857d0c36 0x26741b8836b00e2)))))))) (q (q (q (q (q (q (w 0x20945a9822d04ea 0xaf60388a1f132e 0xb446ef8ddb0b39 0x1c40b7805f0592) (w 0x18ec3648ddc85af 0x19642be821705ae 0x286458880e30e02 0x57c513847b090e)) (q (w 0x108c2948525085e 0x8b413a893d057a 0x17c3378b530c36 0x5bc1b88825132e) (w 0x8b60388a1f133a 0x254c168869b0e01 0x149c26587751bbe 0x5bc412866f095e))) (q (q (w 0x24f451f8997133a 0x1c402f8371018e 0xaf60388b3484eb 0x185a195c66f139d) (w 0x24342308d970386 0x18642a182bd185a 0x1c042be83f30656 0x265c412822d03ea)) (q (w 0x31c49e8a3f0b8e 0x17c27c8071133a 0x265c41282751236 0x2fd413a853300e2) (w 0x31e0388825132e 0x9843b382d71605 0x150c2be86170bca 0x38c58885c70e02)))) (q (q (q (w 0x24f422a8487090a 0x10a40af862d144e 0x14a4292842d085e 0x28fc06384130846) (w 0xdc4412805f0cde 0x265c116899d02de 0x194411640c780e2 0x266c11240c7818e)) (q (w 0x2cd4038882500be 0xdc45dd82259726 0x132448d81f500be 0x1c44cb8825018e) (w 0x36cc517422d811a 0x17c1b8822d04eb 0x31c264891b03ea 0x8b60388997104a))) (q (q (w 0x246c0fa82250be9 0x265c41280c70992 0x2fba112c08d00e2 0x17c0468455090a) (w 0x1c44cb80c70992 0x19344f18be285af 0x12c0c6432b8caa 0x8642d885b31882)) (q (w 0x7740ef8263046a 0xac40fd800d04a2 0xcac16482ef0566 0x129c0718655042e) (w 0x22448680ab08c2 0x248c369874f166a 0x18ac33287930f12 0x28bc03c85c70c32))))) (q (q (q (q (w 0xf64112840d127a 0x150c11682d7069e 0x19bc48d81f50e02 0x20940b784f9011a) (w 0x132453285330332 0x17c1b88997018e 0xaf2025c071147e 0x2345dd8b93169e)) (q (w 0x246c08e837100be 0x31c26488250096 0x12c3288071132e 0x121432880b082df) (w 0x12c08e816f145e 0x13241b8882500be 0x12e0638071132e 0x40208ec1a71971))) (q (q (w 0x3064505811d1236 0x234299804b17aa 0x31c264882500be 0x28ba025c071132e) (w 0x23623d84851622 0x12c216842902be 0x20941b880c70992 0x12e02f8071132e)) (q (w 0xbfa02fc4b90fa1 0x34467940719d36 0x185a063c115022e 0x18a422a864b127e) (w 0x5be2c78bb8823b 0x132459b84550b19 0x11ec2428616831b 0x132470b808c83eb)))) (q (q (q (w 0x85e1c284a2811b 0xcd419989bf0ed1 0x8b6463834e844b 0x4b4098829f01c1) (w 0x4c62f58ce281c3 0x8d6437886b10ee 0xe14323860b0945 0x2b5c67142bd871e)) (q (w 0x13a478888b885af 0x12c4b389750657 0xdc669b8c1486d7 0xe2e23d89c90a2d) (w 0x316c1d0cd390be5 0x19442fa83710caa 0x19d456b43718a52 0x21dc3f688790d42))) (q (q (w 0xed6025886f10d6 0xee601480250955 0x316a1f5c1b5011e 0x338c3fe43f384ae) (w 0xbfc18a87f10fea 0x3c2c35186d912ea 0x8641ffc04b1bde 0x1184253825501c6)) (q (w 0x194412b8d01037e 0xfae1f58c5b0332 0x6c449189370f99 0x29ec213c7ad0e5e) (w 0x1fb443c813d163e 0x2144437886b10ee 0x194427c837107d6 0x33021b8c04b0caa)))))) (q (q (w 0x2429481b30716 0xfae3398ad68717 0x27a21c5c38b06e1 0x12c4ba836b09d2) (w 0x1cb43c4832a86d7 0x12c17f86df0dae 0x1fc403e87a48657 0x1a8c6f8832b062a)) (q (w 0x145c3b2821906d6 0x6d4660843d08f6 0x66432a84f90366 0x12c3288def0012) (w 0x657 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,136351723815006),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,1425502),(12,136903627743435),(15,127242025229758921382625287),(24,6124994650490130194503),(32,7674602227371703672972),(35,10552618576337819271247),(37,95),(39,126033247002113479417102347),(40,544755279439118145865691332752),(41,66497856824778177679360139),(42,111611974123661),(47,7600743172038122463310),(53,6383294111765882896523),(56,777492238729148972721857060906),(58,8633913992245572591751),(59,51989713904173907562283144),(70,75264487703579776154984648),(72,74962330121229603585056975),(75,70730683838633239379574991),(78,114910240563337),(79,100617059377291),(82,1040449725517127830),(88,616567288431679170618536394952),(93,8154433759264942268552),(94,544757697290703330278909321356),(95,9187568541327712256160),(99,209530010094338696736556621852831749666599765115322385),(100,9150666051479267909830),(111,8929206034601757237383),(112,534854175943384603354314457224),(118,14351864157160289263626),(130,117659959230615),(131,12618090910408166268998),(134,129204361502859),(135,1414228695392411677),(140,1026919683100868776),(142,5050921698480637400433887798542482),(152,32342160285472444838887450),(159,703177750965524787600633831443),(163,38689869442725882091987023),(166,1825612478804273427330400673480719),(170,8523368657784717525126),(173,75264561576121164908560528),(174,119859250954395),(175,125358554357967),(183,75264524642109967430238414),(192,57491443542417847953778846112267059206),(196,117660227911766),(197,38688983926947801589170246),(198,75264598474116210959696072),(199,318540521079520479959828728645218772107278),(209,125354862911633),(223,91819019944070),(224,94018043199622),(225,98416425255046),(226,124804368777350),(227,14905419600110310195234),(228,95117554827398),(229,99515601338502),(236,194621209362531),(240,1121529913381937335),(241,1324114368224616454),(243,96218610016391),(245,68915671629080378624761991),(250,1094498969097773234),(251,8560329705972183711912),(252,599232499111769452597506064552),(253,1035927981128999046),(255,132506923434189),(258,7302553858654636807934968194465862),(267,972895731106586825),(271,1342104577746755594),(272,1342130966025822218),(274,9150422830156925337752),(278,1080980472493310064),(279,1053944579064430763),(280,1053937981860438154),(281,1053944578930204810),(282,4746623651378161618327486150950938),(286,16175112400),(289,977399330868134008),(302,1507485),(303,1089956881932107809),(310,136904835801248),(311,579422437386256546727319494803),(312,11289920815357093109778),(314,616567288431679170618871972040),(319,8412701704141611344079),(320,851282596369686674),(321,1089973376620331187),(322,1089971177462849682),(323,1089973376486105234),(337,65288967957211685621801110),(341,8892389114799325896912),(350,9187573042178493653193),(362,72846451628437727014944975),(363,38689574254288856049901594),(379,8117553796212874993811),(405,22199232507232749947523039214279623128838051029051),(406,8412544052312505786507),(416,14794739153262386675778),(426,136904768684201),(430,12349448349),(431,12027736546106405347334),(432,12027736550504451858438),(435,7674777890850203615367),(437,8458359086671807479802024358797338),(440,40379783324296373714329614914711421066),(453,40380188979916691483294216563333537948),(462,2028466291749516073564784185065478),(464,8892384600202501546150),(469,12175256455500821782538),(470,12175328513094859710474),(471,12175328519691929477130),(474,72544183235002227500482618),(475,7707909931336695899347639442866254),(476,118761685377159),(480,8043721780623295242378),(490,1630361895557636173),(494,130307833176236),(501,23287767134),(504,6862999535722595328058),(505,13825785998),(507,12322906976431257542726),(511,4746623651377054813671516826501142),(516,316949224343168704206558650393),(522,134706416525492),(526,122407908650548009959440401),(531,7038456694824476287185657251708944),(533,136905506881717),(537,8412683686441143943313),(548,968376736504135827),(551,12470512451469814947858),(552,12470512453668838203410),(556,16309092526),(570,8486488679886492393677),(576,539804123670901261113053413398),(583,1085468127054266462),(585,14020070494803673833564),(610,118211795427475),(614,1121514518809747640),(624,109415461452963107158966287),(643,247616118703174372530829410332),(647,1026942225773822109),(648,16711647415),(652,827014676888993628745944915982),(653,172627285393437),(669,194620672491619),(670,194621209395299),(671,16242262243),(673,15705358563),(675,136355079839911),(679,277331515939597768003812868140),(704,390684038811704820771912249349535424806926),(705,1085492869287567520),(709,13282196222757367775272),(710,9187514494833246453960),(715,1121523314097201318),(718,534845713757813220527819587718),(720,1080992019110232232),(721,1117020816129196200),(722,1117024664621220008),(725,63145347830451359732031829871780257818),(733,5030636817228663644870905437028408),(745,4464639043075850993704),(750,131957302050988),(751,1080992019110232231),(756,508965588745044048),(765,9187564045425740382425),(775,9039854957905986379926),(777,6937183316948720518830955654995990),(782,549957784193497929607120731413282958934050),(784,100617461956765),(787,297140974714950986839901093940),(790,8966144558749409992854),(792,136355885498585),(793,134706416484532),(807,15369183352),(821,114363102224523),(824,28992077918),(828,14351864145614343323654),(829,8486466158039661658246),(830,14020070494802197045277),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,3449143),(837,3514655),(838,3547451),(840,1711455826915188828),(841,1085494519091929307),(842,3481873),(843,2351385),(844,3449113),(846,3416349),(847,102266863689884),(848,1558304301049831453),(852,255042247670909129261018431505),(853,576504185160417297),(854,14499591248083033849922),(855,3187043),(857,3252579),(858,116010826260627),(859,3285287),(861,3252563),(863,19949416044135956002979846),(864,2711851),(865,8892357580805170086086),(867,282270278373146871828672757766),(869,1026939476524662929),(870,3383643),(872,2810167),(873,3547447),(874,8117553796213210980506),(876,3416379),(877,28411970635968100255842318),(880,1711434386572542012),(881,3350845),(882,80273610948675),(883,14647165200672710262850),(884,2028448957264014187361744988487686),(885,3318087),(886,14942313105852063088706),(888,1089951383434608754),(889,15052993570294320398402),(890,1878064824006098994),(891,1080944184179867760),(893,3187019),(895,41377109994087445669221092327994007752),(897,12550643857),(898,12550774944),(899,3514703),(904,14352080346988189212690),(905,702641815480746012),(907,130305953980587),(908,1080949682677350433),(909,255041945181199823415600717841),(910,3449175),(912,3514711),(915,232760536037143348928926007322),(916,2842911),(918,3514715),(921,1116972981198831736),(922,4722789854223926706202),(923,1053922586415644778),(924,1288077325875019802),(929,3449191),(931,1121523865262686420),(936,3416427),(938,3481963),(940,8634125667475574325417),(941,3394610777814538125334),(948,851282596570955932),(949,120408805597319),(950,3449203),(954,1026942225639629000),(955,3210003717241516040217),(959,576509136654090295),(962,113813212414112),(963,2332704912893443004169322554933270),(965,9187568547375093317812),(966,122408203798455938494070850),(968,72544220182532472010277034),(970,74962256293719261087293511),(971,3383667),(972,25569525854),(973,28186771550),(974,2951834874649145196561),(975,1121529912375042229),(976,114363102478407),(979,100949254004974105169363023),(995,684627416971264024),(1011,132505983910093),(1012,104575551798932480008347677),(1027,1417373),(1029,819754099772031030),(1031,837749804301860922),(1032,28411823044005510519136270),(1034,927821796849270862),(1036,963869287847886934),(1038,981864992377716826),(1040,7822338331537795268742),(1041,9187505489833484738763),(1046,1414180314733232157),(1048,508965588073840688),(1050,7708172398800219968447085843800093),(1052,116009685147786),(1054,118210788794518),(1056,1121521666105155791),(1057,14020102016151365050397),(1058,11744403471),(1059,299615645683329272013247643682),(1108,14764679249),(1138,1094495120471548102),(1141,125359158403281),(1142,113813011112078),(1144,136901815607456),(1146,2941215),(1147,3449209),(1150,1094503917571219657),(1152,1035947773545725979),(1153,27717009502),(1154,74962256293719262832951494),(1155,4722911482202540408888),(1159,3481959),(1160,38689869460746878073749542),(1162,5050914272049511988720052622213281),(1163,4464634545523806421080),(1164,15200693644017212915768),(1165,972895730972352647),(1166,8523422700980246069390),(1167,8412692695292820635790),(1168,129205167054990),(1169,3547423),(1170,28723642462),(1171,4722789852024635015190),(1172,190221619183645),(1173,1058466322915647686),(1174,1288079525166710798),(1175,8043712770668483002454),(1178,136355885252793),(1179,10551960978765352484889),(1180,16175136973),(1181,118211527385238),(1183,837771247731761298),(1184,14765719705),(1185,136905372827879),(1186,132505648357536),(1188,3481935),(1189,132505648308384),(1190,2580767),(1191,3121499),(1192,1026942225773895887),(1193,1040449725382910154),(1194,127005875364010),(1196,1292563883072208918),(1197,2810143),(1198,28413003779752411122581526),(1199,14942272563556993163270),(1200,3209985700644520198170),(1202,1040432131183337622),(1203,3416445),(1204,14315123807345938333762),(1205,824241204979908742),(1207,18136064262251954405949466),(1208,1026940026079535257),(1209,3383631),(1210,3416411),(1211,614088989689740372977409851544),(1213,2744607),(1214,1053944579802652841),(1215,1085494517078286505),(1216,131951596937240),(1217,1507481),(1218,1499289),(1219,74962293200719307437867208),(1221,264947581521495545993851256846),(1223,1089990971021205705),(1224,3247018808625516978190),(1225,125359158263965),(1229,1085481321395232934),(1234,102816082436235),(1235,113812004266123),(1236,972895731307430035),(1237,1117025214578606248),(1238,100617059377294),(1239,1035930179346415643),(1240,576512431497592846),(1241,16711983288),(1243,16175014089),(1244,131957301846176),(1247,1116994424628682904),(1248,8634058125027579117706),(1249,770203506942501000),(1250,16174129257),(1253,130307833036972),(1256,3122240455364105195389349438561857214248787978),(1257,16616688715103144019930474951534026758),(1258,3416435),(1260,1630414672786972770),(1261,12550865069),(1262,1666398390298755122),(1264,4685796227187843842207020426387478),(1266,102266930798748),(1267,1085492868750647503),(1269,4722789854223926640666),(1270,3121467),(1271,13651108582383788974135),(1273,68916704763853643288092819),(1274,103915594293390),(1275,11585073225236054728730),(1276,936862535571259531),(1277,9150670556728430788776),(1279,132505916866767),(1280,118761684787223),(1281,1711429987989159996),(1284,616567590663134074275762970824),(1286,8412683685344585539734),(1287,1657386792460615728),(1290,118211594215559),(1291,8412710711340798935190),(1293,1085485721589465289),(1294,125358889951436),(1296,16175169743),(1297,136904500256972),(1298,72846340947973834312122568),(1299,68916926151810173283926151),(1301,125359158419656),(1302,113643749955257344492765209),(1304,1914089222441615402),(1306,132505044336838),(1308,1482912),(1309,837769598262837394),(1313,132506453704913),(1314,1121529363693240532),(1315,14497194144),(1317,14765596832),(1318,777492239024432028772729323570),(1320,119861331779735),(1321,1094495120471548054),(1323,133056142303399),(1324,8412706208841018761376),(1325,14765629585),(1326,544998783139381304),(1327,4722789871818260496410),(1328,4722848418613416312911),(1329,2028466290842674116885172300431366),(1330,1026939476256555165),(1331,136903627784342),(1332,3209985700644520198158),(1333,1080982672120594589),(1334,1630365194696540234),(1335,136905372786896),(1336,1288079525166710806),(1337,103366442328217),(1338,2028466291749516060052333485178886),(1339,125358889861273),(1340,16174940265),(1341,12765628834750780792861),(1343,10551960980964577091606),(1344,85772108693537),(1345,7674777888649368625296),(1346,16175169617),(1347,900821639964467334),(1348,28455207006),(1349,1666398390298886226),(1350,4722776353871411855374),(1351,576512431497625622),(1352,136905372762313),(1353,4722789864667475001361),(1354,34759975017706602023297038),(1355,3247018808627060539418),(1357,2454431560583041301546289728946210),(1358,27918336094),(1359,102816686514329),(1360,576524531226361948),(1362,9187577559523492823249),(1363,1396163716999209010),(1364,4722789853673566847002),(1367,38690090763120168722120729),(1370,4722852923312622231581),(1372,114363102478471),(1374,16175046861),(1375,1310777),(1376,16711983319),(1378,12617973913),(1379,8486475169637500305608),(1381,8486466158589753508040),(1382,75264635363109006095343816),(1383,136903963369680),(1384,14765654105),(1385,8458052039154094851968165726347290),(1386,8486331036855090659496),(1387,23287824478),(1388,1310781),(1389,15906570445),(1390,13208413754460270772294),(1392,1121528813937164460),(1393,136904768684215),(1394,8560329705974331457736),(1395,1630427867262050378),(1396,1121530463808970968),(1398,120410483171473),(1399,117660361343004),(1400,136901479940246),(1401,16711418009),(1402,101716369547318),(1403,75264561576132708304060583),(1404,136905372598473),(1405,13758603409),(1406,1121529364296949929),(1407,1558296054712582203),(1408,127558852501670),(1410,75264524642109967228846280),(1411,1117025214578606253),(1412,499769),(1413,38689574254288305555890246),(1415,10551947485560401297437),(1416,1040450275608510671),(1417,1121528814205984976),(1418,129204830552118),(1419,1288072926284955665),(1420,544757697290793403921059741836),(1421,932356186829086859),(1422,136905573990583),(1423,4169446095851568209937),(1424,2914918868503589240846),(1426,72846414748459278966325455),(1428,14765719709),(1429,12507189738243388162054),(1430,8966158070098450620623),(1431,38689611147776452572176413),(1435,9187573055923462799573),(1436,16617114724944771795730637837180223498),(1437,11611144349),(1439,1044962122311327951),(1440,1288079527045734425),(1441,981904030141407378),(1442,1121529914053157077),(1443,8486479672687237652682),(1445,1044962122311000233),(1446,132506923434155),(1448,14765645969),(1449,1089990971021189321),(1450,11342708889),(1452,12147990681),(1453,12617777209),(1454,8117409665079062012051),(1457,114852675747837181495312435),(1458,111838699131638170830815314),(1460,4722888963654916227154),(1462,1540153),(1464,113652604392412726822567977),(1465,14020102020550821240924),(1466,74962256293718159898493070),(1467,2028466291749552967052931537059858),(1468,1666466567536140370),(1469,1121528812595183789),(1470,8929206035155875692742),(1471,118761685434451),(1473,1288077323928805393),(1474,851280396406726710),(1475,8929264583050610270409),(1476,1540253),(1477,15200837759205087445080),(1478,12349341757),(1479,16175169737),(1481,1049465169229701254),(1482,12322848430735546228806),(1483,1121521666105204940),(1484,1026924630164873355),(1485,1507361),(1486,12349317265),(1487,12617752729),(1488,10737918009),(1490,1540129),(1491,1482931),(1492,9150666051479267508390),(1493,1040450275608019079),(1494,1089975025887764626),(1495,1085492869287542944),(1497,1121523315976560841),(1498,127005338452137),(1499,1040450275608289415),(1500,8560329705974532849870),(1501,9187568547375831818456),(1502,75264561580636860640370904),(1503,1121529364297220297),(1504,13208386729564038815814),(1505,136904768684185),(1506,544755278406032920444406988938),(1507,12765570287955625001019),(1508,136905439715529),(1509,1121528813870170278),(1510,1121515068766748853),(1511,1103507267192979656),(1512,9187564044322335940742),(1517,118210788769875),(1518,1288077325875019790),(1520,127006881923177),(1521,8855486620551492485288),(1522,1094493471136735379),(1524,1058460275534569670),(1526,1540279456911474743),(1528,10551947485560669921312),(1529,70730204196260227071967433),(1531,1288079523354746894),(1533,132505111208096),(1534,8892384605701536342214),(1535,132506990731433),(1536,1026942225236975816),(1537,4722911475605470642232),(1539,13208332681419164295238),(1540,1089990971155439762),(1541,1040450275608486035),(1543,12618090910408166268950),(1544,96218677100583),(1546,972895730300936330),(1547,1089998118115131558),(1548,8966090515553747280019),(1549,837755298705260571),(1550,1067478468093370536),(1552,14020102020550418202669),(1555,153824246902122092289668271055942659096593),(1557,1040432681274695830),(1560,1040455773166624934),(1564,15369437304),(1565,11437499272096421175334),(1566,125908511481958),(1567,8412692696942356586638),(1569,1044962121573064870),(1570,128107534688406),(1571,1121530462130905249),(1572,127008760782983),(1573,1121528813870399654),(1574,1026942225102790813),(1575,8412710711890353062045),(1576,277328795044833386145847509058),(1577,1053963823470960778),(1581,1687726),(1583,4722789851473335492622),(1584,9187577558973266985127),(1585,927843788289327131),(1586,1080966175620202523),(1587,6774919088359350094984720541106190),(1588,1089970077414260850),(1590,1026919682832433320),(1591,837768498281513018),(1592,12802463769505168965646),(1593,56826413423925238221193362),(1594,842269349062525062),(1596,132506856521900),(1597,103916399616166),(1598,8080646800015084404883),(1600,8523413693231168536710),(1601,1094503917571063974),(1602,101716571013289),(1603,65894427117316265315844242),(1604,1117025214511497389),(1605,316945295002213565533790887965),(1607,132506722271444),(1608,1035929631335964806),(1609,123617129618052973334986786),(1610,6774904225824438227951665614864398),(1611,923341288442667156),(1612,73450730012249808406995078),(1614,1121521663957368967),(1615,75264155684704447117074579),(1617,1067478470576758987),(1619,1089950282781990928),(1620,981903480250957980),(1621,56826413423925238221193367),(1622,8486321992267675230262),(1623,102816686710944),(1624,851283146326794409),(1625,995390085313699978),(1626,127008962691278),(1627,120960037683341),(1628,121510666248348),(1629,119860257620124),(1630,16711491744),(1631,102816551747638),(1632,7969961829223346929810),(1633,127007485976711),(1634,127008761045127),(1635,125358554357905),(1636,11745288327),(1637,127005942538415),(1638,1062978720112394410),(1639,136905372811433),(1642,16175128777),(1643,1049465722005479594),(1644,4722848418062922276878),(1645,11745443855),(1646,136905372598441),(1647,1085492869287575764),(1648,12617949363),(1649,12765628834750780792858),(1650,932346290217803942),(1651,1103501769970024604),(1653,4908912642396202648349303235002568),(1654,131957033476281),(1655,1121523315976298665),(1656,8597218682273772396691),(1658,113813010899089),(1659,136901748514989),(1660,4746653366473757432139193024839814),(1661,136901480038566),(1662,9150422813659485626426),(1663,9150548930945954291766),(1664,118761685573767),(1669,16711606432),(1670,12282306720),(1671,1080981022584717456),(1672,11745321099),(1674,8597218685024632193230),(1675,72846193283931657754501288),(1676,11745411211),(1677,8929061902373466046630),(1678,16443179189),(1681,132504641339545),(1682,128104850071694),(1683,4746653365566915461945481910894726),(1685,16711647385),(1686,102265051635847),(1687,1026938926500774048),(1689,13208386729564038815782),(1690,1116996073896124568),(1691,128106460790951),(1692,1067481767030939814),(1693,12617965749),(1696,1121530462936334519),(1698,40047760303843396544525760412719300764),(1699,64684320575458384507191430),(1700,1026924631440089256),(1701,11745214503),(1703,1974501),(1705,9150670531986265071789),(1706,74962293209725405503021223),(1707,101167351849095),(1708,130304611573926),(1709,75264635363083714307678375),(1710,69521130766643865874161798),(1711,75264635363083714307678358),(1712,16242204843),(1713,247605237042488134778759692312),(1714,1080981022718935184),(1715,936862535235526801),(1717,9150675058121249792105),(1718,1116991675178483832),(1719,16309338339),(1720,1089988765688963158),(1721,13355924648408021327914),(1723,8412557571909225930902),(1724,102816686661798),(1725,132506721935532),(1726,819740354534367366),(1729,16242204859),(1731,13651113095330339184727),(1732,1026942225639727261),(1735,86441664482177448709169177),(1736,122105197404640455812202525),(1738,9150675030637351862389),(1740,124806650757288),(1742,8412557571359201657000),(1743,1026919682631073959),(1744,8412526040113757872262),(1745,134706416476340),(1747,1117012564825276509),(1748,1089990967061004381),(1749,1116992770998689846),(1750,16711647401),(1751,108203325485551235583762502),(1752,113811198918795),(1755,113643749955257346237980728),(1756,15089733908563463725062),(1757,136904768676024),(1758,102816082665638),(1759,103367622207080622914215958),(1760,136903225057464),(1761,1121515614361501830),(1763,100617059385513),(1764,6936818046012461760659),(1766,69823878640316744065187990),(1767,544998783139414076),(1768,16175136975),(1769,75264561576132708304052391),(1770,136903694671989),(1771,1121529363692978356),(1772,136905439895721),(1773,1384601),(1774,11437499272096421175318),(1779,810742502202212376),(1780,1053941280395296874),(1781,1026919682631098536),(1782,927840490828922958),(1783,119857236893723),(1784,86446239585475346231984142),(1785,8486484121854260568154),(1786,32342160285471893740584982),(1788,11745411115),(1789,11744403495),(1790,117657945169943),(1791,579425458483194356601281904807),(1792,963872585039691799),(1793,117659959230487),(1794,810742502202146832),(1796,1035926881885814886),(1797,1094495120404390089),(1798,28455084126),(1799,1396163716999208998),(1800,10551960980966120595481),(1801,136904701575337),(1802,157786026164253),(1803,16711983320),(1804,132505983983824),(1805,1026942225639252121),(1806,972895731106341011),(1807,12322888959833724805134),(1808,1558357077675171899),(1809,1914089222441812010),(1810,113811198886023),(1812,1121530463808970936),(1813,136905573728409),(1815,9187564044875984593067),(1816,16175169681),(1819,118761148645521),(1820,1026939473034977425),(1822,1026941675011047577),(1823,1396207697397170198),(1824,1396207703839662130),(1825,963872585375948886),(1826,264946977058585738679263903761),(1827,117658281517142),(1828,1035948325181448397),(1830,136905372786895),(1831,1049465169229701263),(1832,12617973917),(1833,12617752633),(1834,1026941675816779983),(1835,8412706208291061235857),(1836,136903963353248),(1837,1121528813669023904),(1838,125359090770065),(1839,12617949337),(1840,13872496542763753201720),(1841,10588949045255738941466),(1843,9187564041575570415776),(1844,1121521665501135008),(1845,9187505490932324892829),(1846,1121521665500774557),(1847,132505916383377),(1848,16712106137),(1849,391845605993062425),(1850,1053944579131539622),(1851,8633913996643820470441),(1852,103916131229862),(1853,8892380107599735521449),(1855,1121521666306441376),(1857,1540282755446235158),(1858,11141234782),(1859,6308552719),(1860,1121528813870096557),(1861,932341341542989959),(1862,1288108114348269600),(1863,1026923531727134888),(1864,1558308699096408093),(1865,102816082665614),(1866,1080983767806246939),(1867,1562799100624347150),(1868,4722789871266356789270),(1869,8043708243427744768027),(1872,1121528813870317752),(1873,981902378725490711),(1874,16617195854582279560451134473835200518),(1875,1932094270068727822),(1876,9187514479438271463592),(1877,837769592356388891),(1880,38689869402176441069002778),(1881,8523413693231168274471),(1882,8634004053787322966044),(1883,8154420235271450837128),(1884,1080992567254687822),(1885,810742502202245148),(1886,1080962878159519856),(1887,594245071879327059109264850984),(1888,132506856521917),(1889,1121529913448792245),(1890,132506721820832),(1891,1558304301049856011),(1893,12617719953),(1894,3948013102772791779342),(1895,10551893426970166534161),(1896,837755302261776400),(1897,981883686357368922),(1898,1117012566838542363),(1899,708163969013839111175342243872),(1901,8929075414271926919334),(1904,6789212565475876470904),(1906,7489792475123534790678),(1913,1040450275608486038),(1915,38690090848697360352739384),(1916,8117414155484147122321),(1917,132506856513705),(1918,981886983817609243),(1919,1121528813870317751),(1920,136905640829109),(1921,616567288431679147526644490420),(1922,4464621031426389426256),(1923,9150548945242827260056),(1925,86446239585475346231984150),(1926,114856586624225539609034776),(1927,4722888962556008579164),(1929,8117553796209653702795),(1931,9150548933144977547322),(1935,981868291314892833),(1937,1085492869287116953),(1938,1288079523153321998),(1940,1116996623987441784),(1941,1089975026223218802),(1942,10551960980964375732246),(1943,1026935077941280921),(1944,8486484108109022879815),(1945,6937153602757642903437406078885910),(1947,100949475365900790123339790),(1950,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456429 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6cc1b5843d1981 0xcac03c8df10d46 0x66432884f91bde 0x109a195c04b0012) (w 0x21e458f86a1027a 0x21bc43588770fda 0xdc41c5832b10a2 0xcae02586550ca2)) (q (w 0x12ac30a8547058d 0x37d440e436b894e 0x38c07f8737102a 0x185468082c681ff) (w 0x194407f84a712d6 0xfac67140ff97ca 0x27c4aa85a2858f 0x38c1ff821918b6))) (q (q (w 0x66407f865106d6 0x2b1c3058b1c81ff 0x3fc1b5c52914de 0xcac2948cb90bea) (w 0x19d447040ff89f2 0x12c00383718ce6 0x2c7430689148717 0xcac07f838b03c2)) (q (w 0x21f4339800681ff 0x7861b5804b0caa 0x19d43328dd50715 0x1e240f088790b8e) (w 0x21dc3f68a7b0d9a 0xcac07f886f10d6 0x32e432a865109f2 0x95c2b681f481ff)))) (q (q (q (w 0x34620f0c1c3011e 0x2451d81f50ada 0xd34513801303c2 0x19542538ac7148e) (w 0x11ec2518cb90872 0x12c07f85331952 0x1e412a801283c3 0x2272195c04b07f6)) (q (w 0xede1db836b8cea 0x8644b389490656 0x3c2c1ff86a30d4e 0x2c2c3fe432b8096) (w 0xfae02587f10fea 0x1f443ea85c71915 0x12c0cd87190fba 0xdc43cc83b6884f))) (q (q (w 0x1e474243b78096 0x16040cb444d8096 0x28ec0fa856d089a 0xfac18a842701ee) (w 0xd44071832b06e2 0x19446f784f90caa 0x30c0fa43eb8096 0x19543238567023a)) (q (w 0x30e23d84a70946 0x14cc20981e107d5 0x2b1c06184a3094e 0x32a46738cb908f6) (w 0x4f411a40c381fe 0x255208ec86f0fda 0x4741ff80130432 0x12c32886550826))))) (q (q (q (q (w 0x1ff20f0c4391502 0x109c3f887f50262 0xcac38c86751bde 0x47406180fb03c2) (w 0x128c253835101c6 0x32a4209847b158e 0x13e465c80ff0a66 0xfca061c6550ca2)) (q (w 0x11840808d01004a 0x264c1c48c450946 0x14a40d3823d0bea 0x52c16340fb8186) (w 0x225c70b88c3119e 0x3ec2998a43116a 0x30c289865109f2 0x37d446140fb8096))) (q (q (w 0x1ed207fc8b5112e 0x12c74c89b100fa 0x217407387d8823b 0x7860d680c28263) (w 0x476025811d0901 0x22da11ac04b178d 0x22e445d88bf1e0a 0x15bc492872d046a)) (q (w 0x128c1b8843d0c22 0x19441c78385057a 0xb5a163c04b0826 0x225c46186750296) (w 0xb1c4c9822d116a 0x194427c81e10a66 0x3ec06185150a26 0x6b44a540fb8096)))) (q (q (q (w 0xb5e43982c79326 0xe14251843d14c1 0x21e433a81ad0a66 0x21ac43b899305ae) (w 0x13e407d887310de 0x3ee06186550ca2 0xcae53887290469 0xe8c03e8c7119c5)) (q (w 0x225c46187b70296 0x104c5218439116a 0x6b429943eb8096 0xfae28984f907d6) (w 0x10ec15ec2bd0715 0x331c70b838a87e7 0x144c0f0853307e6 0x30c1f580fb0a2a))) (q (q (w 0xaf429941e18ca2 0x21cc4c982d7035a 0x195406180fb03c2 0x3ee02589248187) (w 0x1a420f0c32511e1 0x12c56b42bd8f12 0x50418a872685af 0xb5a1f5c3a30096)) (q (w 0x171c55a43f386e2 0x12c1b888bb0fea 0x338c17c8a0287ff 0x1d5439687890b66) (w 0x19d470689251206 0x386217cc04b0b8e 0x119e061844d8a4a 0x37bc1f98ce307fd)))))) (q (q (q (q (q (w 0x21840738e9887e7 0x22e43ee83710716 0xffe02583b707e6 0x264c07f838b0261) (w 0x132426584c707fe 0x1954328846709f2 0x109c3fe40ff8186 0x4c61db837107e6)) (q (w 0x225c46183a305f1 0x14544c9822d116a 0x132426584c70262 0x3fc226847f09f2) (w 0x3fe06186550ca2 0x21cc26389930769 0x194406180ff08ce 0xb444f040c38caa))) (q (q (w 0x4c63948ce281ff 0x14ca116c04b091d 0x253c67142f9886e 0x12c48143b59406) (w 0xfce0d68e6c876f 0x6421ffc3a314d9 0x4b2213c04b12b2 0x3a233c0d501ee)) (q (w 0x6d417c4481833a 0x123e09e8e4485f3 0x24a224fc53707fd 0x4f449b44ad9d2e) (w 0x12c3f1880310ce 0x2b8c2cd8ea8899f 0x13c649487f089bb 0x12c46c8e951315)))) (q (q (q (w 0x4a28fc07d0a3b 0x387466040138096 0x148e6648baa8a43 0x4c602581310325) (w 0x12c42a8c5f0fa1 0x15360f485968a8b 0x159e23d847f158d 0x297a2b6c07d0f59)) (q (w 0x294416145758096 0x2b1c2b38cea8b03 0x27b441645678186 0x36245c345858cfa) (w 0x12c0c845919326 0x65602581948323 0x65a0c9c04b0325 0x12c27541978096))) (q (q (w 0x13a602584e889d7 0x125a273c04b09cd 0x12c24c44978096 0x125602584948933) (w 0xfe2276c04b09d9 0x12c1fd43f98096 0xff602583fc87f7 0x29722cbc04b1361)) (q (w 0x12c53f45bd8096 0x176602589268b7f 0x241a2f0c04b155d 0x12c33845e58096) (w 0x1816025879a8bd7 0x2a22308c04b1539 0x12c20446158096 0x187e0258aa88813))))) (q (q (q (q (w 0x2b4a317c04b151d 0x12c41a46358096 0x19c60258b2e8cdf 0x319a344c04b1729) (w 0x12c3f4468f8096 0x17a602585e88d37 0x2da2358c04b1221 0x12c48b46c98096)) (q (w 0x1b5e02589368d9f 0x2a8236ec04b1929 0x12c6f846df8096 0x1c060258dce8ddf) (w 0x3842393c04b0e69 0x12c70647318096 0x16ae02585aa8e6b 0x1b6a39bc04b1061))) (q (q (w 0x12c74346db8096 0x1d0602589ea8e7f 0x2a4a3a2c04b1d05 0x12c40847498096) (w 0x1d4e0258eb08e9f 0x3bda2ddc04b0b75 0x12c78747578096 0x63e025818e8ebf)) (q (w 0x3c2a3b0c04b1e65 0x12c79647638096 0x1d9e0258d8e8ecb 0x1a3b7c04b1805) (w 0x12c30940078096 0x1dee025895c8c27 0x3ea025c04b1d31 0xb5c350477d9d4e)))) (q (q (q (w 0xe6c39484ea85af 0x4f44578acb1682 0x1cbc49181908f03 0x6450684eb01c6) (w 0x266c00940198736 0x192c1758c690f27 0x76c2cd834f090a 0x2fdc35287430ac6)) (q (w 0x2eec2bd840d00f2 0x1e0400c840706a2 0x200409e81b30fc2 0x22f44a281991326) (w 0x235421684f91456 0x6655e88cb177a 0x6426486ff1445 0x264200cc42d1196))) (q (q (w 0x101c206835100f2 0x1bfe0cc842d07b6 0x6b440085010f01 0x1bfc5898475117a) (w 0x12bc45784db0fc2 0x232c4ff8a230a62 0x662168019159e 0x6600c84d7177d)) (q (w 0x235223ac0e90ef5 0x6d43df86a914de 0x1f840748019113e 0x2ef429646a98366) (w 0x12bc465835711aa 0x189c2a7866c8dff 0x5ac0b6828f0476 0x1c5422885010d42))))))) (q (q (q (q (q (q (w 0x126420b80b90682 0x12dc25986ff0f3a 0xc5409d87770d52 0x232431b85e30a36) (w 0x25d436c869d111a 0x1a9438e86a312ce 0x6cc3f080e9032a 0x227c0da87bf00fa)) (q (w 0xdcc2bb423b8032 0x23540ed858f177e 0x440198205003e 0x178c350839d0a7a) (w 0x1f441788c90c6e 0x12643a1848b113e 0x22f2147c71d01d2 0x1abc147854f8cb6))) (q (q (w 0x105c35689690e96 0x12cc37f83fd07f6 0x223446484af096e 0x227c0da87bf00fa) (w 0xa3e0d987e10032 0xa3c354813d0a9d 0x25d44a4823b10f6 0x65435186a50d4e)) (q (w 0x1f40d987e101d2 0x6444f81b50f7e 0xa3e51585668477 0x13245678bbf177a) (w 0x8ea25bc8cb115e 0x8ee00c84b70332 0x14cc25bce190a61 0x31a211dc23b0a9f)))) (q (q (q (w 0x6b465e8b3b03c2 0x290a0f0c23b1002 0x10d446589931cb2 0x1c6c457423b835a) (w 0xcd423e81991a2a 0x9c0fd82e31a82 0x235443d85f104a2 0xc7c124824113ea)) (q (w 0x6444f81cd1d12 0x10e43df84310826 0x20044658a4309a6 0x2f322b3c1e10476) (w 0x232c6a48c690ed2 0x1aa62cd83548c4f 0x1aa411d85670c4d 0x232c0f08a4309a6))) (q (q (w 0x189e1758bcc8acf 0x4022b3c5671099 0x163425584571992 0x23541ab88af0026) (w 0x2f2c1a884d3113e 0xacc1fd81db06a2 0x1a9435386871292 0xb2443280e7032a)) (q (w 0x68421a832f0a22 0x232c5218d2b0fc2 0x159c00c889f0826 0x8ec40084390f7e) (w 0x10e43df807d03c2 0x6600c889f03c2 0x166c177878b0d51 0x2fc29741e1839e))))) (q (q (q (q (w 0x8ee0d982f109b6 0x208a2b3c721092d 0x13242168b47047a 0xb0c1308a4c8dff) (w 0xcac39780e30d1a 0x1fcc28083151252 0x2ebc1718199035a 0x229c0c4886d1146)) (q (w 0x14ac12485f28e2b 0x1c6e17183350a22 0x185a3bdc2771dc1 0x1c6c3bd85818b02) (w 0x18dc17186490b36 0xe8422c477b8ca6 0x33c452186550ca2 0x185c5a189b30c92))) (q (q (w 0x135c32986510a86 0x14ac2fa47818992 0x230c3d388b48f17 0x104c21688c1112e) (w 0x19143c58531175e 0x125438f89490f02 0x1dec26d84af1c06 0x195438a86510a86)) (q (w 0x2eba38ac4c90ca6 0x1916322878b1a9e 0x1dee5d38d17065d 0xcd43c0c52b0026) (w 0x19144d986490b36 0x1dec22c47158e2a 0x19242cd83350a56 0x10f430b86451366)))) (q (q (q (w 0x194426b85430e2a 0x10b46cc816e88b3 0x1e2c17585311d8a 0x11642c78e291df6) (w 0x323a0b7c6510992 0x5be0b786410ab2 0x14b40b78e171485 0x25d4350416f82de)) (q (w 0x1fac42c886110aa 0x11660c889610d46 0x19160b784d30a59 0x1fec45b85011be9) (w 0x10f424c835711a2 0x116438e82610c2e 0x150c3b18def0d4a 0x1c542b6818e8e2b))) (q (q (w 0x77c0ee89d2831f 0x1a740b6813f04c6 0x140418a8459084e 0x21544498e9b0d46) (w 0x21ac76b87f10f62 0x225443f88130fa2 0x19540c4818f1132 0x6b470186510ca6)) (q (w 0x39c458e852f0332 0x63432582c9168a 0x10e4209834513fe 0x5bc26986290c8a) (w 0x1cfc2b1413f8032 0x104c4a4890f1c3e 0xc629416f86ae 0x12620c6ccf91596)))))) (q (q (q (q (q (w 0xf742fb41df92b6 0xc5443a4645839a 0x10d457c47158ff6 0x94e12980128e7f) (w 0x1400481fb011e 0xcbc0fa818d127e 0x307412485170a22 0x19540e985f3157a)) (q (w 0x6363288a6f0a86 0x380c22c818f18c5 0xb2430b82611502 0x192c23d81890a86) (w 0x32a47388b1d15d2 0x1954328813f19ce 0x6b428b418f8032 0x192c3148abd066a))) (q (q (w 0x185a22cc019027e 0x18a423d85430a42 0x6d40c6851714de 0x1aa470b81ad0a52) (w 0xb8c17886510e7e 0x4fc00c8abd08b2 0x104c21c818e831b 0x25142998b3b0186)) (q (w 0x63600c813f031a 0x4640fa8abd069d 0x1aa470b818d1b32 0x6409f842b0e7e) (w 0x1cfc70b813f1456 0x149c13685f48033 0x6609f80190a4a 0x5bc1ab871f0931)))) (q (q (q (w 0x95401381fa827f 0x636515852c82df 0x2c7456a829b03f1 0x27fa0c7c2e31dfe) (w 0x2a4472686ff1456 0x23c02b8f1283f3 0x346c4fa847d03de 0x11661718511163a)) (q (w 0x7ec68c808f04ad 0x1f44739886a8a43 0x1ddc3fd46a98fe2 0x4fc3ed871510ea) (w 0x114c70181890d52 0x311c2bd824b0432 0x10f423e8647154a 0x34b41e1807309ee))) (q (q (w 0x31b422c85210006 0x6b40da83490c4e 0x28ac2978cdf0a5a 0x8ec0f086570cb6) (w 0x7e454880190bf2 0xbda039cd4f0026 0x272c08183db19e2 0x149c14c85f30586)) (q (w 0x31b463c80750a56 0x144438d83351db6 0x78432b865b05c6 0x9b209fc4c90476) (w 0x34e41d085f10a56 0x1d45218b7a8497 0x134c09f824b03f6 0x78432b865b00e6))))) (q (q (q (q (w 0x4c6a780190bf2 0x129c1378cc080e7 0x28ac6478a2308a6 0x15c40f8893915ca) (w 0x2a440fc80730b1e 0x8ec29f8d4f0026 0x1ce00c85f90cae 0x23c57280091981)) (q (w 0x94412a853f03e6 0x31b460e847d0bae 0x288c3138ae91786 0x17d41f08c8f0872) (w 0x163c6ec89431c9a 0x197209fcd4f1522 0x3274747423b8446 0x9c12a823b00ea))) (q (q (w 0x333c09f8d4f03f6 0x8cc1758e8e8497 0x3464128823b18da 0x8ee6a78ccf0496) (w 0xa945a6852b0c95 0xcbc19a81ad0652 0x17e4039823b0456 0xbac636424b8032)) (q (w 0x7840fd426d85de 0x92c1288255004e 0x17e409f8d4f04da 0x393c12a424b8032) (w 0x89c2f882f784a2 0x4fc11d824b0bae 0x4fe03980190bf2 0x2244449844509e1)))) (q (q (q (w 0xe8c28c88aa8477 0xf0e09f80128497 0x23c00482871a8d 0x276c09f89f51aae) (w 0x6cc0098c6d065e 0x17e40f089b3036a 0x17cc2ea865c88b3 0x2c74269852b069e)) (q (w 0xcbc548813f054a 0x1162278c0731366 0x13c4319848513fe 0x642fc818f0c96) (w 0x14660d6869f05c6 0x148645b8a790ac1 0x163c2fdc5fb0cb9 0x14ac24a85ff0a42))) (q (q (w 0x33ec0ed8519095e 0x146c4fb826110b2 0x1a9436c871d0e86 0x1d9c18a80e90d46) (w 0x17e445a87f50faa 0x6cc00c8def0916 0x14860398199035a 0xb8c28c89b30bf5)) (q (w 0x163c00c85f900e6 0x6445388c1a8bf7 0x2ba45bc856e8c67 0x303c24c84af06a2) (w 0x1a8c35289d50e3a 0x163c2fd8e030c66 0x6640d681b30916 0x1fea354c019088a)))))))) (q (q (q (q (q (q (q (w 0x122c11d83571252 0xe6c2734715888a 0x1c544ff8a3509f2 0x303c24c84af06a2) (w 0x1a8c35289750e3a 0x1cc22286a90c66 0x1aa60cc81ad0032 0x1486039852110dd)) (q (w 0x984397868d1059 0xb8c3e182c31252 0x38c7018e0101d2 0x122c29084450d52) (w 0x148600c81b3035a 0x1a7c28c87810585 0x6b4453818905c6 0x183c58e45198a42))) (q (q (w 0x2af428b460f85c6 0x183c1e146a999be 0x146628c84c9094e 0x11a423e8b1d0785) (w 0x17e40398a51018a 0x1162307c5190032 0xb8c00c85f909e2 0x13242514459827e)) (q (w 0x3b6c0f8837508b2 0x2a4409f82e30a22 0x17e40098cc91a9e 0x116630785190032) (w 0x4fc35484851639 0x1cc4ff842d047a 0x4fc0c783c2827f 0x17e422c81ad03c2)))) (q (q (q (w 0x140477244f18032 0x62443685fb1596 0x13c426484d70fe6 0x14640718459085a) (w 0x116629081ad0332 0xa9409f8da30b19 0x3bfc58e818f065e 0x17e45df81e105c6)) (q (w 0x1cc209fc4c90032 0xc5409f88591cc6 0x228c3ea886f0276 0x6b429084590fea) (w 0x1ce03980190366 0x137209fc8f50ac5 0xf0c1718eff1d1e 0x17e426481e11c2e))) (q (q (w 0xcba0c7c0730032 0x40c00681e1863a 0x36741618cfb03d6 0xb8c67b8afd1366) (w 0x17e4039818f0786 0x3af20c7c1b30032 0xbbc17584598cea 0x22b422284ac89bb)) (q (w 0x12b633a88bb0ffe 0x22b42228e15161d 0x19d445d87ff10c6 0x146603e819489e3) (w 0x1ef444e851f1175 0x237a28fc6750ffe 0x66432d867509e2 0x13c60c78655035a))))) (q (q (q (q (w 0x55206fc02501bd 0x28041fd45218772 0x164628685908bf7 0x183e214808d02bd) (w 0x21ea38acccb0025 0x26a238dc8bd0cb6 0x16645e740fd81fa 0xfea2ccc64d0c96)) (q (w 0x4ec0c9471f92f6 0x1dee22f80a48e5f 0x31a20b8c1710145 0x18c4153478185d2) (w 0x18c61768780854f 0x1e0609688eb0151 0xc940b8821118d1 0x1bc20b8c199174a))) (q (q (w 0x834066877f0062 0x2841928c690506 0x11e40be8ef900d2 0x14c466387030906) (w 0x219450e88af095e 0x288c4718677000e 0x232c57d81991c72 0x264c1ca80a68063)) (q (w 0x26fc0b880310a4a 0x287433b8007020a 0x66471c8a2311c6 0x3c1a018c8cb15f6) (w 0x237c21c80a7072a 0x38e45118a1d0062 0xc64658afb0332 0xcca034c439096d)))) (q (q (q (w 0x29e1ca80a902f2 0x288c50e8f070a62 0x232c57d81991c72 0x5c649185ea8153) (w 0x5f409a8179832e 0x331c04c88eb0906 0x3a401880790152 0x237c33b87e1115e)) (q (w 0x288c4718a1d00d2 0x6644658afb1c72 0x67c3df40319736 0xc612f87e10062) (w 0x14cc29887e714ed 0x1a601881991196 0x14bc4c9819d1001 0x10e452187bf09aa))) (q (q (w 0x6644658d2300d2 0x1e0472e40698062 0xc9c400819d0f7e 0x4940958333048e) (w 0x2e6c31881991196 0x388403140998062 0x27401c86f10e5a 0x57409680cd01f6)) (q (w 0x28ac243847b117a 0x6743df8437198e 0xc9c43d82831002 0x232c18f82470482) (w 0x14cc19984f90332 0x238c33b80990a5e 0xbb417882e90c62 0xc40cc8b9b05c2)))))) (q (q (q (q (q (w 0x5e201cc06911be 0x6743df80a300f2 0xc9c43d88010276 0x19dc199831f048e) (w 0xbc4318812111c6 0x1a446f80310332 0x66419a803901c6 0xe626c82f88063)) (q (w 0x14d2031c9670c21 0xf5c1e0406994ee 0x28e12689c08133 0xb0c0f7827b037d) (w 0x7c42bc40a9858a 0x97e01789c082bb 0x15d21cac61b1459 0x77c0cb43c1888a))) (q (q (w 0x11e639486d683bf 0x1356134813b12c1 0x29d2292c2510025 0x25d417f84ed043a) (w 0xd641a984ff0db2 0x2c5c59081310d46 0x13fe1d1813d00fa 0x2f0229ac72909d9)) (q (w 0x248c0c94579921e 0x1c7c28c46f18e12 0x2246ae470980fa 0x1c7e11782330006) (w 0x4a0b7c16f04a1 0x256c24a47298112 0x1e6e3968ce28f33 0x252424a839d07f1)))) (q (q (q (w 0x1a9c1ac83530e3a 0x1f40ca87090d4a 0x1ea607487088f4f 0xfe22f7ca430bdd) (w 0xd5c3d446f18de2 0x52c29a892c8f53 0x14b420983f88f63 0x4c435384f91292)) (q (w 0x4a098c3a30326 0x111424c47e784aa 0x1d8c319886e8fd3 0x2b941c2856e8c67) (w 0x12e407484948ec7 0xeb43608220900b 0x13b411c804d0796 0x1cb418082fd046a))) (q (q (w 0x181c3b987710d1a 0x1c8424c404d8296 0xbf603186668443 0x1842125c24b07f1) (w 0x3b1c75243018dea 0x25d427e84fb09da 0x1844530835906a6 0x23a360c3a30316)) (q (w 0x1bd64d681e51a32 0x20462a8854b0d91 0x204e0dc81bd0b69 0x62c40883370d81) (w 0x18443a88813088a 0x6b4310418b8746 0x65c1fa84988c43 0x4f436b419789da))))) (q (q (q (q (w 0x20460ce86aa8d83 0x3522409c19f0fa5 0x66c3e9481596aa 0x1fcc19a82e1102f) (w 0xb860cc81891c86 0x20643f982ed102d 0xccc51c83350642 0xb8617081990e0a)) (q (w 0x1fca40bca310c29 0xb843d98e47033a 0xb8617087b31026 0x204e69189931e45) (w 0x3b0a411c5930be9 0xa41b9482585d6 0xc7418f881886e7 0x20c63aa86149053))) (q (q (w 0xbf62e3867505f9 0x22ba41ac0cb0509 0x19640c448498caa 0x224632d88a290db) (w 0x12bc26d85bd1161 0x34aa44ac1b30a5e 0x124c50188b1061e 0x230427c88949183)) (q (w 0x215c1598e031156 0xedc3c486050d0e 0x1fcc3608890912b 0xcd40d981ad0fa6) (w 0x3ec34588950592 0x212433a818910ae 0x21260c486590312 0x22c4249850115dd)))) (q (q (q (w 0x196c45188af1156 0x19d443683b70f12 0x2062249c1890caa 0x36b419782eb1b7a) (w 0x76c0c4883f0926 0x76c63d44939092 0x62441f84931092 0xb8409a81928927)) (q (w 0x17d420185729093 0x20642c981e904ae 0x15cc1c283729123 0x164c0f4882304ae) (w 0x88c201825486e7 0x163c2b7889114de 0x2ee417585739162 0x22c42c7864915d2))) (q (q (w 0x2efc2b98b049123 0x15ce45886430542 0x3a8420a81d315c1 0x163c0c488910ae6) (w 0x105624988ad1162 0xabc13088490619 0x9440ed825500f2 0x18ec3c189230da6)) (q (w 0x215c414832f0592 0x1d8a2b9c1890ce6 0x15ec2fa856f0806 0x22b412a8bb50ae6) (w 0x248c36045738926 0xba431d87d30f06 0x19cc42b832f0592 0x1d8e0d68a388c87))))))) (q (q (q (q (q (q (w 0x1fca409c1a71025 0xc1c45186430ec6 0x206463c857b0cb6 0x88c24988ad1df6) (w 0xedc48c46438312 0x21261db87788ec7 0x35c443686430ae5 0x15ec3b14415882a)) (q (w 0x19cc115822318f2 0xbdc0e68d7a8ae7 0x376c3e9464382de 0x88c2b989fb05a2) (w 0x62442b86430456 0x105431b8493115a 0x1d8e38380fa8ae7 0x333c1368829065d))) (q (q (w 0x190c453822b0446 0x6242b988b10c87 0x15ce20a8493115a 0x124c45686430311) (w 0x10542b9861b1162 0x20fc0c48d83115e 0x124e1d18816882b 0x64c0ca80f11b71)) (q (w 0x62432a84148ae7 0x11141d184ec8313 0x105642c885510c2 0x6b43d58ecf0fd5) (w 0x14ba321c199036a 0xf241d547d39456 0x64434b81148757 0x2b622780b3015a)))) (q (q (q (w 0xd5c08ac56701f5 0x159e30d86de889f 0x1dd234bc4351455 0xe1e206840f070e) (w 0x28e44fa820d1bd5 0xccc12a8257066a 0x1b7e03c88c71096 0x95443c82191ce5)) (q (w 0x22b41b88ae309e2 0x6b43ff838906c6 0x205e29381b30fbe 0x13c4701875b10f1) (w 0xdc445d8b1d011a 0x205c1a78a2b090a 0x231c27c852707b2 0x2361cd81b30332))) (q (q (w 0x31943adc65b1d29 0x20a62648370902f 0x12bc40b8475115a 0x103c1a8808d0a5a) (w 0x1f4425889d081a 0x6b40d987bd0fbe 0x104c36f8199036a 0x39b41b8408d80f2)) (q (w 0x135c1b846df918e 0x264241fc8c71456 0x1f7c38c878506a2 0x12bc46384db1446) (w 0x1b7c41488ad06e2 0x194446f46df8a66 0x22ec38c84ad0a3a 0x14c4299883f09b6))))) (q (q (q (q (w 0x23436f889d0ffe 0x39b41b8848b0826 0x12b620988c706e2 0x22b236fc8290a65) (w 0x12b620986df095a 0x1b7e069847102d1 0x31c01a82070129 0xc5c18c80d31d7e)) (q (w 0x20ac445816d02d2 0x196c43c4095918a 0x20a645d8315018f 0x6640b6c4eb02da) (w 0x31a41fc1ad0ffe 0x22ec32b88d9043a 0x19409c883f0a02 0x6d43de81ad0ffe))) (q (q (w 0x1a8c34e8975009e 0x23409c80650326 0x1ffc0da87bd0332 0x2642027c4ad035a) (w 0x44a41fc37f06f6 0x14b445684af01d2 0x12cc089484b959e 0x20a40b5485781d2)) (q (w 0x1ffc28180d309d6 0x1a740d987df035a 0x6640c986a312ea 0xd6c4694829811a) (w 0x193406785950d06 0x24c1648a2b0226 0x13ac04a89d11176 0x132425584f901c6)))) (q (q (q (w 0x20ac45684bf159e 0x6d43de8413118e 0x6cc3ef81ad0ffe 0x25d434e804f0c6e) (w 0x1a5435286990d46 0x1c9437981930d4e 0x108459083510682 0xdc441486ad0e1a)) (q (w 0x12b40cc88c51116 0x28ac425486d811a 0x24a432688bb0b2a 0x444257848d0592) (w 0x44607488c70226 0x24c0b4865f02cd 0x1a3c33c80cf0222 0xfb4590886d06b2))) (q (q (w 0x1ab44b4870d0842 0x104c462882b1116 0x6b43ff81b50f7a 0x1a7402781b30fbe) (w 0x1a9434c86a312ea 0x6640c986a71292 0x12b41b88829011a 0x28ac27588ba809f)) (q (w 0x20fc4568acf09f2 0x25d420988c706f2 0x5b2088c1930d46 0x44402783cf07a6) (w 0x64c351869d12ea 0x6b43ff8199011a 0xdc425681b30fbe 0xcc0698856809f)))))) (q (q (q (q (q (w 0x1c2c38786790dce 0xc5c18c867e8223 0x6b440b804e82cf 0x6b440b404f895a) (w 0x3a40ef416d895a 0xebc29c88de87a7 0x157c65c84df0ca6 0x167c5f1889d07de)) (q (w 0x234c1e4839b0af6 0xd143a38cb8891b 0x167c2ca848c8b3f 0x1a943a1804f035a) (w 0x2340cc816d0326 0x135c209852d095a 0x63428f448d86e2 0x1cec102853d0b4e))) (q (q (w 0x12cc35686ed0e96 0x23144458475095e 0x1324147459f918e 0x167c456865f959e) (w 0x234c31b88c70bf2 0x1d2c29c82048b3f 0x12cc22286ad075e 0x22b4074847503be)) (q (w 0xfbc2cf88df0cbe 0x231444583ed0832 0x1ef40d68413118e 0x18dc0d987df036a) (w 0x1d0c02783c906e2 0x6640b681930d4a 0x234c24684ad011a 0x4442238928840b)))) (q (q (q (w 0x44a088c83f0842 0x34c36f846f0126 0x19b43888166875f 0x44c2d48201019e) (w 0xe0c2b1855f13a2 0xebc628838106fe 0x128c253835101c6 0x13a413a843d0bf2)) (q (w 0x132456684f90c32 0xeb408888ad159e 0x222c46982050756 0x104c46388c51056) (w 0x6b43ff81b50f7a 0xf241b881b30fbe 0x259c4ba869d009e 0x1a943a186990d46))) (q (q (w 0x2340cc816d0326 0x22b2067c48d095a 0x106441f889d12a6 0x44445642058826) (w 0x222c44e83ab12a6 0x1ef420988c51056 0x1f7c0d687ff036a 0x13c1e4839b0366)) (q (w 0x1a9434c86a312ea 0x2340cc816d0326 0x3aca088c0cf095a 0xcc00f88df0a82) (w 0x29d4222851d0022 0x1ffc462882b09be 0x4645680e907da 0x12bc008818d1175))))) (q (q (q (q (w 0x22b4074847503be 0x460c986a5118e 0x19c10080d11d7d 0x12fc04a89d10226) (w 0xcc00f83410e4a 0x237c0c0844301ca 0x28ac45d80c309d2 0x442458acf09f2)) (q (w 0x81408883ed07de 0x20ac445848d019e 0x1ef420988c7118a 0x1f7c0d687ff036a) (w 0xe6c1b886370366 0x25d434e804f0792 0x1a5435286990d46 0x6640b681930d4e))) (q (q (w 0x147a008c4ad011a 0xc5443c86590cb6 0x34c28183ed02d6 0x222c10286e70842) (w 0x1ffc0da87bd118a 0xe6c0d987df035a 0x1a8c34e804f0792 0x2340cc816d0326)) (q (w 0x1bec38586fd095a 0x197c32d8cb8803f 0x215c43c88ad159e 0x5a40b58093062a) (w 0x106437380d30a06 0x231c462888b07da 0x1a8c34e87ff0826 0x2340c986a50d32)))) (q (q (q (w 0x19b4100816680cf 0x14f427485a9015a 0x28ac30c85f91176 0x132456684f904ea) (w 0x158c2af88ad159e 0xe041bf837b107e 0x19c2108379067e 0x1aec385801f11a6)) (q (w 0x20ac37e86fb0d66 0x1ef420988c7118a 0x1f7c0d687ff036a 0x13c1e483710366) (w 0x1d0c351896712ea 0x6640b681930d4a 0x236200fc4ad011a 0x28ac32888bb0752))) (q (q (w 0x34c628837904ea 0x2b3c26484f902d2 0x1f7c46388c51116 0x1a741e483710366) (w 0x6640b681930d46 0x6b43ff8065011a 0x104c00f80110f7a 0x19e02784ad036a)) (q (w 0x314436f84b30929 0x19c45680e9107e 0x6cc3ef88c51116 0x1a8c34e804f0792) (w 0x5b40c986a50e3a 0x44032808d0332 0x1ef40d687ff003e 0x2362033c4ad036a))))))))) (q (q (q (q (q (q (q (q (w 0xe941d388bb0cae 0x4402780670127 0xd441e94067803e 0x254c36f8407115a) (w 0x814049889d18a2 0x7c008806500ce 0x5b40c986a30d3a 0x1f7c027839b0792)) (q (w 0x6b40d987bd0ffe 0x2342568199036a 0x4620988c51116 0x26c01081270079) (w 0xe642bb840f041a 0x16541b285330c9a 0x2dfc274401f89ae 0xf629c86c88043))) (q (q (w 0x367475e829d0585 0x13e18f81e5118e 0x88c18682b713b5 0xb641614065809e) (w 0x231c0328d9d1d7a 0x2f6c456406583ca 0x1ac41e0857506a2 0x236171837080cf)) (q (w 0x24e0a781530ded 0x22ec46c850100cd 0x37240ab8659011a 0x1ffc09a88d303b6) (w 0x237c0f780650126 0x13c111865503e2 0x1bdc02b8e92809f 0x13e0f78065009e)))) (q (q (q (w 0xb0c46c808d00cd 0x195428088df0cb2 0x4d446981591176 0x19c16c80a880cf) (w 0x231c0278d9d1d7a 0x1ffc0f281f103b6 0x13e0f780650126 0x13e0278af10715)) (q (w 0x19616c82df1d79 0x88c02782bb04a1 0xa9475e406580ca 0xb040f28d5b065e) (w 0xe2c4ed804f0386 0xc0c127406780ca 0x941608d9d1b5a 0x231c4ed80670056))) (q (q (w 0x13e1c58065009e 0x13e027822904a1 0x3af4033c31d1a75 0x19402781e513b6) (w 0x3c0c68e8d5a809f 0x196027838b05c6 0x16d2046c5010ff9 0xc45ee40959062)) (q (w 0x52c43c409b90ca 0x9241ee40a99176 0x33e134861e815b 0x3463d182d10f81) (w 0x146a069ce150d81 0x9a439880e5929a 0x44e33a80fa8223 0x38c07a891d115d))))) (q (q (q (q (w 0x6447141279196 0x54e33a867311be 0x2620acc0e70095 0x38ac081409980b6) (w 0xc1419741678992 0x6ac73f41698572 0x1fa20b5c99315f6 0x11f4234416d86ae)) (q (w 0x192a0c0cc090c96 0x166c6eb416782ce 0x37346e941df85ce 0x46417381df058a) (w 0x4660b4827304fa 0x1b2a0efc1711259 0x106c1fd42059c2e 0x21540af8e6c84e7))) (q (q (w 0x18ac2c0879e84fb 0x160215bc2dd04ee 0x312412b42b98c82 0xcd216ec1f11902) (w 0x3ac24b42e7836a 0x30ac3068dd28607 0xb8c16282c31abe 0x39dc636433f800e)) (q (w 0x27d403c85968683 0x194c2a182b70682 0x332c07189b30ca2 0xb8c19783350332) (w 0xa9478142b7800e 0xcbc15b8edb1ab6 0xcfc00382e31996 0x10441eb840e856f)))) (q (q (q (w 0x39607285be867f 0xb9a15bc2b70025 0xd0615b837105c6 0xcd419781ad0651) (w 0xd9616f81cd039e 0x7340d683291b59 0xadc1b88cbd039e 0xe06222832a86ff)) (q (w 0x18d21c1c371056d 0x236445d86a30a02 0x186432886530326 0x27d46308f0300f2) (w 0x4c1978ccb19ca 0x6b43ff8c65062a 0xb8c0e983350332 0x18ac032439990f2))) (q (q (w 0x1961718d5b03e2 0xb1413080e301c9 0x2a0a1d2c2e319f6 0x192463088410ad6) (w 0xe940328f01163a 0x1ffc0d082e31366 0x26143ef87bd0c42 0x227443c83991d7a)) (q (w 0x1961c1837f0682 0x209467d83930bbd 0x19213bc2770856 0x35b2032c2b70cea) (w 0x19cc45042b78ce6 0x1cc1bfc0070683 0xdfa039c065066a 0x27fa039c07305c6)))))) (q (q (q (q (q (w 0x168c5fe84f3136e 0x151c0f885d7146a 0x10b46e8899b0be6 0xb6416f8c6d05c6) (w 0xe246a242df9a9e 0x35042d18345136e 0x17cc6e88d4f0baa 0xae432e4383885a)) (q (w 0x150c4fd81f9163a 0x31b45d382a50706 0x6b42f982490d3e 0xcd4665842d1ba2) (w 0x353c03982df065e 0x3682032c0650026 0x7940f7806780ce 0x276c6bb81690582))) (q (q (w 0xe2c039c2e31366 0x5a416241e580ca 0x7be171816999f6 0x1920f2c1e50025) (w 0x2bf403341f98caa 0x7bc67b81eb03f2 0x79403282e31366 0x7ae3398f2880cf)) (q (w 0x371a0f7c42d0479 0x4c19781eb060e 0x196033800700ca 0x19c0f282df06fd) (w 0x4a032c0650026 0x39ec64740678452 0xd3c4db8cde83cb 0x8a6045801283f3)))) (q (q (q (w 0x90a15cc5571839 0x10a400f42438982 0xb7e0cd8766803f 0xe521bfc50107d5) (w 0x385c5dd43838ce6 0xe561a28a088727 0x9ba16ac42d05a9 0x84c322426f818a)) (q (w 0xea60cf87a88733 0x9f21d5c6750ebd 0x385c058427d90ba 0x9d670b82748163) (w 0x13fa1d6c6730b75 0x15a42e143af833a 0x16c66685f107a7 0x89c12885d704aa))) (q (q (w 0xfbe26e837087d7 0xe52210c6770ead 0x19cc2b34395869a 0xeb631b83ac88eb) (w 0x308223ec58f15c1 0x9144d5448d8626 0xd5c09f82de895b 0x311432d88b110fa)) (q (w 0xcbc3f181db0576 0x91405681b304a2 0x252c2bd88d713f6 0x323c0f28cd5171e) (w 0x1944018a2b089a 0x353c285850d0a12 0x19cc00383710026 0x264209fc657000e))))) (q (q (q (q (w 0x1f41ab83a91152 0x22c422981f88753 0x16c1d485db09ee 0x23c46b89fb1a22) (w 0x94412a81f11aaa 0xbfc42782190ed6 0x1cbc09d86a30db2 0x196c43e869f062a)) (q (w 0x200c3e0807d0cae 0x6cc0d681b50fc6 0x4fc03283ed0332 0x7e6467800706e2) (w 0x292c2d18ec50459 0xdc40fc8d0d027e 0xb7442743a9800e 0xea432b86530a7e))) (q (q (w 0xfb446781f90b06 0x1c1b8813f00ca 0x237209fc0070ce6 0x7e640188bf0d42) (w 0x22fc6d3848f11b9 0xb7633988030f82 0x6b40cc813f00ca 0xe021d4c007036a)) (q (w 0x22c46d3887d01d2 0x22fa1c0c6730fc6 0xfac009448f8ce6 0x290c07e81c907d7) (w 0x19642958381176e 0x175c64481530be6 0x6640ea83a90ca2 0x123c1b881ad0366)))) (q (q (q (w 0x19b207ec13f000e 0x21f428d89290bfa 0x171433988031b4e 0x25d44b380131aaa) (w 0x38c0ca86a30db2 0xc3c14c8e790586 0x4fc24781991a76 0x1a7c15b82d903ae)) (q (w 0x1c1b880fd035a 0x3f432c82dc81fb 0x6d40d6819900ca 0xb7207ec13f000e) (w 0x19407e81530ca2 0x1c0da81ad0332 0x19cc3e040fd827e 0x4fc03e80fc827f))) (q (q (w 0x1e03281b5000e 0x92c1fd8f311145 0x92e03e8e0481fb 0x21f216cc9f50665) (w 0x354c19942dd8ce6 0x1c1168013000e 0x6743fa40078716 0x22ec79b88b6845b)) (q (w 0xb021c0c8a30f6a 0x18dc61c8ee11b3e 0x4a1c5c00705c6 0x1d6c0c9404f809e) (w 0x1ef403e8199008e 0x205a023c065036a 0x22ea1d4c67502c2 0x30435a87a709ee))))))) (q (q (q (q (q (q (w 0x13242938dc3115a 0x1c1718065095e 0x1ef40cc882b118a 0xe2a060c0e3036a) (w 0x30458e83651e02 0xb0c0cc83a50056 0x13c43c851b04c2 0xe6c17186a30db2)) (q (w 0x11c353894907f2 0x6d43de807d02c2 0x1c33a801100ca 0x16b432888d886cb) (w 0x7c457b88d30ac2 0x1941fc800705c6 0x74c00981db0022 0x304326857b06ca))) (q (q (w 0xbfc13082c30056 0x21e418a83a50a36 0xfe41cd83a9009e 0x1a9c36c87431292) (w 0x1f402386a30d4a 0x6640da80110f7a 0x58400382e300ca 0x1c17183350cea)) (q (w 0x11e33a87fe8023 0x1c171801104ba 0x13e68580068023 0x30603287490f65) (w 0x1fec3dc89af1021 0x66400880c1089e 0x12bc03281ad036a 0x30602780070992)))) (q (q (q (w 0xb146e9860d18c1 0xb8c06080e30586 0xca428840c1800e 0x2c42d08277039a) (w 0x1941f68d0f071e 0x2c600382e30c9a 0xcbc18780630cd1 0xb8c58e86190022)) (q (w 0x2c429684f9000e 0x30402781b5035a 0x1c17187148023 0xc741c540118022) (w 0x18e0038cf70a22 0xb8c008816903da 0x144400340b1800e 0xc7432a8af68183))) (q (q (w 0x440b480b10182 0x3cda008c00705c6 0x1cc00340b18ec6 0x306744847c80e7) (w 0x14ac52186291639 0xa1c1c582490be6 0xcbc31b8c39174e 0xb8c008833500e6)) (q (w 0x10c42cc4073800e 0x370c081865f0b1a 0x23c00480730586 0xb9c39f8ccb0dea) (w 0x18dc61c806507da 0xb8c6ab89850022 0x90412a8065800e 0x462039c0070a22))))) (q (q (q (q (w 0xb8c31b8c3919ee 0x1cc0094103800e 0xa640d681030652 0x40e003804f0a22) (w 0x13c008878b15c5 0x2d341194119800e 0x2c740b3852b0012 0xe2c03282a504aa)) (q (w 0x4642cd8bd100c6 0xac288804f0022 0xb8c08182c30582 0x1cc56a402b800e) (w 0x40c060802b039a 0x1c17180110a22 0x1f540738858800f 0xae0d28b3a8023))) (q (q (w 0x21aa027c2d10bc9 0x22fa031c8930296 0x89c0b7406585a2 0x1bbc77e819280e7) (w 0x40e07384268183 0x4660028009011d 0xfe20b3c0e70c5d 0x5a667183a3030e)) (q (w 0xad4159828b0d8d 0x9de190832e83db 0x1f42143c0e70321 0x224c42a886b02b2) (w 0xb0e21e89288583 0x3642162c0f70199 0x1b4424c42e38526 0x8f44094365856a)))) (q (q (q (w 0xe2e0ed8252847b 0xe9623f88eb1449 0x12521d4c0070311 0x2040ca447d887a) (w 0x4e409b80ed0d02 0x279c4fc8a1a88ff 0x10dc0b5436386c6 0xe43ba44bf9cda)) (q (w 0x137667a8e371cba 0x10bc663843914d5 0x13a657d8d2f143a 0x632279c6410c2d) (w 0x30c32e418d8dfe 0x57c4fc895289ff 0x14261b68b1108f6 0xe962c783a51779))) (q (q (w 0x30040af895308c5 0x1612231ca2b08f6 0xb24562451184d2 0x19444c3451d8c76) (w 0x120624087128a3f 0x1fac3d58b1f10c1 0x2df4457453d90c6 0x151e1d183f88a83)) (q (w 0x1fb22b1c3571b5d 0x3bf22b3c13d0296 0x6743fe45819bde 0x136c75045858f76) (w 0x215458b87aa8b1b 0x18bc07d80f50d16 0x377458489f68b33 0x1a9434386a30db2)))))) (q (q (q (q (q (w 0x167e75588588b37 0x1faa2d0c7550b5d 0x22da2d4cbf717ba 0x22fc45c88a30ac6) (w 0x16b60c780468ac7 0x254c207805b02a9 0x1c3f5405b9236 0x30a2ddc2d10b6b)) (q (w 0x1464c45d58ca6 0x177e075844e8bb7 0x32ba2ddc5bb0f85 0x32f470285e585d6) (w 0xb5e16b813f0e0a 0x1e8c09e84790d41 0x1c3d582d70366 0x19c42c7813e85af))) (q (q (w 0x17cc2fa85c505ee 0x95403c85470826 0x4c3de872b1292 0x50410c83b519c6) (w 0xb5c3d6837f062a 0xb5e28083a3000e 0xed61e483d10b5d 0xf4610582010ac1)) (q (w 0x11e643b853910e9 0xff2306ccad10c1 0xe451546218e0e 0x1241ad86e88c57) (w 0xdec22584431ae6 0x14e467183fd076a 0x25241d1854714c2 0x3ec39686150eaa)))) (q (q (q (w 0xdb41de8b1a8093 0x52c27643bd82aa 0x23246c388a48c6b 0x152e2a8854b1166) (w 0x12522a8c6551b05 0x279c5fe46418e42 0x19b604380128c8b 0x4a347c0390fa5)) (q (w 0x84c5d44695934e 0x8542d245718ae2 0xa2c30e4215872e 0x1c64987ea872f) (w 0x1f943fb87ed0626 0x211c146861c8d3b 0x19dc31d8db70b12 0xc6a2c4c5d10c36))) (q (q (w 0x1624149869d05ea 0x173c37986ed0dc6 0x1c0423a876d0ba2 0x1fbc3f287f70c0a) (w 0xc6e30d83ab0cee 0x110c2c4c6570fe9 0x1a1439e853b0d92 0x11d414985d1108e)) (q (w 0x1fbc3f287f70e02 0x186c1d587fd0cee 0x19dc31e86390416 0x19dc424861b0d9e) (w 0x14743e145cf9006 0xc3c33b84bd0b0e 0x14ec5ad8db6897b 0x104c5b8867f0d5e))))) (q (q (q (q (w 0x19dc3f287f70a66 0xc04364828d0366 0xc6c25d846f0f86 0x1de418785d1097a) (w 0xedc38084750eba 0x19dc1d585cf095e 0x1622146c8030c36 0x171c42387fd09f6)) (q (w 0x199a18dc7ef0fca 0xb24165831b171a 0x14bc25785bd0c72 0xedc3c4877909f2) (w 0x1fac30d81b30cee 0xc6e401828d000e 0x14640ed8c430fe1 0x6d43d280e70566))) (q (q (w 0x1b4c07d868b0332 0x15ec6db87fb0bd6 0x19dc1db87790c76 0x12e43f9852f0c36) (w 0x12bc14684f90f86 0x200c18d85bb0b7a 0x25c4297428d8b6a 0x64401431b8a62)) (q (w 0xcfc1a744bb8ce6 0x25c47e8774867f 0x30c1b6840700b6 0x279c4758b2c812f) (w 0x2b1a25ec0c3012e 0x13cc2b74217842e 0xdb461e833e89e7 0x1ed416b87a4867f)))) (q (q (q (w 0xc94193800c85af 0x6f46b988268a3b 0x205419941b98372 0x30c41b680a2837b) (w 0x1c141098c6c8147 0x16266a783351472 0x16d6073813d0c5d 0x16ee12881db084d)) (q (w 0x13a2256c4ad05ed 0x1a5c69744e98356 0x83429245cf8b06 0xccc1938c690c3b) (w 0x124c10c8a39066a 0x18f60a988df0b8e 0x189439b8587184d 0x1efc20984af0c7e))) (q (q (w 0x2d44298852f11c6 0x13f427d81fd05de 0x280c17e8c6909f2 0xccc164830f064e) (w 0x22344178a39066a 0x23dc30889671192 0x18f444f81530c0a 0x86c2e941fd91be)) (q (w 0x141c1e583d50b66 0xbbc471857d0b0e 0xbf443d8c6908ee 0xccc1878321064e) (w 0x1a441048a39066a 0x14c420987370bd2 0x259c0fe88bd0a1a 0x223430a86110eaa)))))))) (q (q (q (q (q (q (w 0x171c0a981611192 0x296c51141fd91be 0x28ac79142098a5e 0x399c515421b9a46) (w 0x13821e5ce5b0a16 0xf5630a85970eaa 0x13b225bc4b71289 0x1cb40a2862f0166)) (q (w 0x336c2cb40b381f6 0xc40a980e3109a 0x141e36087e089c3 0x6b40d988651002) (w 0x138418380070666 0x3ec345865b117a 0xb4415944e182a6 0x22f403e85468ba7))) (q (q (w 0x18f666588648c4b 0x1a1628d894d0e5d 0x213412a82190e81 0x54c400813b062a) (w 0x5c4397469190f6 0x54c0cc869100f2 0xc0a348c87b1002 0x195c45e43038972)) (q (w 0x232c6a486908d3b 0x2e24400469f909a 0x1b6417f830f062a 0x54c3a046ad8d46) (w 0x1ad60d9831a8d67 0x64a35dc1ad0d21 0xe1c29946c180f2 0x1aec56c86b2870f)))) (q (q (q (w 0x2c5c3df46cb85ea 0xccc0b886910352 0xc3c44f815305ea 0x49c31741a98d66) (w 0x1b02093c00710ca 0x6a40a9812702e2 0x734120816e824f 0x1a441998a390652)) (q (w 0x1f820d4c007109a 0x1c432802b02ce 0xb2408187e082cf 0x1c432832f173e) (w 0x69414387e08207 0xc94634820d066a 0x1b0412b81db0206 0xbd40d481670d5a))) (q (q (w 0x1c432884d02a6 0x7343ac4103824e 0x111c0778196824f 0x95c0ed81ec81df) (w 0x165c03c804300f6 0x1814343884d111a 0x8ac365887a82cf 0x27020cbc84d0432)) (q (w 0x38ba030c41100c2 0x6945aa41ed8b1e 0x95c69b840e850f 0xdca356c5f5088f) (w 0x28e463443738b6e 0x163c201856e8b6f 0x40c43d458f94de 0x213412a89210432))))) (q (q (q (q (w 0x289c0aa41038062 0x34bc297843b0a12 0xb4431e4155943a 0x238c2bd876f0592) (w 0x287426487e11272 0x54c46584af0996 0x1aea284c84d115e 0x22bc2c1863d8cb2)) (q (w 0x189446d46b39196 0x18960a986151292 0x1acc312865b0d75 0x227c20984390f7e) (w 0x160c28489ff0a5a 0x16da284c8af1196 0x26452b85c30bae 0x65c0818251176a))) (q (q (w 0x1a4432e81410a66 0x128c25384e110f6 0xd3c4c9847b1002 0x2af422688bd170e) (w 0x213446585090d26 0x38c3194509915e 0x10ec07d84330d16 0x196432b8b871326)) (q (w 0xf7c2948523077a 0xc442688cb11d6 0xef62848153115e 0x65c12881f10449) (w 0x13246c488010282 0x213446585330996 0x196443d83bd115e 0x2992291c657117a)))) (q (q (q (w 0x148c2938691170e 0x22bc46586590cae 0x4f401043bd877a 0x196c19988bd0a4e) (w 0x200418a887b09c2 0x259c501830f0b22 0x236c07d86110e5a 0x22bc46584f9077a)) (q (w 0x8628488df02a6 0x236c21e8a61113d 0x138432c84a71de6 0x54c457852f0d22) (w 0xef66d488bd0042 0x14bc1de865b0d21 0x860108b290042 0x33b46428d611695))) (q (q (w 0x28e459d833518d2 0x21340108509035a 0x89465882f2877b 0x1c1998a39066a) (w 0x196c2da88bc89c3 0xef440084e10d22 0x2134018800710ca 0x132c3f084c902a6)) (q (w 0x2fc2010c8af0042 0x1c43280fb0d16 0x21ec01888e30cee 0xef60108657117a) (w 0x54c45e803102b1 0x1426003886489c3 0xef426d87e109c2 0x291a1dec65710f6)))))) (q (q (q (q (w 0xf4a1dec3bd0d76 0xb6412880998132 0x26e41758c69044e 0x14bc2998393017e) (w 0x195c51186bb1c26 0x237c1de884d1196 0x3adc071842687a7 0x200465481db0282)) (q (w 0xbcc113802b04a2 0x2194018809d18d2 0x14cc29784df000e 0x2764268a390592) (w 0x8346428d610ae1 0x138404e887a89c3 0x2761e986bb109a 0x1f840ed80eb084d))) (q (q (w 0xb640cb863104b2 0x2134018809d0296 0x1c432887b0042 0x1aec19a82c90d76) (w 0x65c64285b6813b 0x1aec19a89bf109a 0x232c04e8a7707a6 0x52c00388df077a)) (q (w 0x27632c869d10f6 0x164c5ff8dd106e5 0xc946348335190a 0x842458807035a) (w 0xca20cbc09d109a 0x28e21b9c1970cb2 0x195c04c43bd8d22 0x94404cc5f10be6)))) (w 0x89c2eb89f507a7 0x21340cb83bd06e6 0xcbc659013a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,183),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,981884784526180375),(9,174),(12,16712081522),(15,136904701501641),(16,133056410042454),(21,11611119769),(24,16241279009),(28,13490135185),(30,4722888963655520280658),(32,7674602227371703672972),(35,131951865372700),(36,174243681686432774924282416076835116040206),(37,576510784042172438),(38,284758249185828961998302830642),(39,4722911482202137485337),(40,544755279439118145865691332752),(41,66497856824778177679360139),(42,111611974123661),(45,8523368657784785199302),(47,7600743172038122463310),(48,8634058125027579355278),(49,981897980947316763),(50,9150566894760553275417),(51,12550758539),(52,8412706203892477853849),(53,6383294111765882896523),(56,777492238729148972721857060906),(57,8671005642625088069800),(58,8633913992245572591751),(59,51989713904173907562283144),(70,1053928081825964123),(72,74962330121229603585056975),(73,8855279414832968810608),(74,576519582752784426),(75,73450766964293001883082960),(76,72846488553457116119359631),(77,10552627581334896435214),(78,1090003066991468658),(79,100617059377291),(81,4746655843864993281921077015306378),(82,1040449725517127830),(83,66801158357495485998276753),(84,1080983769819512859),(86,130307833176253),(88,38689795655747387625971726),(89,576510785048805395),(93,8154433759264942268552),(94,544757697290703330278909321356),(95,9187568541327712256160),(96,10552519497145680920590),(97,1094496220117393614),(99,131956093091898),(100,9150666051479267909830),(103,4722884429266077171738),(104,9150269686871960772624),(105,409872649758679065),(111,1089990971020664967),(112,534854175943384603354314457224),(114,265739867953274902),(118,14351864157160289263626),(119,856757880895007686586643202067),(125,3506304),(126,827014676889565655717609332750),(127,4685796227187843842207020359032854),(129,1090000311970316314),(130,117659959230615),(131,12618090910408166268998),(134,129204361502859),(135,1414228695392411677),(136,517946396431851545),(137,3506289),(138,576509136654090262),(140,113259563843727),(142,539804123670973337397513945110),(147,1053970418393014441),(152,65285942272292748225888270),(159,136349106577424),(163,38689869442725882091987023),(166,1825612478804273427330400673480719),(169,16241401970),(170,594281042735748960481468219536),(172,4722776342875020197913),(173,75264561576121164908560528),(174,1040455772025577647),(175,125358554357967),(179,4908660071190287228990664277671953),(180,856755456439438584738992480289),(181,1121521664963879057),(182,103367400792108542871592982),(183,1035927981598785704),(184,2351232),(188,70370489188366),(192,9187568539678109270162),(196,14362787926),(197,4722884455656772526159),(198,616566985831280373339457708232),(199,16712081569),(200,157232310468630),(201,157232310468622),(202,157232310435854),(203,1090000317943619698),(209,125354862911633),(212,1089997566144381042),(220,1630431714076123171),(222,1026923531123032217),(223,91819019944070),(224,94018043199622),(225,98416425255046),(226,124804368777350),(227,14905419600110310195234),(228,95117554827398),(229,99515601338502),(236,194621209362531),(239,576510784042172430),(240,12550865077),(241,1324114368224616454),(242,1085492868750606505),(243,96218610016391),(245,1116996623987441793),(246,1121528814071767211),(247,16175112399),(250,1094498969097773234),(251,8560329705972183711912),(252,104581234035688153591775311),(253,1035927981128999046),(254,8929305083557459148907),(255,132506923434189),(258,1121515068699443345),(260,1121521666306080913),(266,136355549880457),(267,8486475169637500330190),(269,1085492869220008089),(271,1342104577746755594),(272,1932092074401251350),(274,9150422830156925337752),(276,13892706439),(278,981870486713802769),(279,1053944579064430763),(280,1053937981860438154),(281,1053944578930204810),(282,1558296054712647739),(285,104580127140965141401460814),(286,132505111077017),(289,119311441690744),(293,6641602578039987363855),(297,11409866894),(302,1507485),(303,70730204160208885702017159),(310,1121521663957393580),(311,70730278001249820706267283),(312,11289920815357093109778),(313,12322933991431280402446),(314,75264561576132710787383496),(315,12550865053),(318,75263454510241022623727670),(319,8412701704141611344079),(320,851282596369686674),(321,1089973376620331187),(322,1089971177462849682),(323,11342684313),(326,1116978477213294620),(327,69521647338553068435914952),(337,65288967957211685621801110),(339,614091407504369007302144311444),(341,8892389114799325896912),(347,1116991675178483841),(348,130304208887976),(350,1855571014991044700),(352,539804123671144487382124445728),(353,190229672321053),(354,64987511238522682488291475),(355,1085492869354684573),(362,8892389114799527223503),(363,8043483056851252797456),(364,96218878574734),(366,136351925149754),(367,1288077326143430681),(368,14362001441),(369,122105197404643204591271965),(371,1507473),(379,1049465169229766826),(380,14497161361),(382,63779258589244),(384,576524531696025650),(385,12618117929805699014681),(397,1026941675212374169),(405,3394610782212584636438),(406,8412544052312505786507),(415,69823399137573463825432678),(416,136353267327054),(426,136904768684201),(430,12349448349),(431,12027736546106405347334),(432,12027736550504451858438),(433,72846193315469501341966475),(434,26297162157928486757777430),(435,7674777890850203615367),(437,131955220815950),(440,16644964481),(447,3948013102774603825181),(448,6774919088359793276237139554197518),(449,13872496542212252172313),(451,8412710707492306550926),(453,11409670183),(457,1121529363693281496),(458,9187573055373639868629),(459,4505254168113135039341533031769144145050140706),(460,8892384607350803603625),(462,2028466291749516073564784185065478),(464,8892384600202501546150),(466,75264561580636860640370888),(468,1753174),(469,63779258589276),(470,8929305122037949988920),(471,17780452909914999168502454434195021841),(474,1630361895557537869),(475,3383424),(476,118761685377159),(480,4722884447410435317786),(481,16712081590),(485,1121528813669015712),(488,1612345298024603689),(489,72846488553457116454928527),(490,515045622976736181873918869526),(494,130307833176236),(501,132506923147403),(503,131953811882113),(504,6862999535722595328058),(505,136904500183197),(507,12322906976431257542726),(508,1504246261309063182),(509,1504246261309030414),(510,1504245711217672206),(511,13355951674954057736271),(516,38690090862199362336251929),(522,7018293144695921571928420030791706),(526,122407908650548009959440401),(528,544997684231733304),(531,2066283055127843782678),(533,136905506881717),(537,8412683686441143943313),(547,8597119600882812838030),(548,968376736504135827),(550,16175046873),(551,4722830402015615115286),(552,12470512453668838203410),(556,1080962878159519873),(561,73148535509389344119578824),(563,65289927079803932852248712),(570,66528171884636),(572,8634112156672665083962),(574,1540347076943732758),(575,67300057852072767756942988478953791515),(576,5756041755717075517473),(582,14020102020550418194477),(583,136354072633434),(585,4722852930459380867114),(586,1540279456911474710),(587,1540279456911376406),(588,1540278906820018198),(591,13356465088610716835919),(598,614091105863399064087991525544),(603,132505111486624),(605,1085453280761233436),(606,73451135912689123448275159),(607,1121521662279524497),(610,118211795427475),(614,1121514518809747640),(615,86447346507247450219020379),(618,34759827313132582266470429),(622,8412647638952427331729),(627,1558296054712647754),(628,125358755258513),(629,1558296054712582170),(630,1558295504352788506),(632,9187442421844166320257),(633,616567590331074660502831939762),(639,8634071641874916556986),(643,86447125011187483044929565),(644,16241279030),(647,1026942225773822109),(648,4464630029826598035485),(652,1288072926284922897),(653,172627285393437),(654,1026924630164873363),(655,74962367019220799667667144),(656,8523368657784717566090),(658,1392806),(666,1292583126337929242),(669,194620672491619),(670,594281947732747471301391278134),(671,16242262243),(672,73148055839995283467288662),(673,15705358563),(674,62266395009613750113402894),(675,12322906976431257542670),(677,1666464917665529957),(678,1121523314097250473),(679,16174940320),(680,1859771),(689,59487983428382150590640564383324520527),(691,102265051111451),(694,837748700830187535),(696,9150666051479267647654),(697,1012721392766761445256486690830),(698,576511335945879578),(700,15680250435441118732358),(704,119859250954267),(705,1085492869287567520),(706,1053928084376207393),(708,1085495615851716768),(709,13282196222757367775272),(710,1121528813870055577),(711,9187564043226314301583),(712,8929264588548503953565),(715,70370891841550),(716,62266394973584953698418714),(717,10588949044705714454550),(718,534845713757813220527819587718),(719,981886985562406939),(720,1914089222441812042),(721,1117020816129196200),(722,1117024664621220008),(724,86444911419900391755874318),(725,7708172342584394489531290641326106),(726,1121484828371329052),(731,1089965679099248754),(733,52896776753356905491152918),(734,66528171720760),(735,1288061931168702486),(743,8892357584653997670560),(745,11437526291493953937430),(746,133605495595214),(748,576491542320398358),(749,8966153565948462940307),(750,131957302050988),(751,38689426653311919024693273),(752,4722911466257004249113),(754,136901748498592),(756,62129588469840),(757,3539072),(759,1085497268139491540),(765,100953275899579284265820174),(770,3440768),(774,8634112154473641828406),(775,75264487735108272215695567),(776,3408000),(777,846824135369716858559388114966),(778,3473536),(782,12416532649),(783,576493191252230170),(784,1932087675817869326),(787,136903694917813),(789,1026942225773437073),(790,8966144558749409992854),(791,70370891874326),(792,1089972826193207410),(793,10552519497145680920598),(794,1558295504352788539),(798,133056678862962),(800,1932092624492707862),(801,10552357353810033074230),(802,72846414734948479882879174),(807,15369183352),(815,75264118800223499019993288),(821,114363102224523),(822,13892722831),(823,940939013525417476616874319901),(824,4722852921662146830365),(828,14351864145614343323654),(829,8486466158039661658246),(830,14020070494802197045277),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,265739867953274894),(835,3449143),(836,1504253408134668358),(837,3514655),(838,3547451),(839,8412701704687944147089),(840,1089973375210848370),(841,1085494519091929307),(842,13893066891),(843,1085492869354709201),(844,3449113),(845,12765561280206010277917),(847,8929075404374778544242),(848,1558304301049831453),(852,8892357584104309031068),(853,576504185160417297),(854,8892267506062165663886),(855,3187043),(856,4722884455657577693222),(858,125359091212441),(859,3285287),(861,133053390528626),(863,19949416044135956002979846),(865,8892357580805170086086),(867,282270278373146871828672757766),(868,576524531696156754),(870,3383643),(871,544999334170386520),(873,3547447),(874,8117553796213210980506),(875,1288059731944095769),(876,3416379),(877,2213875024314650247182),(878,827014676003959742973000204302),(880,1711434386572542012),(882,80273610948675),(883,14647165200672710262850),(884,2028448957264014187361744988487686),(885,3318087),(886,14942313105852063088706),(888,2951834876848168452110),(889,15052993570294320398402),(896,66528171753532),(897,12550643857),(898,12550774944),(899,3514703),(900,2951834874649145163793),(905,702641815480746012),(907,130305953980587),(908,1080949682677350433),(909,133048558108730),(910,3449175),(911,70730646913613845308473515),(912,3514711),(915,576493741612089370),(916,13892706443),(918,3514715),(919,1288061931168702478),(920,1288061932712206361),(921,1116972981198831736),(922,3473521),(923,62129588273200),(924,1288077325875019802),(927,16712081609),(928,576493741612023834),(929,3449191),(930,188022327369750),(932,576504185160384529),(935,2066283061724913541134),(936,3416427),(937,4722884429816101527578),(938,3481963),(944,846820508149126327687409426454),(945,2744448),(946,1288061930967343126),(948,851282596570955932),(950,3449203),(951,576527279736946744),(954,1026942225639629000),(955,3210003717241516040217),(957,8523382168583599734931),(958,576510782230208526),(959,576509136654090295),(960,4624936607492623158634518515122312),(962,113813212414112),(963,2332704912893443004169322554933270),(966,122408203798455938494070850),(968,72544220182532472010277034),(969,132505044099238),(970,74962256293719261087293511),(971,3383667),(972,1292581477406097430),(973,15827788350986566361114),(974,2951834874649145196561),(976,114363102478407),(984,3357676757270472687630),(995,684627416971264024),(1011,1392782),(1026,1540297598853333017),(1029,819754099772031030),(1031,837749804301860922),(1032,576504184959090705),(1033,132506453254297),(1036,963869287847886934),(1038,981864992377716826),(1040,7822338331537795268742),(1041,132506654998697),(1046,1414180314733232157),(1050,1089987120515678387),(1052,116009685147786),(1054,118210788794518),(1056,1121521666105155791),(1057,14020102016151365050397),(1058,11744403471),(1059,299615645683329272013247643682),(1138,1094495120471548102),(1141,125359158403281),(1142,113813011112078),(1147,3449209),(1152,1035947773545725979),(1154,74962256293719262832951494),(1159,3481959),(1165,972895730972352647),(1166,8523422700980246069390),(1167,8412692695292820635790),(1169,3547423),(1173,1058466322915647686),(1174,1288079525166710798),(1175,8043712770668483002454),(1178,136355885252793),(1181,118211527385238),(1184,14765719705),(1188,3481935),(1189,132505648308384),(1192,1026942225773895887),(1193,1040449725382910154),(1199,14942272563556993163270),(1202,1040432131183337622),(1203,3416445),(1204,14315123807345938333762),(1207,18136064262251954405949466),(1209,3383631),(1210,3416411),(1211,614088989689740372977409851544),(1214,1053944579802652841),(1215,1085494517078286505),(1216,131951596937240),(1217,1507481),(1223,1089990971021205705),(1224,3247018808625516978190),(1225,125359158263965),(1234,102816082436235),(1237,1117025214578606248),(1243,16175014089),(1247,1116994424628682904),(1248,8634058125027579117706),(1249,770203506942501000),(1250,16174129257),(1253,130307833036972),(1260,1630414672786972770),(1261,12550865069),(1262,1666398390298755122),(1266,102266930798748),(1271,13651108582383788974135),(1273,68916704763853643288092819),(1274,103915594293390),(1277,9150670556728430788776),(1279,132505916866767),(1281,1711429987989159996),(1287,1657386792460615728),(1290,118211594215559),(1291,8412710711340798935190),(1293,1085485721589465289),(1294,125358889951436),(1296,16175169743),(1297,136904500256972),(1299,68916926151810173283926151),(1301,125359158419656),(1306,132505044336838),(1308,1482912),(1309,837769598262837394),(1313,132506453704913),(1314,1121529363693240532),(1315,14497194144),(1317,14765596832),(1321,1094495120471548054),(1324,8412706208841018761376),(1325,14765629585),(1328,4722848418613416312911),(1329,2028466290842674116885172300431366),(1330,1026939476256555165),(1331,136903627784342),(1332,3209985700644520198158),(1333,1080982672120594589),(1334,1630365194696540234),(1335,136905372786896),(1336,1288079525166710806),(1337,103366442328217),(1338,2028466291749516060052333485178886),(1339,125358889861273),(1344,85772108693537),(1346,16175169617),(1347,900821639964467334),(1349,1666398390298886226),(1350,4722776353871411855374),(1354,34759975017706602023297038),(1355,3247018808627060539418),(1357,2454431560583041301546289728946210),(1359,102816686514329),(1363,1396163716999209010),(1372,114363102478471),(1374,16175046861),(1375,1310777),(1376,16711983319),(1384,14765654105),(1389,15906570445),(1390,13208413754460270772294),(1395,1630427867262050378),(1398,120410483171473),(1401,16711418009),(1402,101716369547318),(1407,1558296054712582203),(1408,127558852501670),(1411,1117025214578606253),(1412,499769),(1415,10551947485560401297437),(1416,1040450275608510671),(1418,129204830552118),(1419,1288072926284955665),(1420,544757697290793403921059741836),(1421,932356186829086859),(1426,72846414748459278966325455),(1428,14765719709),(1429,12507189738243388162054),(1435,9187573055923462799573),(1436,16617114724944771795730637837180223498),(1437,11611144349),(1439,1044962122311327951),(1442,1121529914053157077),(1446,132506923434155),(1448,14765645969),(1449,1089990971021189321),(1450,11342708889),(1452,12147990681),(1454,8117409665079062012051),(1457,114852675747837181495312435),(1458,111838699131638170830815314),(1462,1540153),(1465,14020102020550821240924),(1466,74962256293718159898493070),(1467,2028466291749552967052931537059858),(1470,8929206035155875692742),(1471,118761685434451),(1473,1288077323928805393),(1474,851280396406726710),(1476,1540253),(1477,15200837759205087445080),(1481,1049465169229701254),(1483,1121521666105204940),(1484,1026924630164873355),(1485,1507361),(1486,12349317265),(1487,12617752729),(1488,10737918009),(1491,1482931),(1492,9150666051479267508390),(1494,1089975025887764626),(1495,1085492869287542944),(1497,1121523315976560841),(1498,127005338452137),(1502,75264561580636860640370904),(1503,1121529364297220297),(1506,544755278406032920444406988938),(1508,136905439715529),(1518,1288077325875019790),(1520,127006881923177),(1524,1058460275534569670),(1526,1540279456911474743),(1529,70730204196260227071967433),(1531,1288079523354746894),(1533,132505111208096),(1536,1026942225236975816),(1539,13208332681419164295238),(1540,1089990971155439762),(1541,1040450275608486035),(1543,12618090910408166268950),(1544,96218677100583),(1546,972895730300936330),(1547,1089998118115131558),(1548,8966090515553747280019),(1560,1040455773166624934),(1564,15369437304),(1565,11437499272096421175334),(1566,125908511481958),(1567,8412692696942356586638),(1570,128107534688406),(1571,1121530462130905249),(1572,127008760782983),(1573,1121528813870399654),(1574,1026942225102790813),(1575,8412710711890353062045),(1576,277328795044833386145847509058),(1585,927843788289327131),(1586,1080966175620202523),(1588,1089970077414260850),(1590,1026919682832433320),(1591,837768498281513018),(1593,56826413423925238221193362),(1594,842269349062525062),(1596,132506856521900),(1597,103916399616166),(1598,8080646800015084404883),(1600,8523413693231168536710),(1601,1094503917571063974),(1602,101716571013289),(1603,65894427117316265315844242),(1604,1117025214511497389),(1608,1035929631335964806),(1611,923341288442667156),(1615,75264155684704447117074579),(1617,1067478470576758987),(1619,1089950282781990928),(1620,981903480250957980),(1621,56826413423925238221193367),(1624,851283146326794409),(1625,995390085313699978),(1626,127008962691278),(1627,120960037683341),(1628,121510666248348),(1629,119860257620124),(1630,16711491744),(1631,102816551747638),(1632,7969961829223346929810),(1633,127007485976711),(1634,127008761045127),(1635,125358554357905),(1637,127005942538415),(1639,136905372811433),(1643,1049465722005479594),(1644,4722848418062922276878),(1645,11745443855),(1646,136905372598441),(1647,1085492869287575764),(1648,12617949363),(1655,1121523315976298665),(1662,9150422813659485626426),(1663,9150548930945954291766),(1664,118761685573767),(1671,1080981022584717456),(1672,11745321099),(1676,11745411211),(1681,132504641339545),(1682,128104850071694),(1683,4746653365566915461945481910894726),(1685,16711647385),(1687,1026938926500774048),(1689,13208386729564038815782),(1690,1116996073896124568),(1691,128106460790951),(1692,1067481767030939814),(1700,1026924631440089256),(1701,11745214503),(1703,1974501),(1708,130304611573926),(1713,247605237042488134778759692312),(1714,1080981022718935184),(1715,936862535235526801),(1717,9150675058121249792105),(1718,1116991675178483832),(1719,16309338339),(1721,13355924648408021327914),(1724,102816686661798),(1726,819740354534367366),(1732,1026942225639727261),(1738,9150675030637351862389),(1743,1026919682631073959),(1749,1116992770998689846),(1750,16711647401),(1752,113811198918795),(1757,136904768676024),(1759,103367622207080622914215958),(1760,136903225057464),(1768,16175136975),(1773,1384601),(1774,11437499272096421175318),(1779,810742502202212376),(1780,1053941280395296874),(1781,1026919682631098536),(1782,927840490828922958),(1783,119857236893723),(1785,8486484121854260568154),(1788,11745411115),(1789,11744403495),(1790,117657945169943),(1791,579425458483194356601281904807),(1793,117659959230487),(1794,810742502202146832),(1796,1035926881885814886),(1797,1094495120404390089),(1799,1396163716999208998),(1803,16711983320),(1805,1026942225639252121),(1807,12322888959833724805134),(1809,1914089222441812010),(1810,113811198886023),(1813,136905573728409),(1816,16175169681),(1819,118761148645521),(1820,1026939473034977425),(1822,1026941675011047577),(1823,1396207697397170198),(1824,1396207703839662130),(1828,1035948325181448397),(1830,136905372786895),(1832,12617973917),(1833,12617752633),(1834,1026941675816779983),(1835,8412706208291061235857),(1837,1121528813669023904),(1838,125359090770065),(1839,12617949337),(1840,13872496542763753201720),(1844,1121521665501135008),(1845,9187505490932324892829),(1846,1121521665500774557),(1847,132505916383377),(1848,16712106137),(1849,391845605993062425),(1850,1053944579131539622),(1860,1121528813870096557),(1861,932341341542989959),(1862,1288108114348269600),(1864,1558308699096408093),(1866,1080983767806246939),(1872,1121528813870317752),(1873,981902378725490711),(1882,8634004053787322966044),(1883,8154420235271450837128),(1884,1080992567254687822),(1885,810742502202245148),(1886,1080962878159519856),(1888,132506856521917),(1890,132506721820832),(1893,12617719953),(1894,3948013102772791779342),(1895,10551893426970166534161),(1896,837755302261776400),(1897,981883686357368922),(1898,1117012566838542363),(1913,1040450275608486038),(1917,132506856513705),(1926,114856586624225539609034776),(1931,9150548933144977547322),(1935,981868291314892833),(1938,1288079523153321998),(1940,1116996623987441784),(1941,1089975026223218802),(1943,1026935077941280921),(1947,100949475365900790123339790),(1950,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456429 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19641b9c6910665 0x252c4c943bd832e 0x40a291c44d09c3 0x4d411385d707a6) (w 0x120c21c817f00a2 0x2ebc298852f0692 0x27442688cb0a46 0xef40d683bd032e)) (q (w 0xcbc0d6869e813b 0x4f438d4103866a 0x2cec2db41978276 0x109c0cb8801035a) (w 0x76c0f481030592 0x8407a884d0062 0x3caa0cbc00710ca 0x7f419982331df6))) (q (q (w 0x27446d81ad1676 0x21340cb8d1904a2 0x1b1435b81e283fb 0x1efc138801d006a) (w 0x6d405c8497022e 0xa2451c88050972 0x31a417a88e30fc2 0x232c119826d0c62)) (q (w 0x94404e855b0062 0x383c38e86991a32 0x1a1c43280f50562 0x95c03c809b0d4a) (w 0x40c0108007032e 0x88c1b94035909a 0x65c12880350482 0x237a01ac1fd109a)))) (q (q (q (w 0x125c33b835112fe 0x238c3f084b90b2e 0x14fc0188cef1bb6 0x1c7443280f5013a) (w 0x95c03c809b0d4a 0x84003884d032e 0x40c16480348043 0x4ec0b340218042)) (q (w 0x54c01ac0310c5e 0x20043f087bf01ce 0x26e0d681b3036a 0x1dbc1d6857b1d81) (w 0x22bc2ef889e813b 0x2bcc26488410fc2 0x232c257809d11c6 0xb24199802111aa))) (q (q (w 0x6a204ec153066a 0x280c46f85f10b12 0x14bc27c8993015a 0x54c1db8789013a) (w 0x232c04d8333061e 0x27646d8021109a 0x1134056c09b0a61 0xf7429640b9813a)) (q (w 0x17cc17b82450172 0xaa4010884d0bea 0x6cc28340b9813a 0x200445e81130d16) (w 0x14cc2968a651456 0x2e446f809d1196 0x54c1db82bc832f 0x237c46d84f90a4e))))) (q (q (q (q (w 0x27405681970172 0x79425689fa813b 0xd0c52185f50e7e 0x39c01a40ad868a) (w 0xbe40d687bf1002 0xb4421084af0a66 0xd604e802111aa 0xf5205cc1b31e5d)) (q (w 0x4dc03d889f0d7e 0xc642cb87490086 0xbd450180e70dae 0x1aec27c87bf1002) (w 0x14cc29682f9035a 0xedc3c48031111a 0x237c2e385eb1246 0x213401082a9015a))) (q (q (w 0xd0c05c87e111b6 0x238a09bc8cb013a 0xaa405688df006a 0x2e43f0884d0042) (w 0xd6465809d0686 0xd0c01a8a23026d 0x35aa01ac8cb013a 0xd420985e91792)) (q (w 0x213446580ad11be 0x27446d82a90042 0x2c42a0403582a6 0x8446a807d0cae) (w 0x237c1c2838d068a 0x1efc214889f086a 0x27601a8153086e 0x2b604d89b71295)))) (q (q (q (w 0x12bc09bc2d10841 0x238c05c85330fc2 0x26c05688df1cd2 0x23544658343013a) (w 0x19640d4409b8042 0x84465852f1326 0x12bc04d80350c7a 0x26e01088d50842)) (q (w 0xbd407381670dad 0x1aec3f088010f7e 0xc40d981ad036a 0x3212018c5eb1246) (w 0x84c04ec5f10b72 0xc451c833518d2 0x213401a80211912 0x18dc04d88df02a6))) (q (q (w 0xb444c187e08063 0x9b2018c0310592 0x232c081816f044e 0x32f2010c84d0042) (w 0xd415480210c7a 0x86284803111c6 0x13a018c19f0a31 0xd60038cbf095e)) (q (w 0x26e0b281630dc1 0x1b3a056c6590f99 0x54e3f181038c36 0x54c0b1c6510041) (w 0xecc4a987db02a7 0x13243ec8a1d095e 0x296c3d141658fa2 0x81c11b81c7083a)))))) (q (q (q (q (q (w 0x179c2d982950c46 0x171c36784210bd2 0x1f5c3e787c50afa 0x1d541db875d095e) (w 0x1f8c3ee86730c2a 0x28741ec839b0992 0x17cc3ef41678fb2 0x57c50e83db02ce)) (q (w 0x1f6c26087d90fa2 0x65e49687cc82cf 0x160c32a87d50332 0x17cc03c83e50ca6) (w 0x1f440af8a1d081a 0x17ac49184c10fb2 0x59c26487e30ce6 0x20b412e87c28353))) (q (q (w 0x185c32a82610f9a 0x194c3ea82c90936 0x1b3c2108619080e 0x1a340b381a90fbe) (w 0x57c25786730bd6 0x150c26087d90fa2 0x59e26487e30fb6 0x185448787a115b9)) (q (w 0x1f643e8815f0cee 0x6a626487e30982 0x16c414982391535 0x1e243aa86390cce) (w 0xedc30a84710ef2 0x19cc2de84750d92 0x1f142f985c50c36 0x14e43f183c70f9e)))) (q (q (q (w 0x76c29241e58fb6 0x243c04a85610432 0x15f40d486150736 0x14e40f287df0cee) (w 0x12bc3ed81670042 0x57c50e84c90fc6 0x1f7426087d90fa2 0x254c1d88b2482cf)) (q (w 0x1f44260815f02ce 0x3220d4c7d9143a 0x1d540d487df15ce 0xdb43ee84c90c2a) (w 0x57c0b389530736 0x3263ec87d10982 0x3240b3c6730fc5 0x2af416a40c98992))) (q (q (w 0x6a40b287de8353 0x28743e8815f0192 0x54a064c4c10fb2 0x54e26487db095e) (w 0x54c3ef8a4303fd 0x54e26087d9143a 0x1f642608a430555 0x110c3578b6482cb)) (q (w 0x186c11f88470cfe 0x140472887c28353 0xc3c14981a908ea 0xb243eb87cf0f8a) (w 0x82c33b86050eda 0x211c37683968353 0x19a433384fb0ba2 0x1f5c3e787c50352))))) (q (q (q (q (w 0x1db41db87890c36 0x161c10586770c0a 0x6a432b87d48353 0x16f41db87790c72) (w 0xf1c25780210c36 0x156c2d387d9143a 0x13243f1867702a6 0x54e32881650fbe)) (q (w 0x2a34173807d0f45 0x18e42bd856f06a2 0xe8c1db82c90ef2 0x1f5430d85bd0ce6) (w 0x195432d80210a7e 0x1f7426487e3095e 0x17ba0b2c0c902a6 0x199c2bd87df0b8a))) (q (q (w 0x6a63ec863905fa 0x186c0f2c6530041 0x1f8c26084af0352 0xedc3c487790992) (w 0x2f20d4c1530fba 0x6b464b853107c6 0x6a418783150f86 0x5943e684c1143a)) (q (w 0x19cc26387d91456 0xfda05ec4c90fc6 0x241430a83511292 0x6a62f186770836) (w 0x1e8c3e1807d1d99 0x160c0cc8a5b035a 0x2f43ea8a1d03fb 0x1f640a987dd0192)))) (q (q (q (w 0x81e18a870083ff 0x264c04b87c30042 0x1f6452181ff09f2 0x13243f184c1098e) (w 0x7fe05e81650f9a 0x18540d48755093d 0x1f0c27487a30ce6 0x7fc3ef85c70ce2)) (q (w 0x2f43ea83a30ce6 0x131c3ec81650f9a 0x54c3ee84c90fc6 0x186c17e40bd8192) (w 0x194c0618a5a82cb 0x28742f4841b0f46 0x3243ee83ed0fb2 0x13243f1857d02a6))) (q (q (w 0x6a63ef80bd0fb6 0x1f8c3ef84af0205 0x1f6c0d480210992 0x99c6b14103817a) (w 0x12341e8860304d2 0x18143c487430eda 0x19cc2de861b076e 0x1f5c3e280210a72)) (q (w 0x1f0a0d4c7e30fb6 0x30c0fe41ff835a 0x6a41f686530faa 0x32405e81030f9a) (w 0x1f6450e81530fba 0x16820d4c4af0992 0x18542e285390746 0x196c2f980210faa))))))) (q (q (q (q (q (q (w 0x19cc3ee87db0caa 0x290c05e80c90fc6 0x6a43ec84c10206 0x82064c4c902a6) (w 0x1f8c30d81038caa 0x151423f819282a7 0x1e4510867f038e 0x66469285c50b9a)) (q (w 0x31b476086670f86 0xc3c18e8321066a 0xb2c4ed87c9065e 0x1f3c3e282c9059e) (w 0x248c0a987d90fae 0x1f2c1db87890bd6 0x1f8c3ee8673000e 0x3b0469a8c788353))) (q (q (w 0x18ec2bd81fd800e 0x19cc1db87790352 0x54e32c81530fc6 0x19a418a82c70f85) (w 0x6a606487d909f2 0x1f443e18ecf0f45 0x27fc5948199036a 0x248c3c481a90a5e)) (q (w 0x19cc06485eb076e 0x54e0a987cd0fc6 0x14b466f8455042d 0x2b6c28f41a993fe) (w 0x194c061842d0be6 0x54c30d80210352 0x89e3ec80c90fc6 0x8de60c83630f8d)))) (q (q (q (w 0x10b448d8227068a 0x840d486530186 0x3243ec81530c36 0x2ca43e141538fc6) (w 0x8e60c7852e844f 0x2efa11fc1530192 0x1f6411f828f0baa 0x2efa11fc1530192)) (q (w 0x8de3ec8345046e 0x379a133cd6f03e9 0x1c31381fb0f26 0x3242168cdd1236) (w 0x8dc0c689930d52 0x8fc4ff842d1236 0x54e06487d902a6 0x16e216836d00b5))) (q (q (w 0x2df20c6c8e50979 0x128c23d818d0d26 0x31ec3e6418d8a5a 0x332c3e58511065e) (w 0x4c47b863b0592 0x17cc2e286650f1e 0x186c2fa857b0ad6 0x845de87e30ce6)) (q (w 0x28ac3e187d5012e 0x13e40c683691326 0x3240a987d90a5a 0x4c432c87dc812f) (w 0x144409e807d0f9a 0x16c3e880070f96 0x10e43d180c902a6 0x1f8c0108199012e))))) (q (q (q (q (w 0x25c0648529044e 0x144400387ca8263 0x89e3b183f6831b 0x89c3ee818d0159) (w 0x11ec3e184a306a2 0x19cc09885830a26 0x54c02d87d10fc6 0x1f6452184130192)) (q (w 0x8e2056c021012e 0x54c3ec80ad177a 0xaec66040ad8192 0x4c62538ea11896) (w 0x66421c87490f45 0x10c43e880e30b9e 0x1f5422984a700b6 0x54c04b8a43015a))) (q (q (w 0x1f8c33987d90192 0x16c29f826f0262 0x129c21a8a2b0862 0x290c05687d508a6) (w 0x54c06487d9012e 0x2b605687d50cae 0x1f7432982270fa9 0xd4432886730fa2)) (q (w 0x2cdc22a87e30946 0x25c2098a43015a 0x3243ec815300b6 0x25e7058a2a80b7) (w 0xffa056c4631621 0xb0c3ea41318a72 0x1f54280847482a7 0x171c32a865b0042)))) (q (q (q (w 0x2ca43e186590fba 0x636064805b0fbe 0x13e42e384750205 0x1f7c32c87dd031a) (w 0x1f420c6c7e300b6 0x4f413a86ab015a 0x3243ec87d51972 0x16c3ef8675031a)) (q (w 0x1e8c0d687c30332 0xd9c3e840ad836a 0x40427785190772 0x311425180e3018a) (w 0x248c0568a2b0712 0x1c3ec83930bd6 0x1f7c33a80c9031a 0x1e8c294819900b6))) (q (q (w 0x30a056c655036a 0x1c146f34097812e 0x183c04b80bf05d6 0x1f640568533197a) (w 0x2b60c6805b0192 0x8de03e85fb0a31 0xbbc0b782231bcd 0x15ec3268b3f0026)) (q (w 0x189c3ee853f0bd2 0x8dc3e8815f0cb2 0x17ac07d89230e0e 0x1f7c33a80070fb2) (w 0x104c0cc818d00b6 0x14bc0da87a30a5a 0x1f52056c0c9015a 0x85c408845d027a)))))) (q (q (q (q (q (w 0x1954056418d8fa2 0x128c4728152815b 0x1e74351835112ea 0x1f0c3d1813b162e) (w 0x14bc5948199036a 0x1f3406487d9012e 0x54e20987d1015a 0x1f0c3d1807d0d09)) (q (w 0x14bc5948199036a 0x8413487d10192 0x1f3400387cb02a6 0xf7c0ad4217815a) (w 0xc540a0875282b7 0x28ac3e187d50cea 0x85c0ad82f909d2 0x3243ec81530042))) (q (q (w 0x2b43e680070f96 0x5e20a9c05b0fbe 0xd4425580e30cea 0x106c03e813b0f3a) (w 0x6640da87c30f46 0x1f440a9853307e6 0x16c3ef80c90fb2 0x1c9a0a9c0ad0f9a)) (q (w 0x85e1348675062a 0x16c3ef82398042 0x1f0c09d80070f96 0x2b43e687d907e6) (w 0x1e243288f0c847f 0x8fc33a8315076e 0x14b41f984f90f86 0x16c3ef80c90fb2)))) (q (q (q (w 0x8e211fc0ad0f9a 0x1c3e587df072a 0x2ca43e1813b02be 0x16c0a9823f0c1e) (w 0x2b43e680c90fb2 0xb243438ddc8473 0x18cc0c080210d4a 0x2c44071845308aa)) (q (w 0x66411c8c0b1de6 0x183c0af852f1652 0x3243ec8153047e 0x1f3400387cb00b6) (w 0x12c3ea4153815a 0x55407184530332 0x108c2178ef31622 0x3243ec842902be))) (q (q (w 0x1f7c33b80ad0f9a 0x5560a987e300b6 0x14bc51585110fa9 0x343c53581b50f86) (w 0x16c06487d9068a 0x2b43e680070f96 0x15da0c0c1530fc6 0xe141c7893b1c82)) (q (w 0x291c0cc82368473 0x331c3d182390876 0x248c36987070302 0x8413485eb01f6) (w 0x2b43e680c90fb2 0x1f2c0a987e30cee 0x5543e88413000e 0x1e8a0c0c05b0fbe))))) (q (q (q (q (w 0x1c1c0cc81b5046e 0x17ac07d852f1246 0x5543e88181012e 0x1f7c33b80c90fb2) (w 0x104c0a987e300b6 0x634071862c82ab 0x6d43e187a30b7e 0x3243ec8199035a)) (q (w 0x2b42f589230f9a 0x54c3f1867702aa 0x1f0a0c0c05b0fbe 0x1f544c98267021e) (w 0x25c4a8842902be 0x17ac34681810a5e 0x2b43e680c90fb2 0x5540a987e30cee))) (q (q (w 0x4a087c05b0fbe 0xbcc17d820d1bf2 0xccc19a8a39061e 0x1f2c2f5868d04d2) (w 0x1f340878021000e 0x54c3f18677015a 0x33a0aac05b0fbe 0x4ec3978013108a)) (q (w 0x5540cc81ad0f86 0x43c01085eb1246 0x1f7c33b80ad0f9a 0x1f2c0a987e300b6) (w 0x85c3e540cf800e 0x6b43e1813b000e 0x33c05687cd0a66 0x43e02d87df0192)))) (q (q (q (w 0x129c3ea843d0d35 0x18bc39680e314a6 0x19dc087802101f6 0x54c3f1805b0fbe) (w 0x4ec0cc852d09f2 0x33c29981ad0f86 0x16e05687cd0192 0x1c043a984e30601)) (q (w 0xbea064c61b04d2 0x2152067cc3b1bf6 0x22fa087c7ab00fa 0x126422287d50972) (w 0x290c7364153892e 0x74415b41558a26 0x25c1d2418183ae 0x1ef20c6ce17051e))) (q (q (w 0x19d443142178cea 0x19d44624239800e 0x9be3398866847f 0x16a138c6750e31) (w 0x136c020428981ce 0x9ba020c205198e 0x19cc46b426f800e 0x12da0f5c1eb1df6)) (q (w 0x10b42064293885a 0xaae33988dc852b 0x168c1a283890c89 0xcbc0d982f28563) (w 0xb0e00383330577 0x22ea163c67511b1 0x75422c42cb8cea 0x21e2167c1d703a2)))))))) (q (q (q (q (q (q (q (w 0xbcc19a42d58cea 0x17b42a742fd800e 0xd8e33988cc868b 0x166a0c0c1d50301) (w 0xa246fe43678276 0x132460781888513 0xd9c3984373895e 0xe2603e8f3686cf)) (q (w 0xb244be8ddd02c5 0xa2416e81ad13ca 0xe3e0098ddb04de 0xcd4109809d12f9) (w 0x1a1c1c7801306e2 0x1624760409d8d4a 0x19640fe438f8666 0xe4e04e83711bb6))) (q (q (w 0xe4c109820f1af1 0x65204ec013013a 0xd1403c81990512 0x10b46e88a21088e) (w 0xdc46ed826f000e 0x1462107c09d0026 0xb9c0cc813f0512 0x2746ed826f066a)) (q (w 0xc21a2c20f0682 0x17d421c813f0512 0x83c1a083450426 0x9bc6ed8167013a) (w 0x28e417e409d86e2 0x10b4356420f813a 0x1c03c807d0682 0x254a17ec01306e2)))) (q (q (q (w 0xd7c4c881891946 0x156c0f186b90dd6 0x168c10180370066 0x1c25789b7022e) (w 0x1a640b3809d0302 0xd045108dd1085a 0x1a9434382b306e2 0x6d409f82fd032a)) (q (w 0x83c0cc826f0512 0x14b45a683dc8067 0xacc0ed82510066 0xbf40ca86a50d0e) (w 0x9bc14481b5027e 0x10b41078a210332 0xce1a0801306e2 0x34dc4e583db1469))) (q (q (w 0x8410c82510ca2 0xc3c09d811105fe 0xcbc0f0880310fa 0x74c01982c905a2) (w 0x1a8c36c8167000e 0x6d409f82fd032a 0x37440cc826f0512 0xdc410781ad1442)) (q (w 0xb0a019c3410026 0xcc01bc2b70492 0x2741b883411442 0xde04e80368067) (w 0x84328865303f1 0xad4159826905a2 0x4c08bc25103b6 0x1a8c4ba81ad02ce))))) (q (q (q (q (w 0xbf40ca86a50d0e 0x9bc14481b5027e 0x7e6019820f0332 0xbec09d82690975) (w 0x1b640d683710db6 0x4fc17e81950d46 0x6641378289036a 0x86408b4203841e)) (q (w 0xc3c18e82dd0406 0x25d40d681670026 0x65435286870d46 0xa240da813f05fa) (w 0xcc107819904de 0xacc0ed8d58822f 0xdc08b832f0592 0xbf40ca86a50d0e))) (q (q (w 0x9bc14481b5027e 0x926009820f0332 0xaac2d885371891 0x23c124822b13f6) (w 0x94412b8d190432 0xcbc16482b303b6 0x171401b81d3022e 0x1d4404e801306e2)) (q (w 0x65435286870d46 0xa240da813f05fa 0xfb4107819904de 0xd4c4b441178066) (w 0x7422986790312 0x122424781bb04d6 0xe9c1cf874f0566 0xb24150829f0a8e)))) (q (q (q (w 0x31b419782ab0042 0x88c6a4822b0caa 0x1a1c0b38363000e 0x14a4295809d0d4a) (w 0x654353894907f2 0x604521846d05fa 0x17cc2098709066e 0x4fc0098371022e)) (q (w 0xcc1378289036a 0x8ca00ec20f0332 0x76c0108d191906 0x74c16482b31bba) (w 0x80c18782c3065e 0x1a1c10c801d05ba 0x26ac17e81950d4a 0x104c3848351013a))) (q (q (w 0x4c1b881170be6 0x9bc14481b5027e 0x7610781990066 0xb7415981eb16d9) (w 0x9540fc81db0132 0x26ac2ad801d04a2 0x6543528687022e 0x6640da813f05fa)) (q (w 0xdc41378289041e 0x14ba00ec09d0026 0xa04134802103ea 0x76c53b811912de) (w 0x335c218842d1486 0x2fec718814b04a2 0x9047628b0705b2 0xc3c15b8037091e)))))) (q (q (q (q (q (w 0x28e410d82c905ba 0x6cc4c181bd0666 0x6041378007003a 0x7604e801306e2) (w 0x32f41368e8902dd 0x353c0c783350666 0xce00e8013000e 0x9c416a813b0b75)) (q (w 0xa2459d831f008e 0xccc57982c907de 0x8e400e8013066a 0xbbc0b740378066) (w 0x26600e8013000e 0x7341948dbb09e1 0x5bc0138b93039e 0x264197825104aa))) (q (q (w 0x6b400e8013000e 0x34dc2514099806e 0x1324623864d0c16 0x395204ec01d000e) (w 0xdac211840707b2 0xd3c32882c7075e 0x16b411f8c470c52 0x6ec0da8217035a)) (q (w 0x62432982cb061e 0xb541348021013a 0xad45da82cf1a92 0x1a1c15982c9065e) (w 0x95403c81950d4a 0x6cc14481db0332 0x165401980370472 0x9440038d37003a)))) (q (q (q (w 0x13ca08bc0130132 0x15a408b84af08fa 0x624130871d1a6e 0xb541348021013a) (w 0xad45da82cf1a92 0x1a1c15982c9065e 0x95403c81950d4a 0x6cc14481db0332)) (q (w 0x26400e82510472 0x1c01980370026 0xd44304856e822f 0x193432484af092e) (w 0x8404e8189022e 0xcbc6a482d504d2 0x1c7415982b50592 0x1e40ca86a50d0e))) (q (q (w 0x2ed4128825503b6 0x6640d982890132 0x740098007006e 0xce01982cf0472) (w 0x10ac16a83670041 0x8e4073801d03c2 0xdc1838328806f 0x6cc0d685ad1302)) (q (w 0xcc12083ef003a 0xcc12083ef066a 0xbfa04cc32f006f 0x4ec35186d9062a) (w 0xfbc11182d50eca 0x6b42d682890132 0xdc69583331302 0x86400e80130472))))) (q (q (q (q (w 0x90413640378066 0xcc00e83350666 0x2660c780131a9e 0x7201bc01d006e) (w 0x1ddc16a40998132 0xc3c0d684f1008e 0xcc10c832f066a 0x136c4c080070312)) (q (w 0x11a04ec01d006e 0xccc16a81ad1ce6 0x2741f782410446 0x7400984db1302) (w 0x62401b80330432 0x17e400e8019000e 0x6601b801d0992 0x6640d684d5008d))) (q (q (w 0x904111833305aa 0x62404e82c907de 0x1c04c82390992 0xdc019801d0026) (w 0x5c400cc0190042 0x1a2c66d8192803b 0xce00c813501f6 0x6743f184dd0f81)) (q (w 0x200c46781990336 0xce0a78033006f 0x11e045825f1d15 0x1a2c79282771005) (w 0x1f0432d88bf01f6 0x321412a8079010e 0x27679480998032 0xc3413c89db1ad9)))) (q (q (q (w 0x2760198099013a 0x1e40528a691161 0x6f412a816f0332 0x32c13c886705e6) (w 0x233c130827b0386 0x2961648009000a 0x2740528f290619 0x1cca019c0330132)) (q (w 0x196c32c8db1008e 0x336445f40338066 0x1b22023c01911ba 0x1d542d78a610cc2) (w 0x26600c83a30c2a 0xd6c3738c07044d 0x25410f86bf0d7a 0x6430287430746))) (q (q (w 0x1145428046813b 0x2642258443013a 0x23842e285cb0b9a 0x2543aa81310b5e) (w 0x14e445f83a30c2a 0x8432c88dd0cb6 0x233444788d70caa 0x6401988a105ea)) (q (w 0x2666ed87e2808b 0x21604280830e65 0x29646788130511 0x298446b84770079) (w 0x8429f844302ba 0x25a405288670caa 0x6c40181490cf2 0xff47928b1706a2))))))) (q (q (q (q (q (q (w 0x105c4a4868b11c2 0x1d24059841b0832 0x223c023861501f6 0x22fc1d18833119a) (w 0x1f8a01ec01911ba 0xf40cc819f037a 0x196445088cf00f2 0x1c0c267403d8cb6)) (q (w 0x6644678007037a 0x196c45f80fb0d16 0x29600c803d0f82 0x156c02485db0041) (w 0x298424888b106c2 0x38c41988cd111e 0x18544a483fd0036 0x12600c88a10746))) (q (q (w 0x1241e784fb12d1 0x52433c86830df2 0xff40c9837b0036 0x3ec2cb89490d16) (w 0x233444780470c2a 0x237445f83a31066 0x29400c80ab1142 0x196c01e87c1010a)) (q (w 0x37aa01ec65900f2 0x9ec15f82e505b6 0x3d407488670fc6 0x15ca023c0e3119e) (w 0x3543798803006e 0x11cc47080cd0afe 0x181c30185f7087a 0x15942af82ad0af6)))) (q (q (q (w 0x223c03c83510806 0x22c3998833119a 0x39c3f180e30112 0x109422b89f28093) (w 0x101c2e388e10d86 0x1f8c18588cf0092 0x1d0c224886701ce 0x3ec34586050eda)) (q (w 0x16c41e685c50736 0x14e404a86150eaa 0x22c461888d70042 0x2240458733008e) (w 0x195429f824d0446 0xcc10c865911ba 0xcc1848019007a 0x67c04c4047807a))) (q (q (w 0x642cb80498f82 0xdc1918332810b 0x2146f585970332 0xcc0438223008e) (w 0x6403c88cf007a 0x5ec6598b5c806f 0x74c0a7832301b2 0xf40de8a80807b)) (q (w 0xa9a01ec1d70332 0x30c72e40478252 0x2162658e370d1e 0x1c9c2ba878916c5) (w 0x4ca045c019076e 0x26610a85a50426 0x22ea052c01901f5 0x45e00c88d90316))))) (q (q (q (q (w 0x1a2c2cc8bdd0b3d 0xfe207dc01901f6 0xd4c1ce8a7500fe 0x514077412986b2) (w 0x4fe5bb83f881df 0x14fa0a2c6170041 0x17e4142414f8bf2 0x59e2fc846882bb)) (q (w 0x18e20b8c0190c7d 0x6431d417b8032 0x63e2fc846a8303 0x19920e1c4610041) (w 0x642f341cf8032 0x78600c866683a7 0xa0a0f5c5f90cb9 0x18a401041f58bf2))) (q (q (w 0x80e00c859683f3 0x1762107c5f91489 0x642f042158032 0x87e00c877e842f) (w 0x8211cc5f916f9 0x641db423f968a 0x9be00c85ea8493 0x1842138c0190c09)) (q (w 0x6430a42778032 0xa0600c840884f7 0x18ba141c0190c3d 0x6433742858032) (w 0xaae2fc8bc8854f 0x51a156c5f9131d 0x17e405f41478032 0xade00c86b0817f)))) (q (q (q (w 0x365215fc5f9194d 0x6439342c38bf2 0xb2e00c8a8c858f 0x1d02167c0190b55) (w 0x643a442d58032 0xb7600c875285b7 0x1dba048c5f90121 0x6442142e58032)) (q (w 0xbf62fc8b5285df 0x12a1a0c5f90c25 0x17e406f404b8032 0xd16316802081bf) (w 0x2eb2061c0c30041 0x6407f434f8bf2 0xd6e00c857481ff 0x9d208ec0190239))) (q (q (w 0x641e042758bf2 0x56600c815886bf 0x62a1b0c019089d 0x643be418b8032) (w 0x25600c809486c7 0x5e21b3c0190925 0x6408a41798032 0xdae2fc8c08822b)) (q (w 0x2c2180c0190601 0x642cc40b18032 0xdee00c8b7286e3 0x77a027c019009d) (w 0x6416041df8032 0xe4e2fc854a8583 0x2ca1cac5f91069 0x17e42c840b38032)))))) (q (q (q (q (q (w 0xd600c8034872f 0x820d4c1a90041 0x64113426784ce 0x25e04b8020844f) (w 0x3220adc5f902b5 0x17e460b40198032 0x11e2fc80468193 0x3972010c0850041)) (q (w 0x35940b340858c56 0xe7e124878882cf 0xe96280879b0149 0xbfa1d3c61b0301) (w 0x5042808315059e 0x14e02e80528283 0x388a167c36710a9 0x226c1d6c27b0a72))) (q (q (w 0x37cc2d843af9132 0x171413d875506ce 0x2e4c63c43b78432 0xee600180071a32) (w 0xef6119822f0bba 0x9142dc83b70cb6 0x171410c85b9075e 0x14b4257804e876f)) (q (w 0x11d4046823d015a 0x2b632d88b90c36 0x2184056865f11b9 0xf742e28557000e) (w 0xf841a183b70bba 0x2b62dc82451396 0x22ac0a384af15b5 0x196c4e588b9015a)))) (q (q (q (w 0x171410c83af048a 0x2b62dc83b711a2 0x16e405682450779 0x1640f88256815b) (w 0x1662dc8245045e 0x7c62dc806703d5 0x23a0c1c0d90305 0x53c662825714b6)) (q (w 0x91411889cb07ba 0x8f62dc80ad03e2 0x1e3c47b8b6d0301 0x186c0c1808d039e) (w 0x31e415c88dd0af6 0x7a40f981bf03da 0x272c2ee83e9047a 0x8c4185830707ba))) (q (q (w 0x171445c81f10466 0x7c62dc80ad048a 0x8f661d8b0905f5 0x27743b986d30d1a) (w 0x34640f681db11ba 0x10f443082690432 0x177402e84f700b2 0x8cc117887707ba)) (q (w 0x9142dc81f10cb6 0x8f20f8c0ad0e2e 0x2c240f0423d84d2 0x36ac43382fb8302) (w 0x1a3447b8789047a 0x9bc13882490da6 0x23dc3c482fa847b 0x21f413882490c36))))) (q (q (q (q (w 0x15ec68c81db047a 0x177402c81ed18f2 0x8bc05682190b8a 0x21ba02cc5b9048a) (w 0x16211ec86b06ce 0x11c5d7405980ce 0xd9c45f40478a5a 0x23dc1d388a105f7)) (q (w 0x171419782c904e2 0x7b432d81f10432 0x17740568c790af6 0x16e402c8233060e) (w 0x8f443b4059848a 0x7c61b387f0815b 0x139a1d3c501011a 0x1ff21dbc69b1d6a))) (q (q (w 0x1b343c482ef03e2 0x15a40a2843d076e 0x397c0fe83a71a32 0x8642e280ad0772) (w 0xd2449a81e50bba 0xa7c02982971396 0xae414e823307ba 0x16e4122822f12fa)) (q (w 0xb52056c0590206 0x1fd418a81f19bde 0xa7c02980ad10de 0x8644be82b9053a) (w 0x16e411983dd045e 0x16408181e5048a 0x27c66589fa80a7 0x1774081822f0466)))) (q (q (q (w 0xea204fc2450b72 0x1e3425780e30956 0x34dc39d81710566 0x34e40ec857b03b6) (w 0x16c41dc855b18f2 0x9ec3bc86d30eaa 0x22e442c824904de 0x8642e288831166)) (q (w 0xf1c2ee822f0466 0x7942dc82451396 0x164029809f0206 0xb3e1678860815b) (w 0x9840718c870289 0x12bc16782af0566 0x6040b886d30c32 0x15a400481e504de))) (q (q (w 0x15ec68c81db1a6e 0x8cc11782190b8a 0x9144e583490206 0x164029809f0b72) (w 0x177463c8779015a 0xee412482450b72 0x16e42ee822f0466 0x14e02c8103048a)) (q (w 0x1c611e836700e1 0x1c443b808d076d 0xa941928145087a 0x2e4c15c8569174e) (w 0x171468c8c79024e 0xc2ee822f0432 0xc3c12285b90466 0x294396826f0d1a))))))))) (q (q (q (q (q (q (q (q (w 0xcbc02c810303ca 0x16402982c9013e 0xcb418781f080e3 0x1f541dc8823065e) (w 0x1c4437885905a2 0x155c02982c9013e 0x8bc11981e50432 0x272c1f085dd0206)) (q (w 0x14e2dc824500b2 0x14c45082fb11b9 0x7942dc82190b8a 0x9142ee81ed00b2) (w 0x8bc11983b90b72 0x16412285dd0206 0x15e413d40538b72 0x1661a888b9125e))) (q (q (w 0x1ff2038cbf70ff5 0x1c42af853906c6 0x9bc13d8923121e 0x337415c8183007a) (w 0x1e41a883e907ba 0xc1c18581c1010e 0x2ae41bb848b00b2 0x103463c857b0686)) (q (w 0x8cc32d81030462 0xf6c36184250cd6 0x9144e585570692 0xcba02cc5b900a6) (w 0x155c02c82b10426 0x31e411983070cb6 0x14c4e584250cd6 0x16a202cc2450b72)))) (q (q (q (w 0x6543f980e312ca 0x2b44083407197ee 0x186c28081ce811b 0x259c38e808d0fe6) (w 0x40c03886a30d4a 0x38c4b28ea280e3 0x54c06b8046811b 0x2340ca86a50e3a)) (q (w 0x60c01e8071125e 0x7b477d80370572 0x53c02c855b0146 0x196c08183070612) (w 0x1e404381c10616 0x2ae4119823106a2 0xfa433586c3081a 0x272c1a4842507b6))) (q (q (w 0x16e42e2855707ba 0x21d201bc053048a 0x177201ec877056e 0xde2dc8245006e) (w 0x34ca023c1b30511 0x9a410a40538afa 0x13e4103886680b3 0x1c626488510fd6)) (q (w 0x141428186ed05c5 0x82c1bd81650b0e 0x218c4ed8c78811b 0x202442d8861011a) (w 0x19642bd82c910a6 0x9243bc878902f6 0x1fac2578dab0b7a 0x1eaa046c4c910ce))))) (q (q (q (q (w 0x1fac03881a114b6 0x16c42e8a1d011a 0x234038409f8996 0x140c169884680e3) (w 0x81c2de81e102f6 0x214c40483151b56 0x1de443387eb095e 0x218c42882490f12)) (q (w 0x132c02d84c1175e 0x2174038808d0992 0x183410c809480e3 0xe6c1d9825510c2) (w 0x1e441b891d081a 0x21543b2872f01c6 0x27c038852b0c86 0x132c02d80a50d16))) (q (q (w 0x21443f5885d143a 0x6cc7014071811a 0x27e26d8e02811b 0x1f2c32d876510a1) (w 0x216434587eb09b6 0x12bc0528721181e 0x1c404f80710312 0x21840b28862813f)) (q (w 0x140442c86570436 0x358a051c85d0dc2 0x6cc05183170632 0x202442d8e0301d2) (w 0x5ec10587890fd6 0x6246d582490ef2 0x27c43385bd00e2 0xd442840ad895e)))) (q (q (q (w 0x1a2c3f587cb05be 0x303c04f88671b56 0x12bc0528721015a 0x28a01ac0710312) (w 0xf1c37682e30366 0xdf4220803514ee 0x82c0568115092a 0x219c6d585bd02f6)) (q (w 0x1de43c48721013e 0x1c40c48249014a 0x214c404885b0fd6 0x97201ac4af10ba) (w 0xd425785bd0592 0x4d436a885480e3 0x5ac3d58b830062 0x303c24a8859087a))) (q (q (w 0x1f2c052868b0e42 0x136c0c48e030a2a 0x219c2648a2309ae 0xd4257885d00e2) (w 0x1c638e8270806b 0x39743d5409f981e 0x21740cd819d0f96 0x81c42840a38fd6)) (q (w 0xbc457a88670e0a 0x66442e80211306 0x58c430402189f2 0x216409e83a506be) (w 0x23ac217868f10aa 0x62427c819910ba 0x1f2c0ce87ab0042 0x66405185330336)))))) (q (q (q (q (q (w 0xb9c3d540218fd6 0x1e02056c7eb033a 0x2b409181250256 0x1eac0108a7707ce) (w 0x28c0cd819d0f96 0x863f5819910ba 0x28e06e81751cad 0x2e6c1768b851d95)) (q (w 0x28403440ad8042 0xee01d899300da 0x1a61988b551709 0x38f2050c0210332) (w 0x2bd4193818500de 0x840cc885d0142 0x35e0158af48143 0x66421d83910266))) (q (q (w 0x217447580ad0042 0x8440980a107be 0x8442e8c4d10ba 0x145405c40ad8142) (w 0x8442e80a1015a 0x5dc06b83308143 0x8405081990a5e 0x2b40928068815b)) (q (w 0x1a601080a10332 0x1b453b80a30259 0x5a427e812880db 0x58c43081e510b2) (w 0x1cb47018805092e 0x216c05287070e42 0x12bc03487cb1012 0x10bc42a8413006a)))) (q (q (q (w 0x6240cc84bf10ce 0x286010885d09d2 0x28605081990a61 0x2844c988eb014d) (w 0x286010819910ba 0x1f2c051c19f0f55 0x28a050c0a100d2 0x14bc2998993086e)) (q (w 0x1f2c010819910ba 0x2142010c0a100d2 0x840748a710e06 0x2860d58e3880d3) (w 0x219c42f857d1715 0x1e541ff40a38492 0x79442c40a7844e 0x28c0b18861014e))) (q (q (w 0xd442e87350eaa 0x10e4217885510c6 0x68c67f8413071a 0x28427481ab097e) (w 0x1a43e540a390ba 0x80a034c0a50d16 0x1a40c440a79c06 0x84701804a80d3)) (q (w 0x14340348858815b 0x68c27480a30a62 0x80a034c85d0356 0x40a051ce0300f2) (w 0x380c0568851013e 0x792056ccff0312 0x143459480d7806a 0x2b605680dd90b2))))) (q (q (q (q (w 0x41e0d68a591651 0x264c28a84291a5d 0x2b4083c1ad020e 0x3bcc70140ad90ba) (w 0xd4411c412581c6 0xe2420d83fb0312 0x144c735827d021e 0x1a429787ab0a1a)) (q (w 0x49e431803510ba 0x3982094cc4f0a5d 0x218c1248779157e 0x1c1c09388671b56) (w 0x6b442f88630226 0x14b420982368227 0x380c3458707024f 0x21540878203014a))) (q (q (w 0x4ae3d5802113fe 0x1f436e81df1629 0xa52096c02107da 0x4b442a8a1b0146) (w 0x28e05287070042 0x19640c48bf3077d 0x2bfc2738851088a 0x272096c8590736)) (q (w 0xed42d788550b9a 0x624430860d1436 0x52422284430cb2 0x2cc27584e710a2) (w 0x84429885b15fe 0x1d54052872d10be 0x2c54430409d84f6 0x215408783a303be)))) (q (q (q (w 0x12cc54a40b38042 0xa54628818900f2 0xf2405983ed1436 0x1cb409680a3013a) (w 0x84429885b014a 0xde43e587ab0bc6 0x1454286852910b2 0x69c09584f91326)) (q (w 0x44c034803510ba 0x274270852e813b 0x27601a885d0226 0x204c7018397024d) (w 0x217403487ab0a32 0x215404e80350042 0x28e05287070d16 0x180430382910001))) (q (q (w 0x13944af873b0a76 0xfe405781490036 0x2c5c13981df0a8e 0x20243d5810f0a32) (w 0x1a2c42a802110a6 0x9c43b680a50e0e 0x1a442a87ab0836 0x156c42c80a310c6)) (q (w 0xd42964001813a 0x380a00dc0010a1a 0x14642978237034e 0x143442a80210f56) (w 0x29403487070d16 0x6c2098001006a 0x264c01a8b288003 0x6e42e80010852))))))) (q (q (q (q (q (q (w 0x29940d3801f0159 0x27401a885d0a66 0x4a2000c0010036 0x6e0d683f31082) (w 0x153441b401f90ba 0x1bc58c409d90be 0x2e1419882eb1016 0x25241398351013a)) (q (w 0x380c05885190d4e 0x132451184d30312 0x8442e852f09b6 0x1a408781ad0f56) (w 0x77c42c406f90aa 0x7c087806f0a1a 0x1a4428802110c6 0x69c10d80fa803f))) (q (q (w 0x7c010885d014e 0x1be0c48069021e 0x6a204ec50d0185 0x132404e8cdf047e) (w 0x7c000885d00de 0x4a200fc85d0036 0x2b40d3831b1c36 0x7e00f806f90ba)) (q (w 0x844968069021d 0x7406e801f10a2 0x5ba00ec0010206 0x3ada00fc1cd0446) (w 0x1a6243812f150e 0x2e17482ed0015 0x85404f826910dd 0x29e3cc81948147)))) (q (q (q (w 0xa02056c29903e9 0x9a406740af8c36 0x33e11080a48167 0xb741af86630601) (w 0x280a06ec269088a 0x171c1d640fb873e 0x49e1248b8a8227 0xd2c4678243041d)) (q (w 0x233a095c555069a 0xc3c059412d95ba 0xcd419980b38592 0x1a3428d87f9035a) (w 0x21cc134826f0da6 0x2174009865b03ca 0x77433f4149800e 0x87445380ed187a))) (q (q (w 0x2a9c10a83130622 0x15241638283055e 0x1b4c42e8885103e 0x22d40a5800704de) (w 0x2a6c12140ed8292 0x1cdc453825b187a 0x12bc2098bed0bd2 0x2d4429785310f6e)) (q (w 0x8d427c84fb09fa 0x9841318145087a 0x207c1a585590aa6 0x9c438e885d110a) (w 0x22d40a087f9035a 0x1e2413b89750292 0x231c137868d0492 0x3b20a2c00703de))))) (q (q (q (q (w 0x6b40a282c71742 0x52c0a081eb0ff2 0x169c0a488b505ea 0x9bc34682490f12) (w 0x1fe2076c27712ea 0x11d43ec8501153e 0x21741648c3905a2 0x2ca43fc4145800e)) (q (w 0x16f427c8501095e 0x380c1b9416588ea 0x233c095864f1c2e 0x21cc081814502ca) (w 0x1c138871d01da 0x231c2e38149116a 0x394c0c040ed83de 0xb7416187f9061e))) (q (q (w 0x7440eb8163054e 0x1964439885d03aa 0x9243c48779119e 0x30f4095857d000e) (w 0x1a344ba88a71582 0x2174137827701ba 0x21cc0f788c7000e 0x21cc0a581630cb2)) (q (w 0x22d407688c30cb2 0x132c17940dd8292 0x104c702853305ce 0xd444a483fb04e6) (w 0x353c2b7827b118e 0x7540e8855303ae 0x37444b80070aaa 0xc8411940ed9582)))) (q (q (q (w 0x754199824f00ee 0x12bc5c540778026 0x10ec139853312e6 0xa401180770f6e) (w 0xd441ba8003005e 0x178c2d3834b068e 0x382456088cf0afa 0x75406e889701da)) (q (w 0x49a014c1d703a2 0xd1c21d8533095e 0x37456088cf0696 0x270c12a40778bc6) (w 0x3e409088210106 0xb9c179883d01ee 0xd1c2be802900ee 0x4c003834d0696))) (q (q (w 0x3b47048ac1119e 0xa60eb81d103aa 0x6640d982890405 0x231c003885d0052) (w 0xc3c5c440299a9e 0x58c28880190ff2 0x196432b8873116a 0x217401488c30033)) (q (w 0xa656088cf000e 0x233c003801910b9 0xc3c07d40199582 0x132c297833309f2) (w 0x644618d4f118e 0xbcc173824a8033 0x7540e881d70032 0x37444b8ac1000e)))))) (q (q (q (q (q (w 0x6d412540198052 0x75c014801900ef 0x37444b81d503a2 0x6406e8cb48033) (w 0x14cc257821e8053 0x231c79b8e05036a 0x104c1ab885d1a9e 0x20640148e091c3e)) (q (w 0x225c0e881d703aa 0x64003827b1292 0x37fc12b408381ba 0x4c00381630206) (w 0x1e401481d103aa 0x75c03b40ed8106 0x37444b81d503a2 0x92c44b40778106))) (q (q (w 0x75c0e881d501ba 0x81409640838106 0x2a9c24c84af0bfe 0xb9c16480f5043e) (w 0x231c03b80ed0106 0xa470483571a9e 0x9c4369871d0e86 0x225c00c881904de)) (q (w 0xd34003885d01ba 0x660eb81d103aa 0xa600c80b91501 0x1de538814b0a69) (w 0x9401684f50821 0x20e00380c50212 0xc20881630789 0x1c0848025005a)))) (q (q (q (w 0x20c2328349031e 0x1964407402d818a 0x2e603082548107 0x80c0ce81070e25) (w 0x1e40128087001e 0x6401680c501c6 0x270413f840e801f 0x6401684a1001e)) (q (w 0x1ec4041400f8026 0x20741cd8d2f0332 0x10f44958be9080e 0x9403c802d0942) (w 0x20e00c80c5001e 0x10b421184010f21 0x14840e081c90106 0xb424e80c5004a))) (q (q (w 0x170412c4025801e 0x3c01280130822 0x3e01684a11072 0x1ad4299847b02bd) (w 0x1ad2012c0190366 0x2c6c20784291802 0xc08080130112 0x1c01684a1001e)) (q (w 0xcd2007c019018a 0x404091802d834a 0xb2041c0070006 0x1c00181010242) (w 0x37600c8b98805b 0xb4099806b0015 0x1c0018101034a 0x29ca016c0190106))))) (q (q (q (q (w 0xc080802d0236 0xa1c080402d800e 0xb406e80070006 0x15c02e87e68007) (w 0x6427440038006 0x640158c6c805b 0x1ae07c81c880af 0x57a041c1ad148d)) (q (w 0x6450e40dd8032 0x40600c8a4281db 0x288a084c019123d 0x6453b411b8032) (w 0x3600c800c8243 0x23aa091c019172d 0x6428741278032 0x4b600c891c8257))) (q (q (w 0x331a099c019187d 0x644a841458032 0x57e00c87748293 0x31b20b2c0191801) (w 0x646a441698032 0x5d600c8a1682d7 0x39aa0bbc019144d 0x6472e417b8032)) (q (w 0x61600c81a28307 0x10ca0c7c0191bd5 0x641a241a18032 0x6a600c8a2a8347) (w 0x264a0e7c0191b11 0x6413641d18032 0x75e00c828e83ab 0x34ba0eec0191025)))) (q (q (q (w 0x6434b41e18032 0x7be00c8d9e83d7 0xe1a0f8c019097d 0x640de42058032) (w 0x82e00c8e54837b 0xc6a107c0190a39 0x6435a42138032 0x86e00c821a8443)) (q (w 0x822117c0190795 0x6472d42098032 0x21600c80848463 0x183a020c0190081) (w 0x6404b42358032 0x55600c8154812f 0x1b201dc0190075 0x64050406d8032))) (q (q (w 0x41e00c81068143 0x6a094c0190251 0x64005401b8032 0x6607585d28017) (w 0x28e419a897d02d1 0x2dc5958450846f 0xd5c1b080cf08de 0x80c14280430102)) (q (w 0x4fe09f83fa816f 0x8e619d833d1515 0x6042bd81b303f9 0x5ac19787790592) (w 0x8e441d8797071e 0x18dc0818efb0c36 0x89c43f41818b4e 0x220c53784131c9a)))))))) (q (q (q (q (q (w 0x60444783370cb6 0x7f659d82368303 0xa4c35681991d19 0x1d143918923085a) (w 0x3bca113c2a901ea 0x223a11ccb11001e 0xec40a7812301fe 0x35f444184f703ca)) (q (w 0x3c08f80770f9e 0xaa419d833901c6 0x3e11c84af06da 0x1ec4372877b1105) (w 0x3c09680790112 0x1134149833b0672 0x21a411388810472 0x664149400f9986))) (q (q (w 0xff2007c00f00ef 0x254383821919b6 0x4c007887f014a 0xcf419c83370302) (w 0x2d6402b400f8b4e 0x6ac2a74057850e 0x195c44140958872 0x196443487b101ff)) (q (w 0x1ebc03e819f023f 0xce40ee87cf012a 0x25600788890676 0xce403e819d023d) (w 0x3fa08fc8890676 0x153c0d887cf01a6 0x1fbc08f87af0872 0x3c444833b012a)))) (q (q (q (w 0xcec19e89ee812b 0x9a402680fe81a7 0x222419d833d02c6 0x21a2026c095001e) (w 0x222402680958cb2 0xce431a400f801e 0x1cb432b88830676 0x2540b180d30ee2)) (q (w 0x157c4e285ae809b 0x9c413d87430eaa 0x222419e8339066e 0x3e0078887009a) (w 0x222413d875514d9 0x222c19e8339009a 0x1304084400f801e 0x214a026c36d0472))) (q (q (w 0x1ca007c00f000e 0x87c0c44073839a 0x27a04ac35106da 0x5c2069c8ad01ea) (w 0x1a2437440ff8afa 0xb2c27384ed0086 0x111425a84b114c6 0x6bc5794109801e)) (q (w 0x6060078b38823f 0x69c2338211025d 0x218a097c0d50996 0xa1407381ab800e) (w 0x21e408887fe835f 0x9a418a82c68223 0x1ffc0ab8879026a 0x794003886302a2))))) (q (w 0x67404287bc82a3 0x14340abc7ff0e32 0x1ffc0ab80e48363 0x2b467081f48423) (w 0x80a056c00703ca 0x12bc10541b18362 0x22b43ef819f014e 0x3eb)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,100066095161398),(1,86321797415051),(3,183),(5,101716369547403),(6,98967590600851),(7,67),(8,981884784526180375),(9,174),(12,11437526309087280939033),(13,16711803037),(14,12215099446),(15,1035930730847658157),(16,12214255649),(18,118761417466009),(20,936860883149258785),(21,11611119769),(22,14429692049),(24,1288072925815160849),(25,9150517408498885935224),(26,119309226369078),(27,1941675),(28,13490135185),(29,5903665252850925150345),(30,70730646787462470421659686),(32,9187433404198074589324),(34,9150620991290315456632),(35,10804977687),(36,1116985625985089569),(37,50031738748950),(38,127008023109774),(39,544999332492271641),(40,544755279439118145865691332752),(41,108203325485551235583762470),(42,111611974123661),(43,11745337497),(44,517946396499173398),(45,14429650968),(47,7600743172038122463310),(48,8634058125027579355278),(49,981897980947316763),(50,9150566894760553275417),(51,12550758539),(52,4482947376886669760739649415938182),(53,7932879158553416450186),(54,48362825751357527879164040),(55,1117006519256457270),(56,343),(57,1058472368484507821),(58,8633913992245572591751),(59,16174932001),(65,14497194141),(66,14698094737),(69,4243165518150721036314),(70,117659959304215),(72,74962256293718162583183475),(73,8855279414832968810608),(74,8523328116590300037175),(75,995413729176305778),(76,614090803631881119930512515220),(77,14020070494798304485403),(78,995413728974577778),(79,517963990832963606),(80,14496800913),(81,539798076422185381665561829398),(82,428),(83,3247018815222586720270),(84,1080983769819512859),(86,14698365107),(87,4464630027629118283801),(88,4169428079254035374094),(89,777520043395941468405949227063),(91,2312449737668424247285254487015446),(92,8634058125027579388046),(93,8154433759264942268552),(94,1040450825363849240),(95,9187473962984610726003),(96,10552519497145680920590),(97,995415378846400626),(99,131956093091898),(100,1040451923734741107),(103,47834259308566),(104,9150269686871960772624),(105,72543444901316834076852279),(107,120411087355958),(110,14228791503),(111,981902925864427635),(112,534854175943384603354314457224),(114,265739867953274902),(118,14564384972),(119,104584702257691367991533587),(125,62129588371516),(126,827014676889565655717609332750),(127,13872496541113814548536),(128,16174973137),(129,1532018),(130,117659959230615),(131,14430101661),(132,31608697296444705490859237808514012121835503763462),(134,129204361502859),(135,927841588460568591),(136,72542412068297941740609561),(137,517976086736068650),(138,48384350666774),(139,72544183234952194754797647),(140,113259563843727),(141,16711885004),(142,65894058065304357844549654),(143,16711360657),(144,14564294809),(145,136903762043084),(146,8523368653384993406999),(147,14832836817),(148,118761148645533),(149,121510733349021),(150,1040449725315334286),(151,7932861146354064474259),(152,109412029935226482185691215),(153,977399330801049742),(155,4464621029226359218201),(159,55497297290311987246705503494408912910),(160,114860719424477891580616733),(162,14228791441),(163,4243215057748501389391),(164,121510733422799),(166,1825612478804273427330400673480719),(167,15705333875),(168,1080984317495238768),(169,846825948315481241548315213846),(170,1121528813198770333),(171,1080984317562060833),(172,409860005374984217),(173,75264487703576477149823091),(174,819754100241612915),(175,121510599155912),(177,1925234),(178,121510196502728),(179,72543592907666668718784627),(180,98967791960232),(181,103916399616168),(182,103367400792108542871592982),(183,1035927981598785704),(184,1693419987324829752),(186,995413729243398294),(187,8154433776310325674119),(188,1745010702),(189,1121517817142968477),(192,2028456387322359838346022978994186),(193,14765203601),(194,10537345169),(196,14362787926),(197,517972787127312463),(198,616566985499184934618201178312),(199,98967590625448),(200,157232310468630),(201,157232310468622),(202,157232310435854),(203,86445058975838579231752206),(208,968388829588406417),(209,968388832742522994),(212,14832853192),(213,16107044918),(215,1080925485367771161),(216,8855432571302273269774),(220,1630431714076123171),(222,102816082559129),(223,91819019944070),(224,94018043199622),(225,118211661160562),(226,124804368777350),(227,14905419600110310195234),(228,95117554827398),(229,99515601338502),(231,121510599254173),(232,14832697501),(233,1657386792527921200),(234,136901614231724),(235,8486497688185728516296),(236,194621209362531),(238,16174522521),(239,50031738748942),(240,118211460300960),(241,1324114368224616454),(242,1794162),(243,96218610016391),(245,132505984000209),(246,1121528814071767211),(247,98967590600871),(248,136899936362641),(250,326707630354945614436978429493631409856526),(251,8560329705972183711912),(252,136905641074802),(253,1035927981128999046),(254,1053944579131441309),(255,88520886812696),(257,2147663886),(258,995409880751014030),(259,544998783004925981),(260,136903962919057),(261,120960776306895),(263,103915124400275),(264,72543629553405153746763798),(265,120960171901081),(266,30790016974870),(267,544983387359035417),(269,132505849299097),(271,48384350666807),(272,14765645977),(274,9150422830156925337752),(276,13892706439),(278,981870486713802769),(279,136905372688544),(280,136905372696736),(281,1053944578930204810),(282,9187559534128390611151),(283,1053944579131539616),(284,127008090284239),(285,104580127140965141401460814),(292,413),(293,6641602578039987363855),(297,11409866894),(303,70730204160208885702017159),(307,1035949424625729650),(311,432),(312,420),(314,75264487744115471537471603),(315,416),(317,424),(321,32438948806682),(322,2147696662),(324,10200997911),(326,1116978477213294620),(329,16174932128),(337,65288967957211685621801110),(339,114860719424482289627127837),(341,136903225057395),(342,981902930294153331),(349,9150431837357522354337),(350,1855571014991044700),(351,648584874647511056),(352,65894058065325254806978592),(354,64987511238522682488291475),(355,32989308665882),(362,32989308600346),(363,8043483056851252797456),(364,96218878574734),(365,43432856961041),(366,517946946456313882),(368,14362001441),(370,66527433523256),(371,1507473),(379,1049465169229766826),(380,14497161361),(382,981902930159935603),(385,12618117929805699014681),(405,3394610782212584636438),(415,69823399137573463825432678),(416,846820507706404471567714803734),(423,851280397144834163),(426,136904768684201),(429,50583642456090),(430,12349448349),(431,517964540790104090),(432,463919145969901590),(433,50029926785038),(434,26297162157928486757777430),(437,981904029939548275),(440,7600878292671192629274),(447,3948013102774603825181),(448,6774919088359793276237139554197518),(449,13872496542212252172313),(452,12322934004626561294353),(453,11409670183),(455,1085496165607530656),(457,1666451723256750181),(458,950359589014364275),(460,8892384607350803603625),(462,2028466291749516073564784185065478),(464,8892384600202501546150),(466,481935193209544730),(468,1753174),(469,63779258589276),(471,70730646877534465519370282),(481,16712081590),(488,1612345298024603689),(501,132506923147403),(504,6862999535722595328058),(522,7018293144695921571928420030791706),(528,544997684231733304),(563,65289927079803932852248712),(572,8634112156672665083962),(576,5756041755717075517473),(586,1540279456911474710),(587,1540279456911376406),(588,1540278906820018198),(610,118211795427475),(614,1121514518809747640),(629,1558296054712582170),(639,8634071641874916556986),(648,4464630029826598035485),(652,1288072926284922897),(670,594281947732747471301391278134),(679,16174940320),(680,1859771),(689,59487983428382150590640564383324520527),(691,102265051111451),(694,837748700830187535),(696,9150666051479267647654),(704,119859250954267),(706,1053928084376207393),(709,13282196222757367775272),(710,1121528813870055577),(711,9187564043226314301583),(718,534845713757813220527819587718),(719,981886985562406939),(734,66528171720760),(735,1288061931168702486),(754,136901748498592),(774,8634112154473641828406),(782,12416532649),(784,1932087675817869326),(793,10552519497145680920598),(800,1932092624492707862),(801,10552357353810033074230),(822,13892722831),(828,14351864145614343323654),(829,8486466158039661658246),(830,14020070494802197045277),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(835,3449143),(837,3514655),(838,3547451),(842,13893066891),(848,1558304301049831453),(854,8892267506062165663886),(855,3187043),(867,282270278373146871828672757766),(873,3547447),(876,3416379),(877,2213875024314650247182),(888,2951834876848168452110),(898,12550774944),(899,3514703),(908,1080949682677350433),(911,70730646913613845308473515),(912,3514711),(916,13892706443),(918,3514715),(919,1288061931168702478),(920,1288061932712206361),(924,1288077325875019802),(929,3449191),(936,3416427),(938,3481963),(944,846820508149126327687409426454),(948,851282596570955932),(950,3449203),(957,8523382168583599734931),(962,113813212414112),(963,2332704912893443004169322554933270),(1011,1392782),(1054,118210788794518),(1058,11744403471),(1142,113813011112078),(1152,1035947773545725979),(1159,3481959),(1169,3547423),(1184,14765719705),(1189,132505648308384),(1202,1040432131183337622),(1203,3416445),(1204,14315123807345938333762),(1210,3416411),(1211,614088989689740372977409851544),(1217,1507481),(1234,102816082436235),(1247,1116994424628682904),(1248,8634058125027579117706),(1260,1630414672786972770),(1261,12550865069),(1274,103915594293390),(1277,9150670556728430788776),(1287,1657386792460615728),(1290,118211594215559),(1309,837769598262837394),(1315,14497194144),(1317,14765596832),(1331,136903627784342),(1337,103366442328217),(1344,85772108693537),(1354,34759975017706602023297038),(1355,3247018808627060539418),(1398,120410483171473),(1408,127558852501670),(1415,10551947485560401297437),(1419,1288072926284955665),(1421,932356186829086859),(1428,14765719709),(1437,11611144349),(1446,132506923434155),(1448,14765645969),(1450,11342708889),(1452,12147990681),(1462,1540153),(1466,74962256293718159898493070),(1471,118761685434451),(1473,1288077323928805393),(1481,1049465169229701254),(1485,1507361),(1486,12349317265),(1487,12617752729),(1488,10737918009),(1491,1482931),(1492,9150666051479267508390),(1497,1121523315976560841),(1498,127005338452137),(1506,544755278406032920444406988938),(1518,1288077325875019790),(1520,127006881923177),(1526,1540279456911474743),(1543,12618090910408166268950),(1544,96218677100583),(1546,972895730300936330),(1560,1040455773166624934),(1572,127008760782983),(1585,927843788289327131),(1586,1080966175620202523),(1591,837768498281513018),(1593,56826413423925238221193362),(1594,842269349062525062),(1596,132506856521900),(1598,8080646800015084404883),(1600,8523413693231168536710),(1608,1035929631335964806),(1615,75264155684704447117074579),(1620,981903480250957980),(1621,56826413423925238221193367),(1624,851283146326794409),(1627,120960037683341),(1628,121510666248348),(1629,119860257620124),(1630,16711491744),(1634,127008761045127),(1639,136905372811433),(1645,11745443855),(1648,12617949363),(1655,1121523315976298665),(1662,9150422813659485626426),(1663,9150548930945954291766),(1664,118761685573767),(1671,1080981022584717456),(1672,11745321099),(1681,132504641339545),(1682,128104850071694),(1683,4746653365566915461945481910894726),(1701,11745214503),(1715,936862535235526801),(1721,13355924648408021327914),(1749,1116992770998689846),(1750,16711647401),(1759,103367622207080622914215958),(1760,136903225057464),(1768,16175136975),(1773,1384601),(1774,11437499272096421175318),(1779,810742502202212376),(1780,1053941280395296874),(1782,927840490828922958),(1793,117659959230487),(1794,810742502202146832),(1796,1035926881885814886),(1799,1396163716999208998),(1810,113811198886023),(1813,136905573728409),(1819,118761148645521),(1823,1396207697397170198),(1828,1035948325181448397),(1839,12617949337),(1847,132505916383377),(1848,16712106137),(1850,1053944579131539622),(1864,1558308699096408093),(1866,1080983767806246939),(1873,981902378725490711),(1883,8154420235271450837128),(1884,1080992567254687822),(1885,810742502202245148),(1886,1080962878159519856),(1893,12617719953),(1894,3948013102772791779342),(1896,837755302261776400),(1897,981883686357368922),(1898,1117012566838542363),(1917,132506856513705),(1931,9150548933144977547322),(1935,981868291314892833),(1950,8486466127797655748697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456429 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4412b81db06c9 0x9a4113c0f50822 0x196c4b2887910c6 0x1403c84f50cf6) (w 0x22b4065843d03ca 0x218a11ec0c508be 0x13d433d8965044e 0x22b4065843d000a)) (q (w 0x31a065c0c508be 0x6ac06581e504d2 0x6c411081f4818f 0x1ef411e845b087a) (w 0x218c07a80c7010e 0x4c22f88ad000e 0x21e402c81e4818f 0x33406a87df01ce))) (q (q (w 0x32e0a880c7015a 0x3af46d681731979 0xb2416888e106ba 0x36406a87df0196) (w 0x2b40638151019a 0x128c20282548197 0x8cc27b83b10246 0x2384266835d0256)) (q (w 0x243ef810505a2 0xaa40a880c70cae 0x31e16480cb0026 0x6945398b55041d) (w 0x16416480c7019b 0x21e40f280cb01c6 0x86466d872e818f 0x9a405282830d16)))) (q (q (q (w 0x55c63287ff10f2 0x6ac00981e5018e 0x32e07b8174818f 0x2b2063c65b018d) (w 0xec03640ad8cb6 0xec65b8bc48077 0x3540d3850d02fa 0x61402a403b8012)) (q (w 0x5f4062824709ee 0x69c286803b02fe 0x21e40a8821101aa 0x7c43de403b8cb6) (w 0x85c34588e10062 0x9a444e80f5014a 0x1f7c08881ad10c6 0x218c13480f50076))) (q (q (w 0x196c43c80c7000e 0x2e7201dc8ad03ca 0x8543ff87bd0592 0x1f7c07387310062) (w 0x218c13480a50d16 0x1ef41878eca80ab 0x55c6328b17058e 0x9a402a82c501aa)) (q (w 0x294345800710c6 0x21e4063889d02a2 0x117c05681e50cb6 0x13640e8403b8076) (w 0x294383813e80ab 0x58c0a088d880db 0x1abc0ec8d72815b 0x105c0c08969043a))))) (q (q (q (q (w 0x10fc0b1806d11b2 0x125c24a836106a6 0x2274462882b181e 0x9ec3aa80a50e42) (w 0x234a036c00f1176 0x15ec1a8855d0aee 0x640b8830303b6 0x22b447084af05a2)) (q (w 0x1ef401681f10142 0x67c3bc86d30e42 0x564124826f014a 0xec45d810310f2) (w 0x70c26584a6818b 0x2a2063c8ad01ee 0x227403e81790206 0x31c3de80f50252))) (q (q (w 0x36601d80c50fbe 0x5f4036809310f1 0x14c444e83e300fa 0x12bc09085150426) (w 0x2ac00287bd01b2 0x31c07a80d50076 0x1f7c0c280c50fbe 0x154109406d818a)) (q (w 0x1b603681aa80ab 0x1b202ac0550251 0x69c02a406d835a 0x12bc26580d280ab) (w 0x1c431803b1176 0x196408b409380da 0x4a444e40ab8076 0x1b405581a70126)))) (q (q (q (w 0x1e1c16480cc818b 0x3d445d806d09f2 0x2a443c800710c6 0x69c297803b018a) (w 0xe440f040c58126 0x119c097803f0686 0x24c06288ad01ee 0xfe00281a7030a)) (q (w 0x108c049c2db1139 0x67c07681cf0a62 0x3140948092818b 0x67c00388630512) (w 0x24e01f87df0f7a 0x23840bd80ab1139 0x13e41958879015e 0x67c00388630512))) (q (q (w 0x111401f87df0f7a 0x22ec0368093115a 0x36c5e240ab8076 0x2e0c21180dd026a) (w 0x1c8c44e89230a62 0x12bc54a8c0f00fa 0x24c45680ab0a5e 0x22ec00487bd033e)) (q (w 0xa243ef806d0076 0x24e0038863007e 0xa24055c4af013d 0x1b401f800710c6) (w 0x24c050803b1176 0xfc01688ac807f 0xa1201fc1ad0126 0x1b601d803f1d2a)))))) (q (q (q (q (q (w 0x6f4470851110f1 0x6743de8013023e 0x22ec03681990e32 0x1b601d803f0ffe) (w 0x22ec2808b7f06b5 0x3d445684cb01c6 0xfc74a87ff0512 0x1b60d5806d0076)) (q (w 0xd64378839d014d 0x2a5c209807d06a6 0x218c298889d01ea 0x20ac00381b30442) (w 0x60c3de88bb118a 0x22b40c187bd033a 0x1ffc4a084af0996 0x24e01d803f1d2a))) (q (q (w 0x7e40a280dd0875 0x39c42998a471b82 0x29e0d984db05e2 0x25d44b380ad10f1) (w 0x2c3c35181030db2 0x1ffc45d87bd033a 0x1b4063800710c6 0x2362056c03b007e)) (q (w 0x10bc44e83a502c6 0x3a543ff88bb015a 0xfc03681b30a66 0xd443c240ad8076) (w 0x13ac1fa889c815f 0x1e439683510816 0x57c0bc80a5043e 0x2b425784d9024e)))) (q (q (q (w 0x31c003886301ea 0xec01f8e951176 0x1b604984f900da 0x1b438c81af0fbd) (w 0xee01f803b1d2a 0x1a0a01fc00f0d01 0x3c33c406d801e 0x2b600786c68127)) (q (w 0x2da062c00f0299 0x31d4009400f801e 0xe0048002816f 0x28ea004c0070119) (w 0x1c321408d800e 0x3362168234818f 0x39d2069c1550461 0x1c112407580ea))) (q (q (w 0x36617a811c81ab 0x176044805d04a9 0x6a406e845309ed 0xeec044840d11da) (w 0xb6411b405d80ba 0x380c21e80ce81b7 0x23b40d4822109ee 0xeec6888b1b06a2)) (q (w 0x1c02e81890112 0x524285802880bb 0x17400940298a1a 0x2264fa801280bb) (w 0x4a067c2570025 0x52429941058456 0x17f432041118a5e 0x3ac0278215014a))))) (q (q (q (q (w 0x12c45f40eb85a2 0x228416887d0823b 0x2cec5aa8e04823f 0xc94702412396b2) (w 0x324412b4127864e 0x292095c00705ce 0x16f2097c3570c42 0x2e8410a413f85a2)) (q (w 0x21f20a6c26905ba 0x6340ad413f827e 0x15ac12841518556 0x121423d86470946) (w 0x82471b82f903ae 0x90412384c90082 0xa7419480d5039a 0x10601682e70666))) (q (q (w 0x1c140cd8cb11d75 0xccc14e805b0082 0x55601682e70332 0x1b6c0a586570f69) (w 0x39d412b821900f2 0x1eb41878b3b04a2 0x49c19a820d0642 0x67c0738333024f)) (q (w 0x16c0cc80070042 0x55600981551502 0xacc04781c10715 0x12a407180f90006) (w 0x9bc0b382c90da6 0xe141c884670176 0x41c0ee81d1013a 0x132c297850d0a66)))) (q (q (q (w 0x27614687fe8007 0x6642c282490579 0xeac32c85848177 0x1ed415f85110f5a) (w 0x2740ce87bd0f82 0x291c65c843b019a 0x132c29784f90a66 0x1c01081550006)) (q (w 0x19643d640cd8332 0xafc1d582070b0a 0x54404e819d0f82 0x14cc066802902ae) (w 0xc265852f09f2 0x664003802102aa 0x16740058480819b 0x1c146ed81770196))) (q (q (w 0x121c23d8d23148e 0x1c01080030202 0x554265852f0a66 0xfac00540f98332) (w 0x5dc065859d0902 0x11ec1498a4709fe 0x7ac07c8101090e 0x1c01080030a66)) (q (w 0x66429780cd1a46 0x2e0aa84cb1bb6 0x3dc13381030119 0x25c0d180dd0472) (w 0x2c26585330a5e 0x6fa005c19902aa 0x154458081f7134a 0x434035408d800e))))))) (q (q (q (q (q (q (w 0x68417383330ed2 0x4c27f84cb0a66 0x75c0428ddb011a 0x131452381771c6e) (w 0x121c2428e710132 0x14cc21c852f028a 0x2c01cc0390996 0x2c0c2819902aa)) (q (w 0x3494009400b82aa 0x30c15681d080d7 0x78407681290a5e 0xad40ed80ce811b) (w 0x1e46a582b4812f 0x26613782030da6 0x32e0f6858f04a9 0x34045c9835503f5))) (q (q (w 0x3d415a40cd800e 0x3de13482b481db 0x47207cc2230025 0xe0a074c4b901d2) (w 0x7a4009410d8f06 0x27c3b08892823b 0x5460b78012828b 0x1ae2039c00700e5)) (q (w 0x540aac1e3007e 0x57e28c87ac82b7 0x216207bc0f501ed 0x1faa0b3c8610316) (w 0x5be00e88591d22 0x10520b8c01d0fd5 0xb41d441738e72 0x6fc61841758f5a)))) (q (q (q (w 0x5ee00087ea82ef 0x652062c26b0189 0x31443540f181e2 0x8541018285101a) (w 0x1cba02cc16100b2 0x359c00940c5821e 0x5fe1448ddc82fb 0x4220c0c4cb0751)) (q (w 0xd5c077816d01e6 0x1c84383868b028e 0x22fa077c0a50e5a 0x1262079c8d702da) (w 0x4261ab812f09ca 0x17ca040c08101e1 0x8040ad40f1806e 0x564032412f836e))) (q (q (w 0x1a1c26580bd02fe 0x11c319406584e2 0x145a0a3c52f1652 0x14bc523808d08f6) (w 0x5660718047094e 0x18cc0d680830119 0x4fc05e408382b2 0x20c25784cb00ca)) (q (w 0xb9a032c0a50d16 0x3646ee808d8592 0x28209fc2710d0e 0x4fc43787ad0156) (w 0x1ce431980630a32 0x1a2c03283a901ea 0x19f43f54065814a 0x219c000885910a2))))) (q (q (q (q (w 0x1c124878900ca 0x56e0d681fc80cb 0xa2431981838026 0x29434581470996) (w 0x30e03280c302c6 0x3d414281830b01 0x1940b180c30752 0x60e1d287ea8187)) (q (w 0x21542cf801d10c2 0x1940b180c310b2 0xda40d44065800e 0x11c144883d0a5e) (w 0x6dc0aa40c381c6 0x1fc0a181558402 0x80c1428ddd056a 0x1a1c134855b0186))) (q (q (w 0x294345808104e2 0xb2417380d080ff 0x2f4144817f0062 0x1a2c032807f0996) (w 0xc61388687014a 0xa14631850d1651 0x47c0bf40818186 0x1a1c01880810996)) (q (w 0x102018c06504e2 0x1f43d681b5010a 0x2f643582030026 0x5fe01880650186) (w 0x5fc26582890179 0x3da018c0650062 0x1a1c0218143025e 0x8541388203050a)))) (q (q (q (w 0x3aa07bc0f504d2 0x1eb404287cd19fa 0x21f407a820300fa 0xc41d480f710d6) (w 0x6a2018c0650ab6 0x43c07bc52f05f2 0x1fac345872f018e 0xd442a8851014a)) (q (w 0x1c018812f8002 0x6d407b403180ca 0x19401881e481ef 0x19626480828063) (w 0x146409f81f10f59 0x1ce43198063035a 0x1a2c03283a901ea 0xa9a041c031014a))) (q (q (w 0x9bc3c4872d0d1a 0x1fac42c8249014a 0x2144003813f8002 0x4a041c0070106) (w 0x18cc03c81ad01b6 0x1941d480f517ba 0x58c01880a50d16 0x5043f840658106)) (q (w 0x2114766417f9136 0x21843f5801306fe 0x216442a8851003a 0x1c041816300ca) (w 0x2f2041c1e500cb 0x1324061808100fe 0xc604180650062 0x3d403fc2690131)))))) (q (q (q (q (q (w 0x6d406d40818752 0x20443585190f5a 0x2f7403c80130cae 0x1a2c01883a901ea) (w 0x4bc0418065014a 0xc600380650106 0x80c3438079012d 0x48a032c26904e2)) (q (w 0xad2040c7a3034a 0x9a46ee814302aa 0x1a2c08380c08107 0x38c0968079014a) (w 0x25e01880f50752 0x32205ec1c502ed 0x1743bd80bd004e 0xea41b6812d012e))) (q (q (w 0x9e01880e301ea 0x5c07580830f99 0x1540948153095e 0x1a1c0528721035a) (w 0x3b542c0804304e2 0xa1403c804d0752 0x9c018855b0406 0x80c03c804c802f)) (q (w 0x812041c031009b 0x1f340d982130292 0x9a40ed887d0032 0x1a1c03c809904ae) (w 0xc41d482710406 0x4c01380170106 0x1e40cb8010802f 0xea411c812d09a2)))) (q (q (q (w 0x20e07180f501ce 0x1c041801b0c65 0x5c052868b0062 0x25e26482388107) (w 0x156c11c84c3067d 0x74c20f858a817b 0x1d3433f825b141e 0xb3403d806d0126)) (q (w 0x1f343d68e0f0b8e 0x76c43c887110ee 0x6ec132826904d6 0x4c04c82570196) (w 0x156c0d48b510442 0x1a1c124875d0c6e 0x2f41d4804304e2 0xa1432b814f1766))) (q (q (w 0x9c10180790106 0x5ba00bc031002e 0x1c1d480a50e5a 0x1b60d98110804f) (w 0x9a02bc0570025 0xd411c812500da 0x9e00b80070062 0x214401385bf02e1)) (q (w 0x1c00b80a50d16 0x1fac0a08860802f 0x79442c806f02c6 0x9bc3c4872d0d1a) (w 0x5c0188249014a 0x2162013c00710a2 0x5c0f2406d8096 0xbc42c680a680df))))) (q (q (q (q (w 0x9c00380171c06 0x9e0138031012e 0x1c428806f00d9 0x2f841724027804e) (w 0x64168809503b6 0x160402a87d50972 0x22fc13882850d0e 0x1c03780310096)) (q (w 0x1b601383a901ea 0x6414880150159 0x1f3467e8217009e 0x1a1c021856700aa) (w 0x21bc1388203050a 0xea407a806d10fa 0x1bc01380170062 0x39c265805a802b))) (q (q (w 0x9c0268239002f 0x160200ac031002a 0x10e14280198036 0x9c01883a901ea) (w 0x5404b806f002a 0x260c0ff40158062 0x9e16482d1066a 0x2282018c1b30435)) (q (w 0x6b44bb404d80be 0x432027c42d03ba 0x1f541688ddd0da6 0x9a407287f500aa) (w 0x56202dc8bf01ea 0x1b640bf4017802e 0x2e6a02fc96712ea 0x3d413482150592)))) (q (q (q (w 0x2c17080070042 0x812037c01500db 0x20e0438b51085e 0x1ed402a819d0139) (w 0x1543f640879e3e 0x1eb40cf819d0f9a 0x12bc07587cc8127 0x2c17080f7010a)) (q (w 0x6a204ac0070042 0x25e07b820909ae 0x29e2988a4b0875 0x1fb45aa8b5907e1) (w 0x6640cf819d0f9a 0x25404b887c817b 0x16041af40958332 0x12bc29780a109f2))) (q (q (w 0xb2404a80a310de 0x1bc05e87ad05ce 0x1c01080f50332 0x1be00a800b05c2) (w 0x1eb43f6843915d9 0xc43e6819f0336 0xacc5d082fe812b 0x95c12a81db0432)) (q (w 0x3d40cc817900f2 0x9bc34682710d0e 0x1c010800b05c2 0x3062578e368147) (w 0xc94093819f1bcd 0xb84003802101ea 0x30e0cc8b3b0016 0x16040bc807901b5)))))))) (q (q (q (q (q (q (q (w 0x66400981e502b6 0xb84003802101ea 0x58c03780150016 0x2d54704401580de) (w 0xae5ac802b034a 0xaca037c0f50299 0x8640ed82d51742 0x9c4343825504ae)) (q (w 0x32e1b780688193 0x32a401284a91976 0x88401c84cb0222 0xa2402383a900aa) (w 0x214406dc0e301ea 0x4dc3e640e5800e 0x41c02a887d1e2e 0x39432b86330036))) (q (q (w 0x294345885110ea 0xa8a073c015000e 0x1cc6378e5f05d2 0x11c071801516aa) (w 0xa2407a83a90996 0x3ae009800710a2 0x1cc0f3829d02d1 0x4ac0da82e70666)) (q (w 0x146403c80130f5a 0x39c43580eb0406 0x21e400a80a50d16 0x37406584a880e7) (w 0x14cc29780250852 0x11c1d480830996 0x9607180f50512 0x195c0038073027e)))) (q (q (q (w 0xa1408385808197 0x16a073c6570196 0x39c1d480430096 0x10e065865700e6) (w 0x32c021859f0509 0x10e00980070cae 0x3b543ea80e9026d 0xa1402580a91202)) (q (w 0x10e021816280b7 0xe441c28c7d01c1 0x14cc5238d0f0876 0xea404284cb0006) (w 0x38c07a8289008e 0x1fac07b80c48153 0x1c05480350002 0x5c1d440c580e6))) (q (q (w 0x29434580c501ea 0xa9c3f540cb8086 0x314065800110b2 0x1e24345872d0d1a) (w 0x1c12480a504de 0x3160b1804300e6 0x4c09d807f02f5 0x794065c007050a)) (q (w 0x1cc06280ca81c3 0xb400783a88197 0x160448080631036 0x54142804b01b2) (w 0x10c06280e10196 0x13407f400f80e6 0x227444c88a1023e 0x37445a682f68087))))) (q (q (q (q (w 0x3c009842d000e 0x1041d4404b802a 0x5b40d681dd0f5a 0x1c8400986330a32) (w 0x21bc05280eb0d16 0x195c00a887510d6 0x22a007c00f0096 0x167c3f583150a02)) (q (w 0x192000c00110b2 0x23410a4041802e 0x1041d480f501b2 0x1c007800104d2) (w 0x60b1804b0cae 0x27a007c4390a9d 0x66443780930182 0x21a020c00b05c2))) (q (q (w 0x52c00c80130106 0xb8407a80410332 0x400380210016 0x66432b8041029a) (w 0x8400582e101ea 0x1eb200cc0070002 0xd841c484af01ee 0x3d443a887910d6)) (q (w 0x294383802105c2 0x10600a80070016 0x21d4437816d10d5 0x52c1c080628097) (w 0xb2403782e7030e 0x1b4c32b804b1bba 0x29413787070e42 0x3d400a81990032)))) (q (q (q (w 0x4010800b05c2 0x1dc0004019800e 0x1b4038804a80cb 0x5400c80650cae) (w 0x8400582e101ea 0x4a000c0070002 0x15411640198106 0x1f6a025cf1f0f6a)) (q (w 0x67c01387df0842 0xb8407a8199024e 0x58400380210016 0x60008162804f) (w 0x2f12032c0bd0f59 0x108c2418285026a 0x37402e8083004a 0x6b428685310a5e))) (q (q (w 0x14641b0817480bb 0x12bc02e886b0152 0x1a2c0d6850d0a5e 0x214400a8875014a) (w 0x17244ec4071800e 0xf441a881c70822 0xfc0568479007a 0xa2c17387ad00f6)) (q (w 0x95c0ed82b30592 0x80c05a813900f2 0x1b4c0128099050a 0x1d44138874304de) (w 0x21d4406887104ee 0x21dc0038851002a 0xb6403a403d8002 0x1e40da812b007f)))))) (q (q (q (q (q (w 0x2a428c82030f5a 0x1c43f6803d10d6 0x294345885110f2 0xf60038001002a) (w 0x2a4038c07f03c9 0x1c00e805d00e7 0x6d4041405d807a 0x96012807080eb)) (q (w 0x1c6003811101ae 0x76c066805310cd 0x1e40f28257006a 0x1fac2df872f1c06) (w 0x9442f886110c6 0x29434580710366 0x400a82710e86 0x9602e803d000e))) (q (q (w 0x14e01280730079 0x43c09580c7007d 0x21543f5872f00f2 0xf402e802500a6) (w 0x400a80a50d16 0x9c0244025800e 0x2cec24180510186 0x46c2988a8101ba)) (q (w 0x392401484af0242 0x2c0cc80750222 0xccc05981e4804f 0xa634686d305ce) (w 0x13dc0f2813500dd 0x10f401480a707ae 0x14bc29884af17da 0xa6052872104de)))) (q (q (q (w 0x2ec042809701a9 0xa427c850d02ae 0xb8401080270082 0x1c01281990016) (w 0x960098001002a 0x3744356824d05ed 0x400a80070742 0x94013c013085a)) (q (w 0x34416d811e8053 0x1b404a403d80b2 0xa2473781e5007a 0x740d6850d01a6) (w 0x94018800709be 0x8bc06a403d8052 0xf40128031007f 0x318c28c8ed08083))) (q (q (w 0x126052868b050a 0x11c42880c710a9 0x1a2c02081b50092 0xf40038029014a) (w 0xa40cc803e8053 0x960128031007a 0x21e43e6813710f9 0x10bc0be402990ea)) (q (w 0x1e405c80128063 0xc4025814b02f2 0x87c1a8802900b6 0x41c14484af0752) (w 0x6b400d80550252 0x540128007003a 0x3d40c040318002 0x36c142403d8512))))) (q (q (q (q (w 0x21640a087ea807f 0x1e24072803f10c2 0x924142872d0d1a 0x1c00080a504de) (w 0xfe01880250b02 0x4c16c871f04a9 0x8407a817900f2 0xfc0cc800b05c2)) (q (w 0x9400380310b02 0xa2018c001002a 0xea470184af00b6 0xb40c281f10142) (w 0x1c00e81ad004a 0xc1d4403f802a 0x1c00e828901ea 0x57c0314003835a))) (q (q (w 0xfc001819101b2 0x2943458031004a 0xa448080a28007 0x10c257801306c2) (w 0x940c281f10142 0x9243bc81ad0062 0x2c17080f5002a 0xa6003801d0006)) (q (w 0x3af46f6824b0161 0x2d54040802b16b2 0x322015c10b1676 0x3c7c0a5817900f2) (w 0xa403280130056 0xc00582e101ea 0x94003801d035a 0xea2001c031002a)))) (q (q (q (w 0xa1414480f50072 0xa601280030b02 0x218442c818310a9 0xc400080070052) (w 0xa601280030b02 0x14cc5238d0f0a2d 0xa14345803d028e 0xc2c08031014a)) (q (w 0x2152015c029004a 0xac01cc8590a7a 0x9400080070052 0xa12014c0030062) (w 0x6d401c802b808e 0xc400080070052 0xa601280030b02 0x1da415982411821))) (q (q (w 0x4c17383330592 0x1e413786d30332 0x160417080f502f2 0xc00380210016) (w 0x224a01cc029004a 0x1f416b403f80be 0xe42c28065007e 0x8407a827702f2)) (q (w 0x1604014800b05c2 0x1c00080310006 0xa741794003804a 0x39bc19a83330732) (w 0x34c0ee80070872 0x41c0274029835a 0x15b2018c1ad01a6 0xe6160820301b2))))))) (q (q (q (q (q (q (w 0x61c480810900c5 0x19201fc00b05c2 0x1e4020c0130192 0xe478f803f02f2) (w 0xa401880a50e42 0x740d681dd0512 0x940038001002a 0x3c00140018006)) (q (w 0x1a401184a4802b 0x252c654847b1d6e 0xa241d4868b028e 0xdc405280e3007a) (w 0x42c08007050a 0x5401280030526 0x216408781de8047 0x54011802990a2))) (q (q (w 0x940018293000e 0x1e40078040802b 0xb8401080f502f2 0xc00380150016) (w 0x3e01280010b02 0xa2001c0270005 0x6640da80030056 0x940008581001e)) (q (w 0x7cc0094001800e 0x3e12680128007 0x4a00ac16b0025 0x754009402399de) (w 0x9e5da8012804b 0x4a014c1bd0025 0x3894009402b998a 0xe602280128063)))) (q (q (q (w 0x4a019c0330025 0x7c009403d96ea 0xfe1c78012803f 0xb82009c12b0025) (w 0x140407d40418016 0x11615582748087 0xd02024cd271381 0x1eea025c893009a)) (q (w 0xd5c79e404d8a32 0x12e02581530ec2 0x1f443ea816d0fb5 0x2943908144809f) (w 0x14e32c800080a3 0x202cc65b0001 0xc74000405b84f2 0x17e191800080bb))) (q (q (w 0x2031c1050001 0xc8400040658616 0x1b6186800080d3 0x2037c1030001) (w 0x3e40004071860e 0x19e033800080e7 0x203ac31f0001 0x1a540004077860a)) (q (w 0x1f6655800080f7 0x203fc9db0001 0x15440004015802a 0x20e38280008103) (w 0x2014c0290001 0xe400040858bca 0xce01980008073 0x2043c0b70001))))) (q (q (q (q (w 0xfc000401f803e 0x66398000807f 0x22e3068dab0c01 0xc6114825f0061) (w 0xbc60a836b1429 0x1600280df019e 0xeba017c11310bd 0x54197408d9d72)) (q (w 0x7c012cccf004a 0xa60d98028803f 0x1a2c0ca83630021 0x5942064011814a) (w 0x115c09980dd0416 0x22dc08988b88127 0x5c01a84a6812b 0x1e4142809301c6))) (q (q (w 0xbf404e8363027a 0x2f740454035820e 0x624024844500f2 0x9c43b680a50d16) (w 0xec01a80948093 0xec04a80490432 0x14c0338219010e 0x380c0a9403580b2)) (q (w 0xc401a40498312 0xc6033805900a6 0xc401ac42d01e1 0x146409887b88063) (w 0x2943458017009a 0x14f2026c27b0eaa 0x234009804d003a 0x21c01d80950062)))) (q (q (q (w 0x4e02c80530432 0xa4026c2890fd5 0x4640ca8363005a 0x294345801300f2) (w 0x21c01d80950062 0x4e02c80530432 0x2e7c0798dbf009d 0x22c04e80f500d2)) (q (w 0x6240b98445027a 0x1cb4390868b0026 0x234138876d014a 0x21c01d80950062) (w 0x4e02c80530432 0x6d463c808f00d5 0x27ea016c03f13f6 0x4a01dcc7900d6))) (q (q (w 0xc40338073005a 0x25445d401380a6 0xd3c670815c805b 0x160338004809f) (w 0x62c46e80ef11a1 0x1db400281890726 0x23401681b904e2 0x14c13d87550432)) (q (w 0x654008804c800b 0x1e4008c0a50d16 0xfc0d981ad0076 0x1cc0188013000a) (w 0x42002c05900a6 0xa430e8335035a 0x143f3807902a2 0x4f40b8400580b2)))))) (q (q (q (q (q (w 0x80c0c98bdd1d46 0x4e052868b0312 0x21843f586a110a9 0x1ba00ec859003a) (w 0xbc4314005800a 0x5c0c4402990c2 0xbe03c87e6802f 0xee09a80318326)) (q (w 0x3c7a026c0710665 0x27402a81290156 0x10407a81790136 0x9243c481990032) (w 0x13401987e700f2 0x1640108199007e 0x66037800500a6 0x3f4019c18706bd))) (q (q (w 0x104005808d005a 0x3f4019856280ab 0x12c02b823b022e 0x104c02a82190072) (w 0x12bc297853309f2 0xfc07a805900a2 0x2c01080410332 0x1cb43908707000a)) (q (w 0x6413d890f014a 0x63a002c06f00a6 0x660398085197a 0x4f43fd81130ff9) (w 0xa402382851d2a 0x640d68025005a 0x66002821900e6 0x42012ccbd02a1)))) (q (q (q (w 0x940d681b3005e 0x1402980590032 0x114299401180de 0x14c00f81990a5e) (w 0x45200cc0050022 0x46c7018051015e 0x6402c84af09b6 0x2c0208199000a)) (q (w 0x16003806f0022 0x4740f78e5f0091 0x1cc030803d06a2 0xcba008c14f0122) (w 0x1c4008800f0ae2 0x294029814f0e42 0x132007c00500b2 0x3c03740118332))) (q (q (w 0x76c5b682b2801f 0x1b4c1018079007a 0x3d400b401984de 0x1c402c801d0032) (w 0x3c052872d029e 0x1bc008800500a6 0x17403a81ee801f 0x1b404080271752)) (q (w 0x13c008c005001e 0x26fc0d98332802f 0x5c02d800d00fe 0x3c03b8005004e) (w 0x33fa007c06f0022 0x1c8436984950566 0x240c480a504de 0x14ac2448c15087a))))) (q (q (q (q (w 0x76c2b581010a52 0xd421c8119019e 0xdc2f9802b010e 0x397c16482a1053e) (w 0x63c00a8c79065e 0x3c0028efb007e 0x18c0a7806700e6 0x460b388548013)) (q (w 0x21643f5813d0749 0x1b200bc86110aa 0x240028027002a 0x545d382ba8033) (w 0x140078027007e 0x1bc00c80530012 0x22007c0650013 0x294345800f0076))) (q (q (w 0x3d401781788033 0x3c0108041026a 0x2600380090032 0x63c03882eb065d) (w 0x14031814f0046 0x722007c00900e6 0x3aea00cc0890e52 0x3af46f48ed30086)) (q (w 0x418780690032 0x164007802700a6 0x1ec0e54001800a 0x327c03f40018002) (w 0x660a780050012 0x643f380790025 0x140298027001a 0x360008059001e)))) (q (q (q (w 0x3402d805d00d9 0x42000c00f0002 0x9c00a400d81da 0xe545334011800a) (w 0x24008806d00fa 0x1d40364011801e 0x40088c8103de 0x14029814f004e)) (q (w 0x9840064013801e 0x62464081db0026 0x53c13780110da6 0x402c800500a6) (w 0x24264864a8023 0x32040ed800c8027 0x9bc36980130312 0x1b4130829b052e))) (q (q (w 0x20402c800500be 0x4007801100a6 0x32047018e3e801b 0xa5c32584c91c56) (w 0x17403682610536 0x20400b826f0da6 0x4008800d00a6 0x3c002800900b2)) (q (w 0x29434580308003 0x60078001026a 0xc12980811891 0x3633687e68007) (w 0xbc411084db017d 0x24006801b1502 0x664041400d8332 0x9c0068c8103de))))))))) (q (w 0x40058053029e 0x214002800f0006 0x3c00180010332 0xf0c03780050012) (w 0x70012 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h23 h31 h55 h59 h61 h62 h79 h88 h95 h96 h97 h112 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2456429 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3958,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),Z1988,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u15 Z318 15),Z4081,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1282,(R u98 Z2157 98),Z3325⟩,⟨(R Z559 u79 79),(R (R Z1473 u31 31) u61 61),(R u62 Z2339 62),Z3680⟩,⟨Z721,(R u34 Z1811 34),Z2654,Z3862⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4004,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1046 u23 23),(R Z2032 u48 48),(R u62 Z2972 62)⟩,⟨⟨Z392,Z4112,Z392,Z392⟩,(R u82 Z1329 82),Z2211,Z3460⟩,⟨Z599,(R u96 Z1529 96),(R u63 (R u15 Z2401 15) 63),Z3722⟩,⟨Z788,Z1860,Z2696,Z3886⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4024 u23 23),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),Z2067,Z3111⟩,⟨⟨(R u65 Z443 65),Z4142,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1389 u95 95) u123 123),(R u112 Z2250 112),Z3525⟩,⟨Z628,(R u34 (R Z1729 u2 2) 34),Z2525,Z3786⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u97 97),(R u125 Z2746 125),Z3916⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4045,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,Z2106,(R u62 Z3194 62)⟩,⟨⟨(R Z510 u66 66),Z4163,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u96 Z1426 96),Z2277,Z3596⟩,⟨Z671,Z1770,(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨(R Z938 u23 23),(R u98 Z1943 98),(R Z2805 u126 126),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3983,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),(R Z2006 u111 111),(R u125 Z2943 125)⟩,⟨⟨Z342,Z4093,Z342,Z342⟩,Z1288,Z2166,Z3335⟩,⟨(R Z564 u79 79),(R u125 Z1491 125),(R u112 Z2356 112),Z3688⟩,⟨(R u15 Z728 15),(R u98 Z1828 98),Z2665,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1063,(R u112 Z2042 112),Z2994⟩,⟨⟨(R Z405 u88 88),Z4118,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1341,(R Z2220 u123 123),Z3465⟩,⟨Z610,(R Z1551 u126 126),(R u112 Z2476 112),Z3735⟩,⟨(R u96 Z817 96),Z1872,Z2706,(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4029 u23 23),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),Z2080,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4147,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1394,(R u112 Z2255 112),Z3572⟩,⟨(R u15 Z633 15),(R u98 Z1739 98),Z2541,Z3792⟩,⟨(R u82 Z902 82),(R u34 Z1906 34),Z2757,(R Z3922 u23 23)⟩⟩,⟨⟨⟨Z275,Z4051,Z275,Z275⟩,Z1248,(R Z2115 u97 97),(R u62 (R Z3200 u61 61) 62)⟩,⟨(R u15 Z519 15),(R u96 Z1432 96),(R Z2299 u61 61),Z3632⟩,⟨Z693,Z1780,Z2624,Z3833⟩,⟨Z950,(R u98 Z1950 98),(R Z2883 u55 55),(R Z3943 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3991,Z88,Z88⟩,(R u82 Z1010 82),(R (R Z2010 u111 111) u119 119),(R u125 Z2955 125)⟩,⟨⟨Z363,Z4103,Z363,Z363⟩,(R u18 Z1297 18),Z2185,Z3343⟩,⟨Z586,(R u62 Z1507 62),Z2364,Z3697⟩,⟨(R (R u15 Z747 15) u31 31),(R u98 Z1838 98),Z2679,Z3877⟩⟩,⟨⟨⟨Z139,Z4012,Z139,Z139⟩,Z1072,(R u112 Z2051 112),(R Z3012 u126 126)⟩,⟨⟨(R u1 Z420 1),Z4122,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1364 u31 31) u59 59),Z2226,Z3491⟩,⟨Z616,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3745⟩,⟨(R u112 Z821 112),Z1880,(R (R Z2722 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4034,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2089,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z471,Z4153,Z471,Z471⟩,Z1404,Z2259,Z3578⟩,⟨Z651,Z1746,(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨(R u82 Z909 82),(R u34 Z1917 34),(R u62 Z2768 62),Z3928⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4057,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1260,(R u34 Z2122 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z529 15),(R u96 Z1439 96),(R u125 Z2308 125),Z3639⟩,⟨Z705,Z1792,(R (R Z2642 u119 119) u123 123),Z3840⟩,⟨Z961,Z1965,(R (R (R Z2907 u88 88) u119 119) u128 128),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3996,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z2018,Z2965⟩,⟨⟨Z383,Z4108,Z383,Z383⟩,(R u82 Z1319 82),(R Z2196 u59 59),Z3434⟩,⟨Z592,(R u62 Z1520 62),(R u63 Z2394 63),Z3716⟩,⟨Z777,Z1850,Z2690,Z3882⟩⟩,⟨⟨⟨Z172,(R Z4018 u23 23),Z172,Z172⟩,(R u18 Z1081 18),(R u112 Z2057 112),(R Z3092 u59 59)⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1370,Z2233,Z3505⟩,⟨(R u15 Z620 15),(R u34 (R u1 Z1666 1) 34),Z2499,Z3769⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R u125 Z2735 125),Z3912⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4040,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1181 u95 95) u119 119),Z2096,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z491,Z4158,Z491,Z491⟩,(R u96 Z1421 96),(R u112 Z2267 112),Z3591⟩,⟨Z664,Z1764,(R u98 (R u82 Z2587 82) 98),Z3816⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),Z2789,Z3933⟩⟩,⟨⟨⟨Z300,Z4061,Z300,Z300⟩,Z1267,(R u98 Z2145 98),Z3317⟩,⟨Z547,Z1455,Z2329,Z3651⟩,⟨Z717,Z1799,(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨Z966,(R Z1982 u55 55),Z2912,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3959,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z973 18),Z1991,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z329,Z4083,Z329,Z329⟩,Z1283,(R u98 Z2158 98),Z3327⟩,⟨(R Z560 u79 79),Z1478,(R u62 Z2348 62),Z3682⟩,⟨Z722,(R u34 Z1812 34),Z2655,Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4005,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1051,(R u112 Z2039 112),(R u62 Z2977 62)⟩,⟨⟨(R Z400 u88 88),Z4114,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u82 Z1331 82),(R (R Z2217 u111 111) u123 123),Z3462⟩,⟨Z601,Z1532,(R u63 (R u15 Z2402 15) 63),Z3724⟩,⟨Z814,Z1866,Z2697,Z3895⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4026 u23 23),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),Z2070,Z3113⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1390 u95 95) u123 123),Z2252,Z3547⟩,⟨(R u15 Z630 15),(R u98 Z1735 98),(R Z2537 u97 97),Z3787⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1901 u97 97),(R Z2749 u119 119),Z3918⟩⟩,⟨⟨⟨Z244,Z4046,Z244,Z244⟩,Z1236,(R Z2111 u97 97),(R u62 Z3196 62)⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R u96 Z1427 96),Z2283,Z3604⟩,⟨Z674,Z1777,(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨(R Z940 u23 23),(R u98 Z1944 98),Z2859,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3984,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R Z2007 u119 119),(R u125 Z2944 125)⟩,⟨⟨Z345,Z4095,Z345,Z345⟩,(R u18 Z1290 18),Z2170,Z3337⟩,⟨Z565,(R u125 Z1493 125),(R u112 Z2357 112),Z3689⟩,⟨(R u15 Z735 15),(R u98 Z1829 98),Z2671,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4009,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1064,Z2043,Z2995⟩,⟨⟨Z406,Z4119,Z406,Z406⟩,Z1343,(R (R Z2221 u111 111) u123 123),Z3467⟩,⟨Z611,(R u96 Z1644 96),(R u112 Z2479 112),Z3738⟩,⟨(R u112 Z818 112),Z1874,Z2710,Z3901⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4030 u23 23),(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1126 u88 88),Z2083,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4148,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1398,(R u112 Z2256 112),Z3574⟩,⟨(R u15 Z634 15),(R u98 Z1740 98),(R u34 (R u18 Z2551 18) 34),Z3794⟩,⟨(R u82 Z903 82),(R u34 Z1910 34),(R u62 Z2761 62),Z3923⟩⟩,⟨⟨⟨Z281,Z4053,Z281,Z281⟩,Z1251,(R Z2116 u97 97),(R u62 (R Z3201 u61 61) 62)⟩,⟨Z522,(R u96 Z1433 96),(R Z2300 u61 61),Z3633⟩,⟨Z694,Z1781,Z2630,Z3835⟩,⟨Z951,Z1955,(R Z2884 u55 55),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3993,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),Z2011,(R u125 Z2956 125)⟩,⟨⟨Z366,Z4104,Z366,Z366⟩,(R u18 Z1299 18),(R Z2191 u59 59),Z3363⟩,⟨Z587,(R u62 Z1509 62),(R u112 Z2368 112),Z3701⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1839 98),Z2680,Z3879⟩⟩,⟨⟨⟨Z146,Z4013,Z146,Z146⟩,Z1074,(R u112 Z2052 112),(R Z3016 u126 126)⟩,⟨⟨(R u1 Z421 1),Z4125,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1366 u31 31) u59 59),Z2227,Z3495⟩,⟨Z617,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3756⟩,⟨(R u112 (R u96 Z822 96) 112),Z1881,(R (R Z2724 u55 55) u61 61),Z3907⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4036,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1178 u88 88) u119 119),Z2091,(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z472,Z4154,Z472,Z472⟩,Z1410,(R u112 Z2261 112),Z3579⟩,⟨Z652,Z1751,(R u98 (R u82 Z2577 82) 98),Z3805⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),Z2776,Z3929⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4058,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1262,(R u34 Z2125 34),(R u63 (R u62 Z3265 62) 63)⟩,⟨(R u15 Z530 15),Z1444,(R u125 Z2310 125),Z3641⟩,⟨Z709,(R Z1794 u97 97),(R Z2643 u119 119),Z3841⟩,⟨Z962,Z1969,(R (R (R Z2909 u88 88) u119 119) u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3997,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1032,Z2021,(R u62 Z2966 62)⟩,⟨⟨Z384,Z4109,Z384,Z384⟩,(R u82 Z1323 82),Z2198,Z3445⟩,⟨Z594,(R Z1521 u32 32),(R u63 Z2396 63),Z3718⟩,⟨(R u15 Z778 15),Z1852,Z2691,Z3883⟩⟩,⟨⟨⟨Z185,(R Z4020 u23 23),Z185,Z185⟩,(R u18 Z1082 18),Z2060,(R Z3093 u59 59)⟩,⟨⟨(R u65 Z434 65),Z4129,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1375,Z2239,Z3517⟩,⟨(R u15 Z621 15),(R u34 (R u1 Z1668 1) 34),Z2511,Z3773⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,Z2736,Z3913⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4042,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1198,Z2097,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z492,Z4159,Z492,Z492⟩,Z1423,(R u112 Z2268 112),Z3593⟩,⟨(R Z665 u79 79),Z1765,Z2594,Z3823⟩,⟨Z917,(R u98 Z1937 98),Z2795,Z3934⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4062,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1273,(R u98 Z2148 98),Z3318⟩,⟨Z548,(R (R Z1469 u31 31) u61 61),(R u62 Z2335 62),Z3661⟩,⟨Z718,(R u34 Z1800 34),Z2647,Z3859⟩,⟨Z967,(R Z1983 u55 55),Z2920,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3981 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),Z1997,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z332,Z4088,Z332,Z332⟩,Z1285,(R u98 Z2160 98),Z3328⟩,⟨(R Z561 u79 79),(R u125 Z1480 125),(R u62 Z2349 62),Z3684⟩,⟨Z723,(R u98 Z1826 98),Z2656,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4006,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1052,Z2040,(R u62 Z2978 62)⟩,⟨⟨(R Z403 u88 88),Z4116,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u82 Z1332 82),(R Z2218 u111 111),Z3463⟩,⟨Z607,(R u96 Z1538 96),(R u112 Z2472 112),Z3729⟩,⟨(R u96 Z815 96),Z1867,Z2699,Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4027 u23 23),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),Z2076,Z3117⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1392 u95 95) u123 123),Z2253,Z3559⟩,⟨(R u15 Z631 15),(R u98 Z1736 98),(R Z2538 u97 97),Z3789⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1903 u97 97),Z2753,Z3920⟩⟩,⟨⟨⟨Z249,Z4047,Z249,Z249⟩,Z1239,(R Z2112 u97 97),(R u62 (R Z3198 u61 61) 62)⟩,⟨(R u15 Z517 15),Z1428,Z2294,Z3613⟩,⟨Z675,Z1778,(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨Z948,(R u98 Z1948 98),(R Z2880 u55 55),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R (R Z2008 u111 111) u119 119),(R u125 Z2945 125)⟩,⟨⟨(R Z347 u79 79),Z4097,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u18 Z1293 18),Z2172,Z3339⟩,⟨Z569,(R Z1494 u95 95),(R u112 Z2359 112),Z3690⟩,⟨(R (R u15 Z745 15) u31 31),(R u98 Z1836 98),Z2673,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4010,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1065,(R u112 Z2045 112),Z3001⟩,⟨⟨(R u1 Z415 1),Z4120,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1355,(R (R Z2222 u111 111) u123 123),Z3488⟩,⟨Z613,(R u96 (R (R Z1653 u88 88) u95 95) 96),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3739⟩,⟨(R u112 (R u96 Z819 96) 112),Z1875,Z2719,Z3902⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4031 u23 23),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,Z2086,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,Z1402,Z2257,Z3575⟩,⟨Z643,(R u98 Z1742 98),(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),(R u62 Z2762 62),Z3924⟩⟩,⟨⟨⟨Z288,Z4054,Z288,Z288⟩,Z1254,Z2117,(R u62 (R Z3202 u61 61) 62)⟩,⟨(R u15 Z524 15),(R u96 Z1437 96),(R Z2302 u61 61),Z3635⟩,⟨Z695,Z1789,Z2636,Z3837⟩,⟨Z952,Z1958,Z2897,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3994,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),Z2014,(R u125 Z2957 125)⟩,⟨⟨Z374,Z4106,Z374,Z374⟩,(R u18 Z1303 18),(R Z2193 u59 59),Z3395⟩,⟨Z588,(R u62 Z1510 62),(R u112 Z2370 112),Z3703⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1840 98),Z2681,Z3880⟩⟩,⟨⟨⟨Z158,Z4014,Z158,Z158⟩,Z1076,(R u112 Z2054 112),(R Z3017 u126 126)⟩,⟨⟨(R u1 Z423 1),Z4126,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1367 u31 31) u59 59),Z2231,Z3496⟩,⟨Z618,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u112 Z2487 112) u128 128),Z3763⟩,⟨(R u112 (R u96 Z823 96) 112),Z1882,(R (R Z2726 u55 55) u61 61),Z3908⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4038,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2093,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z486,Z4155,Z486,Z486⟩,Z1414,(R u112 Z2262 112),Z3582⟩,⟨Z653,Z1752,(R u98 (R u82 Z2583 82) 98),Z3806⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),Z2782,Z3930⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4059,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1264,(R u34 Z2132 34),(R u63 (R u62 Z3266 62) 63)⟩,⟨(R u15 Z531 15),Z1447,(R u125 Z2319 125),Z3644⟩,⟨Z715,(R Z1795 u97 97),(R Z2644 u123 123),Z3848⟩,⟨Z963,Z1971,(R (R (R Z2910 u88 88) u119 119) u128 128),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3998,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1043,Z2027,Z2969⟩,⟨⟨Z386,Z4110,Z386,Z386⟩,(R u82 Z1325 82),Z2200,Z3452⟩,⟨Z597,(R u96 Z1527 96),(R u63 (R u15 Z2398 15) 63),Z3719⟩,⟨(R u15 Z779 15),Z1854,Z2692,Z3884⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4022 u23 23),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1087 18),Z2064,(R Z3094 u59 59)⟩,⟨⟨(R u65 Z437 65),Z4130,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1381,Z2243,Z3521⟩,⟨(R u15 Z622 15),(R u34 (R u1 Z1669 1) 34),Z2512,Z3774⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,(R u125 Z2743 125),Z3914⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4043,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1201,Z2102,(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z498,Z4160,Z498,Z498⟩,Z1424,Z2273,Z3594⟩,⟨(R Z667 u79 79),Z1768,Z2604,Z3826⟩,⟨Z926,(R u98 Z1938 98),(R Z2801 u126 126),Z3935⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4063,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1274,(R u98 Z2151 98),Z3321⟩,⟨Z554,(R (R Z1470 u31 31) u61 61),(R u62 Z2337 62),Z3665⟩,⟨Z719,(R u34 Z1802 34),Z2652,Z3860⟩,⟨Z970,(R Z1984 u55 55),Z2922,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3982 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),(R (R Z2005 u111 111) u119 119),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z336,Z4091,Z336,Z336⟩,Z1286,(R u98 Z2161 98),Z3333⟩,⟨(R Z563 u79 79),(R u125 Z1482 125),(R Z2351 u48 48),Z3686⟩,⟨(R u15 Z726 15),(R u98 Z1827 98),Z2664,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4007,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1053,Z2041,Z2989⟩,⟨⟨(R Z404 u88 88),Z4117,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1337,(R (R Z2219 u111 111) u123 123),Z3464⟩,⟨Z608,(R u96 Z1540 96),(R u112 Z2474 112),Z3733⟩,⟨(R u112 Z816 112),Z1868,Z2700,Z3899⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4028 u23 23),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),Z2077,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4146,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2254 112),Z3560⟩,⟨(R u15 Z632 15),(R u98 Z1737 98),(R Z2539 u97 97),Z3791⟩,⟨(R u18 (R Z900 u2 2) 18),Z1905,(R u62 Z2755 62),Z3921⟩⟩,⟨⟨⟨Z261,Z4048,Z261,Z261⟩,Z1242,(R Z2114 u97 97),(R u62 (R Z3199 u61 61) 62)⟩,⟨(R u15 Z518 15),Z1429,(R Z2297 u61 61),Z3620⟩,⟨Z692,Z1779,Z2623,Z3832⟩,⟨Z949,(R u98 Z1949 98),(R Z2881 u55 55),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3986,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),(R (R Z2009 u111 111) u119 119),Z2948⟩,⟨⟨(R Z348 u79 79),Z4099,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u18 Z1296 18),Z2179,Z3341⟩,⟨Z581,Z1500,Z2362,Z3691⟩,⟨(R u15 Z746 15),(R u98 Z1837 98),Z2678,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4011,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1071,(R u112 Z2046 112),Z3007⟩,⟨⟨(R u1 Z417 1),Z4121,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1363 u31 31) u59 59),Z2223,Z3489⟩,⟨Z614,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3741⟩,⟨(R u96 Z820 96),Z1877,(R (R Z2721 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨Z218,(R Z4032 u23 23),Z218,Z218⟩,(R (R Z1176 u88 88) u95 95),Z2088,(R Z3123 u128 128)⟩,⟨⟨Z460,Z4150,Z460,Z460⟩,Z1403,Z2258,Z3577⟩,⟨Z650,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u34 (R u18 Z2560 18) 34),Z3801⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),(R u62 Z2767 62),Z3926⟩⟩,⟨⟨⟨Z293,Z4055,Z293,Z293⟩,Z1256,(R u34 Z2119 34),(R u63 Z3235 63)⟩,⟨(R u15 Z525 15),(R u96 Z1438 96),Z2307,Z3637⟩,⟨Z699,Z1790,(R (R Z2641 u119 119) u123 123),Z3839⟩,⟨Z960,Z1959,(R (R Z2906 u119 119) u128 128),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3995,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1021 u88 88),Z2015,(R Z2962 u123 123)⟩,⟨⟨Z381,Z4107,Z381,Z381⟩,(R u82 Z1316 82),(R Z2195 u59 59),Z3432⟩,⟨Z590,(R u62 Z1519 62),(R Z2380 u126 126),Z3706⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1841 98),Z2682,Z3881⟩⟩,⟨⟨⟨Z159,(R Z4017 u23 23),Z159,Z159⟩,(R u18 Z1077 18),(R u112 Z2055 112),Z3071⟩,⟨⟨(R u1 Z424 1),Z4127,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1369,Z2232,Z3503⟩,⟨(R u15 Z619 15),(R u34 (R u1 Z1663 1) 34),Z2488,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,Z2733,Z3911⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4039,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2094,(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z488,Z4156,Z488,Z488⟩,(R Z1415 u32 32),(R u112 Z2266 112),Z3589⟩,⟨Z663,Z1763,(R u98 (R u82 Z2586 82) 98),Z3809⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),Z2783,Z3932⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4060,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1265,(R u34 Z2134 34),(R u63 Z3269 63)⟩,⟨Z542,Z1453,(R Z2324 u111 111),Z3649⟩,⟨Z716,(R Z1796 u97 97),(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨Z964,(R Z1979 u55 55),(R (R Z2911 u88 88) u128 128),Z3953⟩⟩⟩,⟨⟨⟨⟨Z113,Z4002,Z113,Z113⟩,(R Z1044 u23 23),Z2030,(R u62 Z2971 62)⟩,⟨⟨Z388,Z4111,Z388,Z388⟩,(R u82 Z1328 82),Z2205,Z3458⟩,⟨Z598,(R u96 Z1528 96),(R u63 Z2399 63),Z3721⟩,⟨(R u15 Z782 15),Z1855,Z2693,Z3885⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4023 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),Z2065,(R Z3096 u59 59)⟩,⟨⟨(R u65 Z440 65),Z4131,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1388 u95 95),(R Z2244 u48 48),Z3524⟩,⟨Z625,(R u34 Z1720 34),Z2513,Z3784⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1899 u97 97),(R u125 Z2744 125),Z3915⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4044,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1203 u23 23) u32 32),Z2103,(R u62 Z3193 62)⟩,⟨⟨(R Z509 u66 66),Z4162,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u96 Z1425 96),Z2276,Z3595⟩,⟨(R Z668 u79 79),Z1769,(R (R Z2615 u55 55) u59 59),Z3827⟩,⟨Z937,(R u98 Z1942 98),(R Z2804 u126 126),Z3936⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4079,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1277,(R u98 Z2154 98),Z3323⟩,⟨Z558,(R (R Z1471 u31 31) u61 61),Z2338,Z3670⟩,⟨Z720,(R u34 Z1810 34),Z2653,Z3861⟩,⟨(R u18 Z971 18),Z1985,Z2932,Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
