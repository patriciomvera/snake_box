import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2546581 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745452199) (lf 14027448465) (lf 66528306077753)) (node (node (lf 96216999387271) (lf 117661569302606) (lf 96216999387271) (lf 96216999387271)) (lf 1499191) (lf 12765570287955625000986) (lf 3309867)) (node (lf 120409073868947) (lf 68723570860061) (lf 15638257831) (lf 3162467)) (node (lf 100617059360903) (lf 13490512009) (lf 1925327) (lf 9664503824))) (node (node (node (lf 11208302727) (lf 133052584837166) (lf 11208302727) (lf 11208302727)) (lf 97318524526737) (lf 133605092925651) (lf 14020102025498824900700)) (node (node (lf 3422740499) (lf 138552827412566) (lf 3422740499) (lf 3422740499)) (lf 31339772813337) (lf 68725718605853) (lf 3211577)) (node (lf 990895282651873420) (lf 106115557073053) (lf 136905372803241) (lf 3285391)) (node (lf 15637815465) (lf 113813212455051) (lf 13577380161131920359472) (lf 14362001432))) (node (node (node (lf 2885804043) (lf 105565599039546) (lf 2885804043) (lf 2885804043)) (lf 32439150206995) (lf 14832804051) (lf 8658067569)) (node (node (lf 47830433718291) (lf 133056342933606) (lf 47830433718291) (lf 47830433718291)) (lf 136901614297257) (lf 139103053717661) (lf 3260741)) (node (lf 1946361873) (lf 12953518256) (lf 15906726091) (lf 3375481)) (node (lf 102816082649227) (lf 14832738507) (lf 134706483585203) (lf 113260167282716))) (node (node (node (lf 95118293082253) (lf 12885729344) (lf 95118293082253) (lf 95118293082253)) (lf 6863008549520194945170) (lf 14430036119) (lf 3383707)) (node (lf 3959660571) (lf 103916399583387) (lf 128658297348258) (lf 3359063)) (node (lf 1417385) (lf 47834057990151) (lf 139104396091627) (lf 3441023)) (node (lf 12685025453) (lf 12322848423038629232654) (lf 112434676557187076642734132) (lf 12885426211)))) (node (node (node (node (lf 1204363) (lf 16912769148) (lf 1204363) (lf 1204363)) (lf 35737416622125) (lf 16174948553) (lf 1693423836756508728)) (node (node (lf 1187857) (lf 128656685744206) (lf 1187857) (lf 1187857)) (lf 1396146674501828646) (lf 121510733439131) (lf 3457327)) (node (lf 1286173) (lf 95509714830349899516968988) (lf 1908841) (lf 3424615)) (node (lf 8486322021408760414342) (lf 1646729) (lf 1695919) (lf 133050571571216))) (node (node (node (lf 13355835527) (lf 105565330604086) (lf 13355835527) (lf 13355835527)) (lf 132504104607919) (lf 120410953375891) (lf 139104664527069)) (node (node (lf 10403094675) (lf 131956025983066) (lf 10403094675) (lf 10403094675)) (lf 31339772715033) (lf 14832853205) (lf 3473723)) (node (lf 778267) (lf 7084401006900703232156) (lf 1080992019110232232) (lf 3457393)) (node (lf 8560118009301034123400) (lf 120410416439435) (lf 16174948529) (lf 15704342552))) (node (node (node (lf 5033517067) (lf 119859250413626) (lf 5033517067) (lf 5033517067)) (lf 63225610002451) (lf 2007253) (lf 8657969217)) (node (node (lf 47832447000599) (lf 133056611369066) (lf 47832447000599) (lf 47832447000599)) (lf 1116998273120764072) (lf 778331) (lf 3342663)) (node (lf 319523) (lf 680003) (lf 15772246187) (lf 3473785)) (node (lf 8633913991695816810658) (lf 14027432077) (lf 134156727763122) (lf 126454307012636))) (node (node (node (lf 25839664226311) (lf 133053792796736) (lf 25839664226311) (lf 25839664226311)) (lf 1482805) (lf 16711868629) (lf 3440927)) (node (lf 3959644179) (lf 103366643826842) (lf 860261) (lf 3490135)) (node (lf 1368103) (lf 98531217821732469624815622) (lf 130307900154029) (lf 9663873040)) (node (lf 15906349229) (lf 936862535504150670) (lf 139104664576213) (lf 14362001443)))) (node (node (node (node (lf 1105927) (lf 11677491246) (lf 1105927) (lf 1105927)) (lf 35737416622097) (lf 1728595) (lf 16712016057)) (node (node (lf 114910844559501) (lf 138552290541646) (lf 114910844559501) (lf 114910844559501)) (lf 101717107957927) (lf 990912328639266970) (lf 3162419)) (node (lf 121506572230805) (lf 139101174472891) (lf 66527500755017) (lf 3309929)) (node (lf 3825606697) (lf 58829979623499) (lf 62129722695761) (lf 286744))) (node (node (node (lf 7305658333200028598407) (lf 119858981978166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751733905) (lf 981902380739747986) (lf 139104597410012)) (node (node (lf 14161207443) (lf 15435874405) (lf 14161207443) (lf 14161207443)) (lf 66524816023593) (lf 139103053766869) (lf 3309885)) (node (lf 6375530511) (lf 35738222010417) (lf 59930565173291) (lf 3391859)) (node (lf 58827831877675) (lf 1053962173263995018) (lf 64329148424243) (lf 16912449560))) (node (node (node (lf 10403045515) (lf 131953878499386) (lf 10403045515) (lf 10403045515)) (lf 102816619602099) (lf 1761367) (lf 3293443)) (node (node (lf 5838659591) (lf 136355548954736) (lf 5838659591) (lf 5838659591)) (lf 33539064422427) (lf 1810641) (lf 3440975)) (node (lf 1368227) (lf 1745097) (lf 62129722712141) (lf 3375485)) (node (lf 4094009387) (lf 8707854109071898132620) (lf 2007157) (lf 136349911810076))) (node (node (node (lf 3154239499) (lf 14362001475) (lf 3154239499) (lf 3154239499)) (lf 7852204085) (lf 2040021) (lf 3178789)) (node (lf 6107389979) (lf 1548349) (lf 57731273482279) (lf 3440987)) (node (lf 56628540203047) (lf 963883583378350214) (lf 139104127393965) (lf 95667175669776)) (node (lf 25841409253391) (lf 62127843434569) (lf 139104664330421) (lf 1335397)))) (node (node (node (node (lf 4764917767) (lf 11677769774) (lf 4764917767) (lf 4764917767)) (lf 62126769446953) (lf 50033618214931) (lf 70926889558077)) (node (node (lf 936845489248256136) (lf 128657222615126) (lf 936845489248256136) (lf 936845489248256136)) (lf 101167352135830) (lf 1810525) (lf 3424567)) (node (lf 121508719730829) (lf 139100906021037) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 12416524455) (lf 58829979607051) (lf 70926083956785) (lf 12482723864))) (node (node (node (lf 109960827576454) (lf 131953610063926) (lf 109960827576454) (lf 109960827576454)) (lf 8855234388183685070992) (lf 6241820755) (lf 1139544861982818492)) (node (node (lf 7748434236364146507923) (lf 16643981413) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288719541) (lf 14832803997) (lf 3547567)) (node (lf 532509) (lf 106115490054320) (lf 1630362445917470762) (lf 3539315)) (node (lf 90068884532266470469812234) (lf 7315497035) (lf 1666395641519685682) (lf 100066027552796))) (node (node (node (lf 13624369291) (lf 12885450816) (lf 13624369291) (lf 13624369291)) (lf 102816619585683) (lf 1540282755446259734) (lf 3449251)) (node (node (lf 117657878806662) (lf 138555109113976) (lf 117657878806662) (lf 117657878806662)) (lf 1414163272302936090) (lf 106993846205060452603936802) (lf 3244369)) (node (lf 10773348927599370633250) (lf 47834058006599) (lf 59930564993069) (lf 3473789)) (node (lf 11879686315) (lf 52232104534031) (lf 68727329415221) (lf 12214255651))) (node (node (node (lf 43433863536647) (lf 16107044931) (lf 43433863536647) (lf 43433863536647)) (lf 12685090997) (lf 51133398278219) (lf 3309861)) (node (lf 120407060603027) (lf 68723839311931) (lf 1612345848116068390) (lf 3178845)) (node (lf 100617059377319) (lf 5436416071) (lf 1974503) (lf 9664225296)) (node (lf 1360112928808026126) (lf 12396576851988690042896) (lf 1135041812513849524) (lf 15704809578))))) (node (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (lf 11745452175) (lf 16174948557) (lf 1693423836756607080)) (node (node (lf 113809185431687) (lf 119860592590926) (lf 113809185431687) (lf 113809185431687)) (lf 31339772796967) (lf 12765570287955624935450) (lf 3359023)) (node (lf 120409073868939) (lf 68723839311917) (lf 15504007367) (lf 3309923)) (node (lf 127005875364007) (lf 1712329) (lf 1925295) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 136351119769646) (lf 13355786375) (lf 13355786375)) (lf 106114751783081) (lf 118211795902611) (lf 14020102025498824900668)) (node (node (lf 5570224147) (lf 14630559834) (lf 5570224147) (lf 5570224147)) (lf 66524279136309) (lf 68725718491165) (lf 3359035)) (node (lf 990895282651824268) (lf 139101174472877) (lf 132506789159081) (lf 3375473)) (node (lf 12416524425) (lf 129207314784459) (lf 16175177937) (lf 14630469656))) (node (node (node (lf 5033287691) (lf 12482797626) (lf 5033287691) (lf 5033287691)) (lf 63225878454323) (lf 16443416787) (lf 8658067521)) (node (node (lf 3691192343) (lf 136354877866086) (lf 3691192343) (lf 3691192343)) (lf 136902151184565) (lf 9298154428528259072156) (lf 3293509)) (node (lf 4362313753) (lf 106115490054320) (lf 15906726059) (lf 3408249)) (node (lf 129205167055019) (lf 15906480331) (lf 133605898215603) (lf 117658213859356))) (node (node (node (lf 918828891648401546) (lf 126456722931776) (lf 918828891648401546) (lf 918828891648401546)) (lf 8929061901273753084066) (lf 118211661586583) (lf 3522823)) (node (lf 6107144219) (lf 102816351084699) (lf 133056343859362) (lf 3408215)) (node (lf 1482921) (lf 56630151012359) (lf 132507057873101) (lf 3473791)) (node (lf 11879686285) (lf 14027448523) (lf 139104933028083) (lf 12886237248)))) (node (node (node (node (lf 1335435) (lf 100067235512366) (lf 1335435) (lf 1335435)) (lf 62125695688749) (lf 14027399313) (lf 16712114409)) (node (node (lf 97316511015053) (lf 131955220676686) (lf 97316511015053) (lf 97316511015053)) (lf 1396146674501828630) (lf 121510733373595) (lf 3506479)) (node (lf 4093878299) (lf 106115557187765) (lf 66528037642343) (lf 3457383)) (node (lf 1384489) (lf 15638012041) (lf 1080992568866095278) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 106114751766673) (lf 133605092909203) (lf 139104664527037)) (node (node (lf 12013707411) (lf 133055537627226) (lf 12013707411) (lf 12013707411)) (lf 66524279136297) (lf 14832853197) (lf 3506491)) (node (lf 188431) (lf 9298010295745849426076) (lf 1117020816129196200) (lf 3482023)) (node (lf 1400875) (lf 129207314768011) (lf 132507057660081) (lf 16107044888))) (node (node (node (lf 9597722763) (lf 12483076154) (lf 9597722763) (lf 9597722763)) (lf 63225878437907) (lf 1745045) (lf 3162371)) (node (node (lf 3691175955) (lf 136355146301546) (lf 3691175955) (lf 3691175955)) (lf 1531963) (lf 6376054863) (lf 3162443)) (node (lf 352291) (lf 811075) (lf 1062978719843958954) (lf 3539321)) (node (lf 8633859947400709554314) (lf 15906611405) (lf 1099011914909499570) (lf 128653330300956))) (node (node (node (lf 3154255887) (lf 136352327729216) (lf 3154255887) (lf 3154255887)) (lf 3825639475) (lf 1761481) (lf 3473695)) (node (lf 6107127827) (lf 103366643761306) (lf 893029) (lf 3539287)) (node (lf 30239724216359) (lf 118211393167559) (lf 139104396091597) (lf 85771570872336)) (node (lf 1433647) (lf 1712209) (lf 139104664576181) (lf 14362632278)))) (node (node (node (node (lf 1543626759) (lf 113261375242286) (lf 1543626759) (lf 1543626759)) (lf 62126769446959) (lf 50033618231379) (lf 136905574121656)) (node (node (lf 792713258540826760) (lf 119861129461846) (lf 792713258540826760) (lf 792713258540826760)) (lf 101717107957911) (lf 120960977617050) (lf 3309875)) (node (lf 103914386186381) (lf 103916399665309) (lf 66527500754985) (lf 3359083)) (node (lf 7046832169) (lf 58829979639883) (lf 62129722695729) (lf 1335320))) (node (node (node (lf 13745036271623) (lf 12214640694) (lf 13745036271623) (lf 13745036271623)) (lf 132504104607913) (lf 1089988771796639890) (lf 139104597409980)) (node (node (lf 12013756563) (lf 15704342629) (lf 12013756563) (lf 12013756563)) (lf 66524816023577) (lf 139103053766861) (lf 3350935)) (node (lf 1288081172219478030) (lf 4362543153) (lf 59930564976683) (lf 3424627)) (node (lf 32438747488267) (lf 1679437) (lf 63228563054643) (lf 10469269532))) (node (node (node (lf 11476787339) (lf 133053390143546) (lf 11476787339) (lf 11476787339)) (lf 100617462112403) (lf 47834326425623) (lf 3326211)) (node (node (lf 5838921751) (lf 138554572243056) (lf 5838921751) (lf 5838921751)) (lf 32439015923739) (lf 1802448) (lf 3457359)) (node (lf 1400995) (lf 1745101) (lf 62129722712109) (lf 3391869)) (node (lf 7315234859) (lf 1695823) (lf 68727597867123) (lf 138548935098396))) (node (node (node (lf 5301723147) (lf 14630469699) (lf 5301723147) (lf 5301723147)) (lf 12416622771) (lf 2040009) (lf 3195173)) (node (lf 50031738707987) (lf 35738222026805) (lf 56631493189671) (lf 3473755)) (node (lf 56628540137479) (lf 1035941177416278150) (lf 1080994218401956012) (lf 100065222246416)) (node (lf 1360113478899417126) (lf 62127843434513) (lf 1135043461982863572) (lf 15435874339)))) (node (node (node (node (lf 4765048839) (lf 126455514972206) (lf 4765048839) (lf 4765048839)) (lf 62126769446929) (lf 63227757748243) (lf 70926889492573)) (node (node (lf 936845489248239752) (lf 131955757547606) (lf 936845489248239752) (lf 936845489248239752)) (lf 101167352037526) (lf 68725718605909) (lf 3473719)) (node (lf 846763051944411276) (lf 139100906021021) (lf 136905372803303) (lf 3506539)) (node (lf 15637749927) (lf 99739700883462732043010058) (lf 13577380161132188991568) (lf 12885426200))) (node (node (node (lf 109962438189190) (lf 133053121708086) (lf 109962438189190) (lf 109962438189190)) (lf 1466419) (lf 7852433491) (lf 1056863)) (node (node (lf 116560313360530) (lf 16912449637) (lf 116560313360530) (lf 116560313360530)) (lf 136901614297269) (lf 16980353229) (lf 3178821)) (node (lf 204817) (lf 106115490054320) (lf 1630362445917274154) (lf 3309941)) (node (lf 102816082665643) (lf 7315529805) (lf 1666395090623021106) (lf 102265050841116))) (node (node (node (lf 13624500363) (lf 113262583201856) (lf 13624500363) (lf 13624500363)) (lf 133603213631667) (lf 12617996332616565440534) (lf 3482023)) (node (lf 117659959222418) (lf 1414162721943142426) (lf 106994141352965631956762658) (lf 3277139)) (node (lf 1384611) (lf 56630151028807) (lf 68727060930637) (lf 3359103)) (node (lf 12684992683) (lf 12322848423588720623686) (lf 68727597867093) (lf 12215148598))) (node (node (node (lf 5301985295) (lf 16241279043) (lf 5301985295) (lf 5301985295)) (lf 12416622741) (lf 52232909840411) (lf 3326245)) (node (lf 102814874558603) (lf 33539064504349) (lf 1612345298024710182) (lf 3244381)) (node (lf 96218610196615) (lf 7047028807) (lf 1974479) (lf 113259361976336)) (node (lf 97318524510375) (lf 14027448525) (lf 1135043461982617780) (lf 16107044899))))) (node (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 792729753094504590) (lf 14027432081) (lf 13872528070710125199416)) (node (node (lf 927820697673220230) (lf 13825253454) (lf 927820697673220230) (lf 927820697673220230)) (lf 31339772796951) (lf 12765570287405265141786) (lf 3408175)) (node (lf 837755303000948874) (lf 68723839311901) (lf 15504007335) (lf 3342691)) (node (lf 127005875298439) (lf 14027399305) (lf 1892559) (lf 128652524994576))) (node (node (node (lf 10134610055) (lf 138550143057966) (lf 10134610055) (lf 10134610055)) (lf 97318524493969) (lf 133605361361107) (lf 14020102025498824769596)) (node (node (lf 3422773267) (lf 126458467762266) (lf 3422773267) (lf 3422773267)) (lf 35737953558553) (lf 12839352759550854397980) (lf 3391803)) (node (lf 221207) (lf 139101174472861) (lf 136904835670185) (lf 3408241)) (node (lf 15637881001) (lf 120410282221707) (lf 16175177905) (lf 827416))) (node (node (node (lf 2885902347) (lf 113262180548666) (lf 2885902347) (lf 2885902347)) (lf 32439284424723) (lf 14295916693) (lf 8658034801)) (node (node (lf 5838675991) (lf 138553901154406) (lf 5838675991) (lf 5838675991)) (lf 136902151184553) (lf 6376087639) (lf 3342661)) (node (lf 4362313745) (lf 581699) (lf 130307900334251) (lf 3424633)) (node (lf 129205167022219) (lf 14832771277) (lf 134156727894226) (lf 119857237147676))) (node (node (node (lf 918828892453707914) (lf 128655746220096) (lf 918828892453707914) (lf 918828892453707914)) (lf 8929043885775664726162) (lf 118211594469526) (lf 3391763)) (node (lf 32437539397643) (lf 846779546229620890) (lf 133056612294818) (lf 3424599)) (node (lf 1482925) (lf 56630687883271) (lf 139104127639757) (lf 3506559)) (node (lf 15906250925) (lf 13893197967) (lf 136905641320661) (lf 1335363)))) (node (node (node (node (lf 1335443) (lf 102266258800686) (lf 1335443) (lf 1335443)) (lf 35737416622121) (lf 16174948497) (lf 136905641238713)) (node (node (lf 114908697059469) (lf 133054732320846) (lf 114908697059469) (lf 114908697059469)) (lf 1396146674501730326) (lf 120410684874907) (lf 3522863)) (node (lf 6241361947) (lf 106115557187757) (lf 62129454243913) (lf 3506535)) (node (lf 3288670247) (lf 1663051) (lf 1974385) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 113261912113206) (lf 13355901063) (lf 13355901063)) (lf 132504104607917) (lf 133605361344659) (lf 139104664395965)) (node (node (lf 10403111059) (lf 136354072559706) (lf 10403111059) (lf 10403111059)) (lf 66524279136281) (lf 16980353243) (lf 3522875)) (node (lf 1812127759) (lf 9298023808193998979228) (lf 1117024664621220008) (lf 3539313)) (node (lf 32438747504683) (lf 981897982156300426) (lf 1085497268139327664) (lf 16241279000))) (node (node (node (lf 10403029131) (lf 126456320278586) (lf 10403029131) (lf 10403029131)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3187075)) (node (node (lf 5838659603) (lf 138554169589866) (lf 5838659603) (lf 5838659603)) (lf 33539064487979) (lf 778327) (lf 3342667)) (node (lf 417827) (lf 11953940565911115726914) (lf 1941613) (lf 3187075)) (node (lf 1417261) (lf 14832738445) (lf 1099011914909499570) (lf 131951865233436))) (node (node (node (lf 5301739535) (lf 138551351017536) (lf 5301739535) (lf 5301739535)) (lf 7852171315) (lf 2040023) (lf 3490079)) (node (lf 3959644171) (lf 846779546229620890) (lf 958565) (lf 3359067)) (node (lf 56628540153895) (lf 118211393151111) (lf 139104396091565) (lf 9663963152)) (node (lf 26941189349415) (lf 62127843434573) (lf 139104933028053) (lf 14630469667)))) (node (node (node (node (lf 2617368583) (lf 117659421818926) (lf 2617368583) (lf 2617368583)) (lf 62125695688721) (lf 63227757764691) (lf 2072701)) (node (node (lf 936828446616682632) (lf 14362124374) (lf 936828446616682632) (lf 936828446616682632)) (lf 100617327796375) (lf 120960977551514) (lf 3359031)) (node (lf 121506572230797) (lf 139100906021045) (lf 66528037642313) (lf 3391851)) (node (lf 7046897705) (lf 50033081278475) (lf 70926084186193) (lf 11677319192))) (node (node (node (lf 92918464454791) (lf 126456051843126) (lf 92918464454791) (lf 92918464454791)) (lf 132503030800529) (lf 1089990970819895442) (lf 139104597278908)) (node (node (lf 14161240211) (lf 16107044965) (lf 14161240211) (lf 14161240211)) (lf 66524279021593) (lf 139103053766813) (lf 3375425)) (node (lf 237593) (lf 11806492703664571351088) (lf 58830516477995) (lf 3473779)) (node (lf 58827831894059) (lf 5436448843) (lf 1666395641519816786) (lf 10940022812))) (node (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (lf 133602945179827) (lf 1540282755446358086) (lf 3350935)) (node (node (lf 118209782145171) (lf 136355683172466) (lf 118209782145171) (lf 118209782145171)) (lf 1414163272303001642) (lf 1859683) (lf 3490127)) (node (lf 1466531) (lf 14228750536) (lf 68726792478797) (lf 3416479)) (node (lf 4094042157) (lf 44535523139655) (lf 66528306159701) (lf 11677319203))) (node (node (node (lf 3154239495) (lf 15435874371) (lf 3154239495) (lf 3154239495)) (lf 12685058227) (lf 136353804878024) (lf 3227941)) (node (lf 50031738707979) (lf 35738222026797) (lf 1612345848116297798) (lf 3490139)) (node (lf 88858040197222780681601030) (lf 1035945575462789254) (lf 1135037413930401964) (lf 102264245534736)) (node (lf 1360113478899417102) (lf 62127843418129) (lf 1135043461982863540) (lf 15436374118)))) (node (node (node (node (lf 79187223900077411688054791) (lf 128654538260526) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 91882494649641645356941328) (lf 102158438020455122562727954) (lf 68727329366109)) (node (node (lf 1204243) (lf 133055269191766) (lf 1204243) (lf 1204243)) (lf 100617260679318) (lf 68725718605901) (lf 3506487)) (node (lf 990878240020267148) (lf 106115557138589) (lf 136904835915977) (lf 3539307)) (node (lf 12416589993) (lf 99740291233316286277107722) (lf 13577380161132188991536) (lf 548888))) (node (node (node (lf 1138699) (lf 136351656640566) (lf 1138699) (lf 1138699)) (lf 32439284441139) (lf 7852499029) (lf 25636634718)) (node (node (lf 954862087519248530) (lf 128658296356966) (lf 954862087519248530) (lf 954862087519248530)) (lf 106115288719529) (lf 14832738461) (lf 3195205)) (node (lf 532505) (lf 12953551032) (lf 1630361895557480490) (lf 3342709)) (node (lf 102815948431499) (lf 7315628109) (lf 134706483716307) (lf 105563585773596))) (node (node (node (lf 86321394720907) (lf 117660629778496) (lf 86321394720907) (lf 86321394720907)) (lf 133602945163411) (lf 14430134471) (lf 3514795)) (node (lf 117659959222406) (lf 103916399648939) (lf 106994141370980030466244642) (lf 3293523)) (node (lf 1417379) (lf 56630687899719) (lf 68727060930605) (lf 3383707)) (node (lf 11611234445) (lf 12322848423588720623630) (lf 68727597867061) (lf 12482723875))) (node (node (node (lf 96216999387275) (lf 16643981379) (lf 96216999387275) (lf 96216999387275)) (lf 16443187381) (lf 50033349713947) (lf 3309863)) (node (lf 120407060603019) (lf 68723570860085) (lf 15638257891) (lf 3318163)) (node (lf 100616656707719) (lf 7047094345) (lf 1974447) (lf 117657408552976)) (node (lf 11879702699) (lf 14027448521) (lf 2039929) (lf 16107462768))))) (node (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 132505178579089) (lf 1693423836756607032)) (node (node (lf 927837190347636870) (lf 126457662455886) (lf 927837190347636870) (lf 927837190347636870)) (lf 30239992635415) (lf 121510733439179) (lf 3440943)) (node (lf 981870491076804746) (lf 68723570745373) (lf 1044962122311188646) (lf 3359079)) (node (lf 8486285992611741450374) (lf 1908937) (lf 1892527) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (lf 106114751783057) (lf 133605361377491) (lf 14020102025498287898684)) (node (node (lf 82814444134824463330082835) (lf 128657491050586) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 66524816023607) (lf 12839492372788570325020) (lf 3440955)) (node (lf 221199) (lf 139100905971869) (lf 1117024664621465800) (lf 3441009)) (node (lf 15637749897) (lf 129207314800843) (lf 16175145169) (lf 15435874328))) (node (node (node (lf 5033385995) (lf 117660227125306) (lf 5033385995) (lf 5033385995)) (lf 63225878470707) (lf 1810645) (lf 8658034753)) (node (node (lf 47830433718279) (lf 131957099724906) (lf 47830433718279) (lf 47830433718279)) (lf 1116994424628740264) (lf 6376087631) (lf 3211591)) (node (lf 4362280977) (lf 614467) (lf 15772442795) (lf 3449251)) (node (lf 6862972516324592599178) (lf 15906513101) (lf 134156727894194) (lf 10469810204))) (node (node (node (lf 1171471) (lf 131954281152576) (lf 1171471) (lf 1171471)) (lf 8929061900174174208146) (lf 1761493) (lf 3408159)) (node (lf 50031738724379) (lf 103366643826858) (lf 827491) (lf 3473751)) (node (lf 98967590600866) (lf 98530627489893313900199942) (lf 139104127639725) (lf 3539327)) (node (lf 12684992653) (lf 13893165199) (lf 136905641320629) (lf 13825761358)))) (node (node (node (node (lf 89070240874630) (lf 105564793733166) (lf 89070240874630) (lf 89070240874630)) (lf 62125695688745) (lf 8855378520966094717072) (lf 16712114361)) (node (node (lf 114908697043081) (lf 136353267253326) (lf 114908697043081) (lf 114908697043081)) (lf 1396146124410372118) (lf 120960977617098) (lf 3244337)) (node (lf 51131384569877) (lf 106115557187741) (lf 62129454243881) (lf 3539303)) (node (lf 3825541159) (lf 50033081294923) (lf 70926084186217) (lf 10469212184))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 1089990970954121427) (lf 139104127525053)) (node (node (lf 12013723795) (lf 138553095848026) (lf 12013723795) (lf 12013723795)) (lf 66524816023605) (lf 14832853149) (lf 3277117)) (node (lf 6375563279) (lf 1581121) (lf 1925227) (lf 3359091)) (node (lf 58827026571307) (lf 1053955576194228362) (lf 1990771) (lf 16643981336))) (node (node (node (lf 11476770955) (lf 128655343566906) (lf 11476770955) (lf 11476770955)) (lf 92487031319405306755432466) (lf 14832803989) (lf 3195139)) (node (node (lf 3691175943) (lf 133057014022256) (lf 3691175943) (lf 3691175943)) (lf 33539064487963) (lf 778319) (lf 3359055)) (node (lf 811043) (lf 1679561) (lf 68727060930667) (lf 3219847)) (node (lf 3288703019) (lf 15906480269) (lf 133605831098546) (lf 133051376877596))) (node (node (node (lf 43433863553039) (lf 13825065027) (lf 43433863553039) (lf 43433863553039)) (lf 4094107701) (lf 16711868617) (lf 3522847)) (node (lf 6107127819) (lf 102816283967642) (lf 1892455) (lf 3391835)) (node (lf 30239724199943) (lf 127008023044231) (lf 132507057627309) (lf 10939924496)) (node (lf 26941189316623) (lf 44535523155985) (lf 139104933028021) (lf 14631067738)))) (node (node (node (node (lf 4764852231) (lf 119858445107246) (lf 4764852231) (lf 4764852231)) (lf 62125695672337) (lf 63228026216531) (lf 70926889558125)) (node (node (lf 936845489248256140) (lf 126458199326806) (lf 936845489248256140) (lf 936845489248256140)) (lf 101167352135846) (lf 120410617757850) (lf 3408183)) (node (lf 121506572181645) (lf 103916399599773) (lf 66528037642281) (lf 3441003)) (node (lf 11879653543) (lf 58829174300683) (lf 70926084186161) (lf 12214255640))) (node (node (node (lf 110512261177481) (lf 128655075131446) (lf 110512261177481) (lf 110512261177481)) (lf 132504104607889) (lf 1744981) (lf 139104060407996)) (node (node (lf 14161436819) (lf 16241279077) (lf 14161436819) (lf 14161436819)) (lf 94298575369917379513745432) (lf 16980353237) (lf 3522881)) (node (lf 237585) (lf 106115557171377) (lf 1630362445917470794) (lf 3506547)) (node (lf 58827026554891) (lf 6241755211) (lf 1666395641519816754) (lf 95667980976156))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 133603213615283) (lf 1540282755446358038) (lf 3416479)) (node (node (lf 118209782145159) (lf 138554706460786) (lf 118209782145159) (lf 118209782145159)) (lf 1414163272303001626) (lf 63229100089443) (lf 3539279)) (node (lf 1859747) (lf 1630279) (lf 68726792478765) (lf 3441021)) (node (lf 7315365933) (lf 43435743043599) (lf 68727329415253) (lf 11678277678))) (node (node (node (lf 5301723143) (lf 15704342595) (lf 5301723143) (lf 5301723143)) (lf 16443154611) (lf 1794139) (lf 3260709)) (node (lf 102814874558611) (lf 35738222026781) (lf 1612345848116297766) (lf 3539291)) (node (lf 88859811120682653817520134) (lf 1646665) (lf 1974507) (lf 105562780467216)) (node (lf 1360113478899384334) (lf 62127843385361) (lf 1117027414004367540) (lf 15704342563)))) (node (node (node (node (lf 9597689991) (lf 131953073193006) (lf 9597689991) (lf 9597689991)) (lf 106114751783085) (lf 120410953392339) (lf 68727329366077)) (node (node (lf 1812127763) (lf 136353804124246) (lf 1812127763) (lf 1812127763)) (lf 1515577) (lf 51133398229021) (lf 3522871)) (node (lf 990895282651873428) (lf 139101174472885) (lf 136904835915945) (lf 3342701)) (node (lf 11879653513) (lf 120410416455883) (lf 13577380161132188794928) (lf 13825064984))) (node (node (node (lf 1812062219) (lf 138550679928886) (lf 1812062219) (lf 1812062219)) (lf 63225610018867) (lf 1745107) (lf 8658067577)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 136902151184567) (lf 16980353181) (lf 3227973)) (node (lf 532497) (lf 12953551024) (lf 15906726115) (lf 3252619)) (node (lf 129205167038635) (lf 14027432139) (lf 134706483716275) (lf 10469531676))) (node (node (node (lf 112710479093899) (lf 119859653066816) (lf 112710479093899) (lf 112710479093899)) (lf 133603213598867) (lf 14430134423) (lf 3547567)) (node (lf 1269787) (lf 103916399648923) (lf 133606435250403) (lf 3342675)) (node (lf 1482915) (lf 56630687948871) (lf 110016824881924623227781164) (lf 3408255)) (node (lf 15906218155) (lf 12322848423588720590862) (lf 112434676543674628493180980) (lf 12483584058))) (node (node (node (lf 113809185431691) (lf 16912449603) (lf 113809185431691) (lf 113809185431691)) (lf 16443220149) (lf 12765570287955625001034) (lf 3326247)) (node (lf 120409073885339) (lf 68723570860077) (lf 128108608643239) (lf 3514795)) (node (lf 127005875314855) (lf 1646791) (lf 1925351) (lf 119856431841296)) (node (lf 11879702695) (lf 16174948559) (lf 70926621122665) (lf 16241279011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236e10a821b101d 0x236c3b882130eed 0x5240a784f691b7 0x237e1c1835491bb) (w 0x1a1a383c75d0e0d 0x238e38488e18e8e 0x1ada472c75d0d69 0x37c17446b78cbe)) (q (w 0x23a63a3874491cf 0x1c9e3a287470e4d 0x1d7434147458b42 0x180a476c74111d7) (w 0x3c442648ef8a16 0x1d6c31e48f1914a 0x1d743a048f38cc2 0x23de159860691eb))) (q (q (w 0x1d0247cc75d0eb5 0x23bc27a88fb8e0e 0x1d7435148fd8a16 0x240632d870a91ff) (w 0x23e43a0490389f6 0x23bc482c63d11f3 0x1a0e4728682920f 0x123a472c8f50d29)) (q (w 0xefc46f48f5874e 0x242e3ae87229213 0x243631e85a10eb6 0x7ca337c65f0cdd) (w 0x23ac391490f82e2 0x244e12d82e69223 0x197448ac7650c79 0x6d40fa49178cda)))) (q (q (q (w 0x19c43a686909233 0xa22126c159049a 0xbe419a4691854e 0x247613e85fa9237) (w 0x18fc2ee82fd0c45 0x83c28b859c923f 0x1824393859c9243 0x18fc2a7850b1247)) (q (w 0x239e17888e6924b 0x18ca493c27304c1 0x21b2494c1db03be 0x2422495c85f095a) (w 0x125424984d3087e 0x1afe39f86be925b 0x1296252834d0df6 0x1bee436830f10ad))) (q (q (w 0x1bec192831b1081 0x24be18d82e88df7 0x1b4a498c7eb001d 0x8cc1a049338e56) (w 0x1b5637f86d4926b 0x196434c49378d16 0x1bb63ae86ec8cb3 0x1a9249cc65d0d55)) (q (w 0x24f6333893b8eaa 0x3a49cc9390de9 0x1bb43a847ef8fde 0x24fe404800e8ddb) (w 0x3a3f1c7e3001d 0x78419547df8fbe 0x1b124a0c33d0682 0x19ec1a689438caa))))) (q (q (q (q (w 0x12ac1fe8354928b 0x25263b0863c928f 0x252e25d84b706a9 0xc8c31b81e5067d) (w 0x12cc1cf8494929b 0x2546256892c929f 0x7dc4a9c65b0d11 0x216c2c4880e92ab)) (q (w 0x25661fd835492af 0x1334450495b90b6 0x257e266888092bb 0x257a4b0c4cd10b9) (w 0x1d7434a495f899e 0x259611d82d692c7 0x123a4b3c65d0d39 0x25a625684d31212))) (q (q (w 0x1b824b5c7470dc9 0x1964334496d8eba 0x17dc1e3863092df 0x197c396497186aa) (w 0x1f6c007472d8b42 0x1a2439587628fb7 0x25ce0fb86898c7a 0x7dc4bac65f0d19)) (q (w 0x25ac36849778dd6 0x25e610f833e8da3 0xa9c44f497b8646 0xd524bec85d105e) (w 0x1d543a9497f8966 0x260e32e866c9303 0x20944c2c21f02cd 0x197434549879012)))) (q (q (q (w 0x209232ec66d03ee 0x59a336c9870446 0x1aec1a647eb8fd6 0x20264048166930f) (w 0x19560ac86550cf5 0xb9a33dc2231309 0x2616186833b03b2 0xa724c4c31105d1)) (q (w 0x1a5a4c5c15102aa 0xa3c16b898d9276 0x26462f185c6931f 0x252a4c9c75d0d9d) (w 0x1d5437749958812 0x21aa4ccc6e3132f 0x227a4cdc6430c7e 0xffc469499d8c8e))) (q (q (w 0x1924435499f9122 0x238434c49a18c8a 0x23861e084d28d33 0xc8c4d1c22d067d) (w 0x1ec432087aa934b 0x5440aa8296934f 0x26ae26688149353 0x19ec0ff8275052d)) (q (w 0x133c409467b9352 0x133426488929353 0x26be1d4848e935b 0x26c646084171149) (w 0x26ce42f841710d1 0xc163db83051049 0x13e24dac4c91159 0x133c44749b78a16)))))) (q (q (q (q (q (w 0x26ee266889e9373 0x3a4dec7d7001d 0x44405e498b9316 0x3a05ec0a9089e) (w 0x5440c341118fce 0x213407087c88fcf 0x270637f8764937f 0x270e185825105cd)) (q (w 0x1c4a4e2c65b0e51 0x27263a089c78eba 0x272e2cd87270c11 0x273618081b505b1) (w 0x273e0b08165058d 0x1a9c399c7470e65 0x13c029809293a3 0x1c4e4858712809f))) (q (q (w 0xeba397c75d0e5d 0x274e24984970782 0x22924eac36d0061 0x1d424ebc83102e2) (w 0x1cbc39149d9938e 0x277613c832a93b7 0x272a4efc7410c11 0x272e31d854f0a16)) (q (w 0x2786139827905d1 0x72a4f1c69903f1 0x279617482ef03b6 0x19c44f3c74d0c95) (w 0x6dc4f4c1590002 0x1d5439849eb835e 0x27be397874093db 0x21924f8c1b503f1)))) (q (q (q (w 0x24f9c8cb054e 0xa2a325c64d0c96 0x1d0411d86610d2a 0x1a564c087248c9b) (w 0x1822392c5d30b71 0x1a12472c28d11ca 0x27de35289f58eaa 0xa9615282a70f5d)) (q (w 0x27e6119832b0675 0x27ee42a81b51045 0xb6a4fec1710519 0x5c40fc49ff848e) (w 0x197e32f86ac9403 0x13ea501c5d30c49 0x55c2714a0582e2 0x281e47f875089c7))) (q (q (w 0x188a504c65b0d35 0x142c4ef4a0b8a9a 0x2836285860893bf 0x18c2367c90b0d9d) (w 0xab43cf490b8ba2 0x17441788634941f 0x284e4c682889423 0x182250ac2ad0f41)) (q (w 0x12c44bf4a1791da 0x17da4bfc48f0963 0x27d43984a198892 0x242e2a6890a8e63) (w 0x124a50dc48905d5 0x263416a4a1d8202 0x28863958718943f 0x28243854a238d52))))) (q (q (q (q (w 0x18c413f85f69413 0x91c16b4a258c6e 0x28a60da853a944f 0x6d429d8a2305b1) (w 0x28ae3aa87149447 0x17443194a2d8d2e 0xaf419d4a2f8a9a 0x28ce11880929463)) (q (w 0x18da2d5c5ab0ae5 0x197c16a4a358a9a 0x244648881f4946f 0xa2238ac9f50e29) (w 0x113431b49f582e2 0x1b2e3a686ca9473 0x251a51dc5d31121 0x54c4f249478952))) (q (q (w 0x26a51ec2ef13cb 0xc4431a4a3f8712 0x207c10887869483 0x2832521c1eb0426) (w 0x153c3134a0d8c76 0x291e156886a948b 0x11941b5846706a9 0x11941bf837286d7)) (q (w 0x2926267885a86e7 0x256a525c4c910bd 0x153c2cf495b8706 0x293e3a38708949b) (w 0xd52528c46b06a9 0x12ac2474a538956 0x295e223835494ab 0x2966013802f07d1)))) (q (q (q (w 0xd5252dc3c10925 0x119c5284a5d8892 0x297e1b6846494a3 0xd52530c69903e5) (w 0x27bc3034a6388e6 0xe7c528896094cb 0x5841644a679496 0x29265338a4894d3)) (q (w 0x16e24adc4cf12b5 0x299e2e9860713de 0x29ae2a5857f09c5 0x123c20f895b09a5) (w 0x256e52589611492 0x256c52884ab1495 0x13c429c495b92c2 0x1a1438c859d03e6))) (q (q (w 0x198432b865b0e46 0xb6435186a50d52 0x6d431d83010a9e 0x196e2548a528caf) (w 0x2942330c5d30c0d 0x8ec17746a38956 0x218c26b88648e33 0x29264c6828a92c3)) (q (w 0x124a525c39f14a1 0x1642474a538d46 0x258c3914a6d94a6 0x2826504828c94df) (w 0x1672538ca210a75 0xff44ac4a7389e2 0x29d64a981f492b3 0x1f9a346c72d0d19))))))) (q (q (q (q (q (q (w 0xa74396c2990332 0x1e4e3c9800e94ef 0x292253cc2070681 0xcfa4ffc9ff048e) (w 0x8e4524c34104f2 0xa3253dc16302ca 0x279c35d4a7d8d32 0xcf235dc34d0002)) (q (w 0x279e493826104ea 0x29fe2c3858309c1 0x2a0611e824513d1 0x18b4541c27f0bf5) (w 0x9d453f85c6950b 0x56c0074a8794f6 0x2a260ce82c682b7 0xd52545c33f067a))) (q (q (w 0xd4c23a4a8d8812 0x18c2548c34f151f 0x2a4e1aa84490ae6 0x16041d883e311c1) (w 0x2a5648484d291c3 0xcf254bc25b05dd 0xc341754a99857a 0x25164a281589537)) (q (w 0x2a761a081e10679 0x18c254fc38309a5 0x168c1aa8aa18892 0x132c40a45a38806) (w 0x178c3184aa39026 0x2a9e32f82d6954b 0x2aa644980e70f85 0x2aae40a84c5102d)))) (q (q (q (w 0xdc201bc03706a9 0x96c14e4aad86fe 0x2ac622685c4955f 0x125a559c4ad0c69) (w 0x96c2e74a5b94b6 0x2ade20284d2956b 0x2ae631e88f90c0d 0x265c3af4abb8ba6)) (q (w 0x18f455fc47f157b 0xe3c1ca86ba9583 0x2b1626f85c49587 0x124c2478059075d) (w 0x9dc2e085f6958f 0x15d61e585749593 0xea565c54f0a6d 0x1b621c0c0230702))) (q (q (w 0xfe61fc834d0d7e 0x33435fc4130d75 0x1afa36cc45908aa 0x143c0ba46bf8832) (w 0x18f2566c4fb09ea 0x2b463958acf8ec6 0x19f45668ad38e16 0x34400086510dfa)) (q (w 0x3341ca835f099e 0x5428686bf08b6 0x1b4c27d84f507be 0x1d1c39586e50e12) (w 0xd7c26787610ec6 0x298a33ec38f072a 0x100c5464a6388e2 0xe4c0718482951b))))) (q (q (q (q (w 0x9dc13f82e6959b 0x1da409b878e95ab 0x25c00f803a95af 0x1bfc39b401f8136) (w 0x171a56cc6f50b6a 0x259c3744adb84b6 0x209256ec28b12cf 0x191431f881f0ac2)) (q (w 0x2b860e28a9695bf 0x1f9a571c2310681 0xc9419e4ae5832e 0x2ba63af863c95cf) (w 0x2bb63a98aeb8eaa 0x27043744aef8c46 0x2bc622c89c18c7a 0x1d7a579c0c50f29))) (q (q (w 0x18823a9c7530eaa 0x1b141a64af595da 0x2bde0d183408d8b 0x1d1c3728af308b1) (w 0x13d2579c63d0ec2 0x2b4e40f850b15a6 0x2be640582ad0f29 0x1ba257dc53f0b89)) (q (w 0x34c5784afd8dfe 0x18f43a9862695ff 0x2c062248afa8ea7 0x18f416d865f0ecd) (w 0x1a7e35c869e9607 0x2c1631e828b0ece 0x1eda583c0c9055a 0xc043a94b098602)))) (q (q (q (w 0x2c3629f85ce9617 0xb5a587c35f1025 0xa7c1a04b118602 0x2c560d283409627) (w 0x166c394cad10e51 0x2c66119833e962f 0x166c58dc3eb09a5 0x1b86370875d0e46)) (q (w 0x2bca58ec69f051d 0x17ec236881506be 0x131c412864104ee 0x204c40d881f15f6) (w 0xd542b285630b02 0xac3f34af39602 0x2c3257dc2970532 0x3c45814af395e6))) (q (q (w 0x2bcc2478816961b 0x2c041aa83cb0786 0x190431e4af38afe 0x115437486ff0eca) (w 0x20542088565104a 0x160458785811546 0x11b440f8a63102a 0x298a374c81b15e6)) (q (w 0x18222b1c6e90ac6 0x1d9615686e9920a 0x166c1f98ab70ee1 0x18f43ad875d0e46) (w 0x142c2138817098e 0x204c23a8b019046 0x2b7c579854d0b02 0x207c1e583531046)))))) (q (q (q (q (q (w 0x1152587c81b0ac6 0x1604409835f0dc2 0x2aac40a881f0a16 0xd5421284210882) (w 0x2bcc208854d161e 0x206c2b1882315be 0x142c27a45638aee 0x2b7e15e82968dc3)) (q (w 0x171a579c9c108a9 0x1a92587c5e704aa 0x2bae16c86a595d6 0xa6a2b1c57f0ac5) (w 0x3c416d4b1f857e 0x20944a58aa49643 0xd7c57f4b238c82 0x202c40a8b259036))) (q (q (w 0x11b42c08aa31026 0x2c9e2b1881f1646 0x205c52ac3a314a9 0x2cae0cd85289653) (w 0x1b6456180ef0905 0x116420c841301a2 0x1d7c3aa86ef08aa 0xfc43b087470dca)) (q (w 0xecc40c87d51022 0x1b6640d835f103e 0x8ec40681ab1641 0x13542e78ab50a96) (w 0x1b641ed838d0cfa 0xa0440c87d51022 0x1d9c35c86ad06be 0x18f43b1872b0da6)))) (q (q (q (w 0x158c40f8b231036 0x1b6603687708cfb 0x2c6c1ed847908a9 0x1b94369867d0932) (w 0x1d843b187470e56 0x158c40f8b230c7a 0x2c9c1aa881b06be 0x20542c088131546)) (q (w 0x19f61aa8b2908da 0xd32372c0f10905 0x132431e46c38d86 0x1d8c47c86088ec7) (w 0x13542e248f9855a 0x1c2447784f50ba2 0x1d843ae87470e82 0x2c9e28586450eb6))) (q (q (w 0x17142e782770bf5 0x2c9e593863c965b 0x206c40f88230c8a 0xd344a1867e965f) (w 0x176c15a81751287 0x1c24477860909ee 0x1d843ae87470e82 0x204447c87630eb6)) (q (w 0x142c32288190faa 0x185459684d51046 0x131c597835b06c6 0x1e54594881b103e) (w 0xd541d985811026 0x2414301435b8cfa 0x17442c08813098e 0x19142b1894b0c62))))) (q (q (q (q (w 0x207c33e88230a16 0xd8e1ad88251036 0x205a33ec3a312fd 0xd6c412867d06c6) (w 0x1bd21adc57706aa 0xd4c53143638dfe 0x125a37ac35b0cfb 0x34c14546ff8206)) (q (w 0x1d1e483881e8e13 0x206a3b0cad31035 0x119c1ad47478e8e 0x207c1af8b268ec7) (w 0x206c2c085771026 0x1bd44118763102a 0x20541af8ad28ec7 0x119c55149059036))) (q (q (w 0x1d8e1ad87630b02 0x207a569c6a505ad 0x18c2593c81b0dc2 0x20942f48b29896e) (w 0xbc419d4b2f8c7e 0x208c59787629663 0xd6e2b1835b0dea 0x1202369cad10da5)) (q (w 0x39c37ac63d157a 0x2af622384d28ec7 0x18c2568c30f05d1 0xd7c3b04b2f9296) (w 0x2cce1af83da8ec3 0x24121adc57f06b5 0x204c40b84c70aee 0x38c24049058b02)))) (q (q (q (w 0x18f43af87550dde 0x1d7e14c880a8ddf 0x1d04304829f055a 0x1e5431e875b0eba) (w 0x205c263890508be 0x170c26a85811026 0x16f459788250c82 0x207c285856306b6)) (q (w 0x1152482c81b0aee 0x2c9c385872b0dce 0x109c40a8aa306be 0x204c40d8411120a) (w 0x15dc1ad84d50b02 0x2a8c1af8af28e17 0x208c236872b902a 0x2cbc41286410e16))) (q (q (w 0xd6c20885630b7a 0x207c2c088131036 0x10fc1ad45bd8aee 0xa740cc81868e17) (w 0x131c59241878532 0x61c40585811026 0x10c400280b1016e 0x205c1ad87d70e16)) (q (w 0x187455f4187902a 0x104458087470c7a 0x206c40f8823098e 0x2cbc2e887468e17) (w 0x11b4411870b104a 0x158c2a5838d0782 0x205c26385bd0aee 0x10841aa85811026)))))))) (q (q (q (q (q (q (q (w 0x1bba385c35b030e 0x12f43db84990822 0x131c0c3842106aa 0xd6c2c08813102e) (w 0xb5430f859a8faf 0x96c3b8880d07e6 0x1824156880b156e 0x1ae439187410d5a)) (q (w 0x1d1c3ad87670eba 0x208c28587950c7a 0x1704597846d104a 0x131c40f881b0476) (w 0x6ac2108355102e 0x1d6e3a388228d5b 0x1ab42e385d108da 0x131c0c3870b0fae))) (q (q (w 0x15dc1ad8563102e 0x61e2de85811026 0x16f614c802b052d 0x10440c384270e55) (w 0x1604409881b06b6 0x2c8c3228822830f 0x15dc40f81870d5b 0x55c27041878ac6)) (q (w 0x99e0aa826689c3 0x992272c15709c9 0x54c0e3426582aa 0x7260a981c8838f) (w 0x6220e5c1530395 0x554131418982a2 0x9860aa826084c7 0x29fa2b1c155124d)))) (q (q (q (w 0x1134542470b82ae 0x1d7632288ee8e57 0xda22efc4ed0bbd 0xd1c1ce4369868a) (w 0xe6e1a3839a873b 0x14620dcc14b0371 0x13b42f0451989d2 0x93e0a6824e8bc3)) (q (w 0x157a0bac14902e9 0xd2420e455f89d6 0x5de0a48176883b 0x136a1b3c34506cd) (w 0x53c26c44db829e 0x13760a784dc89b3 0x23f23ebc6451241 0x5544f348ef8c8a))) (q (q (w 0x9360a6824c91fb 0x2b0a482c14b13d5 0x13442d14921868e 0x1afe1a486be8b47) (w 0x2493c15f150d 0x194c00046518ca2 0x632780008ca7 0x29a00ec6630039)) (q (w 0x19c40ac40a78cca 0x198e33981588c9f 0x562332c67502b1 0x19e40ac46718cee) (w 0x19ce35e834c82b3 0x18f21a6c6c10699 0x1d54053463d8ece 0x7635c801c814f))))) (q (q (q (q (w 0x233ac74d0e01 0x1d3c33140018e9e 0x19ce3a786728cc7 0x19c2332c73f0cc9) (w 0x1c841a646718e42 0x19de37e86dc869b 0x1b0a328c6fd0ca1 0x1acc33f46798dfa)) (q (w 0x194e35986528cff 0x3a0a8c151001d 0x55c007415f82be 0x54e0a9800e82af) (w 0x3a0aac155001d 0x1f94007415d82ba 0x1ae63f8800e8d67 0x3a35ec7f5001d))) (q (q (w 0x1ff400746c19002 0x1b763da800e8d87 0x3a37ec805001d 0x1dbc00747018ff2) (w 0x1e0038166801f 0x59a005c00b02cd 0xd2c26d400d801a 0x13661a584d882cf)) (q (w 0x59a26dc34b09b9 0x139c26c416789ce 0x136e27384da89b3 0x16aa26ec4431591) (w 0x190c48d45ab878e 0x19ee19b867a8e43 0x2bfa204c4090b45 0x9fc49345a3899a)))) (q (q (q (w 0x116c09683e08e7f 0x265c4b58933090a 0x1d365748949159e 0x2cca0c3c57f030d) (w 0x17123a7c8130726 0x61c27087558892 0x153c59788248ecf 0x2074285859b0a9a)) (q (w 0x10fc3b3476f830e 0xafc405476786aa 0x1f960738b108f6b 0x1fc60c384e10b89) (w 0x188c198c3310c09 0x27144c087410b3a 0x1fd65678ae911e6 0x5523fcc0b70b8d))) (q (q (w 0x10c23fec00b000e 0x20062e287f98ff2 0xfac201876f103d 0x1f943db84bd09a6) (w 0x2b3c57489c51276 0xab40618b048edf 0x246e2648816900b 0x8ec12d88051015)) (q (w 0x249e1e384d2900b 0x1dbc41284bb165e 0x1e5448d8805101a 0x13842e3823b102e) (w 0x208c40d8767030e 0xfac1fd874e8edf 0x1f943db84bd09a6 0x2b3c57489331276)))))) (q (q (q (q (q (w 0x20164cb8ae88e9f 0x202a4f3c3931581 0x2bf422b80c914ee 0x1405880b7122a) (w 0x205455584310f2a 0x1dbc3f8841108da 0x2cba3b7c76706a6 0x1914412881f0ad6)) (q (w 0x11b43fc47f18c7e 0x1dbc2e287f11046 0x61c3b3835309c2 0x1d1c26388128edf) (w 0x12ec269840307f6 0x1d9c1a984e1165a 0x1dbc41185d1030e 0x144c4a247f1902e))) (q (q (w 0x155c29b47f98a22 0x19e435f81590732 0xa840b984f306ba 0xa3c22c8413031e) (w 0x202c0648457160a 0x28ac57e869f04b6 0x2ba448a863d101a 0x205455587950e9e)) (q (w 0x20642e7823b08da 0x206c27087d51022 0x207440b87670766 0x1fc42f18825030e) (w 0x2c2431244f38ede 0x1fc602b81ca8e9f 0x27ae00280b114ed 0x29fe00480b51479)))) (q (q (q (w 0x239e31288e70901 0xa62542c7290b3d 0x11d414f8af908be 0x208c47987410c0e) (w 0x205c3b383530992 0x1dbc27985c10ba2 0x3244f5880a950f 0x1e5448a8afd08ae)) (q (w 0x11b440a8aab0862 0x13cc20885c1150e 0x13ce3b7876706a6 0x12ec543c40309a5) (w 0x18fc3228825103e 0x2afe3b38aab9046 0x16b454e82330ff9 0x100c1e5860b0c1e))) (q (q (w 0x13842e7825f09a6 0x1d9c20185e7030e 0x12f430789409583 0x134c4128643101e) (w 0x207c40784031582 0x178c41286410c86 0x2afe3b38abf0bce 0x32560c6510d25)) (q (w 0x10c454e8ac38466 0x182c236860f0b5a 0x134c20183530796 0x190c40f880f0806) (w 0x179c2f188250c82 0x1dbc2798abf1556 0xefc26944f38ece 0x115a3b7c4ab091e))))) (q (q (q (q (w 0x26ac555c9c1018a 0x104421388150f2a 0x1dbe3b384f30ede 0xf1c20186ad103d) (w 0x12ac3b784d3157f 0x2ac2279c76709e6 0x110c2e747678882 0x18fc411476f8b8e)) (q (w 0x2ac62f485e5104a 0x2b2648a83631599 0x207a579c5851025 0x20945658af98af2) (w 0x288429b854d1652 0x11241c984d5159e 0x20741e98ac7102e 0x61c2798355088e))) (q (q (w 0x2b2c5108ace95ff 0x2bca580c81d103e 0xd543aa84f315fe 0x18d40f485728eab) (w 0x1d52584cb2915ff 0x205a3aac355087e 0x2a8c2638421158e 0x111c3aa85851026)) (q (w 0x1d561aa84f3030e 0x39c31386ed0905 0x1aea376c3010942 0xcfa551c36106b2) (w 0x1b641ee4b118642 0x2b3236cc3eb081a 0x2c42184b238942 0xcfc11587f0964b)))) (q (q (q (w 0x1c12593c2e705d2 0xf72594c1670ca6 0x2ada369c06d0da6 0x1b4c3b84b33897a) (w 0x1edc25e8b1b1666 0x20741c98795026a 0xcf417886268da7 0x2c14574829f1302)) (q (w 0x8ec12d880b0192 0x61c3698754966b 0x26f2369c4f315e6 0x26f6005800d000e) (w 0x1dc2579c4110b91 0x2ce63ca8b378276 0x1eda59dc9271549 0x1d4a59ec325026a))) (q (q (w 0x1d4e40e881f0a9e 0x1eda59fc8050905 0x18da5a0c0ff026e 0xa7c5984b438622) (w 0x1b142ed8ab90c46 0x85c0c985150caa 0x247c2cf859b040e 0x1c8c57489810a9e)) (q (w 0x145c126421791e6 0x180c14280a104d6 0x23cc3a084571572 0x6c4598c91515fa) (w 0x174417882d905ae 0x85c4128b2f0c6e 0x2d044068ae91276 0x16bc3ea88111032))))))) (q (q (q (q (q (q (w 0x12ac1d98187103a 0x37c3aa86d3102e 0x3fc09c87b68363 0x2cc416b4217901e) (w 0x2cbc31b85d105e2 0x167c2a78553104a 0x2ba4479893b0e46 0x6c446d8217101a)) (q (w 0x61c40e85af1032 0x1d5436988170956 0x2a120d8c0df0ee2 0x6c440a42178a9e) (w 0x125440f8411084e 0xefc1e38403091e 0x205c25583eb080a 0x6c641187550da6))) (q (q (w 0x134a542c41108ad 0x1b4c40b8b318956 0xd020d8c1b10eaa 0x115c3ca80c90f6a) (w 0x1c8c57e859f040e 0xa5a3dac8f3122a 0x153c3da4b41832e 0x100c247881f0822)) (q (w 0x12ac40e83eb077e 0x1e523dac4ab09a6 0x1dc62028771028e 0x279612d89e5152d) (w 0x1ed440787711661 0xefc2474771904a 0x205459d87708f6b 0x205c25581b108da)))) (q (q (q (w 0x61e3aa81870da6 0x26a20d8c36f08c9 0x26ac213848f073e 0x1d540c3891b0956) (w 0x18fc2388822830f 0x203c59e87948da7 0x18d423888230c8e 0x1b4c4128ab1088e)) (q (w 0x134a369c18706aa 0x1ab457c475587fe 0x61c36984f30796 0x61c3698abf09a6) (w 0x13ce178833e830f 0x2b2440e46ad840e 0x1dc657686248da7 0x1bba558c29f0679))) (q (q (w 0xd8c38646ef882e 0xe4c1af84f508fe 0x2afe1038b128e1b 0xcfa3b8c3010ee1) (w 0x2b2618781210122 0x2aea57cc29f0675 0x1e52589c80f0566 0x2aae40a84171556)) (q (w 0x61c410835508ce 0x1c4633c87109677 0x115429b8a210dcd 0x105c1c9835f09ae) (w 0x1d744e48aca967b 0x2bba4e4c5d309ae 0x1b5436c4aef8a9e 0x15fc3a346d9922a))))) (q (q (q (q (w 0x5c4f44b458ba6 0x92c12181cf0082 0xb641ee83db0a2e 0x1b542cd859f05ae) (w 0x18f448a87230cbe 0xc442a6880d11e6 0x2094559863105e2 0x1f544088819168a)) (q (w 0x4f44078b1b103e 0x123c1c68813158e 0x2cda125c49301be 0x92e12584d30802) (w 0xe3440986d909a5 0x92c3aa86d9891e 0x205c21f84490f2a 0x208c52b83551676))) (q (q (w 0x26aa59bc1871042 0x2cde1aa8b3708ce 0x251259dc2f10c49 0x16822aec55d0ab6) (w 0xa7c3008341040e 0xcf40f082388c03 0x18043044b478682 0x1d0430187230e82)) (q (w 0x2d26178833c8c03 0xc3419f4b4b8c46 0x11c459b4b4d845a 0x2bfc3184b4f86aa) (w 0x123a2f6c5ed15ff 0x12025a8c411071a 0x27aa5a9c0e30942 0x8ec17449eb816e)))) (q (q (q (w 0x2b6423f4b5581be 0x2d5e103833e95b3 0x203a014c02908c9 0xa7c15986251692) (w 0x174c5748abb1302 0x2d2a5acc4990f2a 0x2c4c5a2881d0a9e 0x2aec4c0829f0f2a)) (q (w 0x134c201881f15d2 0x20845a78b590ba6 0x249a589c823030e 0xd4c5128b4f0976) (w 0x20945a784bb030e 0x11e42da4b139626 0x2a862238aa09697 0x26043104b59944a))) (q (q (w 0x2d762a7862096b7 0x177a5afc237067d 0x17122efc60904e2 0x180a5b0c5e90842) (w 0x17ac2e345df8bbe 0x10c009865296c7 0x10725b2c3df07b6 0x2d9e22a84590146)) (q (w 0x28c20e8b650dbd 0xd32051c45508b2 0x104436d835b06ee 0x204440c845516ce) (w 0x10442e2434d9042 0xa143af435b88ae 0xa7c05f85b90476 0x1b7e11b83408db7)))))) (q (q (q (q (q (w 0xf7c1ed80430739 0x1d7e06b81b0873b 0x2d961de83b70a6d 0x2d7236dc6db08ad) (w 0xeac24a4b678ba6 0xc441754b698206 0xbac13a826496d7 0x3ec1754b6d85de)) (q (w 0x10ca5b8c1c516df 0x29545b9c495016a 0x2dd61a984ab0746 0x208c36c824b0f29) (w 0x1dc43db4b7787a6 0x208c2e98499095e 0x1ccc36d8ab88ee3 0x2ddc208894912d6))) (q (q (w 0x2cdc1a885f30ee2 0x20842e9881516ea 0x134a3b8c823104a 0x2a7c5894b75951a) (w 0x1204167862496ef 0x1ccc4cb89810b72 0x2ddc24c894915d2 0x20543b88817082e)) (q (w 0x208c41288210ba6 0x10cc05a892c859f 0x2cdc56383510ee3 0x123a543c3d3150e) (w 0xefc07c83530866 0x2a7c269892d169e 0x153c31183010f6e 0x20842e98a87103e)))) (q (q (q (w 0x207457489811046 0x1264257874e950f 0x208c41085d3150e 0x12123a7cae91302) (w 0x205c20b839301e2 0x207457489970e9e 0x20944108815059e 0x37c4b242cf901a)) (q (w 0x1c823a7c4930b92 0x1812390c2190562 0x2a7c0c349658b26 0x2cde1a88b74950f) (w 0x13d411d853105a9 0x13841af85130b8e 0x1b1432a85791036 0x15542e885dd0bb6))) (q (q (w 0x260431386250aae 0x2524574865f149e 0x20642bb881d0c7a 0x205441187d51022) (w 0xc0424c818706ee 0xb3c54384af0f6e 0x206a298c80d104a 0x136c2bf85558ec2)) (q (w 0x156c2ed86790e06 0x2ba44c086270c4a 0x14c440f87530a5e 0x126425787b70602) (w 0x208c4088819150e 0x16bc4068815104a 0x14c6167818706ee 0x10442bc84e11659))))) (q (q (q (q (w 0x205c59b849913ce 0xb3c0c383510a62 0x2cb23b0c577103a 0x104422a4b778822) (w 0xd7c26a8b79965a 0x208c2bf881b0aaa 0xb3c0c38351102a 0x2dee3b0894912d6)) (q (w 0x2b2c24284d516ed 0x2dec40e80f10726 0x207c57489971456 0xd4429888170ec2) (w 0x209440682cf030e 0x14c65478b4e859f 0xd441e987710db1 0xcf414f8ab88db3))) (q (q (w 0xbc4182880f0ec3 0x1b6424c84af0c4a 0x14c441188210ba6 0xc165748981104a) (w 0x105c4f38499166d 0x15dc40e8305102e 0xc1641088150a62 0x2de236cc35f08a9)) (q (w 0x15e440d84e106be 0x20542bb894912d6 0xc16182818706a2 0x1e5436d84110495) (w 0x2524399896b1576 0x2072125c34f0ba6 0x92c24c8b67168a 0x20945748981103e)))) (q (q (q (w 0x1b6e05b8a7e8497 0x92e410824b1029 0x8ec54f849911cd 0x92c40b84170b72) (w 0x205429883510be6 0x265c4a48733059e 0x174c1828ae91302 0x92e41188251042)) (q (w 0x50c3db4531950e 0x260459d87608be7 0x7643f8476195d2 0xb9c19f877185d2) (w 0x1d4c2a782f1166a 0x28a3a9c81f103a 0x206c1af834d07da 0x1d842ed87530afe))) (q (q (w 0x20443ca85f3101e 0x205441288230faa 0x1b544a4896b059e 0x16bc182881f122a) (w 0x12bc23b84990496 0x19d40b340a38a62 0xc0c1c9864f1602 0x15742bf8627103a)) (q (w 0x145c2ee85db1036 0xacc3048ab90a16 0x1f5440888190f2a 0x252447488251046) (w 0x16bc40f8ae91302 0xc0e407818706ee 0x142c3a9857f1035 0x23a440f86090f2a))))))))) (q (q (q (q (q (q (q (q (w 0xc3c19e829f1292 0x205441288230606 0x130c24c8305059e 0x61c1a783510a62) (w 0x28e05188170496 0x157415882190669 0x189c31285dd0bb6 0xc340df82ea8433)) (q (w 0xb3e2338b748497 0x28e051846b1625 0xc0e1e383531449 0xc1654f84d3169e) (w 0x205c377846b1029 0x252c25f84ad0f6e 0x208405183050932 0xd362b58a24860b))) (q (q (w 0x2d4298c3af0929 0x17ce56384330012 0x1edc24c85770da5 0x2a7c2568817097e) (w 0x1bbe0518305030e 0xab4063867f02e9 0x13e422c8705056a 0x142c1af84db0c12)) (q (w 0x14bc2bf881b0aaa 0x25ac18285af1046 0x207c4a488e9149e 0x11ac40a87950da6) (w 0x205c25f87b70932 0xc140c38a9f095a 0xa5a051c6ef0146 0x1b2c4c3417584b6)))) (q (q (q (w 0xafc19d4305873a 0x15562b58630873b 0xa7414d827304cd 0x11bc23483548cff) (w 0x111c1e288de88d3 0x1b4e5b9848e8d97 0x1bbe2f782bb0c25 0x1d4e2b383190c6d)) (q (w 0xb9c17580b304c9 0x252439985b48ec3 0x203654a86d28f6f 0x205c53184ab08e2) (w 0xa72473c0a308da 0x9fc2fc498784b2 0xd441a98b4e94ff 0x1b6620b86d8950f))) (q (q (w 0x28c547c46d1555 0x1b62473c8e71042 0x6fc17349c19382 0x10b42e74aab84b6) (w 0x15bc11785ac9627 0x2cd60f486348adf 0x2cde1e583c3091d 0xba259dc1e30245)) (q (w 0x15b43194b4584b6 0x2dce186833a969f 0x61a5bbc25b15f5 0x28c4738b7988e6) (w 0x23d421f86d28147 0x2dee0d0852891cf 0x23d25bec1250901 0xe7c36948f5887e))))) (q (q (q (q (w 0x2e062b3863296ff 0x2dfa2f6c5ed06a9 0x15945124b8386a6 0x111c47a4b8586aa) (w 0x19ce33986c691eb 0x5b6289816d09ed 0x9325c3c5b10515 0xafc19e426b84d6)) (q (w 0x2e2e2e888009713 0xd6a542c0bf1509 0x1d1c48a85d115fa 0x17962f285c486b7) (w 0x20025c6c2331379 0x9d41304b8f89c2 0x1cee33c873a9723 0x1cda5c9c43f0869))) (q (q (w 0xd4c1a64b9595fa 0x2e5e0b3853c869b 0x1d6e2e885e30eb5 0x115a5ccc3530ae5) (w 0x105c22a4b9b882e 0x2e7e2e98746973b 0xb624efc8f313bd 0x12ac5bf49399272)) (q (w 0x175c06086ba96ff 0x16d422b801906ba 0x20543ca8417173a 0x1f54408881908da) (w 0x2bf439983990722 0x135c48a89491602 0x20742c2881b1042 0x28c409857b0b02)))) (q (q (q (w 0x1f5640b8b79104a 0x174c5b38b4b1601 0x205c2bd881f09ae 0x2ba44c089490e66) (w 0x161440d87d51046 0x28c4098581103a 0x2e2c3a34819904a 0x13842bd8a8708d6)) (q (w 0x28c40985810b0a 0x20840c387d51046 0x12ac36947479032 0x208a3eaca6308da) (w 0x1d1c54387d5173e 0x208426b8b01071a 0x160440e85851036 0x28c409857b104a))) (q (q (w 0x1e54062835a8e8f 0x11cc2358823102a 0x16042bd858509c2 0x1d1c0c380a31026) (w 0x1d1e4a58b8486b7 0x256440cc94b09a5 0xd6c0518813150e 0x2d2e11d82969603)) (q (w 0x105c15685bb1016 0x2c0423588150f2a 0x13dc3048169053e 0x1ccc47484d70a16) (w 0x252440e881b149e 0x2a3c41185810b0a 0x20840518813103e 0x11cc40c480b902e)))))) (q (q (q (q (q (w 0x2c064a5834c951f 0x28c409857b1015 0x13843ad88009017 0x204c23585810b0a) (w 0x61c1ad8a870146 0x28c409857b1016 0x202e25684d28eb7 0x2a1c4ac835b0eb6)) (q (w 0xd02051c0a31026 0x17ac319435b8342 0x1c6e36a871a8eb7 0x135c30b861b15b1) (w 0x20544108417167a 0x208c239846d030e 0x206c40e83930c7e 0x190440f85790aee))) (q (q (w 0x2a3c412461b8146 0x17fc56c4a878c36 0xe4c26b84170e1a 0x16b41168b8c8bff) (w 0x208440085eb0c52 0x11ac1c388150bfe 0x134c24c84b71296 0x15dc40d881d09c2)) (q (w 0x1914407881f0af2 0x209454388230c8e 0x205c40980a30c36 0x186e2388a8c8bff) (w 0x190431f881f1046 0x101459c470d8146 0x207c322882314c6 0x1c3441280a30812)))) (q (q (q (w 0x203e34f828c8e1b 0x207a2ffc70d0bfd 0x17fc320870d8af6 0x134a409c0a3104a) (w 0x298c4a5881787f6 0x17fc40ec4731037 0x191438648139026 0x17fc05188131046)) (q (w 0xd5421f8ac68bff 0x2a9a386c56b0ac2 0x2dd239cc739048e 0x298c23888138956) (w 0x18fc40f8823150f 0x1c345ac4aa78c82 0x2092386c4ad030e 0x17fc0518aa71016))) (q (q (w 0x11c41df86d295b3 0x207a59cca6308da 0x2ce4411870d0c8a 0x12b456c8383030e) (w 0x17fc0518aa7104a 0x2a9e5988a628e1b 0xfec5314ad98bfe 0x2b663868ad91663)) (q (w 0x209440f84ad0ea9 0x2b64411863f0c8a 0x28e2ff80a30e1a 0x18ca2ffc27d0679) (w 0x11242fc470d83ca 0x157256cc613104b 0x120259cc5dd0bb6 0x2c40a84b7981ce))))) (q (q (q (q (w 0x7041754b858056 0x2e36159883c9717 0x189a4c9c99307bd 0x145c2ae4b9f8602) (w 0x2941264ba18a2a 0x3a407686529747 0x3ac0778650974b 0x12f425c8354974f)) (q (w 0x82410681589753 0xbac13a82ee841b 0x3400587da9757 0x2eb625b86368fb7) (w 0x1f6a5d7c0ff05d5 0x10fc2e247db800e 0x3143cb4bb18892 0x2ed621f84309767))) (q (q (w 0x123a1d3c3a711cd 0x2c92473c495016a 0x2a7c23a4b25887e 0x2ee612b82e6976f) (w 0x177a5ddc44908e9 0x100426945df8e76 0x2ef61158b108e77 0xe025dfc31d0679)) (q (w 0x67e04a8097033e 0xe06190831d0fb5 0x23ee30488fb09f1 0x2a609080a90245) (w 0x26c0d3838b003d 0x95c2f385c6834f 0xbac05982e68717 0x2f0e10a81f49783)))) (q (q (q (w 0x29125e2c0e71399 0x281e18089cd140e 0x2f1e1b6808307d1 0x166a258c4b10925) (w 0x9dc13249db93b6 0x2f2e22384929793 0x27be3ae89ef0b69 0x13dc5e6c1ed0a71)) (q (w 0x27144808a210b3a 0x1a340fb4bcf8c76 0x29340da89108d1b 0x1d665e787589223) (w 0x2f2e52d8bcb06a9 0x5525e8c46506fe 0x9dc1304bd3815e 0x188a5eac5cf0b8a))) (q (q (w 0x10a41b94bd78aae 0x2f6e21385ce97b3 0x109c2e282770b9d 0x2f7413085ce97bb) (w 0x7045b64bdf884e 0x2f8e4fb82d897c3 0xb5a5f2c43f14bd 0x27dc16a4a139426)) (q (w 0x2f9e38a853a93ef 0x1a641474be983ea 0xa6234cc1711402 0x1f9c0b1819904ce) (w 0x135c2da4beb8cfe 0x27464e885b897db 0x16e25f7c2150ee9 0x6ac38c4bf1848e))))))) (q (q (q (q (q (q (w 0xd9a38cc1f3051e 0x16e2339c3450ce6 0x25d40f94bf393da 0x2fde123828897eb) (w 0x2dca5fcc68303e5 0x258c1444bfb845a 0x18b453f4bfd8d6a 0x12541e5854a94ff)) (q (w 0x9c33f4bff8746 0x27dc0fc4c0197d6 0x10cc220849493ef 0x5a45a54c038dfe) (w 0x25d432f81f305aa 0x301622084329697 0x301e11e82fd05a9 0x134a604c5710c6d))) (q (q (w 0x153c3114c0b9662 0xdd61bf8374981b 0x982607c4d70b6d 0xf0413a854b05ba) (w 0x30462b286310c66 0x18cc24382dd0a95 0x18bc50d44878c62 0x18d416f84949437)) (q (w 0x121c2a085431436 0xe1c40086130ac6 0x2dc608835508d2 0x2ec42f185c70b8a) (w 0x1ec035877a88d3 0x1506236895e890f 0x16822b1c35f07bd 0x1a240fc4a1b87e6)))) (q (q (q (w 0x25ce0b889728d13 0x2002608c0d308ad 0x12ac24a4c1388da 0x27d40514c158746) (w 0x2ec45538c1293eb 0x211407087c0954f 0x214407087cc982f 0x9840b281c69833)) (q (w 0x12542a5805705c6 0x13445318909078e 0x2ec42e385c5016e 0x2ec46098aa70b06) (w 0x2a9e32488d2838f 0x18f2609c6410b35 0x1ec42d4a37946e 0x2c00386c09837))) (q (q (w 0x88c10f8006983b 0x88c10f87fc983f 0x2c00387de9843 0x8142c381888fbf) (w 0x1f7e00687de8313 0xe4c52686cf07b9 0x11342fb4c2387e6 0x309e31b8c258c66)) (q (w 0x30a62e3876f1239 0x30ae431835f10b9 0x1d4a616c27905cd 0x309618c8567184a) (w 0x17da617c3190ec1 0x15f42b94a399472 0x18d431981cb0796 0x2cd43184c319252))))) (q (q (q (q (w 0x30b61398c2c966b 0x30ce0ce81990409 0x171a2faca390be9 0x1c140b34a398e16) (w 0x48a61bc655186b 0x30e625e84d30792 0x62261dc42b06e5 0x60414e41899866)) (q (w 0xb0c1628006987b 0x108e2118354987f 0x2232620c3c314a1 0x174c4644a3b9476) (w 0x1e342e987889887 0x15dc2bc84e0988b 0x31262f18632988f 0x20d2625c35f1059))) (q (q (w 0xf240324c4d89ae 0xcf2627c0930132 0xe3c35f4c518616 0xf2c2b9438f872a) (w 0x18d431981c318a7 0x315e13e8c2d18ab 0xc2c62ccc2d0679 0x2bce2e88af298b7)) (q (w 0x31761a783510985 0xb141a04c5f953e 0x18cc629863498c3 0x318e188833e98a7) (w 0x315e1858c570679 0x8940bd80810409 0x2ff65fe833482f7 0x3196202840b06a9)))) (q (q (q (w 0x2cae30983871655 0x142c2ce4825904a 0x2eba634c21318cf 0xc4419d4c6b8636) (w 0xd0e0cb834298db 0x412637c94b0c6d 0x15e42954c7180b2 0xb14636452b8b5a)) (q (w 0x31d61c9848298e7 0x2c5e320854f162d 0x18440d283870a59 0x7d401f82d88a5b) (w 0xfe0da88eb11fe 0x7da63bc1b50a71 0xafc14b4c79926e 0x15ec2c2852898f7))) (q (q (w 0x135c4818ace98fb 0x2cfe0738b3e9207 0xd0233dc67b0679 0x32061118c7f857a) (w 0x9dc2e080b704cd 0xd441a9840e9907 0x32161c988cc86a3 0xcea643c00b02a1)) (q (w 0x99a644c21f0646 0x322e14d8297015e 0xd4c25b85730c71 0x1341e780628c73) (w 0xf3e08f81230c6e 0x105c5cd8b950b75 0x2c0068700972b 0x30fe16282c3187e)))))) (q (q (q (q (q (w 0x3236119822d0fb5 0x1f6a647c0e10f71 0x24b2648c22b0462 0x4ec3cb4c93895e) (w 0x325e2338958992b 0x319411c4c9989a6 0x2ecc4174c9b951a 0x32762f883549767)) (q (w 0x2c922d5c1e50b55 0x113453f4b2588be 0x101e203856e94ff 0x29322b7c4c90dc9) (w 0x343fe46e58c82 0x280e31f8a028ffb 0x3042522c6411489 0x13145cd4a4d899a))) (q (q (w 0x304606b8c3c9737 0x2d4a566c4c71599 0x131c5914b538992 0x1b6626386d89647) (w 0x31a2612c1651849 0x131c4e04c3d8c8a 0x281e3208a069383 0x241a62bc16518ad)) (q (w 0x18fc55d49078c8a 0x1576275855c9577 0x2ce25d0c4e91741 0x13a43fc4b3989d6) (w 0x1f5623887d48ff3 0x18023a6c4cf0e99 0x18fc3fa46018c8a 0x36c00280dc8feb)))) (q (q (q (w 0x3762628b9c81b7 0x2f825b3c64516cd 0x131c4f34b9d8012 0x23e631f88f893cf) (w 0x244259ec4cb1679 0x273c5b949118c82 0x16424583b097c3 0x1dbc2fd85c68763)) (q (w 0xa6012802898d3 0x41264fc1810cfd 0x13da650c003000a 0xc7c19d4ca389ae) (w 0xae419d4ca58572 0x32a638284da994f 0x99e13380050fcd 0x1f9e448835f1189))) (q (q (w 0xa6c655c1831655 0x198c35082b6995b 0x198e24c8b1a856f 0x1a86462850b11b1) (w 0x1afa657c5050b8d 0x9fc3094cb186ba 0x230428588d49967 0x22f428588ca996b)) (q (w 0xca61948634996f 0x307c005800d0d79 0xae465cc223043e 0x3437e4cbb90c6) (w 0xafc65ec0070016 0x32fe0ce821f0572 0x189a660c3930909 0x2282661c6251672))))) (q (q (q (q (w 0x14f2662c89d0ba6 0x2b41744cc78726 0x332e3f882e89993 0x333618581651386) (w 0x30a2518c2331461 0x5fc2704ccf84b6 0x96c0ba8cd198d2 0x16d620b85b499a7)) (q (w 0x2d3e2b685f5169d 0x294266ac4ad0c6d 0x142c50d4cd7897a 0xfde1fb855c99b3) (w 0x5d266dc30702b1 0x307266ecb77032e 0x3437e893f0ba6 0x55a66fc0070016))) (q (q (w 0x3386003800b001a 0x542671c2510ff9 0x339e0058ce5801a 0x17e25b9c21f16e5) (w 0x174c46745f98886 0x12844564ce991a6 0x7ec19d4ceb8fa2 0x270e18589c303f7)) (q (w 0xcea676c39f14c5 0x41a677c2c50446 0x33c65e082eb00b2 0x1812679c4d70dc1) (w 0x109c2e24cf58a16 0x1bfa67cc5d119ef 0x1a5437246ff8756 0xc5c6714695948a)))) (q (q (q (w 0xb9267dc2ef05d6 0xbba172c30f01ee 0xac14c4cfd815a 0xa6267fc25b02ea) (w 0x3406015817d19c6 0x295a681c46d01b1 0x30921bfc46506fe 0x295e18681bf1226)) (q (w 0x314c6138b990bed 0x122e2458cf09733 0x1a52612c25905cd 0x794613469587e6) (w 0x35414c4cf19732 0xa6c0bf8ce29a0b 0x2bb45014d078532 0x2bcc3124aed8c7e))) (q (q (w 0x23cc1b187510902 0x1d446614af3922a 0xb1428f8ad89a13 0x142c3ac86229a17) (w 0x1d662a786410ba6 0x239615680c911c9 0x1e82686c2470515 0x34463518d0f899a)) (q (w 0x344668884c90f45 0x1e4a689c4cf0f3d 0x3456003800b001a 0x37c20889d105b5) (w 0x1c024e8c495091e 0x345e006800b000e 0x1a0e0fa86830669 0x3466006800702a5)))))))) (q (q (q (q (q (q (q (w 0xafc15e8ce118d1 0x2c00381109a37 0x5c44164d1d801a 0x3843e24d1f910e) (w 0x6d45f389189a43 0x16dc39881f297cf 0x348e4ba89188e63 0x7e427d83d70a79)) (q (w 0x1aa44a989011442 0x135c0b881b505aa 0x26f435e8d171a3a 0x15f42bc85770af6) (w 0xc443ef82f1048e 0x33843fe8991183a 0xc8c006800b000e 0x1f6a692c33d063e))) (q (q (w 0x1c0a88d25052e 0xc8c00587fd001a 0x1f2a692c33d063e 0x178c3094d2781c2) (w 0x34ae26b88a49a53 0x3182690c0f11a41 0x34966928d2d8466 0x5c463b8a2d0511)) (q (w 0xb9a516c24709ae 0x10ec3884d2f8622 0xdec0c985190772 0x13ec29e85bb0b6e) (w 0x6d451681f309ee 0x2884480895309ae 0xa2434b89ed0d36 0x30fa28cc171048e)))) (q (q (q (w 0x34bc3ef85190aee 0x1acc35e8991183a 0x16340aa81530d72 0xafc3ed829f0bfa) (w 0x349416182c519c2 0x349416282c3000e 0x349416182c50016 0x349416282c3001a)) (q (w 0x15f44de45198af2 0x349416282c30a32 0x34c06187a08a33 0x14664d285188d73) (w 0x1c46145898d05b5 0x26f641381b5106d 0x48c08f804d00c5 0x18e26783de809b))) (q (q (w 0x3a5d9c6b91765 0x1c35e4d258016 0xcf2698c00b001a 0xab43d44d33863e) (w 0x3460e4d359196 0x7d449b83dc983b 0x2fd65fa863c926f 0x2f42691cd230c79)) (q (w 0x19045674bd1884e 0xd7c03d83e09a6f 0x34ee069828c9a73 0xcd269eca610511) (w 0xd5c0184bf997f2 0x34f60b88d3c8063 0x34fe04f8245051d 0x13b40c7827102b1))))) (q (q (q (q (w 0x350e03886509a83 0x22f25f8c41717e1 0xf7c1ee835f0726 0x290c46d88669a8b) (w 0x20dc0b888bc91b7 0x2342521c1f71232 0x31da6a3c6490c8e 0x4f43d34d498a9e)) (q (w 0x3536113833e9a97 0x353e18681bd1225 0x72a6a8c25b0b91 0xcfa6a9c70b0a8e) (w 0x5945344d558456 0x19041f9821694d3 0x24e649c84829aaf 0x35662e985dd186d))) (q (q (w 0x5da362c5150d89 0x5de0f981f5002a 0x356e15582a30ca9 0x187e302861f0b39) (w 0x13da6aec13d0f41 0x14e26afc50b02e2 0x15e444b4d619442 0x10b42e44d6382e2)) (q (w 0x35766ae885c9acb 0x1f0a6b3c0ed0c95 0x358469b4d6981c2 0x27643114d6b8a9e) (w 0x10fc23a49d98a72 0x171c2e88ab89adb 0x19645d98d0c9adf 0x3c45694d718d4e)))) (q (q (q (w 0x286a6b9c893135a 0x1dbc2184d758436 0x14cc2414d778b9e 0x2ecc14645338c4e) (w 0x35ee19087ea9af3 0x37c0708c930f85 0x29246308d7a9afb 0xd4c5bf4d7f867e)) (q (w 0x36060b4820496ff 0x4ca6bdc31d1af5 0x1e826c1c2d9127a 0x89c6c2c77d0276) (w 0x36263858c689b0f 0x35f60788d7d1125 0x1f0c6bf86151b11 0x361c52487a1026a))) (q (q (w 0x4a45824d899aba 0x24ec44f82d70c7e 0x34343e186971afe 0x91c3d08bb3026a) (w 0xbc414f8d89113a 0x20bc6c3833f0682 0x34da094cd5d108e 0x33c3254d7f938a)) (q (w 0x87c13987ea9b13 0x362e19f833d0446 0x20bc6c6cbb30515 0xb5c35386591b1f) (w 0xd04178829f1afa 0x8ec4238d871b16 0x46a094cd5d0252 0x28bc2ce4d8b83c6)))))) (q (q (q (q (q (w 0x242c2ce4a2f8c0a 0x1782485c50b0c0a 0x12b44d645e18876 0x364e2388b749b23) (w 0x2446cac44b0245 0x18d26cbc4d318ca 0x91c5694d998bc6 0x361e6c38d5c9b37)) (q (w 0x367619d827d0c69 0x367e3e181350f41 0x1e8419281350f85 0xcfc6ae81291142) (w 0x1faa094cd5d1b0e 0x15e444d4d878646 0x288a6d1c8971b43 0x34fc5694da58726))) (q (q (w 0x34fe31e869f048a 0x193c38184db02d9 0x16b26d3c64b0ca2 0x287c1444da9834e) (w 0x27a615589e8943f 0xb4c09980cf1b4d 0xa8c4f44da7847a 0x369c1478289019e)) (q (w 0x24544c181711a7e 0x2524527863d0d3e 0x7ca151c1ad0366 0x5ac14449e996ae) (w 0x6d44f44b578556 0x91458149e985e2 0x5ac4f44d3f81d2 0x7e4096828e93d3)))) (q (q (q (w 0x36ae0da88989b4f 0x193c26d819309ed 0x1d4329864b0e0a 0x5c40f981f900e2) (w 0x7e414381329b5b 0x359e0748d66850f 0xbfc0b7816b0c9e 0x2c0c16a8c071b4e)) (q (w 0x18f432f869f12ea 0x36be2c0895e9b4f 0x227c31f893b15d2 0x2dd444d4db19142) (w 0x28042c288969b67 0xb646dac6a912a6 0x29142bd889a9b6f 0x1df420084d30932))) (q (q (w 0x36c444c8db700d6 0x24ec3a88ae912be 0x205441782d911fe 0x18fc4238d7d0252) (w 0xcf26d8c8a1113e 0x225c26f8db79852 0x2254438852f1b5a 0xbc42d788150fd2)) (q (w 0x34fc6d882fd05fe 0x293c31e8975105e 0x18fc581823b1292 0x35f409488a1113e) (w 0x2a0269fc8471aba 0xa1c038807513d2 0x260c4ba8d3f1132 0x21c448a863d1606))))) (q (q (q (q (w 0x205441787e9112a 0x227c31f8d7d0252 0x211c4508db105fe 0x244444c40719aba) (w 0x23d410a806b13d3 0x10044ac889b0efa 0x12bc26983eb07fe 0x1f0c038895f135a)) (q (w 0x20544238db10602 0x35ba038c8a10252 0x4cc44b828509be 0x1fa444a88710546) (w 0x260c0da88990b5e 0x18fc569823b122a 0x2a041558d78850b 0x2b4c142807503e2))) (q (q (w 0x20bc3f4889510e2 0x1a7c0d681b31afa 0x3622142c63f0c7a 0x7c414742a38196) (w 0x2d5c32782a30266 0x1a7c14282fd059a 0x21c448a863d1306 0x35f441787e9112a)) (q (w 0x36bc0d681b30c7e 0x227c03881b51132 0x211c09488a1102a 0x7e40b88da280e3) (w 0x1ec2bd8880850b 0x190444d82850557 0x1aa449d895315d2 0x260c4ba828685fb)))) (q (q (q (w 0x4ca143c9150c7a 0x34fe4c18b579766 0xa1c32082850d16 0x2ccc5314287905e) (w 0xa1c035877d1adf 0xb6c16c83010f86 0xa1e6be882f05fa 0x302c17ec4ab14c5)) (q (w 0x368e2578c0a9b13 0x36b64af8d891359 0x34fc48a4287850e 0x5bc0b58a809a7f) (w 0x226a6d8c1ad0366 0x34fc3208db98aee 0xa1c0da88991afa 0x205442388a100e2))) (q (q (w 0x16044404d3f8252 0x36bc69f4dbb80f6 0xa1c0da88991b76 0x4a4450881500e2) (w 0x36d416a4071908e 0x8544f44287848e 0x256444d877d11ea 0x134c1f583ff0802)) (q (w 0xa1c18087c3095e 0x4bc50a89fe850f 0x257c4d682870262 0x2254438863f1b4e) (w 0x227412388a10fd2 0x1aa44a98284850f 0x35f416d82ab105e 0xa1641782471136))))))) (q (q (q (q (q (q (w 0xa143208dad1b4d 0x22544388287113e 0x227412388a10fd2 0x2ac46864285905e) (w 0xbc44178bb3050f 0x19a449d865905ae 0x91c6be8b570cce 0x22644178dbb113a)) (q (w 0x36bc40a8285036a 0x1c414281b51132 0x35740948815108e 0xa1650a828c80e3) (w 0x28da4f4c2c30679 0x273c4ee49ff836a 0x194c654816c946f 0x298a0b6c2451502))) (q (q (w 0x8543724b57897a 0x36b65ab84d29a7f 0x13642db85e10b75 0x193c32a86750e7a) (w 0x1cf626f84688bc3 0x5c461e8a6f0d21 0x2986530869094df 0x224c29d84b51469)) (q (w 0xa1225ac0f5008e 0x5c416c81f9025a 0x36d62858db8850b 0x13da27cc01909f2) (w 0x356c38284db1b6a 0x6b40b684f9051a 0x21c444c82850366 0xa160b887e9112a)))) (q (q (q (w 0x368226dc31f1b0d 0x1c0c0b38c770aa6 0xc9425a86511502 0x15fc16c88991ad2) (w 0x225443882451b62 0x5bc44b85af0fd2 0x1d46a14d8782d6 0x7540d681f29a87)) (q (w 0x59c6a187029b6b 0x31dc0218b289b7b 0x7540eb89190a76 0x24642e8896483ab) (w 0xee402186330abe 0x59c63b853d0a9a 0x193c32a86750e3e 0x15fc44c81d51502))) (q (q (w 0x8f412282cd0506 0x18543f4889510e2 0x5ac0b7889705e2 0x17a431a42838b5e) (w 0x18142c9855e92cb 0x18cc32985d10e3e 0x14f42a683b9008e 0x1f0a1dcc61518ee)) (q (w 0xee2072c0e5096a 0x24640ea8653186a 0x21c4145812d013e 0x285417880e50fd2) (w 0x225c581857f1132 0x1a7c4ba8ae91456 0x16bc4a488e90c7a 0x7562bf889881cb))))) (q (q (q (q (w 0x225c14180e5036a 0x18f44ba8ae91456 0x3960b7894911d2 0xa32141c2131b71) (w 0x258c383816d09f2 0x2fe435a81b3035a 0x21c444c8283066a 0x5c432387e9112a)) (q (w 0x1fa44388d4282db 0xb64092828c8773 0x1a14343893b0cb2 0x2fe410683b91402) (w 0x8f4122816d036a 0x5c432387e9112a 0x287c1418daa82db 0x91c0b6420d97fa))) (q (q (w 0x5b60b88647041a 0x36ca106c2131b65 0x23ac47487231216 0x17a410681f30d0e) (w 0x91c166889d0c6a 0x12fc17881710c8e 0xa0e0b682f70f86 0x15342b08a6f1135)) (q (w 0x4bc50043b98c6e 0xee444c81b505b6 0x1a7c4a9893b0c7a 0xa0c348869b0d2e) (w 0xbc417b87c3097e 0x5b6323817102da 0x2fe4141c2131b41 0x191c2bf8899036a)))) (q (q (q (w 0x21744be816d112e 0x4a440a8071113e 0xe6a1dcc847105e 0x14f42ac847b07b2) (w 0x1c0c366816718ee 0xb6454086510ca6 0x23fc4e3803f11e6 0x91c19a86830d6a)) (q (w 0x15fc44c8283048a 0xee40b7816b1b62 0x191c3f4889510e2 0x21744be816d112e) (w 0x4a440a8071113e 0x225a01fc847105e 0xcd20eac16d03aa 0xb5447f86b50506))) (q (q (w 0x191c01f81d5036a 0x21744be816d112e 0x4a440a8071113e 0x225a01fc847105e) (w 0x25f40b682838afe 0x21740948815113e 0xe6e0388847105e 0x1a1c1dcc8e90c0d)) (q (w 0x836323820d03e6 0x31dc1dcc3b90e2d 0x193c33a816707b3 0xe6c44c820d02d6) (w 0x18d42a685d10bd2 0x91c166889d0c6e 0x5b432387e9112a 0x4a440a889f12fa)))))) (q (q (q (q (q (w 0xbcc17a82f1105e 0xfc17b87c3097e 0x836038885d108e 0x134a1cdcb1b0b3d) (w 0x226c3be847b881a 0x84653082130422 0x28ac04f84b50ca1 0x21c45748b051606)) (q (w 0x17441ec409f8fd2 0x59c31b86350a9a 0x14ea1ecc6470b5e 0x15344e8838d0772) (w 0x26b455986370ba2 0x191c1ec889d097e 0x227c25f81b502da 0x193c33a809f105e))) (q (q (w 0x8440b7816b02b2 0x12fc10681d5036a 0xbd417b82f30f86 0x25f4323803f05e2) (w 0x211c3f4889510ba 0x1c40948815105e 0x35f416c403f913e 0xa3204fc6851276)) (q (w 0x24ec34f82d9025a 0xa0a096cae90c7a 0x1a7c6bc416d82e2 0x20bc0b6863d03ab) (w 0x23fc383828482db 0x83612388eb12c6 0xa0c10687411419 0x22640b685771136)))) (q (q (q (w 0x2634146416d905e 0x4b4097813105b2 0x4b60da809f03f2 0x2ba449d8a2b1b0d) (w 0x4be0b88247113a 0x1e8439d813b0ef9 0x4bc098c95f1b22 0x4b6417816d025a)) (q (w 0x6d404f82ab03f1 0x226c2bb88991ac6 0x27e417812d0c8a 0x181a096c1d5105d) (w 0x18f44d68ab30ba2 0x4b6096874b025f 0x4b40b8813101c9 0x91c04f82f1113a))) (q (q (w 0x1ac418440e5905e 0x36d40fc81351a86 0x2ecc146869b12a6 0x20bc3f488710f42) (w 0x226c6b1832f0c2a 0x27c16680e50c8a 0x20bc122823d113e 0x257c48b8132813f)) (q (w 0x211c50a809e81cb 0x1c40948815105e 0x363201fc03f113e 0x20bc16a86a70cb2) (w 0xa0c0b88a12813f 0x27c0da88991afa 0x27e4178a15105e 0x258c34f8741025d))))) (q (q (q (q (w 0x27e04f82f11b1e 0x20bc6be8bb30e21 0x226c2bb8899036a 0x211c50a809f0c8a) (w 0x1c40948815105e 0x193a01fc03f113e 0x3940d981ad0546 0x1fa444a88711606)) (q (w 0x27e440807b12be 0x298a072c4bf1259 0x136c3f58c490ae2 0x982096c2c3058a) (w 0x264440085c5085a 0xc7c26d851f09c2 0x12ec5978d990aca 0x34a4531847308e2))) (q (q (w 0xfc03885e3025a 0x3644605412d9aba 0x91c5d98b0512be 0x302c4af412f905e) (w 0x35cc56984ad0263 0x5b66be882f048e 0x4ec3be8401151d 0x9bc3d082a9013e)) (q (w 0x20bc123812f02da 0x35c4513409f9afa 0x1f0a097c82f1afa 0xa7c3d0813515ce) (w 0x36ec6d5412f825e 0x260c49d813305b6 0x2ecc143869d0d2e 0x27c31d812f05e2)))) (q (q (q (w 0x27e41782471afa 0x4be2bf84e50a0d 0x3574096809f1139 0x4a440a8847007e) (w 0x6d416a403f80e2 0x27e12a8afa80e3 0xb6416a80a504d5 0x4b626b8d6a8253)) (q (w 0x5b659582771049 0x75613e82790c65 0x2dea106c4d70b75 0x14a2108cd29070e) (w 0x9ae3778261870e 0x314a142c25516c5 0x142c48642878bde 0x2ba4515853c8557))) (q (q (w 0x9e414b42cd89ae 0x12bc26942f384ea 0x142c1988c6685eb 0xe4c51443318c8e) (w 0xf66205894a8773 0x102e25c8a8d1b59 0x12d60da8be31231 0xaf46bd8d550fd5)) (q (w 0x13e601f8d5d0572 0xcf41a082311af5 0x2bea27ccd5d09f2 0x156615f851b0452) (w 0xaf43f584db1aa9 0xfe01f8d5d0572 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(14,130868802688602808906743815),(15,7674746351356946292876),(20,118211594018951),(24,6124994650490130194503),(27,954875282531164297),(31,9335016373884288114774),(38,66498447197157976588845200),(39,792727552393306248),(49,1504246261309030414),(56,11585037196439035723823),(79,73450729872625577655386280),(81,11677712430),(83,126033542186047456325828627),(84,990895282651816076),(94,121508115734677),(109,14362787991),(110,1540294300586926150),(114,139102919041178),(136,927821796849270862),(148,52174511276858908223245567086349860904),(150,37783175123059703584374826),(151,1089998668676251814),(152,136903963361375),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(172,14905419600110310195234),(173,92918531571846),(174,95117554827398),(175,99515601338502),(179,194621209362531),(182,623997044361407791257462661287),(186,1094477526137757862),(187,747804643539490373091471999016),(189,788223404620783751),(195,133604085973038),(196,55919534564749182701256838),(207,936858133631975564),(211,1049453074198962316),(216,1040449725516660871),(220,10994736881380184383498),(227,9187577560622870315190),(228,1053944579064430763),(229,1053937981860438154),(234,139104060121269),(253,7121289990348647784615),(262,13651108587333000773682),(264,76473745663680668939780273),(267,38690238422652149052342320),(268,34714232180086052712446159812967899255549509206050),(293,1058452027854921882),(294,282280554095039643588122443794),(295,11289920815357093109778),(304,131957033582760),(305,1089973376620331187),(306,1089971177462849682),(307,599232499111751435999570624679),(309,76473745650164369345388712),(321,129206978396246),(322,1139544311555612853),(323,76473745650166568704188588),(337,14351864157160289263626),(338,136343804387383),(341,38690090848697360352673840),(347,2028399433919380983149711151349784),(358,38689869460746878073782314),(359,16175038679),(370,7121285483450149871763),(377,103916131229862),(378,14698545309),(382,16711917787),(385,9335169527060293624013),(386,3724368744495445259213762556098501381221564482),(404,626471412470831097305934168220),(408,7627097171416228316220263823319101),(417,869298094524932263),(422,9335169527061703000269),(424,1080981022584717456),(429,128106058154153),(433,3514715),(435,12027664488512367419398),(436,12027736550504451858438),(437,968389382498779286),(441,8486470663288824971398),(442,126458200121478),(447,995413729243398294),(448,7121294492848293650486),(453,1121529913046163637),(455,2028466291749516073564784185065478),(461,13577794500544579862576),(462,1121502422705299632),(467,8929282598548832698575),(472,1053963822531436699),(476,109411771653779054783848495),(487,76472675504789025985822864),(492,139103053684881),(507,20771479616320842147974504603294384145),(508,247613398288011824690650169360),(515,1085495067303846033),(516,16980517073),(517,136905372704925),(526,12470512453668838203410),(529,968389932053233811),(564,9335174031210683580598),(573,16175038609),(579,113259361722383),(581,66800641758581733673107611),(594,247616118703174372530829410332),(600,1139531116342476954),(602,32340979549718945017839630),(620,194620672491619),(621,9335016377732847435862),(622,136355885244595),(624,15705358563),(625,16242229475),(626,16242262243),(633,12953452605),(636,963872585375948886),(652,139104932995265),(661,74962293209714411527602344),(662,16108036281),(664,70730278001249820706291850),(665,517286689427102108695301729244003095109658),(672,16711794783),(682,1139544862318362829),(684,616566985941803192001534238888),(686,2535581007851665260734022372622370),(689,100949106390486919353589774),(695,1558296054712582203),(698,1135037413930541228),(721,70374583222327),(725,130307833077937),(730,13651113095330339184727),(734,101167352135815),(751,511805950012342414503419297276739015213122),(752,4125806661722910743014263376384913609589063714),(754,1121529913046376658),(758,76473745650166570851860680),(761,599233709292125307270466224332),(762,9150688575525389566132),(764,1135041812513841332),(767,134703127953589),(768,15200986377992790671440),(781,16712081617),(783,62481180045575623294736281731837919280),(796,76473561182725833286451372),(798,28992077918),(805,14351864145614343323654),(806,1697955469567909910),(807,14315123789751604543522),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(811,20771479611374824904953459660200058906),(812,3449143),(813,14832853192),(814,1292559484488826894),(815,3547451),(816,13872528072909484089400),(817,761937),(818,14647165183078376472610),(822,9298028306845622304814),(823,3547423),(824,14794739135668052885538),(825,247614002861602096447494873094),(826,3187043),(827,3318099),(828,14942313105852063088706),(829,869295895434633391),(830,2040021),(831,8929061901822569136274),(836,4722789847075960176654),(838,316946806048744545341571121166),(842,309519165923766788373264859153),(844,31131869222130632009891854),(847,3547447),(848,9298276032309361516649),(849,14832853207),(850,21140340830),(854,12952510513),(857,80273610948675),(859,3547457),(860,14361747479),(861,2028448957264014187361744988487686),(862,1035908187906162790),(863,2028466291749516060052333485178886),(864,1089951383434608754),(865,1080944184179867760),(866,1010195646232350740450671951938),(869,1810641),(871,3023183),(872,2810191),(873,8929215044004330766538),(874,3514703),(876,12618090917005437362255),(877,1053958323832209555),(878,702641815480746012),(879,132504104665233),(880,13208413754460270772294),(882,13577366650333239574576),(884,576527279736995896),(886,316950432973840415854866948125),(890,4722789871818260496410),(893,851266649557827642),(894,1116972981198831736),(895,1058466323049701515),(896,1053922586415644778),(899,3383655),(900,1396163716999209010),(901,1859759),(902,1139544858761240749),(905,3023211),(906,2973999),(908,6288294749438710112992674367979542),(909,2974031),(912,96718677800186443045756969),(914,13651153631026661179442),(915,3088753),(916,24764219486),(917,136355885326525),(918,69519986937908557633470598),(919,3383667),(920,287236849347309189185243791398),(921,3449203),(924,13688002049638943612954),(925,14765645969),(926,9335174031210683621558),(927,8966198589848968142992),(930,13909421554458692288560),(931,9335169527061300281544),(934,38688983926947801589170246),(935,777500098112323837167787278395),(937,1139539913106481325),(938,16175038671),(940,20771641890461717504352015853178814511),(941,1139544312226742453),(942,1693419988130340967),(943,1040449725516931207),(944,8929070911221921120426),(945,38689094629935189986861085),(946,4722911475605470371865),(947,133605831188693),(951,133605831123122),(952,70729097265498520244568235),(969,80273610948632),(986,990912328639324365),(987,4722888963654916227154),(1002,136905439797450),(1003,13577348635934796931113),(1005,819754099772031030),(1007,837768498281513018),(1009,864771402066083904),(1010,11585118278274758623261),(1011,9298194954321929101383),(1013,963869287847886934),(1015,981864992377716826),(1016,1053937981860438171),(1018,309521584107542002496432750657),(1020,2454431560583041301546289728946210),(1022,98968060395688),(1024,9003105606939157643476),(1026,23287824478),(1028,1135006073687965820),(1029,16980336848),(1030,1089992070801309908),(1031,1950089428668301334),(1033,132505849725133),(1035,14765646029),(1036,16980246728),(1037,139104932716744),(1038,16980582607),(1133,8855301942176215605295),(1134,196819561537571),(1135,14228791500),(1136,119860660625546),(1137,2941231),(1138,38690090808156164995727385),(1139,120960977551507),(1140,3449209),(1141,3383599),(1142,3088687),(1143,4464634545523806453830),(1144,1035947773545725979),(1145,27717009502),(1146,129207314849999),(1147,13872528070710124879897),(1148,4612231011163011735577),(1149,38690090808164962095530022),(1150,869296994879168658),(1152,3481959),(1153,38689869460746878073749542),(1154,2170465435547780508135207559380998),(1155,544999334170386526),(1156,14228791499),(1159,11142297321521979711530),(1160,309519165923712734181814820878),(1161,1094478076094898346),(1162,28723642462),(1164,11142315338119512449038),(1165,119858445148206),(1166,1135043461982617785),(1167,14020088512500382261301),(1168,2028466290842674116885172300431366),(1169,38690090848700109802635312),(1170,37783396483988588098682928),(1171,15906603213),(1172,139104596893867),(1173,995401079087382592),(1174,14765744282),(1175,1139513522008596634),(1176,963850593868234838),(1177,3481935),(1178,132504104665257),(1179,232756908816962640674497576974),(1180,232760536037143348928926007322),(1181,3416379),(1182,2580767),(1183,1134987379708313724),(1184,9298028310144627409052),(1185,10884029409635961733186),(1186,2028448957264014187371642338213922),(1187,121510733422799),(1188,28186771550),(1189,16980353224),(1190,139102986444973),(1191,1139531116141191322),(1192,16980336794),(1193,3481903),(1194,1914056233065955342),(1195,105558351282222),(1196,14228791503),(1197,12885680192),(1198,138552827412575),(1199,14362984543),(1200,8634112159971199967296),(1202,1139544311153205436),(1203,2810167),(1204,139102919491794),(1205,3449175),(1206,3383639),(1207,2547999),(1208,626472622208433566263493066932),(1209,38689426680315922522431502),(1210,3547439),(1211,1544761063621574670),(1212,106115489980589),(1213,139101174358189),(1215,1139531116342493384),(1216,3416445),(1217,3514655),(1218,869297544769192109),(1219,842273746773524627),(1220,1139516821147631770),(1221,824241204979908742),(1222,2580791),(1223,18136064257745605194104854),(1224,1139547611231699122),(1225,15237433987234829746190),(1226,139104395960529),(1227,3416411),(1228,2842967),(1229,136352327803005),(1230,1117010363989803073),(1231,1135022013384884302),(1232,136352327802993),(1233,132504104698029),(1234,139104395731117),(1235,138554572283928),(1236,113261375381550),(1237,117659421892654),(1238,14631485535),(1239,990912328639307915),(1240,8929260079443331440723),(1241,8929206021953145167936),(1242,136354072559711),(1243,13208413754460270542886),(1244,136353267253343),(1245,136353804124255),(1246,8633913996085943459883),(1247,1035930179346415643),(1248,4722884453457749270607),(1249,58337570707452373950128295),(1250,3481969),(1252,37783396492999086157127754),(1253,309521583996834513707028054072),(1254,94905289007684416478355482),(1255,136351858475181),(1257,8634062630277010899082),(1258,64987400504012844940984455),(1259,8486484158686758821927),(1260,316950433269051380226706604074),(1261,13688060625574446301264),(1262,9298010295746184970396),(1263,4722911480553876996152),(1264,102816753819802),(1265,1400645325454360590),(1266,73450877460088965743984778),(1267,4722848418613416312911),(1268,136902151209141),(1269,1035943925054292115),(1270,3416435),(1271,36574286205943719618429010),(1272,11142315338119445266446),(1273,9150639008432972570679),(1274,93698170950993854387904562),(1275,18136064235225958058344462),(1276,5111763965556690314089785361506460),(1277,9150422825756194070571),(1278,11437445227251558113302),(1279,38689574254271261716135983),(1281,14020088512500852293692),(1282,13208332681418425950255),(1283,309519165923766777377276010522),(1284,1616823056242884630),(1285,14020592919508079771708),(1286,13872496541113814605880),(1287,927808048926761015),(1288,139102985822269),(1291,1364661063958462520),(1292,136355885498548),(1293,111225898279992691517685777),(1294,990912328639144083),(1296,3481963),(1297,32644945066126123295170586),(1298,9335169527061367455956),(1299,11585073225236054728730),(1301,3416427),(1302,284758853980834193189330411567),(1303,62481180355079673956030731645761290288),(1304,1085473625686335657),(1305,7121204400513036157064),(1306,139102986403949),(1307,76171477072064794515128476),(1308,134156727500975),(1309,9298248997517256466510),(1310,8633918497494601515146),(1311,936859235224002700),(1312,1139544860908855483),(1313,747786514375139103323181146126),(1314,14020088508102268911676),(1315,9150449786876590481433),(1316,12953493680),(1317,120410953343179),(1318,188022327492663),(1319,3449191),(1320,1761484),(1321,120410953367706),(1322,129207314825421),(1323,76473708734137883092770989),(1324,936862535503896711),(1325,120410617782426),(1326,16443343048),(1327,968389382498336903),(1329,2040012),(1330,1670905838619754552),(1331,38690238458685343312314418),(1332,136352328261805),(1333,1090000867967975594),(1334,990912328974876811),(1336,1914089222441615402),(1337,911162558709718156508953706535),(1338,1914056233065988110),(1339,8486326530506415587462),(1340,12953518129),(1341,1080970025589129360),(1342,1364621477110136854),(1343,134706416558269),(1344,16616688732438838669006218255830958086),(1345,1135043461982617789),(1346,1540347081171648599),(1347,16712081627),(1348,1116994424628740273),(1349,1116998823077920948),(1350,16174973137),(1351,16980582608),(1352,16644751565),(1353,76473413581743948660539564),(1354,14765686987),(1355,1094477526070542490),(1356,106115490046121),(1357,869297544030929050),(1358,12953518253),(1359,1802441),(1360,16980476117),(1361,16617114724944771795730637837180223498),(1362,1139547611231781084),(1363,1135039056150757441),(1364,8043744272225300602907),(1365,8966176069101918019757),(1366,117661570228358),(1367,1094477526070509718),(1368,12953550905),(1369,139104597270716),(1370,1094498968359362743),(1371,14765629585),(1372,576527280542302264),(1373,563016481593081912),(1374,1745104),(1375,12952477745),(1376,11326598117525976858630),(1377,8892199937224012562579),(1378,1099011915513651410),(1379,8634067138824709456076),(1380,66498631687124958158471313),(1381,13356005721448725102666),(1382,12765628834750780792861),(1383,28455207006),(1384,869297544366366874),(1385,4722789854223926706202),(1386,134702725243050),(1387,10470162456),(1388,9298280542513306992820),(1389,1099011914909311159),(1390,1544765462205054998),(1391,869295345343209638),(1392,8966176068551893532811),(1393,106115221495953),(1394,1035925232752582790),(1395,139101174431901),(1396,27918336094),(1397,4722789854223926640666),(1398,4612231017210527318076),(1399,38690238436166247341867068),(1400,576512435188973590),(1401,4929066279031579845472555744329754),(1402,4722929496601989464156),(1403,106114684625033),(1404,106115489988665),(1405,8486331036855090659496),(1406,3514711),(1407,9335151511563212128460),(1408,9335169527061702877384),(1409,4722789853673566847002),(1410,4722789852024635015190),(1411,38690090763120168722120729),(1412,76473561182725833756418252),(1413,38690238400127003955519517),(1414,4722789871266356936746),(1415,1121529913046130869),(1416,106114684657821),(1417,1094498968963268755),(1418,128106058088617),(1419,4612194984016132948048),(1420,132504104698025),(1422,1950088878576943126),(1423,1121502422369616022),(1424,1414180314733232170),(1425,12765709907790410670109),(1426,14631461015),(1427,70729281737447804836888721),(1428,282281160218219458583758716934),(1429,9187577558973266985127),(1430,9298276039463033012434),(1431,139104597409992),(1432,16711819471),(1433,13758603409),(1434,139104597278893),(1435,130306826453197),(1436,2535600817311215543840439949131810),(1437,8117414166480538542228),(1438,34760602292582301121044559),(1439,38689094629935189449990173),(1440,828762948696940713),(1441,1139540462862344379),(1442,1094478076094898330),(1443,8855306451275415355536),(1444,12953518141),(1445,1072111691360620170398830813226),(1446,132504104689837),(1447,76473708765689468830515373),(1448,120960976576587),(1449,1558314196654506013),(1450,103366642786331),(1451,16711917725),(1452,1139547061408858332),(1453,15385161086953331720284),(1454,114852675792886373922201692),(1455,132504104698001),(1456,1139544311555875029),(1457,1139544311555596466),(1458,1630361895557636173),(1459,114852565094406983399596124),(1460,1058466873409495179),(1461,1139516821147566234),(1462,8929066404872709161106),(1463,846779545692643467),(1464,1058449279075721355),(1465,869297544769167533),(1466,16175038676),(1467,73450729886136926427529384),(1468,104575551798932480008347677),(1470,12765570287955625000983),(1471,1089991520709894349),(1472,1139544861915447469),(1473,8929215044004330725581),(1474,116009685147786),(1475,93696068076206599713513494),(1476,136902151209143),(1477,846779546028163211),(1478,9150404751430072582169),(1479,73753441168080973772538068),(1480,851282596369686674),(1481,133055538421906),(1482,34760233299147434435690518),(1483,109420847483397314911485994),(1484,626472622208523650349258932396),(1485,1540294300586926102),(1486,8929066404873044705419),(1487,114852675792881974466011165),(1488,2535600816102142132265419658395682),(1489,282280554095039643588122443803),(1490,15089733922307694616582),(1491,14942272563556993163270),(1492,14832697501),(1493,102816485294234),(1494,139104060350652),(1495,986391685037899933),(1496,16309305557),(1497,14362787863),(1498,119861130453138),(1499,136354207547604),(1500,1094478076094881962),(1501,136355885269192),(1502,106114483200145),(1503,106115221594269),(1504,103366643761299),(1505,11142342353119804006414),(1506,94905289007702009469853725),(1507,7933036814230610911367),(1508,1103514961828012178),(1509,120410617741466),(1510,109411771653782901061181479),(1511,8620303888645783627377463232553007),(1512,1094495120403939478),(1513,98416425255046),(1514,8966135548799832473746),(1515,114852675792886373519163437),(1516,69521315270132641979064454),(1517,1094498968963571890),(1518,1094498968963571893),(1519,73450582456316567458594962),(1520,9150454358104572559533),(1522,968391031765778567),(1523,32644945066125572801159182),(1524,32644945066119525420056590),(1525,599232499111764944048062873734),(1526,13651113095330943262802),(1527,6862837375892594237487),(1528,111829918476942290041921591),(1529,1878064824006098994),(1530,4722789847626051567654),(1531,11437499272096421175334),(1533,1085473625619234989),(1535,8670987648569556943002),(1536,599232499111764944048062873743),(1537,599229175598864247485581377675),(1538,1089992620221554834),(1539,11585118260682304167978),(1540,1139531665762648237),(1541,16711909583),(1542,114852675792886373922201660),(1543,13651113095330943262770),(1544,968374537145409671),(1545,13577366650333306880080),(1546,129207314784410),(1547,927843788289327131),(1548,1080966175620202523),(1549,927847080649941007),(1550,1089970077414260850),(1551,869293696008708231),(1552,7121253958802984001682),(1553,21270183513565901537832296685938810894),(1554,846779546565165203),(1555,9335169527061367193780),(1556,9298276039463032791218),(1557,8486466149785069477952),(1558,102816753819818),(1559,76473487157030168680571050),(1560,9335151508261589835914),(1561,833262149740863630),(1563,282281160255261575416230772770),(1564,112712559599764),(1565,73450730012249808406995078),(1566,111225640025577860217970735),(1567,9187532497135450030186),(1568,15906562251),(1569,8929278042715825545322),(1570,9298248963432396005392),(1571,1974499),(1572,1139547611231781052),(1573,7600878270131204579382),(1574,8486321992267675230262),(1575,53199082445646305766228104),(1576,106115422945461),(1577,9335151511563211866284),(1578,626471413208682846405227020459),(1579,9335133471323024957615),(1580,869298094726357162),(1581,106115422920874),(1582,1135028616763613340),(1583,138553096478876),(1584,136902151110825),(1585,139101174456496),(1586,14228791441),(1587,111225898316026438285582384),(1588,9298276039463032750258),(1589,1139531114798727325),(1590,1139516821147680944),(1591,139104060244156),(1592,914332989407846546),(1593,9335174003719671251113),(1594,104576031423286146071388186),(1595,13355929156955920621615),(1596,1508732266602610702),(1597,1121502422369714342),(1598,128106997809320),(1599,106115154444457),(1600,106115154436265),(1601,134704335896755),(1602,9298212923638247186507),(1603,6641602578041531416710),(1604,1139516820946280621),(1605,8929061902373466046630),(1606,8892199938323725557814),(1607,819740898048262171),(1608,7121262966551994310710),(1609,14698127514),(1610,12214255633),(1611,14430118095),(1612,14765711567),(1613,7822360836893427728552),(1614,1139545409590984885),(1615,73146875099735434166681735),(1616,102265051635847),(1617,13208386729564038815782),(1618,1139516820879220912),(1619,869298094457921712),(1620,224308023345251),(1621,75264635363083714307678375),(1622,75264635363083714307678358),(1623,1099011915244781735),(1624,17115838912022541379696567684838801414),(1625,1121523863249158325),(1626,9150675058121249792105),(1627,9150639029324163661929),(1628,8486371567602402451558),(1629,69520060747404500412448832),(1630,1116991675178483832),(1631,7121276479000144109688),(1632,104576031423285595711594522),(1633,517250467903359839219810658547481989939234),(1634,9298249001915302977622),(1635,13355924648408021327914),(1636,846779546229465235),(1637,70729097265498520043225259),(1638,70729281732942006387622062),(1639,76171477315281164759933111),(1640,5111781311830583937523975525310631),(1641,5111781311830583955540573393682601),(1642,139104060399804),(1643,14832820381),(1644,911162559004888579685101207569),(1645,1000293334364073782189368819741),(1646,73450729886136926427553966),(1647,76171477310752275358351477),(1648,124806650757288),(1649,842273747646120104),(1650,6641602578041531351174),(1651,810742502202335366),(1652,9298249016208954138736),(1653,9150566931049000927325),(1654,136903896195275),(1655,1121502422705234089),(1656,626472622208523650349258932401),(1657,108203325485551235583762502),(1658,113643749955257346237980728),(1659,1099011914909573335),(1660,1094498968963571829),(1661,6899906535768945041562),(1662,842270998262898835),(1663,1094477526137757831),(1664,6899911046515666509959),(1665,136899332292742),(1666,968375087236792467),(1667,8523238036351483216022),(1668,560806610869239962543122608298748321005602),(1669,76171514204268461733347497),(1670,11437499272096421175318),(1671,14362075160),(1672,14831837208),(1673,13825204248),(1674,98967590600728),(1675,1053941280395296874),(1676,810742502403670154),(1677,623995229164649726271867469996),(1678,927840490828922958),(1679,8486430115490425069607),(1680,119857236893723),(1681,38689574254270711222099982),(1682,54408008319304680359378960),(1683,1053928081825685531),(1684,1139547611231748280),(1685,8486484121854260568154),(1686,136905372475561),(1687,1139516821147631786),(1688,1035926881885814886),(1689,139101174431925),(1690,1117021357562339383),(1691,233104854622302),(1692,100949106390486919286439983),(1693,1396163716999208998),(1694,31131906138138427236147242),(1695,111225787599529898594918417),(1696,14905496164052754554914),(1697,14942159963120948363279),(1698,6774904233074746505169469876854798),(1699,136355549028417),(1700,109412398870107956040917039),(1701,15435874369),(1702,106115489980561),(1703,8965986917367544127627),(1704,1099011913835569335),(1705,124806113878154),(1706,106115489964177),(1707,37783101309054662545375249),(1708,2535600817310809674953263623241762),(1709,123617129618052973334986786),(1710,14362869846),(1711,108203325476538538166509615),(1712,1914089222441812010),(1714,1099011914439475347),(1715,14351864159359312551942),(1716,963856087936098331),(1717,4612194984015730294826),(1718,136353804869832),(1719,16711393425),(1722,111225898279992691517825041),(1723,8966135553199758000274),(1725,7896075762190894997590),(1727,202868284858462),(1728,792729753094307879),(1729,28411970635968100255842318),(1730,14362476630),(1732,16711901391),(1733,6936773003967129141396),(1736,139103053725791),(1737,16712081628),(1738,990909028627619980),(1739,990895283994075281),(1740,1139547611231649980),(1741,38689869402176441069002778),(1742,9335043399330544656560),(1743,14362574934),(1745,136903896195229),(1746,267427390608980069483643527194),(1747,174245343079428345645767602044337928880162),(1748,8892393607401084952716),(1750,16711811229),(1751,15772336223),(1752,2028404386284037923464322595741730),(1755,76171477315281165162610866),(1758,282281160218219465731658104847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546581,get4 s2546581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf41a0823109b5 0x1c9201fcd5d007e 0x2b04127455f882e 0x1a460e08b6e8d07) (w 0x1a5e1a2834908b5 0x1a0e0a680a50d05 0x93e33c8693049d 0x1e5a349c35f1409)) (q (w 0x1e6a358c2a5171a 0x3462152c2a5148e 0x2c08346cd8016 0x1ac3c346ef801a) (w 0x1c7e035878a8e23 0x8be11782350ff9 0x205646885611195 0xa5a412cccb05cd))) (q (q (w 0x1bc3bb48ff82a2 0x144083490b90b6 0x1b3437782ee921b 0x5c463c85628ddf) (w 0x258e11d8ad2922f 0x25f644180e70f81 0x180a4e3c17f1915 0x7d24e8c4ed09d2)) (q (w 0x3ac35d4a0185a2 0x28566718afa9427 0x41e0018005020d 0x3492377c7fd0ddd) (w 0x44250fc007001a 0x23fa514c0fd01f2 0x27ec46548ff82aa 0x291e5d085a093f7)))) (q (q (q (w 0x2fd24f1c9e3051d 0xd7c27d4a6182d2 0x2b0612b82e894df 0x2c6e444854f1115) (w 0x2dbe41682a7111d 0x2c003800d0db9 0x1c00686c28dbb 0x21cc4a24b7b8016)) (q (w 0x25125c6c8a30fda 0x2f8e3fd88b510f2 0x1aea5fcc5e70c25 0x6d45864bfd882a) (w 0x2c3611d825b1082 0x116261ac5bf0c25 0x2c8263cc4571962 0x2df45cd4b21836a))) (q (q (w 0xe642424b7d882e 0x764366439981de 0x332e0b88ca29963 0x232a68cc07b1111) (w 0x349646688c70a32 0x358e3fe800d1aed 0x22f44638cf51195 0xc8c18f8ce09ae3)) (q (w 0xc8c18f8cbc9ae7 0x59418f8c529af3 0x361e3fe8d769afb 0x27326c6c27f0b8d) (w 0x23643e889cd81c2 0x6d44634d8f90aa 0x59411c4da190a2 0x1ec4224dab82c6))))) (q (q (q (q (w 0x27de0da89f69b67 0x1dea5f7cbef10a1 0x211a6dac88b042a 0xc346aa4d699ad2) (w 0x36ee15c8cbc9b73 0xcfc19e822b0462 0x346708d869b7f 0x2c00387ee9b0f)) (q (w 0x1b346974dc1801a 0x2dea6e2cce31b87 0x31826e3c22b046e 0x5d456c4dc98462) (w 0xaf40b181970342 0x373609a87d29b97 0xaf449a4dcf8f62 0x374658d8890926b))) (q (q (w 0x333c6e9cabb1839 0xa7c4048ce1197a 0x375e1798c8a9bab 0x46c090844f0175) (w 0x113e11583388243 0x3766190831d1839 0x376e3e58b111a2d 0x3776190831d1b81)) (q (w 0x15e45bb8c47199d 0x2aae1868aaa9bbf 0x30d26f0c025155d 0x112448e4c3589fa) (w 0x2b1a6f1c4270b92 0x379648e8353089a 0x346a6c5c3211b15 0x113a6f3c2b90ffa)))) (q (q (q (w 0x3c4457444f8642 0xc746434de990ae 0x2b7a643c44f067a 0x346a668c16319a2) (w 0x14142704d1b8572 0xa6455782bf199e 0x35c0ab4deb84b6 0x374c65e4ded81aa)) (q (w 0x363c4654dd39012 0x234c55d88ce9b1f 0x215c0da88cc9bdf 0x27ec09688d09be3) (w 0x236446a88c31196 0x271e0b189c6825b 0x141a666c2511999 0x37bc4684df38a5a))) (q (q (w 0x1ff40038a769bdf 0x2c0038ce49beb 0x1c363868c5299cb 0x37de2f18b250b89) (w 0x2bea5c0c3231701 0x2b1a1a1c2970686 0x18dc2fb85710886 0x17d45c044438c6a)) (q (w 0x54a2fac3230ace 0x1b344f582bd19fe 0x2aac2a38285156a 0x96c17480570b16) (w 0x5626fcc3111226 0x76419f4dfb8416 0x2ab26fec3111226 0x2982556c02d08c2)))))) (q (q (q (q (q (w 0x79411c4a61836a 0x1eec07188489bff 0x291e523859e9c03 0x2bea352c6a51b1d) (w 0x27c1954d8f84ea 0xcf41a08a9d0462 0x2bec1338c8a813f 0x1e1c2a78c6684cf)) (q (w 0x27fc3c24e038f0a 0x9543fe4e058eea 0x7ac704cafb1c0f 0x21344ff88bc9c17) (w 0x21544ff88ca9c1b 0x231c6748c0e9c1f 0x153c6214e11919e 0x22f42e98c0c9887))) (q (q (w 0x303645f88c51182 0x1b724d1c3211345 0x153c57a4e138462 0x385e2bc87aa9c2b) (w 0x5d4666850518d1 0x384a70cc57f04b6 0xcf41a0830b061a 0x28565fd8a149c27)) (q (w 0x23fa4fcc16113f1 0x29144544bfb8752 0x34fe4e28d3e9c37 0x1f143e583b90f81) (w 0xa742828c289c3b 0xaf40ae8de69c3f 0x25c1c2803a9c43 0x277c361403b8126)))) (q (q (q (w 0x223a1c2c6bd0dfa 0xec2711c78b00de 0x7ac46d43b18782 0x35060a48d4091b7) (w 0x158a6e3c2311b8d 0x19246ba45638996 0xe6626483989aeb 0x33222fac1650be9)) (q (w 0x132c69c4cc9815e 0x342e0b18d0a8997 0x319a2acc5210ab1 0x12dc5844c678c8a) (w 0x2d3e0b28b4e9613 0x36c269cc14f1ab1 0x13146a24d59829a 0x2a060a68a809a8b))) (q (q (w 0xbaa6d8c2bf15b1 0x58c669448b8916 0x1d6626b875899a7 0x31e25bec4c516f9) (w 0x18fc5234c79898a 0x177e4e885de948f 0x31d210cc6490431 0x17a458444c7898e)) (q (w 0x31d62768d389613 0x2e524e1c2b91385 0x190410b44c5898a 0x2c362648b0c842f) (w 0x2e561e583c50b59 0x34e64688e11117d 0x10cc22083530a61 0x374438453193a6))))) (q (q (q (q (w 0xa2708c34510f6 0x77c36640299726 0x370e3fe8dc29727 0x389618f8dab194d) (w 0x226444d82151231 0x38a629f84e09c4f 0x31fa715c1d90395 0xae46994c7f8462)) (q (w 0x2b4c07387ca9a67 0xad41fb4e2d93fe 0x16742d085dd0bb6 0x158a15ac6030c12) (w 0x3fc56843f78d9e 0xfde1fb8a1a9c5f 0xc44718ca191565 0x37f40e54e33999a))) (q (q (w 0x244c17480571bfb 0x38de1888e3584b6 0x124c247825d18e1 0x24cc2b14e398b9e) (w 0x38f618084b49c77 0x6d46d082150f09 0x153c3948c669c7f 0x39064e38b468e53)) (q (w 0x1d12721c2b918a1 0x11d23a2c60907d6 0x2a442078e45957a 0x3926372884e9c8f) (w 0xeb653585810759 0x35ec3e184a115d9 0xbc4450889f1126 0x393607387d29c97)))) (q (q (q (w 0x393e42484a10f75 0x85c4e28877148d 0x105c3b14e519a6e 0x394e4568ceb10aa) (w 0x337c72acab91979 0x1f4472988d89caf 0x39662548a8c9ca7 0x396e2d683871c89)) (q (w 0x1a82172c25905c9 0x1eba72ec6e91576 0x1ec272fc78b0276 0x398e55d8e618276) (w 0x3114731813b0f59 0x311619e829f1572 0x398e3d4813b0f09 0x397a6cac4b91b29))) (q (q (w 0x3145cd4c45988a 0x307468a87eb1ccb 0x25ac622822b1b82 0xae415e833f1292) (w 0x4ec3d14c45867a 0x4d43e74e678efe 0x1daa735c7ad1cd3 0x12843c78e6d8276)) (q (w 0x397c7338e6b15da 0x4d436e4e6f9b9e 0x39bc63f8e719a2a 0xbc4186830f0616) (w 0x4dc3e94c45988a 0x39843c64e738f1a 0x1e2273bcabb1ceb 0x39ee3d68e798276))))))) (q (q (q (q (q (q (w 0x395c1158e5f1cee 0xcfc14f82bd0572 0x65c6454e7d867a 0x7ac1a08b471cff) (w 0xa7c15e8e569d03 0xc741908e811d07 0x39f41788c451cde 0x1ecc49087c09cdf)) (q (w 0x1214050801906f6 0x2e6c06e84a115a6 0x157200cc0f1082e 0x22a443987ed0a2a) (w 0x65423a84370032 0x27443018e4f0c46 0x2aec57685d30802 0x317c6e782691c8a))) (q (q (w 0x23cc3a887410656 0x2ba44cb894912d6 0x399468a401985e2 0x25ac00c831d1bba) (w 0xa7c55d40199292 0x8ac5de83411b9e 0xc8465e40198032 0x392c00c8e53063a)) (q (w 0x646ec8e6a8033 0x311473e8e6f18fe 0x1fb607884b48033 0x3fc56b8abb1b99) (w 0xaf411c81d91536 0x7ac19e833f053e 0x1f32439ce5f0032 0x30342858c45826a)))) (q (q (q (w 0x391c301858511ea 0x1d043a88a9f08ea 0x174c57688f30932 0xbc41878ad71b9a) (w 0x21ce00c8e5f10e6 0xa7c15c822b1ba5 0x23d663f833d067e 0x39c26ecc1351a29)) (q (w 0xc341878e4b8616 0x32f2727cc7f11ea 0x21ca729c30d0616 0xc2c60e48739c9e) (w 0x39ec63f88f5061a 0xc3c5d7487390e6 0xcf414f8e76975f 0x36ac73f4e4f9cbe))) (q (q (w 0x21cc0f58341168e 0x2aec1908dce9ccb 0x399414f82b91d06 0x1292727ce5f1c9e) (w 0x3408485150d66 0xcac5bd80070016 0x1a5c09a84a48d67 0x1e445d044a5818a)) (q (w 0x13ac28a84a50f3a 0xd642524e65877a 0x222c3d5807b07be 0x12961de84eb1cca) (w 0x1fa44388a471135 0x10dc3598269094a 0x1cec1f584750c06 0x13ac1de84d3153e))))) (q (q (q (q (w 0x174c57686230932 0x23cc3a887410e46 0x2b3c499894912d6 0xef60f0820705e2) (w 0x1ec4404831d1b99 0x373a1dec1e1077a 0xa7c7418abb177a 0x23d41de8a490682)) (q (w 0x31fc439801908ee 0xc7465e43bd9c9e 0x1f44359cbbd094b 0x1ebc6df81350fd3) (w 0xef67278c7f077a 0xcfc47a8b3b0099 0x3a0c4e38c1c809b 0x32d4026831d0642))) (q (q (w 0xfac23a86010896 0x1f3c25784d3153e 0x23544678a91026a 0x23cc00c83bd0f5a) (w 0xae46e9401990e6 0xcfc116804d853e 0x39b21dec935067a 0x134a300cad7026a)) (q (w 0x30722d4c4af0b52 0x3142d48ddd1736 0x18046bd831d1a2a 0x6411b81e1126a) (w 0x641de894912d6 0x21ce09d878a8b53 0x396c47ac40d0c01 0xd0474189a303d2)))) (q (q (q (w 0x641de85a91492 0x340a88c7a8033 0x5463fe80070016 0xef60f0830b1b96) (w 0x16a60b181a11b61 0x322c003800d190d 0x14043094b3b8656 0x9d413f82f315f6)) (q (w 0x7840f58b471676 0xd042d48b89077a 0x184a280c019057e 0xafc13a827f0ab2) (w 0x36c428d82668ab3 0xef42d485010ab2 0x6415f8b890682 0xd7c452401983d6))) (q (q (w 0x1eaa280c4591736 0xe6a28dc7870276 0xd021cdc54d0c5e 0xcf41888d331cfe) (w 0x25c42694b3b8032 0x12b45ac49719296 0x2de424c8b58990f 0xe6c6438dc1082e)) (q (w 0x23cc5748723132e 0x1f7c60e8b7b0dba 0xc941038b3b09b6 0xcf41a083110646) (w 0x34ba1cdc0191a66 0x33c42b38b9319c6 0x12fc36e4b3b984e 0x2ae42e881350c6a)))))) (q (q (q (q (q (w 0x18d25c9ccbd1a2a 0x17d43864d7b9432 0x35ec25b85f71726 0xe6c14f82bd067e) (w 0x1aea5c9c0191a66 0x2bac24f80490296 0x2de424280c1018e 0x105c5cd80e71c22)) (q (w 0x2ba44cb894912d6 0x342bf8384893f 0x321c2b980070016 0x14542ea849f1b82) (w 0x2a443748ab909d2 0x2dec68a87df0dba 0xc946bc84db183a 0x2e4c17883110646))) (q (q (w 0x34cc1cd829f057a 0x1d8c3ef439b8032 0x370436e84171b8a 0x35ec24c84ad097e) (w 0x34cc49a89a5183a 0x39c4a88dc0893f 0x345c0da8aeb01be 0xc942bb87df0dba)) (q (w 0x1fac24f82f10622 0x34cc1cd89a5126a 0x65c672439b8032 0xd0418883231916) (w 0x34cc1cd82bf1712 0x76468d40198032 0x250a1cdc25b1226 0x14ec0bb83b50696)))) (q (q (q (w 0x153c0da86e51a92 0x127e6f3801882ef 0x145c28a83f51289 0xad410b85dd0bb6) (w 0x21443ba884f0c0e 0x215c42588430fba 0x1d04391879910aa 0x176c0bb44db91e6)) (q (w 0x1a8428b850b0a2a 0x1c8c3748ab913a2 0x2ba451588f30e82 0x35220bbcacf12a6) (w 0x2364461854f14e6 0x1c8c0da8bf502ee 0x1aee5748a2b11e6 0x1aec46589df1179))) (q (q (w 0x1d8e2a78c668d77 0x1f5c48f84e7186d 0x1e324a1c54f1a92 0x1d44391894300d6) (w 0x13bc5748a2b11e6 0x52456789531232 0x388a539c1b517ea 0x254c48c8a730b0a)) (q (w 0xfd433c4a73959e 0x145c28a8159148e 0x181c37485dd0bb6 0x1e143fb88771166) (w 0x1aec53988cb119a 0x23cc3a087230502 0x291a1fac4db0a36 0x1e0c3f9888707e6))))) (q (q (q (q (w 0x142c2ee85db10ea 0x23cc39186e91572 0x1e9c66c879e89b7 0x136c3504a478ed2) (w 0xfcc2b144db8dd2 0x230c711888f14e7 0x30de44f8b938f16 0x136e567893309b6)) (q (w 0x176c2b183ef17c5 0x2ae449985130bba 0x222c0378acf0dd2 0x234c44d8787117e) (w 0x391c1bb84db11a2 0x8ac1fa857f0b02 0x81c2d7849f039a 0xcfc19e829f0736))) (q (q (w 0x24421cdc0191532 0x2a1414e43ef87e6 0x25ac0b487fd0b96 0x2ae44a48bf50ba2) (w 0x1fac3ef8d17036a 0x81c1168cbd19c2 0xcf419f829f0572 0x2a641cd85771bbe)) (q (w 0x33721cdc01903d6 0x1ca442745cb9c32 0x1d0415a472990ae 0x1fdc43b87a90e46) (w 0x1ca44ff88f3119a 0x383c1038e0d0a16 0x2b7c11d8c7f1c0a 0x6419b85cb032e)))) (q (q (q (w 0xad61cd82f103d6 0x215c42786951089 0x1fdc43b8d088d2b 0x1a544ff88f3119a) (w 0x391c1bb8a9f0932 0x62c10382b50b0a 0x8ec63f8e051c1e 0xcdc2e5819715be)) (q (w 0xe6c17881eb0032 0x21444ff88c6856b 0x2b7c11d82b50d2b 0xcdc2e582f1032e) (w 0xad60f580190736 0x9fc1798caf15f5 0x1ca60f087df04aa 0x641cd83370b96))) (q (q (w 0x32bc179491183d6 0x345c542c25504fe 0x18f47058b4b036a 0x81c17889111533) (w 0xe6c0f08337056a 0xfcc1fb42b58032 0x211428583f780de 0x21544288775109a)) (q (w 0x1a5c4384911908e 0x2a7c24c8cc28d2f 0x391c61b887186ee 0x25ac5a5814b0d2e) (w 0x252431e89330ea2 0x15fc2c08d3711e6 0x224234bcc7f0316 0x1e3435088c507ee)))))))) (q (q (q (q (q (q (q (w 0x2fc17886971142 0x31fc48881970536 0x172c15a857f0b02 0x7ac00c839b066e) (w 0xd7c57843f7840e 0xfdc44d88bf1116 0xcdc0cb829b017e 0xad42bf85810736)) (q (w 0x78415a857f1c12 0xe6c00c81eb066e 0x96c1868d1a856b 0x1eec09a879887ef) (w 0xaf43ef83210d2f 0xad41a083f71492 0x250a578c0190736 0x7a61bc9ff029a))) (q (q (w 0x394428b83eb10e2 0x181c2ee85db0dd2 0x1c8c61b87f710ee 0x28ac47987510e82) (w 0x1a9435d84ef15d2 0xa7c2d7828107ea 0xc846e781e7039a 0xfdc57882bd093e)) (q (w 0xbc415a83410032 0x306416c43f58736 0x127c19083f51b42 0x2ba449d82bd05e2) (w 0xad41a083f715e2 0x9321fac0190736 0x352448f80a509ce 0x153c4ff81b505b2)))) (q (q (q (w 0x19e42518b9e8d77 0x1ba40ac85151742 0x376c30385dd0bb6 0x1aec3fb88771166) (w 0x24ec47987510e82 0x1a9235dcae91456 0xfdc15e8cbd0642 0xb641368ba29833)) (q (w 0x23346f8860713fe 0x82c60c86bb1176 0xbc42d78281041e 0x1d0415e829f1492) (w 0xfdc574893b11e6 0x1aee00c839b0682 0x29437481930499 0x181c16c81cd0bba))) (q (q (w 0x22d46d0869516f6 0xfd435d88d111a6 0x23cc57487411276 0xbc42d7828115e2) (w 0xfdc15e829f1492 0x641cd82b50682 0xfd65d88b2c8327 0x1154370841109aa)) (q (w 0x18243a0896d0e0e 0x2134422850b06be 0x181a34ac84710aa 0x145443a87f31672) (w 0x167c2d085170a16 0x7e51f801e8d77 0x1d0400f83eb0d75 0x1aee69b88f3138a))))) (q (q (q (q (w 0x1aec3508745003d 0x1f9412089208d77 0x143403c83050aba 0x158c1ed855b0a1e) (w 0x167c21b893b0b42 0x319457489c51266 0x7c69b835f07d6 0x23643e888c3111e)) (q (w 0x21f444f88031172 0x79c34a84db0d76 0xaf414f849f0642 0xe6c15a834107ee) (w 0x64c2bf85810a5e 0x7bc4c940798032 0x182447d83eb0e82 0x79c285835f003e))) (q (q (w 0x1f7c426884517de 0x391a0f7c84710aa 0x9063bc876d10e2 0x19e2182c2bd1bcd) (w 0x127e5cf81590946 0x21d43f987c9123e 0x13a428585150b26 0x319421b860909b7)) (q (w 0xc1419081e7003e 0x1d041a082bd053e 0x1d4412088f30ea2 0x1ba2120c2f111e6) (w 0xd0414f82410d42 0xfac03d83de8483 0x79c1af8933003e 0x230c447878b1a6e)))) (q (q (q (w 0x90444f88d9197a 0x854107820b03de 0xaf414f8a4900f2 0xe6c15a834107ee) (w 0x640c9857f0b02 0x10741ca8b3e80f3 0x31c33b84a30c96 0x5643278be30182)) (q (w 0x17742ed845908aa 0x2ae44b585130a22 0xd7c4a487cd0dd2 0x22fc44581cd0642) (w 0x22d44288b7b0f56 0x234c44d88790ff6 0x15fc2c0807911a2 0xa7c15e83f70326))) (q (q (w 0x16bc15a8a490682 0xd0203cc39b0032 0x24d46ef839b0e52 0x3060f5801900f2) (w 0x15e4063c4e11761 0x1f7c0f48e5b151a 0xe6c06082b9066e 0x1e449a8ddf0aee)) (q (w 0x62060c1eb0032 0x78410382f11532 0x24d42bb839b0682 0x346a0c9c0c100f2) (w 0xae468b89ff0476 0x396c0638a8c83df 0x15dc17881ef03d2 0x30403c89350032)))))) (q (q (q (q (q (w 0x15e41cd8193066e 0x1cac400407980f2 0x2ec41aa8a9f095a 0x1e62060c4e11522) (w 0x31fc3dd87750282 0xaf419e8311064a 0x38b445340c780f2 0x17044b4419393fe)) (q (w 0x2a7c2d58351165e 0x31c0c984ad09a6 0xc9463f80c10b0a 0xd040cb8adf0476) (w 0xaf419e82f10032 0x7646e240c180f2 0x34cc1888913067e 0xa7c55c8854818f))) (q (q (w 0x31c19f870d0ba2 0x1e419e80190182 0x2c00683848327 0x2ae438f41ef800e) (w 0x1d044a98d711232 0x7bc11588f3159e 0x1c342e88207053e 0xcf469980c1067e)) (q (w 0x2462120c19300f2 0xad65678953090e 0x8ac15a8ab91195 0x64c12085851caa) (w 0xcf414f80c11a66 0xcfc38685d1040e 0x24b46e0419380f2 0x171c06f80e70e56)))) (q (q (q (w 0x27fc0da823b15d6 0x35cc3ef8d170dba 0x64c1788323064a 0x1e469980c1018e) (w 0x291c3d540c18032 0x1f2407388a48327 0x9041af84588483 0x2b4c4b58aa912fa)) (q (w 0x391c54f84ad1292 0x8ec05f891105e2 0x81c0cb8adf0536 0x31fc19e8341064a) (w 0x15fc2c08df9057a 0x7ac03c80190182 0x223c3ae88868483 0x388c53942b59116))) (q (q (w 0x181c46888c30f16 0x33d444b42b5856a 0x24cc15a889f1136 0x17444798acf0e82) (w 0xad60f582391702 0x18d455984b71001 0x326c4058d76860b 0xc142f487fd001a)) (q (w 0xa7c15a822b19c2 0x1604699833d067e 0x1e400c80c10afe 0x152a15ac24103d6) (w 0x171c315872b152a 0x35cc36687fd0ede 0x30412082b50646 0x30603c8d330032))))) (q (q (q (q (w 0x1dbc6bb84ad16e9 0x24d462387fd001a 0x1e469980c1134a 0x1c9c3ae40198032) (w 0x135c4ec407998ce 0x226c44c88970a9e 0x30666288a1113a 0x27ba120c25902a9)) (q (w 0x1d8c65c42b589ae 0x1ba472e8cb4860b 0x373c2e98e6a870b 0xf7e2e987b08737) (w 0x28a1cdc39b120d 0x107600c83f78afa 0x88c14f82b91cad 0xae419e44a3843e))) (q (q (w 0x157609a87c88ab7 0x89c56b8c450736 0xe6e00c80a30b0e 0x1ebc2e0c1410f15) (w 0x28c113839b0fa2 0x337c483439b8032 0xc7465c8b7b197a 0x88c251833d0736)) (q (w 0x640518587043e 0xe161c28dee8737 0x128e3d781350fa1 0x29247418321070a) (w 0xe6c1a0829f067e 0xfdc00c80a30b0e 0x270c0ba439b8032 0x1c2c667867798d2)))) (q (q (q (w 0x166a34ac25b0146 0x27141788a450cc6 0x1d0c3a4833f1302 0x153c4928609040e) (w 0x2c440f746638a16 0x1d3a38fccbb0e0f 0x33ac2e88a9f1ada 0xc045cf86230932)) (q (w 0x215446587d10a9e 0xc741828d168e4f 0xcf41038223043e 0xcbc38f43058682) (w 0x277c15e82b9053e 0x640518305053e 0x1292182c8f30e46 0xd0419e8223043e))) (q (q (w 0xaf465f8706894b 0x1c1e252829f0572 0xd0419e831d0cd9 0xc1435086e9053e) (w 0x87c18e8b7a860b 0x1c7e1a0833d0446 0x7bc394c32112f1 0x1c7c14f82b9057a)) (q (w 0x87c39f832a8e3f 0x28c1a0833d044e 0x1cfe1cd80190d2a 0x1e0c28b84db0d75) (w 0x18242ed81cd03ce 0x181c0f7833f0282 0x213465d87a70f92 0x160c197872713be))))))) (q (q (q (q (q (q (w 0x24ec47987510e82 0x6434a80a315d2 0xaf415c829f0736 0x277c46241ef8e7e) (w 0xa7c0f788d90737 0x31143d541ef8e7e 0x1c1a0f7c1ef09b7 0x28c2c181ef060a)) (q (w 0x28c0f7871f0032 0x6405185870032 0x15f46688afa83df 0x15dc270825b199e) (w 0x7be20e81ee860b 0x373c6338c43120d 0xbc41038c0d09b6 0x23cc3a88723067a))) (q (q (w 0xa7c1c2441d8946 0x1f446df85c08d2b 0x107419b86950f5e 0xb9405d8c38883b) (w 0x11ac6e981d906aa 0xa7c15c82bd08ce 0x7bc20e830f067a 0x13dc00d8672883b)) (q (w 0x345c66f8aee8037 0xaf45bd88090b83 0xcfc1a082f1061a 0x242220ec41d1492) (w 0x134c2a5867388ce 0x2bb431184990a9a 0x37340d58e690ba6 0x138c243819303ea)))) (q (q (q (w 0x1c8c19e82f1040e 0x2b3c4a988f30ea2 0x3764709419383de 0xcf4187830b18fe) (w 0x1aec0c984a28d77 0x160419e830f153a 0x397a0c9c341083a 0xe146df46bb870a)) (q (w 0x64c14f83370d76 0xcfc1868dd48d77 0x64c15c82bd0d76 0x333463441938146) (w 0x1e0a35dc25b09c2 0xd02383c8bf042a 0x1aec5558d1b0b96 0x2dea0c9c19304b6))) (q (q (w 0x81c65c8d170ec6 0x19da2e5c21f0446 0x138420e8ccf04b6 0x99a0c9c1930b06) (w 0x363a20ecc8b032e 0xd0419e841d02c6 0x2dec6bf85ca8cef 0x87c11181eb0cda)) (q (w 0xd9e36483668b97 0xd040c9867b0ced 0x4b233bc6950cdb 0x19b40c98677197e) (w 0x10f42ec89448cf7 0xc045cf862316ca 0x176458887d08bb3 0x21f4401850f0a1a))))) (q (q (q (q (w 0x73426b854f1172 0x34dc51088f30ea2 0xf542c4888e8bb3 0x14dc2ec8b1709ea) (w 0x153c26b89011442 0x232c0968cbd1a6e 0x236446888c310aa 0xaf433d867711aa)) (q (w 0x4b60c9866d0572 0xf562a78a7918cd 0x78452884bd0655 0x16841f5833d09a6) (w 0x58c70545d9840e 0xcf41a081e10bb2 0x176647987230a16 0x19b61a082271ce9))) (q (q (w 0x380c33dc13b0f51 0xf541a08207044e 0x1c8c2ec80a30cda 0x4b40c981ef11e6) (w 0x250c17f8b4a87ab 0x4ec3d345d9836a 0x176405182270f06 0xd043f985af040e)) (q (w 0x23cc4e28a210ea2 0x213445e8d370c7a 0x4b40c983d5118a 0x188c67c88a487ab) (w 0x17661808b9f0942 0x28c336c1b51695 0x1c7e113851a8d93 0x1c7c0518b490cd9)))) (q (q (q (w 0x214431e88c7040e 0xf560c983d50682 0x277c42681771179 0x64c14085cb0146) (w 0xf5410382b9053e 0xf5414f89de82ef 0xcfc1908d308503 0x23cc3a885d90f92)) (q (w 0x231442688bd0a9e 0x64c27081ef0502 0xf5415e82b9025a 0x16246f2417782ee) (w 0x22a2140ccf7084e 0x27fc5e2823b17b6 0x14cc57545cb8602 0xa0445484a101ce))) (q (q (w 0x234c18085cb103e 0x1d4431e865f118e 0xa06574899711e6 0x87c051806b1231) (w 0x2ef43c3833f040e 0x25d414087cd0642 0x231c4288b7b0c7a 0xf5415c82bd02ee)) (q (w 0x4b40c984e103de 0x188c67c8cea82ef 0xa063e88301173e 0x129417882070d91) (w 0x215431e833d0682 0x35242788bf487ab 0x87c2ce80a313f6 0x32f4190833f040e)))))) (q (q (q (q (q (w 0xa041ea82b9057a 0x23cc4e28a210ea2 0x153c42a81ef1a6e 0x230c46c88d11196) (w 0x64c270812d02ee 0x9d42c18afa825b 0x375c0f081970656 0x64c096833d0682)) (q (w 0x2a7453d832a82ef 0x5dc2c1833d013e 0x1ec204fc12d0326 0x12645764177826a) (w 0xf5634a809e8503 0x13c614f89df1099 0x176c2ee8b39093d 0x1ba455c85170a2a))) (q (q (w 0x34c40e688f30ea2 0x1fcc43a88b10f92 0x2954528449f93be 0x13c22e5c4270a67) (w 0xaf415c829f093e 0x1f9224fc193013e 0x12840738af30476 0x18f432f85cb1152)) (q (w 0x127c42887cd0602 0x64c09683d503de 0x4b41cd88d2825b 0xcea04fc09f053e) (w 0x1072096c321043e 0x4ec3c3439b863a 0x2dec3d58bbd07ab 0x13c609d8774893f)))) (q (q (q (w 0x16841f58cd709a5 0x81c2858d37138a 0x4ec3c145d98682 0x1e9c69882310d2b) (w 0xd0419e831d0bb2 0x17646e3851a8bb3 0xcf41a08a9d063a 0x34c45de86948bb3)) (q (w 0xae414f89df0f4e 0xae415e849f057a 0x127e0f7809f0bb2 0x39d22ecc13b0f19) (w 0x2a7418e88090462 0x176234ac33d0682 0xaf46f387b1177a 0x27c33b849f0d2a))) (q (q (w 0xd0224fc4a3013f 0xe6e252833d0736 0x12963d78bbd10e5 0xe6c15c82bd197a) (w 0x64e04f8193093e 0xc7465e82311cbd 0x176619e8341153a 0x176415e84a51bcd)) (q (w 0x27e04f8193093e 0x271a0c9c21507dd 0x353c71043ef857a 0x35c06a8c6919c2) (w 0x37ac6688ccd1c32 0x127e2bf825b0b0e 0xb5a252c427091d 0x11922ecc30101c2))))) (q (q (q (q (w 0x379414985c50a06 0x141a33bc4271bc6 0x5fc0d08d0708c2 0xcf41a081e1168e) (w 0x1a5463f85c08d2b 0xc2c1a081e105e2 0x27c2bf84e5067a 0x8c434a45c183de)) (q (w 0xd046e386948d93 0x202234ac33d0616 0x139434a85c10d92 0x7bc04f857f0616) (w 0x170619e834103c2 0x25d43368d1903ed 0x28c2c286970c7a 0x17046eb81690afe))) (q (q (w 0xcf41a082f1040e 0x36e46e945c1813e 0xaf415c829f0c02 0x1ec25a466d8b82) (w 0x34743ef830101c2 0x81c11586dd1a2e 0x10162028a508d2b 0xcfc4ee81e7003e)) (q (w 0x28c15e82b90d2a 0x2baa364c5850d2b 0x2024070822b09e6 0x1b2442b87d31be2) (w 0xaf415c809f0c02 0x19b405181ef0b82 0xcaa279c09f0afe 0xcf41a081e1150a)))) (q (q (q (w 0x21146ab87748b83 0x4dc3c6466d909e 0x19de2bf86768d93 0x161430086951b9d) (w 0x13cc2bf849f0b82 0x161c279c09f03de 0x355c36145c1813e 0x1d7c00781110e02)) (q (w 0x3ec73a8d95086a 0x764172812101fe 0xaf415c823903c6 0x15fc19e833f040e) (w 0x2ef46e9400f861e 0xa7c15c82bd001e 0x127c1878585067a 0x3e2e0809f03de))) (q (q (w 0x121c3368d231cc5 0x2aec10a878885cb 0x348a172c0a305ca 0x233442b878d042a) (w 0x1614243851b05ca 0x3c720829f0146 0xb9604f857f013e 0x81c3ef8a611a2d)) (q (w 0xcf41a0831d1bae 0x27c1f7866d809a 0xb945de800f0146 0xb9604f857f0b82) (w 0x24ec4e282d71c91 0x37c09986670cd6 0x17c269811d07d6 0x119c52880bb097a))))))))) (q (q (q (q (q (q (q (q (w 0x39d428d80bf0476 0x35c2c288ff090e 0x5fc56f829b04ba 0x2d1c178831d040e) (w 0x28c2bf833d0682 0x2114611884880bf 0x294234ac84f0eea 0x10ac05d871f9872)) (q (w 0x1722393c91d0b8a 0x387a39fc293164a 0x140c39f84650b86 0x78c6ca891d0e4e) (w 0x19dc15c83370472 0x345a281c2bd0b0a 0xbc41908ddd0fda 0x170c281833e8b87))) (q (q (w 0x19dc24382b90d2a 0x7bc02f82bd0b0a 0x140e051809f0afe 0xbc42a780f11b49) (w 0x85419f87850efe 0x140c1038bef1b6a 0x7bc02f85850cee 0x39d4051809f0afe)) (q (w 0x37c24a405f8a36 0x170c25a838d095e 0x34742a7807b17ce 0x371c3ef88091a2e) (w 0xd04178831d040e 0x2f9a281cbbd067a 0x3c41c98a230d5a 0x34746e0854f00f6)))) (q (q (q (w 0x1f7c5bd88091a2e 0x161428182b90cee 0x15fc02f8c7f177a 0x7bc00780a305ca) (w 0x27c2c385c1013e 0x36fc63f8e52801f 0x1014269405f9cbe 0x384503849905cb)) (q (w 0x64c3c58dbf0fd2 0x232c2c2888f00f6 0x21541f7882311a2 0x7bc2bf88d900be) (w 0x223a02fc00f013e 0x140e03581930b0a 0x36fc63f86b309e5 0x232c42a85030f16))) (q (q (w 0x208c02f857f093e 0x234446c809f03de 0x3e04f8587001e 0xcf457d830b0ff9) (w 0x3c49a8b4d009a 0x214c4e688c8809b 0xae45df405f8f9e 0xbc414084d2813f)) (q (w 0x17c3008b5f081a 0x15dc31e865f0146 0x17e6e7804d001e 0x3c4d189350cd9) (w 0x17c02680a30aee 0x156c65e404d801e 0x17e49a8b4d1ca6 0xe6a140c5770d49))))) (q (q (q (q (w 0x17c14089a31b76 0x3c0268823126a 0x27e2026c00f0af2 0x2cb202fc163057a) (w 0xa062138e390ece 0xd0429581e913b9 0x18045af8237081a 0x3c182893508d6)) (q (w 0x31a21cdc1ef009a 0x18f432f8b210476 0x37043fe8bda893f 0x27c3ef8d17093e) (w 0x28c49a839b1346 0x1342bb830509c2 0x3c2bc800f03de 0x2cea007c00f0afa))) (q (q (w 0xcfc721833d057a 0x37f2026c00f0622 0x37e417480570b02 0xc44026825b1226) (w 0xae450a404d801e 0xc445188b4f1b8a 0x7bc2bb8e3483df 0x1360078311009a)) (q (w 0xc4419f8e4319e1 0x7be007804d0b06 0x8040dd8adf1b89 0x96c48984e116c6) (w 0x1342be81ef0b06 0x33c2026c00f0622 0x3c699841d066e 0xaf473841ef809a)))) (q (q (q (w 0xd041928323060b 0x3c0f7833f1a66 0x1c8c3a08a2e83df 0x34c465e88f30a16) (w 0x81c14f82bd16f6 0x17d419f8d33067a 0xd021cdc00f03de 0xc7c182841d883a)) (q (w 0x7bc2fa839b064a 0x38e20f7c04d001e 0x2d0457d4305895a 0x127e235894a8737) (w 0x109c18244f38c6a 0x33843fe85c6860b 0x4d43dd45039702 0x170e23588188b83))) (q (q (w 0x13842c58b6112b2 0x3c0f780a30032 0x18041188e708beb 0xcf41a08a9d064a) (w 0x37fa336c00f1a66 0x12fc31b84d318ca 0x18041158e708cef 0x140c2f486770d2b)) (q (w 0xaf42fa8d33067e 0x7be00781ef0cda 0x7bc19283231ce1 0x3c699866d057a) (w 0x277c14f88fe83df 0x3204003800b001a 0x32f4698897b1a66 0x34cc4bd8c8116f6)))))) (q (q (q (q (q (w 0x34720f7c1ef001e 0x37041c985038af6 0x31dc29e854d190e 0x6d46988c1d09ae) (w 0x34822fac5771a2e 0xbc419282d9060a 0x1ec48c8207067e 0x28ac2fa857b1a3a)) (q (w 0x18f457489750cbe 0x269468b87df036a 0x15dc27089351a66 0x13400780a30032) (w 0x660f7857d03de 0xcf467882bd018d 0x1366998311067e 0x35ea063c4f10f31))) (q (q (w 0x35520f7c4bf064a 0x16ac31b44f18646 0x12fc19284d3067e 0x31fc2788e708beb) (w 0x15fc69985f50c02 0x2aba336c00f0032 0x23fa33bc25b0e5a 0x261a352c157199e)) (q (w 0x54a356c2590e5a 0x1ace17582e904b2 0x1c9e0e1825905dd 0x23fc0ad815f0591) (w 0x217c660885a8e5b 0x974589473f90ca 0x5340a785ba8e8b 0x83620b820c8ec7)))) (q (q (q (w 0x218c434890310c9 0x1e2607887988ecf 0x1f9612e89eb0b9d 0x2faa359cb8b0d65) (w 0x30ac42d47e993d6 0x2cc05a85ce8fdb 0x216c26b8cc69007 0x106e20d8bfc903f)) (q (w 0x208e236858512bd 0x1dbc246895914b1 0x160427085cf053a 0x2cd419448539046) (w 0x21c62668d5c8653 0x21f64af8da31941 0xb4464c95907d1 0x214c3b7848d004a))) (q (q (w 0x1604270825b156a 0x1236411887d12be 0x1234411cb7f14c5 0x11b44d6846d12be) (w 0x214e2668898891b 0x1f0a43ecced0929 0x35a4423889b140e 0x12bc47dc95d099a)) (q (w 0x21f4488c499095a 0x16042bd885312be 0x257c2c489ab091a 0x16044f2882290fb) (w 0xc43e895f0b12 0x12364d6846d091a 0x208e26484cf1105 0x2562246c46d0919))))) (q (q (q (q (w 0x21f625784d31762 0x1c8c6c88a3518cd 0x195c47582f11142 0x1ac10a8e27096a) (w 0x23ae070889b10a6 0x1cec01f849911f5 0x211c3e188eb0efa 0x138443e84cd112e)) (q (w 0x12344dd857b0b0a 0x257c2c088531356 0x124c21f8432807f 0x30243ecd910867) (w 0x1f0c43e895d0602 0x1604002863b1942 0x272a060c84712be 0x10741f5895d053e))) (q (q (w 0x12bc04f84d303de 0x211c44d81b50182 0x26ec2bd84cd112e 0x160442989ab091a) (w 0x161401f895f10e2 0xfe4af858912be 0x16242468e370d75 0x30601f895f0b0a)) (q (w 0x303c14f823b0685 0x2f3c3a487350c0a 0x153c28584d705e2 0x225c44e889b0eb2) (w 0x38cc266895d198a 0x16242c289ab0182 0x214c24689bb0c76 0x21c44af803f0af6)))) (q (q (q (w 0x3066678cfe807f 0xfa0f7c54f00f1 0x17ea01fc95f0b02 0x2f7467b846712d2) (w 0xd0e01f848d084e 0x10761cf8c0107d1 0x29441a989271449 0xd0c01f848d095a)) (q (w 0xfec20e46bb89c2 0x13841a1800514a2 0x162401f80d706da 0x1076267888686db) (w 0x28ec4488db503dd 0x2adc26788891116 0x26a420e848d1372 0x1cd609e879e83df))) (q (q (w 0x29442558c9f03dd 0x35c00286bb06da 0x7be2708343007e 0x18ec6748a651a71) (w 0x2f1c07f860086db 0x12ac1fd839f092a 0x7be01f81ef14a2 0x22244468a3b181d)) (q (w 0x28343a0872f099e 0xa6c11d829f06da 0x35c2c581811822 0xdb620e848d1372) (w 0xdb2397c4cf1115 0xd0c01f86bb03de 0xd4c40941ef89c2 0x7be0f7803f14a2))))))) (q (q (q (q (q (q (w 0x141c2bc852d0535 0x1d7c1b7842709ca 0xfc06b81ef030a 0x2ec1908c3883df) (w 0xd0e1a9809f1bea 0x236c1598a1703ed 0x121c689834312b6 0x26a40b4817d0a16)) (q (w 0x2ccc20e872f1372 0x305465085810cfe 0x1234002863b14a2 0xfc06b81ef0b96) (w 0x14b62b48a6a86db 0xae415e82e31bea 0x14b22b4c29b053a 0x35c14c8d0105c6))) (q (q (w 0x14b60df852c8d77 0x5f435d82b91be9 0xe8c2968c150ad2 0x7bc01f80d70b96) (w 0x29ac2a689228ad3 0xa7414d82e3053e 0x23b40f947598c76 0xa7c61681ab0c12)) (q (w 0x5a40be86bb1bea 0x15a44ad82130eb2 0x26e44d4850b0a5a 0xe8c2c0841d0e5e) (w 0x18ec1b68a51182a 0x35c0f785cb091a 0x15dc0f78583007e 0xfe0f7857f03de)))) (q (q (q (w 0xc8c27941ef935a 0x854690865686db 0x21243e288af0efe 0xe8e26488a9114e) (w 0x2f1a279c4c91149 0xd0c1b683a311c2 0x95426e82bd1bea 0x14001829d0536)) (q (w 0x297c01f84f3091a 0x29441a7818707f6 0x22ba1a1c1ef01ae 0x238452c434f8992) (w 0xfc001834306db 0xd0e0f78a5107f6 0x275404184c91ccd 0xa6c12a82c90346))) (q (q (w 0x35c246803f053a 0xc1a1836d03de 0x7bc52883fb007e 0x206406043438b12) (w 0x11ac270848d0686 0x25640028a5f086a 0x35c01f882317ca 0x1401441ef83de)) (q (w 0xd0e2c088228053 0x208a0f7c1ef007e 0x7bc01f836d8af6 0xfc2c2882283df) (w 0x1f9406c403f83de 0x7be2708589007e 0x1b0c49f8b5d0e01 0xdd41f4448d8c76))))) (q (q (q (q (w 0x1254212805112b2 0x55448883a9135e 0x26ac33b87e514ee 0x13844298589007e) (w 0x70417741ef83de 0x16040f7895e8a5b 0x11bc1aa41ef92be 0x12ac2548b2d08df)) (q (w 0xa4c5fd848f095a 0x109c2e78745007e 0x55425589ae8ad3 0x1d1401f856906d6) (w 0x4422b4c4270b9e 0x109c5294111899e 0x12a423782808caf 0x3f424783050956))) (q (q (w 0x15a4088865700b2 0x109c01f8745156a 0xc1626788908503 0x109c140853309c1) (w 0x13243f741ef83de 0x7bc59285ce88df 0x1324454453389c2 0x2c10381a88ad3)) (q (w 0xe42a6857100f2 0x1744025807f07a2 0x149c1d085c507d2 0x11ac2308a51164a) (w 0x127c6fb8b6112b2 0xa541498df7136a 0x16042708533050a 0x354237882309e6)))) (q (q (q (w 0x7bc4d68569007e 0x119c5928b2c8073 0xe40f789ad08da 0x1e61a184e08073) (w 0x26d201cc1ef0072 0x174426a835711de 0x17242e7846508da 0xe8a1e8c25d0856)) (q (w 0x206448d84d3097a 0xfa42c4807f0cee 0x10841aa83a108ba 0x15a41e8846f08d6) (w 0x7bc4d6803909e6 0x20642fd43a1807e 0x171412a846d08ce 0x11ac2c083a10b9e))) (q (q (w 0xdaa12ac1ef135a 0xe861fd89590842 0xe41d0807904a9 0x7bc41181ef135a) (w 0x226c4e4889c8073 0x12b44ae84cd112e 0x2c424b8493071a 0x298c06c89bb015a)) (q (w 0x1e64d6895f16fe 0x225a056c4cd1261 0x133444d41ef899a 0xe403c885284ab) (w 0x24442494079807e 0x29dc4f586ad0166 0x214c4d6803f1356 0x2b403c895f0b12)))))) (q (q (q (q (q (w 0x1e64af8581007e 0x2b600481031805 0xfc2c480d917d5 0x257c1d480ad0012) (w 0x1e601c89ad00f2 0x253a1d0c58917d5 0x18d42b98325020a 0x57c6978a190c62)) (q (w 0x12b40a9815d02aa 0x1cb2082c03f0222 0x11b401c8105007e 0xe7c1b5410580f2) (w 0x35421488e706e6 0x1e401f84ad020a 0x94c2338970820b 0x11ac01f858914ee))) (q (q (w 0xdaa0aac82301aa 0x5520afc46b0846 0x11bc23680790072 0x41603c803f020a) (w 0x180a0aac45f091d 0x142c31d875711d2 0x5541c689c884a7 0x94c24684991316)) (q (w 0x1c04361893f0ba6 0x11b437e436b807e 0xfc36086bd06d6 0x41608280790072) (w 0x239a1b5c39f02bd 0x10a41b9836b0d46 0x1e401f810501aa 0xdae26488aa820b)))) (q (q (q (w 0x35405b858914ed 0x35440b815e873f 0x229a1d1c0791046 0x67c30043d18992) (w 0x11941e684bd07ce 0x57c1fd83a3073e 0x1e406a803f1046 0x416082803f08de)) (q (w 0xdca0afc5810221 0x57c06a84290b02 0xd0c0828079007e 0x40c1d04105820a) (w 0xea40aac155092a 0x57e2568009007e 0x117c5288b3716b1 0x7a4221419f895a))) (q (q (w 0x107c512857302ca 0x67a1a1c4ad158e 0x1e4082815f0a82 0xf1c405419f8072) (w 0x107c2568343144a 0x57c01f819f06e6 0x150403c8039020a 0x41403c803902be)) (q (w 0xe401f815482bf 0x4141d4800900f2 0x67e528807882ab 0x67a129c25316cd) (w 0x123a0aac1550956 0x117c536419f874a 0xe7e267888c8687 0x1e21d0c4cf1111))))) (q (q (q (q (w 0xad21d1c1050686 0xad623689b90ba6 0xfc1d183730822 0x57c182872f00f2) (w 0x10741d08039073e 0x174c129415582aa 0x1e4351815482bf 0x160c1a187e882ab)) (q (w 0xeac01f8b69091e 0x1e408281550072 0x208a082c0790d46 0x55608280791932) (w 0x94e03c846b1296 0x5541a7849902bd 0x15a427989b504a6 0x4141e8803906d6))) (q (q (w 0x208c2c0807908da 0x1c4c2cd4039820a 0x2fb203cc63b0a6e 0x41631d854f13b6) (w 0x2d640b281e91c61 0xe9c2b94155895a 0x2dfc2568b5902aa 0x57e2bd803882ab)) (q (w 0x3545ec425392be 0xe94081849486d7 0xd0c5288beb0747 0x15f401f836b0222) (w 0x208c01c8c470502 0x208c351825302be 0x161401cc15f04a6 0x2112129c95f02bf)))) (q (q (q (w 0x305c3e08db51c7a 0xc1424383a1099e 0x4442148a1c8503 0x133c42243438746) (w 0x67e0cf8ac686d7 0x94e26986a304a5 0xe9633c81af02b1 0x94e0af82531045)) (q (w 0x1dea1d3c5790071 0x133c51443ab899e 0x31941a188230502 0x15fc4d4846714a2) (w 0x94c01c8587125a 0xfc411895f074e 0x11b41818a508073 0x257c1298039007f))) (q (q (w 0x109c339848e8073 0x208c4af82530072 0x12ac25488de8073 0x57c12988230072) (w 0xe4267882c8073 0x1044533830482bf 0xf1c156848f16b2 0x29444dc8d131212)) (q (w 0x257c31d846d08ce 0x2b1a129c15f073e 0x34fc3a442818f6a 0xab42c386071352) (w 0x26e4689841d0ba6 0x257c31d846d056a 0xe7c397841102be 0xeac54683a107d6)))))))) (q (q (q (q (q (q (w 0x257c140841f18ca 0xfc18242b589a6 0x134c4af82b50607 0x25d42438bc2856b) (w 0x6ac0e1874b1352 0xeac535836b0c0e 0x91c2e982ad0e5e 0x344c5468c65078e)) (q (w 0x294412989091372 0x257c31d846d08ce 0xad4269815f073e 0x94e4af84d30606) (w 0xad601c84cd105d 0x1e62a784d700f1 0x2562181cc9904a5 0x13346624343883e))) (q (q (w 0xe7e1f1848e86d7 0x4121d3c58504a5 0x142c44e807916a2 0xffc12a83eb099a) (w 0xdac4ae825309a6 0x1e618188531376 0xc0c03c83a703dd 0x1e42c0825280f3)) (q (w 0x1e4605825280f3 0x1e4181815480f3 0x41612984d307fe 0x1e408285810bd9) (w 0x134c1ff83fd07f6 0x1324418407984a6 0x325c4d641058072 0x1e40aac82309a6)))) (q (q (q (w 0x44405f81b080f3 0x172411d80b30516 0x1a7c47486070ba2 0xab431d871d0e2e) (w 0x1cba088c15f1a26 0xe340888acb0af2 0x109c249848f00b2 0x2cb426a84e100f2)) (q (w 0x26e41828ac706a6 0x292c03c84270742 0x16603c8427091e 0x44615a82ad1a1d) (w 0x134c4ac8425073d 0x16602c895f00f2 0x1e4213828109a5 0x1e4213848f1496))) (q (q (w 0x6c62bd895e82bf 0xffc1fd8b0912b1 0x57c4af84d304a7 0x4c202cc07900b2) (w 0x1e202cc05908da 0x1646d780590b96 0x1e6351805982aa 0x18842a7857b04a9)) (q (w 0x214c30387431302 0x18ec6888581055a 0x12b44ae82b50932 0x4c603c805912be) (w 0x4420aac0790361 0x153c5ad411180f2 0x160430288530e86 0x126431d81ef0a16))))) (q (q (q (q (w 0x12b41b5895d12be 0x161403c825500b2 0x1e44af81550222 0x55453189ba82ab) (w 0x55603c80590956 0x1384506864d0b8d 0x15ec12a858503de 0x4c45d985810ba2)) (q (w 0x5544af82b50072 0x298c03c89bb0222 0xdb401cc0590956 0x198c109895a80f3) (w 0x153c68882ad1246 0x142c08280590c76 0x41601c89b50ad2 0x246c082849f069d))) (q (q (w 0x1e42c2858909e6 0xf444d6882300b2 0xe441185810072 0xe601c89ad08da) (w 0x1da202cc06f0325 0x10945634079828a 0x51c3b5410586a6 0x1e43c741118286)) (q (w 0x4c61df83ae80f3 0x51e1a08a37067d 0x289a0aac65b0209 0x1e20afcd0d131a) (w 0x18fc57540798222 0x23ca088c301036a 0xa9441441938072 0x191431f88d28363)))) (q (q (q (w 0x224426388ae83df 0x39344574255919a 0xa9670d88a68503 0x23420a2c1450f1d) (w 0x120215ac63f0c82 0x2452181c03901e2 0xc744f443058072 0x1e7c0a187c0869f)) (q (w 0xdb601c880486d7 0x3c449c439f898e 0x1e6a1d0c0390726 0x1e3a1d3c7bd026a) (w 0x25f408843ab827a 0x2224448888f0f82 0xc0449c41118072 0x1ee21d7c03901ce))) (q (q (w 0xe43e8878f0eca 0xebe1c983ae87a3 0x22a43e2854f1615 0x29121f3c039056a) (w 0x1d4429d84c705a2 0x24544798a2106c6 0xe42a786411a6e 0x258c57942d18726)) (q (w 0x6d41d043fd8072 0x3c417c83fc8743 0xe40b8868887ff 0x1f3416887ca883b) (w 0x4fc09e876885a3 0xc0407383fc883f 0x108609a87a287fb 0x108e320864310cd)))))) (q (q (q (q (q (w 0x69e1e283cd034d 0x1f121e6c1ef11b1 0x10a63d1885f0286 0x110e4cd83fd0f79) (w 0x110a1d5c1390755 0x10a4236899b07fe 0xb421ffccd70932 0xb462bc82b507fa)) (q (w 0xb44453857907cd 0x11b424c857f0222 0x44601c85870146 0x223c3e0863f07f9) (w 0x155c70e42d19106 0x15dc3fc80a30f96 0x1f342ee85db0afa 0x1d04156850b0c0e))) (q (q (w 0x1e3c3dc83d11456 0x1f443e487b30f7e 0x19b41fe8ae911e6 0xebc46543d18072) (w 0x15f42bb89fb0fa2 0xb2c1e882b50c7e 0x155c45342d185a2 0x14444548b8d0aee)) (q (w 0x277c2ee85db0a26 0xab45cf86250c12 0x23cc41889810e82 0x18fc180866d15d2) (w 0x22b43d187c5114a 0x294408883b305a2 0x126423683ff19ae 0x88c63041118072)))) (q (q (q (w 0xf46139833c85a3 0x1f4a1f3c3931595 0x8ec6db41438286 0xb6416d84d505e2) (w 0x15f40518df10a7a 0xe446682810596 0xb6c0f78ae885b7 0x1bcc4cb865f1442)) (q (w 0x233412a83930dee 0xa0446c88af1122 0xab441f42db8072 0x7bc469866d13be) (w 0xb6c2bf8577118a 0x23643d8814310da 0x44424c846d19ae 0x191c44741118072))) (q (q (w 0x191c42f42db90b6 0x351c43343fd915a 0x84c19a43ff9342 0x223c322888a8853) (w 0x232c32288c68887 0x22b432288a888bb 0x1f1409b877e88cb 0x230c32288be88df)) (q (w 0x44624f8110891b 0x266c46c864710d9 0xe9e1d583a68993 0x2d4c3e089e70f95) (w 0xeae01c8ae9132e 0x13362958b150b59 0xf2c26682370c01 0x317423384c3078a))))) (q (q (w 0xad41e644cf874e 0x1f0409a879e856b 0x1ea409a87ca879b 0x136c1e683e709e7) (w 0x144e01c8ae91456 0x22443e98acd1199 0x2cb426a85128a4f 0x265c29383ab0822)) (w 0x119c01c82b515d2 0x1d5c4cf0932 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,9298276011972355948638),(12,9150620994589386866782),(13,487301631484064890391735115939970007236679),(14,130868802688602808906743815),(15,936845490791784588),(20,1089990971020664967),(24,6124994650490130194503),(27,954875282531164297),(28,95),(29,6494010598407284031622),(31,1139543761397407953),(38,76473708756678421620678839),(39,792727552393306248),(44,37783101309046414865981457),(47,76171218835662160956563612),(49,1504246261309030414),(56,11585037196439035723823),(60,10470162497),(79,106115154485405),(81,11677712430),(83,126033542186047456325828627),(84,990895282651816076),(86,8929210537655118815371),(94,121508115734677),(96,76171477315281164759916679),(99,12483428410),(109,14362787991),(110,1540294300586926150),(114,139102919041178),(130,8966171583096624423118),(131,119857237680263),(136,8966113035201688485947),(144,6936786505969716838540),(148,52174511276858908223245567086349860904),(150,869295894897729693),(151,1089998668676251814),(152,1053957225595887754),(161,1134992876326363161),(162,85766269239313),(163,76171477090079192823234716),(168,9187347844052834156712),(169,94018043199622),(170,8966171582546465898696),(171,124804368777350),(172,14905419600110310195234),(173,92918531571846),(174,95117554827398),(175,34758831188952601950634006),(179,194621209362531),(182,623997044361407791257462661287),(186,1094477526137757862),(187,16912449565),(189,788223404620783751),(195,133604085973038),(196,55919534564749182701256838),(201,3383424),(207,8634067138824709456011),(211,1049460222970953873),(216,1116998272918487097),(220,10994736881380184383498),(227,9187577560622870315190),(228,1053944579064430763),(229,1053937981860438154),(234,139104060121269),(247,138554572284025),(253,7121289990348647784615),(262,111829881547431942942285874),(264,76473745663680668939780273),(267,4612194984015461744688),(268,4237577169922119083631047376055497164277121058),(279,1085466478256726161),(288,842273747645841542),(293,1058452027854921882),(294,282280554095039643588122443794),(295,18943527388892315203066625550404968466),(297,1139544312092696783),(298,856730678146176996341057290266),(304,131957033582760),(305,1089973376620331187),(306,1089971177462849682),(307,599232499111769452597506064552),(309,76473745650164369345388712),(320,9298140883638609731611),(321,129206978396246),(322,1139544311555612853),(323,76473745650166568704188588),(337,14351864157160289263626),(338,940906974040123966614305194044),(341,38690090848697360352673840),(346,138555110064257),(347,2028399433919380983149711151349784),(358,38689869460746878073782314),(359,16175038679),(360,136902151102633),(365,1117005970171502670),(370,14765711505),(377,103916131229862),(378,14698545309),(382,16711917787),(385,1558296054712647739),(386,3506304),(404,76473561092630749182853276),(408,7627097171416228316220263823319101),(417,986406530055807183),(422,9335169527061703000269),(423,136902151151773),(424,1080981022584717456),(429,128106058154153),(433,3514715),(435,15052930516600733884422),(436,12027736550504451858438),(437,113260167282753),(438,2842752),(441,8486470663288824971398),(442,126458200121478),(447,995413729243398294),(448,7121294492848293650486),(450,5111781311528574055189794104524856),(453,1121529913046163637),(455,2028466291749516073564784185065478),(460,1558304301049856011),(461,8486331036855090684078),(462,1121502422705299632),(463,4722848418613416288282),(464,32342160285471893807915055),(465,990912328303599755),(466,145657470096019569166547280476480911769634),(467,1573020),(469,41875712506516145018320114234558742619),(470,73148720008353628869181578),(471,309517351981630540618521722909),(472,128657693171867),(476,109411771653779054783848495),(478,76171513983568989845381297),(486,13825704014),(487,76472675504789025985822864),(488,106115490029747),(490,131951059927065),(492,139103053684881),(495,1134973634403524632),(499,109412398870107956041179215),(503,8929264569304701395113),(506,1135043461848514770),(507,16174006318),(508,247613398288011824690650169360),(510,1117012567241269338),(511,136355549544577),(514,14430118033),(515,1085495067303846033),(516,16980517073),(517,136905372704925),(525,19109680895795185690677187267669344262),(526,4722830383870988599310),(527,1179713),(528,14630469661),(529,131954281291901),(532,96718788444595699669467183),(537,8929215044004330291346),(545,1117024662808698958),(551,869295894763380881),(558,1117024664687747178),(562,1117024663614005338),(564,9335174031210683580598),(567,119857237590106),(573,16175038609),(579,113259361722383),(581,8154375214670621786268),(582,1117024664419311718),(591,16980353239),(593,16644276344),(594,1094495670428688586),(600,1139531116342476954),(602,32340979549718945017839630),(610,4243192539750297124886),(611,12765628834750780792858),(612,138555109671041),(613,12322888959833657655343),(614,74962293209714411527741616),(620,194620672491619),(621,16107405424),(622,136355885244595),(624,15705358563),(625,16242229475),(626,16242262243),(632,139101174341777),(633,15704752234),(636,963872585375948886),(640,846820508149126330985944309782),(641,1085466477786890318),(652,139104932995265),(653,16107307120),(662,842270998598467723),(664,599233709255209296722970951818),(682,1139544862318362829),(684,75264524470952838343073969),(685,106115490046133),(686,126454307012633),(687,111830250545370408986271794),(689,12322888959833724805134),(695,1558296054712582203),(698,1135037413930541228),(721,70374583222327),(724,76171514204247570341306537),(725,130307833077937),(730,13651113095330339184727),(734,101167352135815),(736,102265050841113),(737,16980304080),(741,133606435152087),(748,1414199006430904349),(751,62476312257366017395436917140472004674),(752,4125806661722910743014263376384913609589063714),(754,1121529913046376658),(758,76473745650166570851860680),(761,599233709292125307270466224332),(762,139103925969053),(764,1135041812513841332),(767,134703127953589),(768,1278096),(781,16712081617),(783,62481180045575623294736281731837919280),(796,76473561182725833286451372),(798,28992077918),(805,14351864145614343323654),(807,14315123789751604543522),(808,14942159955973048975366),(809,15089733908562725388294),(810,15089887040847405711394),(812,3449143),(813,14832853192),(814,1292559484488826894),(815,3547451),(816,13872528072909484089400),(818,14647165183078376472610),(822,1116998822741934174),(823,3547423),(824,14794739135668052885538),(826,3187043),(827,73450729886136376067539078),(828,14942313105852063088706),(829,15704342545),(830,2040021),(831,8929061901822569136274),(833,282270278373146871828672757766),(838,316946806048744545341571121166),(840,846779546028187787),(841,108202661326189092844003375),(842,869293696008650908),(843,12483526714),(844,31131869222130632009891854),(847,3547447),(848,9298276032309361516649),(849,14832853207),(850,623996742166607659126263726214),(856,136351656190009),(857,6936818045462168944774),(859,3547457),(860,14361747479),(863,2028466291749516060052333485178886),(864,1089951383434608754),(865,1080944184179867760),(866,1010195646232350740450671951938),(868,138548129792029),(869,1810641),(870,98967590625448),(871,3023183),(872,2810191),(873,8929215044004330766538),(874,3514703),(876,12618090917005437362255),(877,1053958323832209555),(878,810742502202245148),(879,132504104665233),(880,13208413754460270772294),(882,13577366650333239574576),(884,576527279736995896),(886,316950432973840415854866948125),(887,8043622688235273388188),(890,4722789871818260496410),(893,851266649557827642),(895,1058466323049701515),(899,8855473062466562695215),(900,1396163716999209010),(901,1859759),(902,9335151511563211866289),(904,1080943082922696719),(906,2973999),(908,6288294749438710112992674367979542),(909,2974031),(911,118210117738644),(912,96718677800186443045756969),(914,13651153631026661179442),(915,8670811988390866796691),(916,106114617548957),(917,136355885326525),(920,287236849347309189185243791398),(921,3449203),(922,13825065025),(924,13688002049638943612954),(925,14765645969),(926,9335174031210683621558),(927,7018293144695921616952871096942618),(931,9335169527061300281544),(934,38688983926947801589170246),(935,777500098112323837167787278395),(937,1139539913106481325),(938,16175038671),(941,1139544312226742453),(942,1693419988130340967),(944,8929070911221921120426),(945,203417369329699),(947,4908922549542408554641803662852134),(951,133605831123122),(952,70729097265498520244568235),(964,102260688511000),(969,80273610948632),(987,4722888963654916227154),(1002,136905439797450),(1003,13577348635934796931113),(1005,819754099772031030),(1007,837768498281513018),(1009,864771402066083904),(1010,8966153571994233585811),(1011,9298194954321929101383),(1013,963869287847886934),(1014,8486466157489234174016),(1016,1053937981860438171),(1018,309521584107542002496432750657),(1020,2454431560583041301546289728946210),(1022,98968060395688),(1024,9003105606939157643476),(1025,133605830647955),(1028,1135006073687965820),(1029,16980336848),(1030,1089992070801309908),(1031,1950089428668301334),(1034,9335169524304802873450),(1037,139104932716744),(1038,16980582607),(1039,7342742365850772844723108072390698),(1042,8633923006042299809964),(1081,136349106503705),(1124,954876934013632654),(1133,1080969473349263407),(1134,196819561537571),(1137,2941231),(1138,38690090808156164995727385),(1140,3449209),(1144,1035947773545725979),(1145,27717009502),(1146,16174948508),(1147,13872528070710124879897),(1148,4612231011163011735577),(1150,869296994879168658),(1151,828762946549137542),(1152,3481959),(1153,38689869460746878073749542),(1154,2170465435547780508135207559380998),(1155,544999334170386526),(1156,14228791499),(1157,7600923328665922953231),(1158,981870491076804751),(1159,11142297321521979711530),(1161,1094478076094898346),(1163,2089320948200596116642836349575182),(1164,11142315338119512449038),(1168,2028466290842674116885172300431366),(1172,139104596893867),(1173,995401079087382592),(1174,14765744282),(1175,1139513522008596634),(1177,3481935),(1178,132504104657065),(1179,232756908816962640674497576974),(1180,232760536037143348928926007322),(1181,3416379),(1182,2580767),(1184,9298028310144627409052),(1187,121510733422799),(1188,28186771550),(1189,16980353224),(1190,139102986444973),(1192,16980336794),(1193,3481903),(1194,1914056233065955342),(1195,105558351282222),(1196,14228791503),(1200,8634112159971199967296),(1202,1139544311153205436),(1203,2810167),(1204,139102919491794),(1205,3449175),(1207,2547999),(1209,38689426680315922522431502),(1210,3547439),(1211,1544761063621574670),(1213,139101174358189),(1214,8043708243427744768027),(1215,1139531116342493384),(1216,3416445),(1217,3514655),(1218,869297544769192109),(1220,1139516821147631770),(1223,18136064257745605194104854),(1224,1139547611231699122),(1226,139104395960529),(1227,3416411),(1228,2842967),(1230,1117010363989803073),(1231,1135022013384884302),(1233,132504104575133),(1234,139104395731117),(1235,138554572283928),(1240,8929260079443331440723),(1241,8929206021953145167936),(1243,13208413754460270542886),(1246,8633913996085943459883),(1247,1035930179346415643),(1248,4722884453457749270607),(1249,7121285486199667286183),(1255,136351858475181),(1256,206716776947813),(1257,8634062630277010899082),(1259,8486484158686758821927),(1262,9298010295746184970396),(1263,4722911480553876996152),(1264,102816753819802),(1265,16624574905800796888285198),(1266,73450877460088965743984778),(1267,4722848418613416312911),(1268,136902151209141),(1270,3416435),(1272,11142315338119445266446),(1273,9150639008432972570679),(1274,93698170950993854387904562),(1275,32340979549720044529565710),(1277,9150639005139001606187),(1278,11437445227251558113302),(1279,38689574254271261716135983),(1280,91276150149420264703877134),(1281,14020088512500852293692),(1282,13208332681418425950255),(1284,1616823056242884630),(1285,14020592919508079771708),(1287,927808048926761015),(1288,139102985822269),(1289,16617195854582279560451134473835200518),(1292,136355885498548),(1293,111225898279992691517685777),(1294,990912328639144083),(1295,810742502202146832),(1296,3481963),(1298,9335169527061367455956),(1299,11585073225236054728730),(1301,3416427),(1302,284758853980834193189330411567),(1304,1085473625686335657),(1305,7121204400513036157064),(1308,134156727500975),(1309,9298248997517256466510),(1310,8633918497494601515146),(1312,1139544860908855483),(1313,747786514375139103323181146126),(1314,14020088508102268911676),(1316,12953493680),(1318,188022327492663),(1319,3449191),(1320,1761484),(1322,129207314825421),(1323,76473708734137883092770989),(1325,120410617782426),(1326,16443343048),(1329,2040012),(1332,136352328261805),(1333,1090000867967975594),(1335,13208332681419566997542),(1336,1914089222441615402),(1337,100949475365900790123339790),(1338,1914056233065988110),(1340,12953518129),(1341,1080970025589129360),(1342,1364621477110136854),(1343,134706416558269),(1344,2028404386284037923462673126735878),(1345,1135043461982617789),(1347,16712081627),(1348,1116994424628740273),(1349,1116998823077920948),(1350,16174973137),(1351,16980582608),(1352,16644751565),(1353,76473413581743948660539564),(1354,14765686987),(1355,1094477526070542490),(1357,869297544030929050),(1358,12953518253),(1359,1802441),(1360,16980476117),(1361,16617114724944771795730637837180223498),(1362,1139547611231781084),(1363,1135039056150757441),(1366,13826056343),(1367,1094477526070509718),(1368,12953550905),(1369,139104597270716),(1370,1094498968359362743),(1371,14765629585),(1372,576527280542302264),(1373,563016481593081912),(1374,1745104),(1375,12952477745),(1376,1094478076094881946),(1377,8892199937224012562579),(1378,1099011915513651410),(1379,8634067138824709456076),(1380,66498631687124958158471313),(1381,13356005721448725102666),(1383,28455207006),(1384,869297544366366874),(1385,4722789854223926706202),(1386,134702725243050),(1388,9298280542513306992820),(1389,1099011914909311159),(1390,1544765462205054998),(1392,8966176068551893532811),(1393,106115221495953),(1394,1035925232752582790),(1395,139101174431901),(1396,27918336094),(1397,4722789854223926640666),(1398,4612231017210527318076),(1402,4722929496601989464156),(1403,106114684625033),(1404,106115489988665),(1405,8486331036855090659496),(1406,3514711),(1407,9335151511563212128460),(1408,9335169527061702877384),(1409,4722789853673566847002),(1410,4722789852024635015190),(1411,38690090763120168722120729),(1412,9335147007963584700620),(1414,4929100957977402257311998371430447),(1415,1121529913046130869),(1419,4612194984016132948048),(1420,132504104698025),(1421,8855491110951476633678),(1422,1950088878576943126),(1423,1121502422369616022),(1425,12765709907790410670109),(1427,70729281737447804836888721),(1428,282281160218219458583758716934),(1429,9187577558973266985127),(1430,9298276039463033012434),(1431,139104597409992),(1432,16711819471),(1433,13758603409),(1434,139104597278893),(1436,2535600817311215543840439949131810),(1438,34760602292582301121044559),(1441,1139540462862344379),(1442,1094478076094898330),(1443,8855306451275415355536),(1444,12953518141),(1446,132504104689837),(1449,1558314196654506013),(1450,103366642786331),(1451,16711917725),(1452,1139547061408858332),(1455,132504104698001),(1461,1139516821147566234),(1462,8929066404872709161106),(1463,9150512902143969075257),(1464,1058449279075721355),(1465,869297544769167533),(1466,16175038676),(1467,73450729886136926427529384),(1468,104575551798932480008347677),(1469,1080962878159519856),(1470,12766687193307663786071),(1473,8929215044004330725581),(1474,116009685147786),(1475,93696068076206599713513494),(1476,136902151209143),(1478,539769061058762446553242501160),(1479,73753441168080973772538068),(1480,851282596369686674),(1481,6774938895399978805198602399047727),(1482,1085495068377850032),(1483,109420847483397314911485994),(1484,626472622208523650349258932396),(1485,1540294300586926102),(1486,8929066404873044705419),(1488,2535600816102142132265419658395682),(1490,15089733922307694616582),(1491,14942272563556993163270),(1492,14832697501),(1493,102816485294234),(1494,139104060350652),(1495,986394433816969373),(1496,16309305557),(1497,14362787863),(1498,119861130453138),(1499,136354207547604),(1500,1094478076094881962),(1501,136355885269192),(1502,106114483200145),(1503,106115221594269),(1504,103366643761299),(1508,1103514961828012178),(1509,120410617741466),(1510,109411771653782901061181479),(1512,1094495120403939478),(1513,98416425255046),(1514,8966135548799832473746),(1515,114852675792886373519163437),(1517,1094498968963571890),(1519,73450582456316567458594962),(1520,9150454358104572559533),(1523,32644945066125572801159182),(1524,32644945066119525420056590),(1527,8855274904080005603375),(1528,111829918476942290041921591),(1529,1878064824006098994),(1530,4722789847626051567654),(1531,11437499272096421175334),(1532,1121529913448792245),(1535,8670987648569556943002),(1538,1089992620221554834),(1539,11585118260682304167978),(1540,1139531665762648237),(1541,16711909583),(1543,13651113095330943262770),(1544,968374537145409671),(1545,13577366650333306880080),(1546,129207314784410),(1549,927847080649941007),(1550,1089970077414260850),(1551,869293696008708231),(1552,7121253958802984001682),(1554,846779546565165203),(1555,9335169527061367193780),(1556,9298276039463032791218),(1558,102816753819818),(1559,76473487157030168680571050),(1560,9335151508261589835914),(1561,833262149740863630),(1562,9187573050425635963059),(1564,112712559599764),(1565,73450730012249808406995078),(1566,111225640025577860217970735),(1567,9187532497135450030186),(1568,15906562251),(1570,131951865233433),(1571,1974499),(1572,1139547611231781052),(1573,7600878270131204579382),(1574,8486321992267675230262),(1575,53199082445646305766228104),(1576,106115422945461),(1577,9335151511563211866284),(1578,626471413208682846405227020459),(1579,9335133471323024957615),(1580,869298094726357162),(1581,106115422920874),(1582,1135028616763613340),(1583,138553096478876),(1584,136902151110825),(1585,139101174456496),(1586,14228791441),(1587,13577348635934797389872),(1588,9298276039463032750258),(1589,1139531114798727325),(1590,1139516821147680944),(1591,139104060244156),(1592,914332989407846546),(1593,9335174003719671251113),(1594,37783396502000237560561704),(1596,56826586155609843818239467277732888582),(1597,1121502422369714342),(1598,128106997809320),(1599,106115154387089),(1600,106115154436265),(1601,134704335896755),(1602,9298212923638247186507),(1604,1139516820946280621),(1605,8929061902373466046630),(1606,8892199938323725557814),(1607,819740898048262171),(1608,7121262966551994310710),(1609,14698127514),(1610,12214255633),(1612,14765711567),(1614,1139545409590984885),(1617,13208386729564038815782),(1618,1139516820879220912),(1619,869298094457921712),(1620,224308023345251),(1621,75264635363083714307678375),(1622,75264635363083714307678358),(1623,1099011915244781735),(1624,98967926169768),(1625,1121523863249158325),(1627,9150639029324163661929),(1630,1116991675178483832),(1635,13355924648408021327914),(1636,103366643605651),(1637,108203104088588605979025455),(1638,8633945524040772264110),(1639,76171477315281164759933111),(1641,623996742166819330510323900585),(1642,139104060399804),(1643,14832820381),(1645,1000293334364073782189368819741),(1646,73450729886136926427553966),(1648,124806650757288),(1649,842273747646120104),(1650,98967590600871),(1651,810742502202335366),(1654,136903896195275),(1655,1121502422705234089),(1656,626472622208523650349258932401),(1657,108203325485551235583762502),(1659,1099011914909573335),(1661,6899906535768945041562),(1662,842270998262898835),(1663,1094477526137757831),(1664,6899911046515666509959),(1665,136899332292742),(1666,968375087236792467),(1669,9298280542513239957673),(1670,11437499272096421175318),(1674,98967590600728),(1675,1053941280395296874),(1678,927840490828922958),(1679,8486430115490425069607),(1680,119857236893723),(1682,8633945489401927565418),(1683,1053928081825685531),(1684,1139547611231748280),(1685,8486484121854260568154),(1686,136905372475561),(1687,1139516821147631786),(1688,1035926881885814886),(1689,139101174423733),(1690,1117021357562339383),(1691,233104854622302),(1692,7505115550093248009750285254524978),(1693,1396163716999208998),(1694,31131906138138427236147242),(1696,1819518574713471015),(1697,14942159963120948363279),(1698,827014676888993628745944915982),(1700,109412398870107956040917039),(1701,15435874369),(1702,106115489980561),(1704,1099011913835569335),(1705,124806113878154),(1707,37783101309054662545375249),(1708,247607957310063223079140941863),(1709,123617129618052973334986786),(1710,14362869846),(1711,108203325476538538166509615),(1712,1914089222441812010),(1713,73450582451812417672675496),(1714,1099011914439475347),(1715,14351864159359312551942),(1717,4612194984015730294826),(1719,16711393425),(1721,1139535513248047272),(1722,13577312602188029632529),(1723,8966135553199758000274),(1726,9335151511563211907253),(1728,792729753094307879),(1729,28411970635968100255842318),(1730,14362476630),(1731,8966099522201434030248),(1732,16711901391),(1733,7121240444704224657556),(1734,1094498966950027442),(1735,69520208325863988654358696),(1737,16712081628),(1738,117110606110860),(1739,990895283994075281),(1740,1139547611231649980),(1741,38689869402176441069002778),(1742,9335043399330544656560),(1743,14362574934),(1744,8855491099955487432747),(1747,174245343079428345645767602044337928880162),(1748,8892393607401084952716),(1749,1080963428250927248),(1750,16711811229),(1753,927843781712404495),(1756,106115422855313),(1758,282281160218219465731658104847),(1760,981883686357368922),(1761,9334921798841533825192),(1763,869293696008462448),(1764,136902151053457),(1766,138548935098393),(1767,16912711804),(1768,9298240005716868702286),(1771,8929075414271926919334),(1776,8965959893569615552647),(1780,1135026965348057115),(1782,1022435325195247754),(1784,9298212957725321977899),(1785,8855477611152610369702),(1789,1000289707586574404256400736290),(1791,8855504605810728960144),(1792,981886983817609243),(1795,1094475326778867880),(1802,38690238436166247341867100),(1803,15503065112),(1809,9150512881256066572303),(1810,76473413397076021429518480),(1812,15906685155),(1813,1053939631262097546),(1815,986394433817034909),(1821,15680196381248863199246),(1823,594281947880267333963476230187),(1825,106115422937269),(1826,136353804845256),(1827,9150666042132076757136),(1829,7121294495597341245596),(1833,9150454359204419666040),(1836,132505984000209),(1839,16644178040),(1840,16912449553),(1843,14630912090),(1845,16241623154),(1848,98967590600860),(1849,138548935262332),(1852,133050571571225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e3428a83f1162d 0x176c3eb82a5060e 0xecc39187510bba 0x130c2a788f31c2a) (w 0x161c23388a9030e 0x1f1462e84990af2 0x22bc456863f114e 0x81c26643078072)) (q (w 0x15f40c3807b12e6 0x22b431f800f1062 0xf2c1e288a5115e 0x220c18384670986) (w 0xe462e83a70756 0x1dfc1788d4c878b 0x2c5c3a883f3054a 0x22a42c5850b11e6))) (q (q (w 0x18fc18388a5078a 0x220c45788ad114e 0xe41d384990756 0x2842ed824e860f) (w 0x2ae4146851104da 0xab40b886e913ea 0x21e43d588bf1072 0x18f434f88d1116a)) (q (w 0xab44ef424f8072 0x223c3cf8887105a 0x336c31343ab8072 0x17742ed8b390cf2) (w 0x1fcc3e485150a2e 0x277c3748ab910ea 0x23cc3a089d10ea2 0x357c3d343c58072)))) (q (q (q (w 0xfcc15544cf855a 0x133c11888350ee6 0x252452784d519c2 0x171a267c039040e) (w 0xc2c267854b05ba 0xd0419e8a9d0e56 0xeac24c83c5053e 0x373c2c185af049e)) (q (w 0x61c1d981110946 0xf041e5858318ba 0xe415a800f0986 0x15dc23381110d2e) (w 0x3e183857f074e 0x1ddc1c9806f07c1 0x44601c885b10ca 0x93e457864310bd))) (q (q (w 0x1dda183cb530f81 0x11b400743ab826e 0xf0603d841c801f 0xf163c181710ee5) (w 0x306c431841d1051 0x61406b8aae8987 0x3e66b800e899f 0x21b2288c13d0f45)) (q (w 0x54a211c423154e 0x29ec54445138382 0x7d228bc33f067a 0x5c441c4527890e) (w 0xf0441c452b917e 0x4fc3bf43c1917e 0x150624f800e8a67 0x1a322a5c0391291))))) (q (q (q (q (w 0x2f822b4c3f300de 0x15c61888c530e1a 0x8422edc0390de9 0x29a467f4621833a) (w 0x2d1402b89128c77 0x193651d888e80af 0xa7460880d502a5 0x115601c845481ab)) (q (w 0x120a099c0390265 0xe424044838072 0x11fe01c847e8903 0x116a22cc03908b1) (w 0xe422b445b8072 0x121601c848488af 0xf6a1eec03907b9 0xe41f043db8072))) (q (q (w 0x195e01c8aba87c3 0x2c1a331c0391609 0xe455c46738072 0x1a3601c87f48d13) (w 0x2ba231ec0390c79 0xe456746ad8072 0x1af601c8b028d77 0x28a376c0390dd9)) (q (w 0xe45bc40a38072 0x1bde01c8b168deb 0x1eda37ec0391205 0xe448347018072) (w 0x1c5e01c89368e27 0x2bb238ec03915e9 0xe4569472b8072 0x1cbe01c89388e5b)))) (q (q (q (w 0x34da3a1c0391aad 0xe46b547458072 0x1d2e01c89fe8e93 0x369a10bc039042d) (w 0xe46c147578072 0xb3601c82cc8eb3 0x25ca3afc03917e9 0xe448b47658072)) (q (w 0x1ed601c8aea8ed7 0xe123dbc0391b35 0xe44ef43858072 0x1fa601c8e148f7f) (w 0xfda280c0390a01 0xe437443f78072 0x19b601c866c8dd3 0x1cfa3b3c0390ecd))) (q (q (w 0xe400c473f8072 0xe601c82aa8033 0x3072155c1091cd5 0x1f3c69689a3069e) (w 0x102454742ab8556 0x21a432188d7069f 0x2bf422c42ab8556 0x2284321885c8f9f)) (q (w 0x20fc32188288fdf 0x201656e84568feb 0x204e3cd86430f61 0x205e462864310c5) (w 0x20663cd813b0eed 0x3240b8897708b1 0x20042f38d629047 0x2244321885a90a7)))))) (q (q (q (q (q (w 0x21f64d1860090e3 0x1ef4420830100e1 0x50a44bc86d10ca 0x8d46b148df8c86) (w 0x8ec44b4235880e 0x1fd432f839b19ba 0x242c08888230dae 0x16b410388df046a)) (q (w 0xd7c2f3860b0c1e 0x15f443888010146 0x93c2bd8577188e 0x204c2bc88170fde) (w 0xaac23884731752 0x4466c98a630796 0x3a11ac0e70e5d 0xaac6c981110af6))) (q (q (w 0x15d42d6400f8c36 0x3a088c161033a 0x2002007cd9305fa 0x178c25b84ad188e) (w 0x2a746b1424f88da 0x34b440085e70c1e 0xaac127800f188e 0x196c6c9846d08e2)) (q (w 0x2032007cd9308e6 0x16bc17e847108da 0x1bc411424f801e 0x105c183440786be) (w 0xc1e44088911106 0x182e1c98d451131 0x186e45285631125 0x1fbe5bd86411011)))) (q (q (q (w 0x14a23fac2c50586 0x6d438b48178b0e 0x4f43d648718726 0x237e18883bc912f) (w 0x238603d85851119 0x239e001800901b1 0x3072475c18f03e5 0xc8418e81131466)) (q (w 0x22c19b811a91db 0x134408a80948117 0x134c0488122822b 0x2ea41c481148123) (w 0x112c048833e822b 0x3072048c4d318ca 0x24418e88ed0346 0xc43604091822a))) (q (q (w 0x98c0cc80b90b46 0x174047831d183a 0x112c21f811d023e 0x22742698c651592) (w 0x1914336883b14a2 0xc65998a6311aa 0x4407880ef0d05 0x2e44c186c10266)) (q (w 0x9a413983050cc6 0x23044108c1d11c2 0x17408b82270462 0x10bc04a80990f7e) (w 0x12e425783891156 0x24401884d11752 0x19b441d80db139e 0x2274062887b0c8a))))) (q (q (q (q (w 0x298c46a87ad14a2 0x3912018c29f1666 0x8dc20680990712 0x298c5288031119e) (w 0x2ef42ba40319666 0xe1c25f85770b5a 0x8dc2068e4509a6 0x26c08c833e80bb)) (q (w 0x260c06f8132811f 0x307413d83050116 0x134c1c4808f0462 0x1eb444e80c51c8a) (w 0x19b44e7803100ce 0x294402e88cf0c8a 0x22e5998a6311aa 0x4cc048c66f0c79))) (q (q (w 0x112c08e80df012b 0x22c632808d0d96 0x2274062803100ce 0x17446786450f5a) (w 0x2ccc53188d514a2 0x2e8453c859e8063 0x1a24374872304da 0x1ffc43d81930cc6)) (q (w 0x235c46a88cf0c8a 0x233c322866d1076 0x319421b8ae711aa 0x22e5998a6307d6) (w 0x23c1188bbf1839 0x22c72284d30712 0x20ec01882ad089e 0x17446786450cda)))) (q (q (q (w 0x227453180c511aa 0x39e43d68b3314a2 0x79c00f40318f5a 0xc60188e6a80bb) (w 0x862045c3c714d5 0x18f40c986b70ea2 0x1ab2046c64305f2 0xc9c6cb408f9302)) (q (w 0x225c43440b9897e 0x6d435e40318062 0x45632c8d3a81b7 0x217a08bc48b14d5) (w 0x96467e411b9736 0x866062879a823f 0x274a136c9970909 0x40439381010162))) (q (q (w 0x10be36783dc864f 0x10de2b186d10db1 0xec61f485810761 0x1162227c4170bb5) (w 0x105c242448b92ce 0xeae1d587bc8973 0x1f32341c73917e1 0x4f43d846c18272)) (q (w 0x298c2018dac8d9f 0x50c21184c90e4f 0x1ef20a1c86d1026 0x100c40981351b5a) (w 0x190c21184c914c6 0x2ccc3bb41438286 0x21a432388d48847 0x265c06f84808993))))))) (q (q (q (q (q (q (w 0x1ce661687608c87 0x21923d6c47307fd 0x1eb23ffc8cb0c8e 0x206c1ff48138af6) (w 0x204e40981430af6 0x206e3e686490f79 0x19263d586490f35 0x2b2410c99d10b9)) (q (w 0x1cc2056c1cb00b6 0x1ffa398c171048e 0x298c16d483b94c6 0xaac264487b9026) (w 0x191c53188c28557 0x10240a144c990c6 0x225e6238bb08813 0x153459e85790991))) (q (q (w 0xaac41d887b16b2 0xff42338821112e 0xd4c21f8577158e 0x11c40a18813088e) (w 0x75c0e982d890f7 0x6c635881b083a7 0x11fa0ebc4ad0be5 0x15344cb8b590932)) (q (w 0x1b6459e84170dc6 0x20840eb83fd0726 0xb6c0a18a510992 0xd32264c7ff1026) (w 0x15e4264434d8976 0x21ec0a1834d0aee 0x2a3c0a142ab8556 0x2012155c2ab0812)))) (q (q (q (w 0x191c431434d848e 0x102426944c99186 0x1b9c49984ca8be7 0x132e40982db0726) (w 0x173c2d6822f0c01 0x28c26584550822 0x20042f586290afa 0x15e427084c906be)) (q (w 0xe1c1fe883b1042 0x12ec25f849f0aee 0xb6c2f9894b095a 0x21ec15585af001e) (w 0x50e40981430812 0x2a3a117c13d10cd 0x2ccc1d342ab878e 0x50c09e864885b7))) (q (q (w 0x102627e84e087fb 0x4d409d84231035 0x11c4324835507fa 0x50e0a183ff0f5a) (w 0x1a0a1fec247051d 0x2b40e443ff81ce 0x21343b28826815b 0x105c22d41c99486)) (q (w 0x13260c987228847 0x13d2265c73510b5 0x2dbc42d44fd86ba 0x191e06284568be7) (w 0x224210dc21b0b3d 0x34cc68e46498c82 0x1b6657e845a8d07 0x30223d6c08f0c45))))) (q (q (q (q (w 0x50c18247ff8632 0xdae18b836a900b 0x1b54099845307c1 0x204e288885e88a7) (w 0x13240dc4bf1299 0x182c1ee404d9712 0x20865f986ac8c17 0xe64509483b882e)) (q (w 0x265c24e849b090a 0x1ab44f3836106b2 0x1c021ccc3930e9a 0x14f243dc4ed09ce) (w 0xe6244bc14b029e 0x105c3a6887b068a 0xe4c3568a2b112e 0x1d3603d81328733))) (q (q (w 0x121409983d708b5 0x21ee1878d4c87af 0x367a44bc9330d75 0xc3c6cf44f989f2) (w 0x230627c8b5f113b 0x1e84460813d10b9 0x31fc72187ea9183 0xa0a46ac4f91b72)) (q (w 0x2e445088f90a16 0x224c44f87a11136 0x3fc07d8c2d0396 0x36e409a87c313c2) (w 0x23045248227105e 0xc2c19e82c30f42 0xcfa05cc8d509f2 0x2e43f58231113a)))) (q (q (q (w 0x1aea05cc4f91b72 0x2e46ae428394e2 0x13e618782ea8173 0x32ca05cc0b91b09) (w 0xb0c5fc47a184f2 0x1fae51086ba8f87 0x1eb62a786410f59 0x1a7c38c482f8ba2)) (q (w 0x2dc132471992ea 0x7946248738913b 0x2a7c1aa489f83b2 0x230639d8ab7020a) (w 0x1d02143c165050d 0xab434448d58326 0x27842b087f091af 0xa0a2b0c1d5185a))) (q (q (w 0x2d421842838726 0x1d92218c4410912 0x3634412448980de 0x95c0b28577188e) (w 0x23864d9873e8fe3 0x105c378896b1499 0x23b64a986ba8de3 0x7dc0fc8e3f17dd)) (q (w 0x23ce24f8b5891df 0xcfc19e819d1961 0xd7c3e7830491f3 0x240e1e4811c91f7) (w 0x2dea38ec5d30e39 0xcf419f827d033a 0x12fc192881b0c6a 0xad4622881b8286)))))) (q (q (q (q (q (w 0x2efc5bd49078f56 0x50c5de8dc90fea 0x241c26d881b07aa 0x2a740a143d58f56) (w 0x123c63884929037 0x2dec13c8298920f 0x219a485c17919c6 0x1f3418689118272)) (q (w 0x219a485c90b062e 0x60435949158d82 0x3ec36146b39216 0x1acc26d890b81ee) (w 0x7ec61246b38302 0x245e09f886683f7 0x318c15a491b8f0e 0x94412c8c210cda))) (q (q (w 0x34e248ec6b3163e 0x247e678854b0e66 0xa743d5891d045d 0xaf411746b38d66) (w 0x8ba48ecb7b0f56 0x24763d5891d0572 0x248e3d582bf045d 0xb9c491830d14d1)) (q (w 0x1acc149891d0376 0x2dea491c297123b 0x1f34488830b130a 0x248c0bc81811216) (w 0xad2485c91d05de 0x245200cc0190622 0x152c3998d390636 0x161c00c81430b06)))) (q (q (q (w 0x66485825b0476 0x1f341028c211221 0xbac173869100a2 0x307c0a1891e80a3) (w 0x1445e98025040a 0x94414a85870b06 0x6417389130476 0x2ad200cc6b3023e)) (q (w 0x5d40c18b8509c2 0x1eaa0c1c1c10386 0xe64454422f845e 0x234c15a889b0d23) (w 0xb8c5cc80d70a62 0x9641288bd305ba 0x162410082971116 0x7044638183119e))) (q (q (w 0x1acc00c81c30376 0x9fc5bd4019923a 0xa5c0bc8cab03f6 0x2dcc3598bd30d86) (w 0x8120c1c91d0032 0x338c6108cef05ba 0xac012829704a2 0x1acc5b98183000a)) (q (w 0x961178019123a 0x22a20c1c1430d59 0x17e43e6819f1646 0x60c5b5830f11a6) (w 0x16dc39b89ed06c6 0x22fc2c188c709ae 0x8ec46780250382 0x222c14b82df04a2))))) (q (q (q (q (w 0x24740ba8a7f0ba2 0x1e1c6308916833f 0x184c0d0820500fa 0x7042c48587033e) (w 0x67e48e8019004a 0x338c67d8b731229 0x940e082df033e 0x1420cfc91d052e)) (q (w 0x940cf81c10012 0x14648e829704a2 0x70417780fb0d81 0x1443598295004a) (w 0x2b545bd419f90ce 0x5e40cf8b731956 0x6401281c100a2 0x1fac29e4019923a))) (q (q (w 0x1f142b787ba804b 0x67e47681f680a3 0x3c442841c382d2 0x18bc2ba41fb9152) (w 0x2c7431e457583d2 0x18be163833a8bf3 0x7ca359c2470d79 0xab43c546bd8426)) (q (w 0xef41a046c18ed2 0x4ca1dec2bf1712 0x17662ec80e1127a 0xd1c1a5853710ed) (w 0x26c02580648d87 0x10bc2cf47378132 0x40436d89d2885f 0x2cc486459f8012)))) (q (q (q (w 0xcf413988f88fd7 0xaf415c8dc0919f 0x242e03d83e091db 0x94412d826115b1) (w 0x149e46d852684c3 0x2224443820d1101 0xd02486c883111a 0x237c5c449118526)) (q (w 0x35bc1d348df9222 0x245609e87a89223 0x132248bc54f10ca 0x36b41d344c98286) (w 0x50c2cd83eb123b 0x108e1af8422923f 0x13262648917123d 0x21b248bc8df045d))) (q (q (w 0x245c26487b1027a 0x96c56c850911be 0x2172264c2510526 0x247e43489178236) (w 0x18da3ffc4bb0ffd 0xe9a155c4bb0556 0x298c15589238636 0x18da155c8df0992)) (q (w 0x298c25d85651246 0x22e1df808a8993 0x22c2698ba9074d 0x6ac48885268117) (w 0x50c31e89750116 0x2b6413085250146 0x160c2bf85810992 0xa4c12d88df0556)))))))) (q (q (q (q (q (q (q (w 0x2472045ca6304a2 0x94412d8ad90b4e 0xd3c04588df0526 0x303c453408b8116) (w 0x1f3c40242619156 0x16e420b82608527 0xaae280888284c3 0x248a08bc1c5022d)) (q (w 0x4841d3434f8622 0xefe15f83408243 0x13260cb86211915 0x28a280c22d0681) (w 0xfcc03142218442 0x6644f086cc8a4b 0x169e1c68aca8a4f 0x166a2dcc2270681))) (q (q (w 0x11621bcc37906f6 0xc441de459b8192 0x5e467143bd9712 0x1f3e14d829916e6) (w 0x222c44887ad1111 0xcec17885830b12 0x9dc3fe821f1912 0xa6465681790ba2)) (q (w 0x22ae33682bf0536 0xa5410280670bb1 0x32aa14ac0bf0476 0x222414a8c7b105e) (w 0x1f0417881db0b06 0x3224096833b1122 0x22ac33682bf043e 0x329a096c88b108a)))) (q (q (q (w 0x32ac68e827f03fe 0x4b433682bf02f2 0x184c1c38816825b 0xafc1118c2104ee) (w 0xd043368c7b015e 0x22ac33682bf025a 0x2b941a0412d8b12 0xac33682bf0b0a)) (q (w 0xd040f08ce683ff 0x784703429598fe 0x31fc5c483411bae 0x19b42eccc7b057e) (w 0x20be2f1870c902f 0x23c31284991815 0x215c3a588cc811f 0x184c69485d1011e))) (q (q (w 0xbc46eb81a10b02 0x205c5c48341168e 0xafc0ff8c7b0476 0x1ff2047c0a30cda) (w 0xd040cb81ff83c2 0xa6414d8b8904ea 0x23e047866d057e 0x1ff23a5c3251711)) (q (w 0x205e63f84f11a66 0x22ae1a08197168d 0xd0463f827503fd 0x4720ffc2bf1712) (w 0x36b41e4872d01be 0x298c05d832b1752 0x974694847108e6 0xbc46eb81e10342))))) (q (q (q (q (w 0xafc5c48b471156 0x19b4096808f108a 0x19b41df8dab0476 0x22ac63d425d825a) (w 0x4b433682bf04ba 0x220c4be844e84bb 0x223444084990956 0x13fc587846d156e)) (q (w 0x347404f87a114c6 0x31fc0ff81e10736 0x9745c483410bb2 0xafc096808f108a) (w 0xa545c4408f8cda 0x1904448812d9a66 0xe6a12ec2bf1116 0xafc2dc83410b0a))) (q (q (w 0x4b615f812c852b 0xa64015829504b9 0xae04782bf18f6 0x9765bd86451979) (w 0xad463f8d3309e2 0xc8c115839c852b 0xa540ff802a89ff 0x5e4455402b811e)) (q (w 0x34a20ffc2bd0056 0x58c0ff8c8b06b6 0x192444541ff857a 0x19244ac8dac8c93) (w 0x23c0ff894108e2 0x322a0ffc2bd02c6 0x18b42c28581171e 0x2564269880b093e)))) (q (q (q (w 0x2c2464548df867a 0x65c46f83530b02 0xad415e81630682 0x7fe04781ff0886) (w 0x23c28d86451cbd 0xac5a3451b8056 0x237e28d82bf03fe 0x347448ec5ef1af9)) (q (w 0x160c2c482bf1912 0x237e28d81ff11be 0x237c3248589168d 0xac0ff851b057e) (w 0xbcc19e402b811e 0x18fc404408f8572 0xaa179ccbd03ff 0x2694341451b8af6))) (q (q (w 0x1a0e28d802b126a 0x19b446fc63f111d 0x15641168d1c9247 0xafc49a8b890682) (w 0xac34188911246 0x4dc3bd402b8a36 0x1a0e09b87c08a37 0x5e40c089c319cd)) (q (w 0x2dcc3e7808b052e 0x162422147cf857e 0x1f3e01587cf0cda 0xaf412e8a570099) (w 0xad414a8e250622 0xad4188833d0cda 0x1363e7802b0cda 0x31ec045c08b0535)))))) (q (q (q (q (q (w 0xef402647cf857e 0xef4015404d8056 0xc2c0ff8e529247 0x156e179855b03ff) (w 0x2d342ad8d330a05 0x134015866d126a 0x1834534402b9246 0x244c0ef8cb10b5a)) (q (w 0x96c0b08afb0b8e 0x16b43068c68809b 0x1340f4831903c2 0x96c2e3816115f6) (w 0x31a431585ac809b 0x171c0ce82c1034a 0x18ac6818cd28c1b 0xa641cd819b0b5a))) (q (q (w 0x34743068cff02ea 0x15dc015804d104a 0x15f42bc87e50fe2 0x311c3b78a8d0b8e) (w 0x1152026c57b04b6 0x9c6f041758822 0x47c0ed8cc8804f 0x2a5c0ed85268337)) (q (w 0x66c6a98ab48737 0x47e004811f0162 0xa6414e839b1689 0x141433b419b84b6) (w 0xa740cd88030e16 0x47e12d8005023e 0x244c616836b19c1 0x13842c0854710b6)))) (q (q (q (w 0xa640cc802b0a0a 0xb221b5c25b053a 0x9f414e81990c1e 0xac12d82990b8e) (w 0x3ec1d3419986d6 0x4f43c942c98056 0xac164836b8fc6 0x118c46442c9823e)) (q (w 0x162c55a876f01b2 0x16c57081c109c2 0xb2454b815300a6 0x96c0268199023e) (w 0x1342c284ca809b 0xac265404d8056 0x36607f83a680a7 0x161427089e51aee))) (q (q (w 0x96c01580530b02 0x255a029c003023e 0x14c0f585890e6a 0x664015804d01ae) (w 0x21a4106885e809b 0x14e432886310ba 0x24520cccd6f1ccd 0x3fc0cc42c9841a)) (q (w 0x352c01882c9074e 0x50c2a587330172 0xbac0ee81208333 0x160411d81650332) (w 0xe3416641218b0a 0x36417584970356 0x1ccc02985bb0822 0x218c43484d70a96))))) (q (q (q (q (w 0xac0a1812110ca 0x16142c082590476 0x12cc5c140d9809a 0x6660b28c2e8243) (w 0x6141b78df30535 0xbba06bc0d70b16 0xe8c02d8aff09ba 0x40c2568493092a)) (q (w 0x22e045829680b7 0x22a0bac35f02e9 0x20320eec17d0582 0xb264058449007e) (w 0x50a03cc0790755 0xd4c5844295852a 0xdbe3fa814286a7 0xeba1cdc695074d))) (q (q (w 0x18fc33043ab8942 0x118e1de85d8875f 0x4420ffc31103fd 0x241934111834a) (w 0xc9e0b28560834b 0x50a259c1e1113d 0x19043f445058ab6 0xe632280388a4f)) (q (w 0x45a1a4c3490835 0x191430f411796e2 0x7be0f783848837 0xb0414d8aad0a0d) (w 0x5fe28f817f0b0a 0x50a1b7c36f0569 0x19143df41ff83fe 0x151e0a18766870b)))) (q (q (q (w 0x118a2adc63f0e39 0x134401f412d825a 0x130e0a184c2807f 0x7ba2b0c1431619) (w 0x10c42e441ef8bfa 0x10c618882e91482 0x14b22ddc4ad020d 0xbfc5eb452d8206)) (q (w 0x23cc62084948bb3 0x1a3c10e460d895a 0x363c4a0421d8cca 0x187c19b85ac8c3f) (w 0x17c2bc8575070e 0xbca30fc66d056a 0xcf419f82b9045a 0x17c30f8661856a))) (q (q (w 0xd5472c84af00bf 0x12b415a84ab0952 0x28c4330461f8cda 0x12b433682b50ccb) (w 0x1a5629185ac8d1f 0xc34404871d8466 0x187c666868f0aea 0x12a431f83551cb2)) (q (w 0x19b425682b50956 0x394c2ba871c8c3f 0x12a41aa8e590cca 0x12b415a861f0956) (w 0xd5472c805f0cda 0xad425584af0952 0xad42be866d095a 0xad42bb866d095a))))))) (q (q (q (q (q (q (w 0x21ca02fc66d095a 0xad43d784d3081a 0x1e3230fc05f0cda 0x18fc2698e61081a) (w 0x19b402f82b50c3e 0x1e2c32287868c3f 0x10fc2bb8ac68ccb 0x100e4058b750806)) (q (w 0x18c445584dd052d 0xf1c4b482bd1902 0xa54207835104ba 0x25346998a9f0806) (w 0x19b401583d31016 0x22ba02fc05f0c3e 0x1e2a15ec8ad0c7e 0x186a30fc78d0c7e))) (q (q (w 0xfdc332460b8c16 0x186c2be82948c37 0xac03d806d0146 0xe8468b461b8cda) (w 0x7fc24c87df0aee 0x24d4015866d09a6 0x2d7c1788a49081a 0x17c11b834111da)) (q (w 0x7a46d443a187ee 0x2d7c1d081e983ce 0x215a1d0c40d046e 0x1f42347c8550c7e) (w 0xaf407382810c7e 0x1c761d0887c8503 0xd0404782070385 0xfdc30d89dd0656)))) (q (q (q (w 0xae473841c38e3a 0x24d40e18767867a 0x24d43b341c38e3a 0x24d40e18e4b0e3a) (w 0x197409941c38e3a 0x23c14c80bf02d2 0x292410382b90c36 0x1984179827507ee)) (q (w 0x24d4282868f0502 0x17e02f81c30e3a 0x287c36e81411a29 0x24d402f8d330387) (w 0x345202fc71d0742 0xe84140ca1f0276 0x1c7449a805f013e 0xae609b87c480bf))) (q (q (w 0x1dfc4548a731149 0x19143e643a19126 0x186e09b85058fa2 0x253412e465d8cca) (w 0x12fc19f833d033a 0x19b415a8d33064a 0x191442a466180be 0x198432e471d90a2)) (q (w 0x17e336805f052a 0x58c02f82bf0991 0x5de3208176852b 0xfba0bcc1790145) (w 0x17c15f851f1a52 0x5460a8805e87df 0x54414ac3ef0529 0xef4264c3411a66))))) (q (q (q (q (w 0x206c02f82bf02ee 0x13220bbc05f057e 0x136a264c05f057e 0x1f320bbc10902ee) (w 0x27c32ec7d30c82 0x206c0cb84c902a2 0x17c15f83bd0682 0x37fc624466182ee)) (q (w 0x322427f8c8b0676 0xafc0b281610646 0x132427fc05f0f9e 0x19b602f86610f9e) (w 0x1d9e53986d108b1 0x2284462806f0fce 0x1efe1e986410f1a 0x11b42df817f07aa))) (q (q (w 0x68464086130146 0xa6c05f8c7b0056 0x27c64584630682 0x1f3c0bb866d0cba) (w 0x118e02f82bf0cc2 0x27c231881b02a1 0xafc0bb866d0cba 0x1ec015409f80be)) (q (w 0x9fc0478cab0146 0xafc1a081e102a2 0x28c0cf805f1712 0x23c0b4827f1956) (w 0x81c5c481e102a2 0x27c02f82bf0682 0x226c47d88be811f 0xf7423e845682ef)))) (q (q (q (w 0xc14396893315fa 0x22f452a88a50e8a 0x1bc02c83f314c6 0xbc447d88c50f06) (w 0x2e4015805f1712 0x8ec64080a318fe 0x16fc0bf81771906 0x16a463d81a10c26)) (q (w 0xd040cb829b017e 0xef4047846d057e 0x67e015809f00be 0x211c037835f0ecd) (w 0x5dc0cf8775109a 0x184c05f85bf02fe 0x28c2368c7b0536 0x32040cb85a90342))) (q (q (w 0xef41a0808f18fe 0x27c02f82bf0056 0x23e1df805e8057 0x9ac0a88c8904cd) (w 0x17c15f8211052a 0x2b942dd8636813f 0x32c464481e516d6 0x2cac0cb85ef02a2)) (q (w 0x23c04f808b0622 0x17c015874b057e 0x27e1de805e811f 0xafc0c2812d168d) (w 0x27c14a808f00be 0x205c11c412d8056 0x17c0968c7b09fe 0x4b6015809f052a)))))) (q (q (q (q (q (w 0x27c0968c890991 0x27e015805f057e 0x31b419183ef02a1 0x23c04f839d194a) (w 0xae02f82bf0056 0x182a047c89714e5 0x15640a8409f912e 0x2e24696834103c2)) (q (w 0xae015805f057e 0x20844f682611361 0x4b609f876880bf 0x21120a8cde904a9) (w 0x1b320bbc88301e2 0x3214457417f83ba 0xe4c09383dc832f 0xa9c468419f898e))) (q (q (w 0x2a2a0d0c83910ce 0x11242fd41e5864a 0x98638d83dc8473 0x3592133c07b1115) (w 0xd7c22a429584be 0xe762aa8a50857f 0x125a1dec7eb0761 0x1e9a1dfc495180a)) (q (w 0x71a1f7c8350192 0xfba0e3c5e7161e 0x115c22a8a4d1896 0x118e67f867688ab) (w 0x2972264c0ff1925 0x294227fc4bf153e 0x12fc30045559666 0x1bc10a876a8ab3)))) (q (q (q (w 0x16ee03586648b53 0x33ca2dfc39307b9 0x153c60945e786be 0x13c44d286648bdf) (w 0x182e6908e008bf7 0x19863c281370f95 0xde11880370e6d 0xdb60a1836d11c1)) (q (w 0x1ed2229c98308a5 0x8c4300466d836a 0x1e9a38dcc610cef 0x4d43dc455d8aba) (w 0x2fc239bc7970e5b 0x27b449d8a271422 0x1d2e26c87008e8b 0x1eba0f2c02b03c9))) (q (q (w 0x1ed64358767827a 0x2232299c53310bd 0x1f3e44088831076 0x217c45688f70f45) (w 0x114c13647e58286 0x1ec1c98183100a 0x1fa64b7813284db 0x17b210dc3f30435)) (q (w 0x15b43a987ff153e 0x59450c83190c6e 0xdd41d845ed966a 0xbac17381070fd6) (w 0x12b42c281df0632 0xef21bac5ed097e 0x1ffc1ba837f08c2 0xbac17384b7086a))))) (q (q (q (q (w 0x12b40ef83191782 0x12dc4ac85ed097e 0x298c61343758bda 0x1ffc18c816506ea) (w 0x6fc08b83ac86eb 0x12b418c87ff0ace 0x179c45241178bda 0xdfe45688a71126)) (q (w 0x24a411d85d10f9d 0x113c06f82eb05d2 0x220c4468a511102 0x12b424c83190ffe) (w 0x113c5aa8820875b 0x50c24c8319082e 0x2e42f685d10056 0x50c1cf88988763))) (q (q (w 0xbac06f844f0056 0x126418c83b11252 0x50c1ba8117075a 0x45e01885ed0056) (w 0x185408b85111255 0x294401585ed095a 0x312431d41178ffe 0x15c08f81df02a6)) (q (w 0xac18c81171226 0x6e00d84f4822f 0xacc3dc802b0f79 0x2e6c3d142b3855a) (w 0x37c298891f027a 0x14001807b0266 0x201457e863d0cde 0x132c01880b90286)))) (q (q (q (w 0x35c0c2829b017e 0x28c2bc858509ca 0x35e015857f0b0e 0x5ce1b2817309f5) (w 0x105c5cd89990de9 0xc660028c3a830b 0x23e2159c2b30f1d 0xdd617482eb04ae)) (q (w 0x14da1cfc2c318a1 0x13da1d6c3b50776 0x25920c7c195031e 0x135c42643b18982) (w 0x313441b43b5909e 0x10d60da890e877b 0x17441bb8b2f10d9 0x11862a7854d0e26))) (q (q (w 0x177c33c8d411945 0x23a442c886108c2 0x142c0a1854b149e 0x153c2a98713070a) (w 0x24ac31844618aa2 0x10f423f886d0a9a 0x265c2a784610876 0x1c4c2e881430d5a)) (q (w 0x1b541f0443b90c6 0x14d4527869288c3 0x225c1f0841d0a96 0x12bc1d3447f86be) (w 0x13962858cca8983 0x2ee227bc30b1581 0x188463945118616 0x178c21885110ffa))))))))) (q (q (q (q (q (q (q (q (w 0x107e20f88188863 0xc0e20b86f10605 0x115c0db85510691 0xe3406282cd0a6e) (w 0x218420083e90f36 0x2bf442e80110fc2 0x328c37e837b060a 0x2884017890102d2)) (q (w 0x21a426b81430d76 0x20c015886510ce 0x4842568afe8023 0xa6c43680bf123e) (w 0x1d7414f85d10ba6 0x219c2c28863070a 0x16040c987410af6 0xbe015814310d2))) (q (q (w 0xb7c43685a7077d 0x8ec06c811700a6 0x19fc14e82c119c6 0x15ec43383d30536) (w 0x218c2c0886509ae 0x14e01588690b0a 0xb448f8ced07d1 0x21ac2008053017e)) (q (w 0x28844f68011005e 0xc1435d86ad15fa 0x16142bd895710c6 0x20c0a183d30b02) (w 0x21aa008c02b0fc6 0x1ef429d8d6f0876 0x1e6c1f48135071a 0x219c2008083005a)))) (q (q (q (w 0x210443281b50af6 0x160435d8a2112ae 0xb6015814307a6 0x38442f8c930f79) (w 0x8ec06d80df0ac2 0x255c432802d053a 0x21040a183d30b02 0x16141e9804d0056)) (q (w 0x1d7c1038098805b 0x28c2c08865036a 0xb40b481810042 0x210404181430802) (w 0x1f8c01583d3009a 0x2af2008c0110056 0x4440c40218802 0x12bc21940118056))) (q (q (w 0xe9c1e9804d01fe 0x2252016c0050056 0x139c45188b70b6a 0x157c3c6402f89da) (w 0x106a029c77f0f16 0x1e2c3c1878d0a16 0x2cc46d64083827e 0xf3c225895881b3)) (q (w 0x20c2ac811709a6 0xbc448d807901b2 0x1adc3918741066a 0x50c46d863d0326) (w 0xc00280110056 0x28a03cc29f0b0a 0x1e603c80838b12 0x1e1202fc05f0d59))))) (q (q (q (q (w 0x14cc09f8783041a 0xc00280110172 0xac0a186ad13da 0x134018802d0b0a) (w 0x8ec2de412187a6 0x15ec2c080790242 0x4861e9804c80f3 0xd741dd85d507f1)) (q (w 0x84c01c8c3d0eba 0x1e8c3ce87ab01ba 0xc46a58767027a 0x1d044f6802f0172) (w 0x64c3568afd0e46 0x440158143100a 0x1e40448003000a 0xb409083d30146))) (q (q (w 0xe2c485850af6 0xc03c802b1221 0x4657e84568007 0x35dc05a80b10335) (w 0x188a016c25b156a 0x181a01cc3350b26 0x23542e986450566 0x36f203cc7d10c8a)) (q (w 0x2c60da8919121e 0x19d46a1841d02cd 0x82c107864f02b2 0x2c60da8d490162) (w 0x2e4205ac4170699 0xc8400641218856 0x175c3a5420d863a 0xe4c32889210e06)))) (q (q (q (w 0x331c3fb429b872a 0x244a14ec14b029e 0x18431c42b38636 0x2ccc63284ff1b2a) (w 0x279a030c4bf09a6 0x298a1a4c49b0826 0x27a447c434d956e 0xeee187833e86f7)) (q (w 0xa321e7c2f11561 0x45c0cc441b855a 0x3341eb442b8376 0xab41c243d78832) (w 0xb0c3d0833c8867 0x112e1c687d48877 0x280a273c0f10265 0x1e7a299c10d0216))) (q (q (w 0xac2b845358b02 0x84c038879b0f32 0x8ec2ce85890146 0x18d42e3854d05e2) (w 0x1744391865f165e 0x138438981930c7a 0x1914235894b0f52 0x1e7c2bd87ab0a16)) (q (w 0x14de3d3846d0f5e 0x1e6a2a8c57b0f3d 0x162405182130682 0xe142ce829f040e) (w 0x15443d5850b0a9e 0x1ec431f81930e46 0x1e9c3d4879f0a6e 0x289229bc46d0f5e)))))) (q (q (q (q (q (w 0x1b844a583790a9a 0x1c8c48087b10036 0x64c35d85d30baa 0x1e94322850b0e26) (w 0x29441d9846b08a2 0xc423687af08ce 0xc426b857b0f56 0x1ea43cf87a70a6e)) (q (w 0x6e29a879f0b0a 0x119c2698c650259 0x1e6c00d83d30a82 0x5c410a8568825b) (w 0x2adc3cb81870ed2 0x1504096802b0b06 0xf4c528846b0b96 0x1ebc28586450036))) (q (q (w 0x1c4a096c7a708da 0xc43a387b10ba6 0x119c235812d0f5e 0x1eaa096c46d0f4e) (w 0x15fc09681878aee 0x126c6ad86c4825b 0x31d429386890c06 0x1d041f38283035e)) (q (w 0x64c391854f0fae 0xde632286bb1442 0x2adc3b482150e85 0x1e441bc87a30cb6) (w 0x1e5c1d987a50f3a 0xe4c3d145278056 0xfcc037897f085e 0x20943b484dd042a)))) (q (q (q (w 0x1ffc55b854d0786 0x252c2b88b430622 0x1ea401585270f62 0x1ebc3d586450f2a) (w 0x18dc18d814489bb 0xfcc037842f0a9a 0xb6c3b441458426 0x1e6c3228393028a)) (q (w 0x72c63583a6828b 0x1ffc0a287a300b6 0x1e543d487af1296 0x161c2bc84dd0f56) (w 0x294400d812d09de 0x129202dc46d08d6 0x11ac32d8467152a 0xa7c06b86b0828b))) (q (q (w 0x1e4c0a280310cae 0x11ac32d859f0746 0xf4c23687af14a2 0xe9206bc12d0036) (w 0xabc158849b07e2 0x195c2ad82170506 0x5162a782130c8a 0x3544657845f155d)) (q (w 0x47c3c980571506 0x51401884cf04b6 0x35c3d183790f2e 0x13743cd805b0f62) (w 0x161c2bc87950f56 0x11ac3d2879d0f22 0xecc23687af08ce 0x4b43d4801b14a2))))) (q (q (q (q (w 0x109c3a7405789de 0x35e3d68e1680b7 0x17442e9805b0061 0x1e6423687af01ae) (w 0x18f432f846b0cb6 0x16e09687a900ae 0x2a41038a490175 0x134c3d583c90e86)) (q (w 0x155461c876916ea 0xc0417c878f0f36 0x119c528805b05e2 0x1e6409687a90036) (w 0x16e235865b00ae 0x11b430684270961 0x161c05140a988d6 0x1da20a2c66d01af))) (q (q (w 0x15ac2aa87ab0436 0xbdc31b878f0a9a 0x64c391814505e2 0x1e6400d87a914a2) (w 0x11ac32d812d00ae 0x16c3d880a901be 0x18dc1e184a4828b 0x19b435982f10062)) (q (w 0x161c3cb8795036a 0x37c0a2879b0056 0x294402d87b10152 0x4b402b87990f52) (w 0x385a02dc46b0cb6 0x11b43d7805b0c8a 0xfcc10a887080b7 0x1e5403785790f56)))) (q (q (q (w 0x4b43d4801b0b0e 0x16c3d180570f32 0x252c5288ab70ed2 0x16406b40a988d6) (w 0x1bb43c785550ed2 0x18fc2bc87ab0a9e 0x1e8c1c980a90f62 0x1ebc02b879900b6)) (q (w 0x6c09687a908da 0x1662e987ac80af 0x1da467b8541156d 0x1bdc38983f30ba2) (w 0x6c3d483d314a2 0x1ebc285812d09c2 0x16e02b87a708da 0x17142e385710241))) (q (q (w 0x1c4a054c02b0c6a 0x11b43d780a90ba2 0x4b402b84e10f4e 0x16c3d8846b1296) (w 0x2ccc19440a98f56 0x35d456d82850ed2 0x1c4c39181b10ba2 0x2a43cd81930dd2)) (q (w 0x11ac02d87b11296 0x4b4270801b14a2 0x1ebc3d5850b0c8a 0x16e02b87a708da) (w 0x1ec44a5803f09a5 0x1eac23587130ba6 0x16c018846d0f5e 0x189201fc0570f4e))))))) (q (q (q (q (q (q (w 0xadc3fc82f90872 0x63c2db82470486 0x293c39986030bb2 0x152c38087410ea2) (w 0x18fc32b85d30326 0xc426b8b010f62 0xecc3d2879d0f22 0xfda02dc7af0f4e)) (q (w 0xa9c17c8129036a 0xb3a054c63f0bb2 0x2d2431241218932 0x1e6c09087af0c7e) (w 0x180c14f81950152 0x16c2d787a50d12 0x197c2358a51007e 0x64c3a887410c7a))) (q (q (w 0x4b43d487990c7e 0x2a623687af00ae 0x33dc090c541059d 0x1ec405485d10253) (w 0x1e6402d84e107a6 0x1ea400d8057007e 0x11b42358a51025a 0x16c4a582ce80b7)) (q (w 0x118a02dc03f08d6 0x1ac414f8ab508be 0x17440a1879b0d12 0x2c042be839d1686) (w 0x2944235894b0ad6 0x1ebc02b812d09c2 0x2a602d803f08da 0x7da0a2ccd316ed)))) (q (q (q (w 0xa5c03d81690666 0xc426b85b70476 0x25d4399829f028a 0x1e5431e854b0d12) (w 0x1ec431f87a90f4e 0x5162be879b0f5e 0x18fc0a281b10d11 0x1e520a2c7af0f62)) (q (w 0x1e5c10382290912 0xbc4505418f8056 0x1da40c7833b0b5a 0xa7c30186df0a12) (w 0x64c34487410ea2 0x15c3d3801b028a 0x16c233803f151a 0x2a43d8863f025a))) (q (q (w 0xc202dc46d0f5e 0x16c2e885d30252 0x138401f80a90f62 0x6c1e9812d00ae) (w 0xf9a00dc46d0f5e 0x15341dc403f89ae 0x1bcc1788a210c66 0x6d41c984c70e5e)) (q (w 0x2fdc0f682d480af 0x6d43ab405b848e 0x8f412280b08153 0x2a44ba8a21048e) (w 0xc2054c63d0d76 0x9bc32740b197b6 0x14442f58c548253 0x8a4111821f1b86))))) (q (q (q (q (w 0x370a096c31118c6 0xcfc114822318ae 0x6ec0cc41458622 0x4b6015812d028a) (w 0xcf419f84b31515 0x5160b283110056 0x1cf423485450861 0xac2f18c4918a6)) (q (w 0x63e28c81450622 0x63c01588f90ec1 0x63e18883d10622 0xc440c7837b05cd) (w 0xc440158516831f 0x2a2a0cac18f025a 0xac0ca833d064e 0x4b60c7812d0622))) (q (q (w 0x754616854318a5 0x2d7c19e8a8b04fa 0x514188802b025a 0x32441c412d831e) (w 0x15e422e418f8f56 0x1d1417880311b32 0x24ec05c80f105ae 0x241c2088a4c832b)) (q (w 0x1abc04e83090212 0x9bc0ac86710ca2 0x52c334896b0c2a 0x37c496409d9166) (w 0x654453809d05ae 0x199c49d80b9065e 0x6d445981ad1502 0x28c0d9802b137a)))) (q (q (q (w 0x394453409d825a 0x37c07080f10f96 0x12b404e40e58266 0x28c0da88bd10ee) (w 0xc2408786f4813b 0x19443578419014e 0xb5c13781590ce2 0x5c404e88a701e2)) (q (w 0xcbc540828f0e12 0x6cc0d6814b0c2a 0x28c0da88771166 0x199c4cb893b08a2) (w 0x1ea204ec6690cb2 0x2740b58d3b0552 0x28c0da86690cb2 0x2a3c2bd845c813b))) (q (q (w 0x1ac44487850802 0x127c6cc40a780f6 0x178404e80310172 0x27b40b885fd1be2) (w 0x199c49d82d705e2 0x193c6b381f10266 0x5bc0a581ad02d6 0x6d443b88b31ab2)) (q (w 0xac05182cb137a 0x16dc007409d8286 0x27432086191b42 0x199c49d89ed05ae) (w 0x1c146b384d90266 0x6b40a586550c9e 0x5c40b7816b03e2 0x6d443b88b31ab2)))))) (q (q (q (q (q (w 0xac05182cb137a 0x32405c409d8286 0x39c180846d131e 0x5c46c9840b0f96) (w 0x229c2bc87a9117a 0x3c6928247150e 0x50c01588370bfa 0x25bc0724109918e)) (q (w 0x20dc05380c31a1a 0xb3a087c1430056 0x32405a4195893e 0x20dc15681950172) (w 0x43a0ccc1430056 0x50c0158837055a 0x12b42bd8402821f 0xd7c245828c842f))) (q (q (w 0x15e445e821b82e2 0x65444480b90192 0xac41b82ad0af6 0x18fc6f887a90286) (w 0x7ac427810913f6 0x17d4279423d918e 0x30fc628426f8286 0x232c6968b4d1a2e)) (q (w 0x8f413788cd0c7e 0x4b211ec143118e 0xa8404e426f88da 0x23bc1a98c64813b) (w 0x20dc1238d590062 0x213c43b88b30056 0x1174547814304de 0x8f432088cd0b1a)))) (q (q (q (w 0xa3c04e828a850b 0x19ac32c8953050a 0x29c06180e50cd2 0x213c015883703d6) (w 0x117432088cd04de 0x1ea40a1823d0b1a 0x29e25f85c0813b 0xa340b885791099)) (q (w 0x3242df86d70d3e 0x1dd43cc806f055a 0x211426983eb081a 0x21240ca80b90af6) (w 0x29c3cc40e5842e 0x7ac4fd871d01ca 0x6d40a1802b137a 0x1b445cd40a7813a))) (q (q (w 0xc436988490b7e 0x2e43cc8aa50192 0x11b4484806f078e 0x2a7c3ba8351081e) (w 0x21141f584d1069a 0x29c28c881d151e 0x6d40a1802b137a 0x5146e140a7813a)) (q (w 0xcfc39c8257033a 0x29c1888d2f067a 0x29e0d581430056 0x8cc17981ff18b1) (w 0x2a3416783cb099a 0x119c15a8b4d14a2 0x6ac0a1846d08d6 0x316c0a140e5814e))))) (q (q (q (q (w 0x8cc0888340828b 0xad45a6814505e6 0x1c620cac4d10286 0x2e6c37586e30c86) (w 0x5c41278dc1082e 0x15e468a8d310192 0xac0078d2d191a 0x7fe10384990286)) (q (w 0x197411ec1410f55 0x29c320826f8f0e 0xa160a1833d061e 0xd94343896b18f1) (w 0x5c4064882303ee 0x1e3445d88c500d6 0x50c015883f0172 0x8c414286c8852f))) (q (q (w 0xc3c0ff865d0fde 0x2e41a0881b067a 0x29c07281950286 0x5043c642858356) (w 0x1ec46d68db90fa6 0x50c16284d11012 0xd5461c826e8563 0x371c1758579017a)) (q (w 0x11cc22382b10c82 0xcdc0d580a7032a 0x197205ec143050a 0x2d340ff42b18282) (w 0x65405c84bd04de 0x371c0d580a701ca 0x11cc22383550286 0x7fe0d580a7032a)))) (q (q (q (w 0x36e453183b3052d 0x19043f787b1115e 0x52c05e81ff0b1a 0xa14162809d036e) (w 0x29c07281950286 0x11cc32d82070356 0x2f60d580a7032a 0xc342ba85ad06dd)) (q (w 0xa1430880bd067e 0x29c0ca84d10286 0x50c0ca839f0356 0x10da05ec0a70356) (w 0xfac4cf88c500de 0x388c21b88c2832b 0xaf40ca863f111e 0x2ec430f8ac70062))) (q (q (w 0x2a441f5840d087e 0x13842bd84d316ea 0x2e415a858d0af2 0x24043498502832b) (w 0x5c426b828d0d36 0x1f6c2bc80c91a62 0xac0078b4d1a2a 0x302c32441ff8286)) (q (w 0x20fc06487b084df 0xac05c86410f7e 0xac2142c3d50286 0x2ee5e080bb0246) (w 0x1e32091c7ab0f0e 0x48c32087b10176 0xc346dc833f03c6 0x11c416281ff0fde)))))))) (q (q (q (q (q (q (w 0x51404e829f032a 0x50c07280b9017a 0x1b2205dc1ab014e 0x5043c341238c82) (w 0x8c4091c1230f56 0x78e0a187ef0cba 0x34c420387551a39 0x323468a8a1f0af2)) (q (w 0x5140f18d2d0dbe 0xac07280b9017a 0x81c40d81ab014e 0x2ec19e830f0682) (w 0x8cc17940bd8286 0xd0440d80bd056a 0x6ac0a181450176 0x237c44840bb814e))) (q (q (w 0x3245048692817b 0x34c468a84d702e2 0xac14f82c30fb6 0xc343f740e58286) (w 0x1e343208786828b 0x20fc320883883c7 0x2e6a0ffc1430056 0x1c3a14bc69d15fa)) (q (w 0xcc0b98365003a 0x1b7c482877500d2 0xa7c15082a90492 0x32414b828d051e) (w 0x6d4421884b0286 0x2a1c424879902e2 0x6d4426868f001e 0xce23680b8803b)))) (q (q (q (w 0x3c2bc83b5003a 0x37c4347864110a2 0xac05380bb137a 0x7604e81b50286) (w 0x1a645a86411175 0x2ecc04ec0c30035 0x20e4322883c814f 0x1eba05dc1430056)) (q (w 0x332a0b9c7b10c7e 0x34c214bc90f11c6 0x9cc64685791a7a 0x8ec00e802b053e) (w 0x50c1168233040e 0x20fc31f883c8543 0x50c150833c8553 0xade32087b08543))) (q (q (w 0xbde32e813509b6 0x1c24145809d0171 0x1ac0fa86870cb2 0xa7c1b7822b03c6) (w 0x7fc103823b067a 0xc061508143003a 0xac41789e904c5 0x186c2fd43098286)) (q (w 0x2cc055825d1b16 0xcf447e8273033a 0xa840a1802b0612 0xac54543098602) (w 0x9dc2368143064f 0x50c184812d0e1a 0x50a13bc3010542 0x9de13b82a1867e))))) (q (q (q (q (w 0xe0c5d4890306a9 0x319400f43019b5a 0x134c25d80368613 0x22fa194c14318ca) (w 0x19721bcc8c50c82 0x2e440918c61041a 0x83615a81430056 0x8e0d4802306e1)) (q (w 0x30d428f84730a0e 0x161415a836f0fde 0x24043803a8353 0x79c5c8820d000a) (w 0x5a40d48161061a 0xac05c80d313c6 0x9d411d81eb0286 0x1614324807b03fe))) (q (q (w 0x6a623682b48077 0x342c0a2403b8076 0x50c015803b04c6 0x78a01dc2b504ea) (w 0xdbc1a0414580d6 0xac131820d861a 0x50a1b8c2750286 0xc240f1420d841a)) (q (w 0xcac035816103ce 0x25640698dad13c6 0x2dc23685e50172 0x5c41b8820d1722) (w 0xec27083790b16 0x50c01582b503fe 0x9d411d801d03d6 0xca4300403b84ee)))) (q (q (q (w 0xc8c13183530ffa 0xac01d8311064a 0xee13b82750286 0x9d419286770ff9) (w 0x9dc01d81e10286 0x2ac33e8300841b 0xac5c889410166 0x1972055c2750286)) (q (w 0x8c4055830f0246 0x78410682b50fde 0x9d40a1803b066e 0x34b4738403b84ee) (w 0x16bc131830f061a 0x9d40a1802b001e 0xfd2055c03b04ee 0x13840158b91016e))) (q (q (w 0xaa2059c1430af2 0x1572091c1430056 0x2f403d80a70d32 0x50c091802b0af6) (w 0x74059820d861e 0x50c2bc82770476 0x98a059c0ab0076 0x2ac2bc80b3041a)) (q (w 0x8ec00e81430056 0x2ae01d827704ea 0x124a059cac30285 0x148c23a420d895a) (w 0x17a42bd85ad0632 0x15e427085c50c56 0x2cc3fe851911ea 0x2e4405b8325015e)))))) (q (q (q (q (q (w 0xec015831104c6 0x9d40a180ab0646 0x2afc5fb403b84ee 0x1a9c4a98659121e) (w 0x50c12382d50d52 0x30a401840ab82e2 0x7409180ab0167 0x98e27784e10076)) (q (w 0xeac13ac57b1059 0xe0454387b91062 0xb1408480ab107e 0x740158263001e) (w 0x98e0a182f10b1a 0x1f7c19081410f75 0x1a3c3ba8799058a 0xd040a1827904c6))) (q (q (w 0xb140e142638286 0xd04185830d061e 0xa32131c14304c6 0x7e43438659014e) (w 0x5c42bd80bd00de 0xa7c13181230c3e 0x740a1802b0682 0x231431f88c2814f)) (q (w 0x34c213bc57904c7 0xc2c13b8d2d0af2 0x50a154c143061a 0x148469843019492) (w 0x15341f583210b5a 0xeac1dc85bf0f92 0xc042bd888700de 0xb5435489331442)))) (q (q (q (w 0x22f45438247114a 0x23143c1884d106a 0x50c015800f0af2 0x29c15482f1003a) (w 0x51e01581468553 0x29e05382a904ed 0x65608882cf0329 0xd0468e80e50065)) (q (w 0x345c007857b0af2 0x10340f4814305e6 0x652072c0a70602 0x10340a183411a5a) (w 0x29e15080e5014e 0xcf418e81370f91 0x8b41198d310586 0x3960a18579014e))) (q (q (w 0x8dc0158579078a 0x1ee20cac143014e 0xb0c19e831d026e 0xf140ca8171191a) (w 0xac2bc80a7046e 0xe4c13a41958286 0xef4543853d1062 0x3c0a1802b106e)) (q (w 0x424628884e83d3 0x4260a18d17187e 0xe7c68e8cc71b81 0x50a127c143049e) (w 0x185c39842758876 0x93c13a88090fbe 0xa5c29c85090af6 0x1a14515800f09ae))))) (q (q (w 0x3943c1400f83e6 0x28ac0f48109001e 0x15e40ca81f30d0a 0x81c11682330b1a) (w 0x740a180a7046e 0x233431f88ca801f 0xc409080b881cb 0x331c1f084d706be)) (w 0x84c4770726 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(1,963884132261617799),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,9298280541963684945967),(8,235851083300886),(12,1080966727188471920),(13,1761304),(14,128651517878315),(15,936845490791784588),(16,14295883921),(17,4706048928651060985213798170566822),(18,576519582752784426),(19,1094477526070321287),(20,1089990971020664967),(21,1581239),(22,8966135553199758074039),(23,1666464917665529957),(24,1982578),(25,2039894),(27,524949448326762068645235622033),(28,63144820487807105766540395606845128760),(29,128654873993263),(31,896306371617738378730550288463),(38,133603213631566),(39,792727552393306248),(40,104580127014836859749089308),(41,7505115550092362133623752429551632),(43,5132053776805204168304699088691226),(44,4612231017211802509372),(45,6369444173129812637842476311650351),(46,7674696811761380950161),(47,4908922549543367785345734207529010),(48,9335133493863080239249),(49,1504246261309030414),(52,138554572284005),(56,11585037196439035723823),(60,9150287690829002579996),(65,1695790),(69,1121499123901980838),(70,20771641885506027784754795814830170146),(71,38689795655747387625971726),(72,2351232),(74,70370489188366),(78,14428856343),(79,579425459663930066662071066638),(81,1425454),(83,9298244509314482970671),(84,21270183513565901759080624585122897954),(85,319423290553241559113841106986),(86,73148646149317538956542123),(88,1017933926738837618),(89,9298276030114432434290),(90,34759975013187610843996182),(92,1753174),(93,136355549028406),(94,1135043459364692046),(96,76171477315281164759916679),(99,12483428410),(106,64986515114354248252702858),(107,1892398),(108,16711803037),(109,4722848400468722704410),(110,1540294300586926150),(114,1135043461243740266),(130,8966171583096624423118),(131,119857237680263),(132,60154341730824425470149466332034580494),(135,5132029024654580487837171184951321),(136,76171219020328988810092713),(138,1896063275637334054),(139,139100771770541),(141,103371201222221288014610454),(143,133603213631635),(145,138555109154870),(148,117269494126184688160931874),(150,139102583791803),(151,1089998668676251814),(152,1053957225595887754),(153,157231907782670),(161,1572993),(162,9298239956233677561871),(163,9298276011972557668508),(168,856730678146176996345218302044),(169,94018043199622),(170,8966171582546465898696),(171,124804368777350),(172,14905419600110310195234),(173,92918531571846),(174,95117554827398),(175,34758831188952601950634006),(179,194621209362531),(182,623997044361407791257462661287),(185,138555109154840),(186,1540347077950365775),(187,981897980947316763),(188,100616656707630),(189,788223404620783751),(191,75262532177551932897190023),(193,3408064),(194,34760011924705550136483862),(195,15771500568),(196,55919534564749182701256838),(199,1080963973643952151),(201,3383424),(203,9298212975317508284491),(204,42041724006807375241025648087682998297),(205,1094477526070411414),(207,104584406303642405363646543),(208,9150666030035837517881),(210,66196289524733063027941523),(211,1049460222970953873),(212,138554572988545),(216,136352328237113),(220,10994736881380184383498),(225,810742502202245264),(227,1121529913650462901),(228,6125867125761287662362824324538382),(229,1053937981860438154),(233,1414190210337841178),(234,139104060121269),(235,626470808524551736640463814860),(238,1121499123834757255),(241,1135039057157431312),(242,1139547058120065181),(247,9298249016216269037624),(253,1080983769819512859),(255,138554572283958),(262,139102919475354),(264,76473745663680668939780273),(267,16980517083),(268,105558955261975),(269,31133049944360687289884694),(270,2271877482961575959455378239143952),(272,97318390079534),(279,16107700336),(282,27808651491857247890653213),(284,138555110105268),(286,131948911763473),(288,842273747645841542),(293,1058452027854921882),(294,282280554095039643588122443794),(297,1139544312092696783),(298,856730678146176996341057290266),(302,9150666023438097121409),(304,1634850650502807566),(305,1135043460975304806),(306,1089971177462849682),(307,1080977167783157775),(309,76473745650164369345388712),(310,58032387354609374378450970),(311,9298280541412989608014),(320,98967590600848),(321,4722852930459380867114),(322,623994323835474659699786899503),(323,9335174029561348718773),(329,105558955311126),(330,1099011914439549075),(333,95792390568091402064855578647472985836203183930753030),(334,1630431714076123171),(336,12617908353),(337,14351864157160289263626),(338,940906974040123966614305194044),(341,846820508149536170097108508694),(344,9298239962830747148305),(345,9335146978823103660189),(346,138555110064257),(347,138547123068952),(348,119857237147665),(350,1135043460169998426),(351,1540287703248683087),(356,1139545412141285595),(358,4722884455657577725994),(359,16175038679),(360,136902151102633),(365,13758890129),(370,14765711505),(377,9298276004824792498305),(378,14698545309),(379,138554572505217),(382,16711917787),(384,12148146305),(385,4243165518152532975671),(386,3506304),(387,856730677555863171585989828686),(388,954859889301266572),(403,136352395395252),(404,76472380284824603260493953),(408,7627097171416228316220263823319101),(417,986406530055807183),(420,38690238395621754725376079),(422,16711909521),(423,16980091067),(424,1080981022584717456),(425,1139544312495554773),(429,128106058154153),(433,3514715),(435,15052930516600733884422),(436,12027736550504451858438),(437,105562915291270),(438,599233709218279772077454524442),(439,1135039059909247105),(441,8486470663288824971398),(442,1094480824941109402),(444,1135039062928793702),(445,136902151209131),(447,59487983428382150590640564383324520527),(450,66528037625912),(453,1121529913046163637),(455,2028466291749516073564784185065478),(460,38690238431659348105814095),(461,98967926145180),(463,136902151200949),(464,6774919088359793276237139554197518),(467,1573020),(470,1630361895557537869),(471,1693422187489157176),(472,1139544310683238557),(474,8634112156672665083962),(476,109411771653779054783848495),(477,106115422879901),(479,8929210537655118545042),(480,594280738806801738289658585130),(482,8486322008206566809616),(486,13825704014),(487,12952510521),(490,16107184240),(491,856757880895007686586643202067),(492,139103053684881),(493,1504246261309063238),(494,1504246261309063182),(495,1134973634403524632),(496,1504245711217672206),(499,109412398870107956041179215),(503,1035927976699158551),(506,1135043461848514770),(507,1974318),(508,247613398288011824690650169360),(510,11437499272096353927190),(511,287236849089221411937397956637),(514,14430118033),(516,15705383139),(525,11437526291493953937430),(526,4722830383870988599310),(527,1573008),(528,14630469661),(529,103367400792108542871592982),(532,96718788444595699669467183),(533,1139543759182487725),(537,544997684231462937),(538,91277847448039477437923375),(545,1117024662808698958),(549,136905439797323),(551,4722884447410435317786),(553,129660504260980009196535822),(554,12618608887593540706386),(555,188022327492630),(556,188022327394326),(557,1540278906820018198),(558,1117024664687747178),(560,1932087675817869326),(562,1117024663614005338),(564,9335174031210683580598),(567,119857237590106),(573,16175038609),(575,316944992623153177490748727310),(576,1558296054712647706),(577,1558296054712582170),(578,1558295504352788506),(579,113259361722383),(582,1117024664419311718),(591,16980353239),(593,16644276344),(602,32340979549718945017839630),(604,12765664862997775466522),(608,14832853184),(609,69520835551190734189486122),(610,4243192539750297124886),(612,14698373277),(613,13825998926),(620,194620672491619),(621,16107405424),(624,15705358563),(625,16242229475),(626,886401642377635721902182293551),(627,1288079525166628878),(632,139101174341777),(635,1094480824873951386),(636,869297543829495962),(638,13208337187768711700553),(639,139104664256669),(640,132504104665261),(642,1117024659453255708),(648,1094480824873951402),(649,842269349062525062),(652,139104932995265),(653,113259361976349),(658,12322933991431280402446),(661,8855473083357954695207),(662,986391134678147211),(664,599233709255209296722970951818),(665,14020088512500851777563),(672,1094496220117393614),(675,73148646198845033249505318),(677,3440768),(682,14429692049),(686,15436316774),(689,12322888959833724805134),(695,1558296054712582203),(698,130307833176253),(717,1540278906014588953),(719,8634062628076712738963),(721,70374583222327),(724,279805581928444819058503049233),(725,130307833077937),(732,106115221545105),(733,9150666003644001148943),(735,12322906976431257542670),(737,16980304080),(749,576511335945879578),(755,886401642377635721902182555727),(759,13577366650333239771216),(761,9150512907648506642489),(762,139103925969053),(764,576490992228941846),(767,134703127953589),(768,1278096),(773,119859250954267),(783,1135043455203942416),(791,74960522106096258303525032),(798,3539072),(803,188022327492633),(804,1135039061318180942),(805,14351864145614343323654),(806,9298276038911934242894),(807,14315123789751604543522),(808,14942159955973048975366),(809,15089733908562725388294),(811,68727597850680),(812,3449143),(813,14832853192),(814,1135039057962737692),(815,3547451),(816,128653330612330),(817,576491542320398358),(818,1117024658647949328),(822,4722848401019082498074),(823,3547423),(825,4722911466257004249113),(826,3187043),(829,15704342545),(833,113260167282705),(836,70376865300536),(838,37783396497502685851615297),(840,4868318085423767759209294285430863),(841,108202661326189092844003375),(842,8892393607402762928297),(843,12483526714),(847,3547447),(848,9298276032309361516649),(849,14832853207),(850,623996742166607659126263726214),(854,3408000),(857,4722884429266077171738),(860,14361747479),(861,3473536),(862,11142342363015744405542),(863,2028466291749516060052333485178886),(864,1116971876250738704),(865,199027308986435),(869,1810641),(870,98967590625448),(871,16912449601),(873,8929215044004330766538),(874,3514703),(876,1932092074401251350),(877,1053958323832209555),(878,810742502202245148),(882,13577366650333239574576),(884,70376865202232),(887,8043622688235273388188),(893,851266649557827642),(894,4722884455657577693222),(895,1058466323049701515),(896,576524531696156754),(899,8855473062466562695215),(900,1396163716999209010),(901,1859759),(902,9335151511563211866289),(904,1080943082922696719),(905,66528239034471),(906,2973999),(907,24181431311148993462222862),(909,136902151053468),(910,1117024661466521658),(911,118210117738644),(912,96718677800186443045756969),(914,13651153631026661179442),(915,16712081565),(916,106114617548957),(917,563016481593065532),(918,100066027552793),(921,3449203),(922,13825065025),(923,12215091254),(924,8929070911222122463402),(925,14765645969),(927,856725237389638869256136818714),(932,563012083009732650),(934,1288072927291588630),(940,2213875024314650247182),(941,1139544312226742453),(942,1693419988130340967),(943,576487143736950822),(944,8929070911221921120426),(945,203417369329699),(946,4722830383871055749134),(947,16643981377),(949,255041945181199821217651351566),(951,133605831123122),(952,70729097265498520244568235),(964,102260688511000),(976,136904768463029),(982,563013732679901244),(986,16644571256),(987,4722884429816101527578),(993,1121529913448865973),(1002,136905439797450),(1005,819754099772031030),(1007,837768498281513018),(1010,13873068555996823978074),(1011,9298194954321929101383),(1012,170975803129870),(1014,8486466157489234174016),(1015,9298239976027773534337),(1022,98968060395688),(1024,9003105606939157643476),(1025,133605830647955),(1026,3506368),(1028,1135006073687965820),(1029,16980336848),(1031,1950089428668301334),(1033,14631305306),(1034,9335169524304802873450),(1037,12349448321),(1038,16980582607),(1039,7342742365850772844723108072390698),(1042,8633923006042299809964),(1065,616567590146571189319584022696),(1081,136349106503705),(1085,869297544165040273),(1099,2744448),(1102,1089987120515678387),(1120,1094503367077224593),(1127,106115490013355),(1131,576527280541982745),(1134,196819561537571),(1138,38690090808156164995727385),(1139,14362534027),(1140,3449209),(1141,11142090152090762821673),(1144,1035947773545725979),(1148,106115490021547),(1149,576517382991372310),(1151,828762946549137542),(1152,3481959),(1154,2170465435547780508135207559380998),(1156,14228791499),(1157,1504245711217672239),(1158,7505090787060779112545627602010162),(1159,11142297321521979711530),(1160,16711680145),(1161,1094478076094898346),(1162,15704342593),(1163,103371201321342812893478934),(1164,11142315338119512449038),(1166,9335174029561348759733),(1168,2028466290842674116885172300431366),(1174,14765744282),(1175,1139513522008596634),(1177,3481935),(1181,3416379),(1184,9298028310144627409052),(1187,121510733422799),(1189,16980353224),(1190,139102986444973),(1192,16980336794),(1193,3481903),(1194,1914056233065955342),(1200,8634112159971199967296),(1205,3449175),(1210,3547439),(1213,139101174358189),(1216,3416445),(1217,3514655),(1220,1139516821147631770),(1223,18136064257745605194104854),(1224,1139547611231699122),(1226,139104395960529),(1227,3416411),(1235,138554572283928),(1243,13208413754460270542886),(1247,1035930179346415643),(1248,4722884453457749270607),(1255,136351858475181),(1256,206716776947813),(1257,8634062630277010899082),(1259,8486484158686758821927),(1262,9298010295746184970396),(1264,102816753819802),(1265,16624574905800796888285198),(1270,3416435),(1272,11142315338119445266446),(1273,9150639008432972570679),(1275,32340979549720044529565710),(1278,11437445227251558113302),(1280,91276150149420264703877134),(1282,13208332681418425950255),(1287,927808048926761015),(1292,136355885498548),(1293,111225898279992691517685777),(1294,990912328639144083),(1295,810742502202146832),(1296,3481963),(1301,3416427),(1302,284758853980834193189330411567),(1308,134156727500975),(1310,8633918497494601515146),(1314,14020088508102268911676),(1316,12953493680),(1318,188022327492663),(1319,3449191),(1320,1761484),(1325,120410617782426),(1329,2040012),(1335,13208332681419566997542),(1338,1914056233065988110),(1341,1080970025589129360),(1342,1364621477110136854),(1344,2028404386284037923462673126735878),(1345,1135043461982617789),(1347,16712081627),(1349,1116998823077920948),(1350,16174973137),(1351,16980582608),(1352,16644751565),(1353,76473413581743948660539564),(1355,1094477526070542490),(1357,869297544030929050),(1359,1802441),(1360,16980476117),(1361,16617114724944771795730637837180223498),(1367,1094477526070509718),(1369,139104597270716),(1371,14765629585),(1378,1099011915513651410),(1384,869297544366366874),(1393,106115221495953),(1403,106114684625033),(1404,106115489988665),(1406,3514711),(1420,132504104698025),(1421,8855491110951476633678),(1425,12765709907790410670109),(1427,70729281737447804836888721),(1428,282281160218219458583758716934),(1430,9298276039463033012434),(1432,16711819471),(1433,13758603409),(1446,132504104689837),(1451,16711917725),(1461,1139516821147566234),(1462,8929066404872709161106),(1466,16175038676),(1469,1080962878159519856),(1470,12766687193307663786071),(1475,93696068076206599713513494),(1481,6774938895399978805198602399047727),(1482,1085495068377850032),(1483,109420847483397314911485994),(1484,626472622208523650349258932396),(1485,1540294300586926102),(1486,8929066404873044705419),(1490,15089733922307694616582),(1491,14942272563556993163270),(1492,14832697501),(1493,102816485294234),(1494,139104060350652),(1495,986394433816969373),(1496,16309305557),(1497,14362787863),(1498,119861130453138),(1499,136354207547604),(1501,136355885269192),(1502,106114483200145),(1503,106115221594269),(1504,103366643761299),(1508,1103514961828012178),(1509,120410617741466),(1510,109411771653782901061181479),(1512,1094495120403939478),(1514,8966135548799832473746),(1519,73450582456316567458594962),(1523,32644945066125572801159182),(1524,32644945066119525420056590),(1527,8855274904080005603375),(1528,111829918476942290041921591),(1531,11437499272096421175334),(1535,8670987648569556943002),(1539,11585118260682304167978),(1544,968374537145409671),(1546,129207314784410),(1552,7121253958802984001682),(1555,9335169527061367193780),(1560,9335151508261589835914),(1561,833262149740863630),(1571,1974499),(1575,53199082445646305766228104),(1577,9335151511563211866284),(1583,138553096478876),(1584,136902151110825),(1586,14228791441),(1587,13577348635934797389872),(1590,1139516821147680944),(1591,139104060244156),(1594,37783396502000237560561704),(1598,128106997809320),(1607,819740898048262171),(1608,7121262966551994310710),(1609,14698127514),(1610,12214255633),(1612,14765711567),(1614,1139545409590984885),(1617,13208386729564038815782),(1620,224308023345251),(1627,9150639029324163661929),(1637,108203104088588605979025455),(1639,76171477315281164759933111),(1642,139104060399804),(1643,14832820381),(1648,124806650757288),(1649,842273747646120104),(1650,98967590600871),(1655,1121502422705234089),(1661,6899906535768945041562),(1663,1094477526137757831),(1664,6899911046515666509959),(1666,968375087236792467),(1674,98967590600728),(1675,1053941280395296874),(1678,927840490828922958),(1679,8486430115490425069607),(1683,1053928081825685531),(1684,1139547611231748280),(1685,8486484121854260568154),(1686,136905372475561),(1687,1139516821147631786),(1688,1035926881885814886),(1690,1117021357562339383),(1692,7505115550093248009750285254524978),(1693,1396163716999208998),(1696,1819518574713471015),(1697,14942159963120948363279),(1701,15435874369),(1702,106115489980561),(1712,1914089222441812010),(1715,14351864159359312551942),(1719,16711393425),(1721,1139535513248047272),(1728,792729753094307879),(1731,8966099522201434030248),(1732,16711901391),(1742,9335043399330544656560),(1749,1080963428250927248),(1750,16711811229),(1753,927843781712404495),(1756,106115422855313),(1760,981883686357368922),(1764,136902151053457),(1766,138548935098393),(1768,9298240005716868702286),(1780,1135026965348057115),(1782,1022435325195247754),(1789,1000289707586574404256400736290),(1812,15906685155),(1813,1053939631262097546),(1815,986394433817034909),(1821,15680196381248863199246),(1826,136353804845256),(1827,9150666042132076757136),(1843,14630912090),(1849,138548935262332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546581 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3c1f585630171 0x173c018412189a6 0x1a4c20884d7032b 0x12ac52880b9057e) (w 0x1bc08482bd0242 0x293c36a857b017a 0x1a1c3458a2b12d6 0x1384131890f0d0a)) (q (w 0x48c00e82070076 0x50c05382370c3e 0x3e2bc800f01ca 0x16b462386290b8d) (w 0x29c11b851a814f 0x32442281850062 0x127c1c380b9025a 0x20b444187c10f3e))) (q (q (w 0x50c015894b0af6 0x12fc25684990076 0x1a0a053c00f132a 0x10343bd81430bea) (w 0x29c2bd800f09a6 0x2f62d78c26814f 0x14e2072c2610a75 0x5c426b81f90e2a)) (q (w 0x4866ce81428213 0x48e0a1802b0c5d 0x1d6c0f4c1430a32 0x8dc11681c283e7) (w 0x18dc3ad84bf03e6 0x85c6e041c38286 0x1f7c0378be70726 0x70a0f9cd17143e)))) (q (q (q (w 0x70e150800f0b4a 0x3a0f4c1e9001d 0x6643d441218242 0x16340788057102a) (w 0x29c0a1800f0a32 0x1e8c1568a2c80af 0x20c445388ad114a 0x3c28c802b00ae)) (q (w 0x42202bc54d0286 0x213c413884d1b66 0x18a42bc8057104a 0xac0908499095a) (w 0xec00e81eb0286 0x15b42a680a707a6 0x70c01881e9001e 0x205408787a880af))) (q (q (w 0x50c00785190b1a 0x43c1dc8e66821f 0x121c0fa86851456 0xc405383d3003a) (w 0x8dc10381c30a9a 0x75a087c14300ae 0x4865598a510be2 0x1dd41c9806f17d1)) (q (w 0x484087884f1092 0x81c11b882503e6 0x15342b6856b00ae 0xec00e81eb0286) (w 0x70c05383d3001e 0x17dc0ea833c80af 0x3c28c8bad0c66 0x15e0e180570286))))) (q (q (q (q (w 0x3843ac80c31a29 0xac3ed810f80f6 0xc7c36e87df0286 0xbc418883250646) (w 0x50c007801d00ae 0x2a3434a4057814e 0x8cc25b85751296 0x4860a1800f00ae)) (q (w 0x1984072839308dd 0x1ec26983eb081a 0x50c19280a7003a 0x3c09086310a9a) (w 0x2a840908b74814f 0x85c00780a70c56 0x2c6402b400f801e 0xc2007c00f0286))) (q (q (w 0x1dc4697405782aa 0x67413e839a814f 0x3c3868143067a 0x4860a185f50542) (w 0x50c0aac36f0679 0x19044634199801e 0x183c15a41c3919a 0x50c0078121067a)) (q (w 0xa2c0b58a8083ab 0x2e40648361051a 0x14943d888570352 0x7fc1a383d50c82) (w 0x6a600781e300d2 0xf7429d859507a9 0x75c1cb81a883af 0x6a600781c3003a)))) (q (q (q (w 0x2fdc084858f10a1 0x171c0b880311946 0x19242c284e106f2 0xcf414f81d50352) (w 0x7340ec822b05ce 0x196452786d50332 0x1a14343868b1456 0xec00e820703ea)) (q (w 0x4840e1814303fe 0x4260a1833f001e 0x50c090c30f0561 0x2ca20ccc7ab03c6) (w 0x6644288247048a 0x7fc0b8816f0292 0x21420d4c39710f2 0x14e40d482d50242))) (q (q (w 0xbc400e81430a76 0x24ec0f186490386 0x48600787ab1456 0x2e5a0ccc00f0331) (w 0x2a041238675008e 0x301c16c82d50c9e 0x4842ab819910a2 0xbc400e887911a6)) (q (w 0x5240e180690212 0xde42c2816f02d6 0x24ec00781ff02e2 0x2a0416a41219456) (w 0xcbc37d82b08333 0x324c19541a98286 0x66406f81cd14f6 0x65c0d482cb05b2)))))) (q (q (q (q (q (w 0x21fc3d88717072e 0x484320821507e6 0x740f581431276 0x70c034810905e2) (w 0x1614324816f02d6 0x78c0ff817106f2 0x8541ea4069801e 0x78c034868503ea)) (q (w 0x1fba034c00f003a 0xc34185836f15c6 0xa940cb41218286 0x14740eb865b0726) (w 0x28ac4c086d50932 0x1a14345834d0f42 0x78411881f50fde 0x424178801d040e))) (q (q (w 0x161432481c3056a 0x22a20d4c00f0286 0xe4c0cb81cd8c82 0x16c42841d58386) (w 0x1b5c2cb869f0cbe 0x7541ee871701ca 0x113422085c90062 0x7c18483eb0952)) (q (w 0xa7c1b781e7069a 0x4840d4834118c2 0xde42c2864900d2 0xec00e814302e2) (w 0x7fc15a810905e2 0xbda00fc00f0386 0x65202dc2b51b5a 0x1a620884d50b66)))) (q (q (q (w 0xada02dc00f00b5 0x50c015818f0192 0x123c0ea40e583fe 0x115c324841107ba) (w 0x11c459886cb1212 0x11b405c83eb056a 0x394019418f856a 0x25ac36a805b031e)) (q (w 0x7c0fc86870d16 0x7e00782b5003a 0xce4c884091a51 0x5a41038023025d) (w 0x323a011c1f903ea 0xac16c82d5048e 0x1c5a02dc0310286 0x2fbc42483f30896))) (q (q (w 0x32455b8b9b0eea 0x209c3cc884514c6 0x24ec4b5805b10a2 0x2e401186850d0e) (w 0x11b423980310c5a 0xac16280330c26 0xbc4007803b003a 0x42400f83250622)) (q (w 0x18a011c5850286 0x4bc0fa83570b32 0x1aa40b489531266 0xc412382d513ee) (w 0x1f6c68b8d1d1322 0x8c3ef8b7b1ae6 0xec00e802b0b0a 0xc8c18882f1001e))))) (q (q (q (q (w 0x50c084801f063e 0x91c0b889f68047 0x1f7c3ed8d171a62 0xf1410a852a8067) (w 0xac0c7c1f903ea 0x6a6007801d0286 0x213429c858f1995 0x21444278827076a)) (q (w 0x24ec5158a4f00b6 0x1cec0d486850d0e 0xcc16286130c5a 0x13842c589910062) (w 0x740f5802b0046 0xc44178800f0076 0x7c18f8323064a 0xd6a011c1430212))) (q (q (w 0x26440188033058a 0xbc401d802b09c2 0x7c18f83230622 0xce01181430212) (w 0x1b743ed810f1a39 0xcc2c2851f0fbe 0xbc400e802b0046 0xc7c19183250622)) (q (w 0x8e0a18109003e 0x37c073895108c9 0x199410a823c8067 0x1414019845d096a) (w 0x7c188871d064a 0x8c08482f10286 0x10fc194405b801e 0xe4c23284ad091e)))) (q (q (q (w 0x161422181d7071a 0x7e40b8805b091a 0x1aa44a989331442 0x974282803305b2) (w 0x8c05d845d0e3a 0xc441928323063e 0x50c08482f1003e 0x110a00fc00f003a)) (q (w 0x2adc1fd866500de 0x2a7c4a684d31526 0x3c15a801f0286 0x104405581948047) (w 0x161424084e1091a 0xe4c355844306c6 0x1194073823505b2 0x1c740118499095a))) (q (q (w 0x117405d803b003a 0x50c15a85f50a0a 0x584091401d801e 0xc4441280a702ca) (w 0x8ac2dd40238286 0x50c0b281610246 0x8c00e82f1003e 0x3c15a81eb0076)) (q (w 0x50c2ff825c80b7 0x50c11885ba814f 0x16c62980a7067e 0xad4011801d05e2) (w 0x3c01d81eb0286 0x20740f1401d803e 0x8c4011c48700d6 0x740a1801f001e))))))) (q (q (q (q (q (q (w 0x740a182c50682 0x1ec40e8d1c8077 0x7c0078143123a 0x31f202dc03b003a) (w 0x1ec3d0864908e6 0x16c1b787ef067a 0x7400f800f0286 0x100402e403b8076)) (q (w 0x1ec1158649067e 0x16e0b08143028a 0x16c0a184f10045 0x7400f800f0076) (w 0x2a3c1ec834c801f 0xc8c18f825c803b 0xc8417b401f8286 0x2924630833f0fde))) (q (q (w 0x552011c2b50286 0xee0a1822b0242 0x16e1b78bbf0fdd 0x176428864110ad) (w 0x3502053c1cd115d 0x3d407981ad0ca2 0xb5c16a8bf102de 0x197c4f682f1051e)) (q (w 0x53c1a5833d0d3e 0x131414f86eb0dc6 0x91c0a180b51736 0xf52055c0e503fe) (w 0x15fc1bc876b07e6 0x78c19f806f040e 0x3c0a18bbd0642 0x5040f140b583fe)))) (q (q (q (w 0x1a422d40e78cba 0x8ec4808afd0d26 0xa344c7869b0d3a 0x15fc1bc817106be) (w 0x39c115833f05e2 0xa7c1b780f1016a 0x192407281ff0286 0x1a600780a70b02)) (q (w 0x71c23984df0a51 0x2d60a181630f86 0x8c4073c57f0509 0x206c1a080b50fde) (w 0xc42c0864900d2 0x3c0a184510156 0x4840734069814e 0x5c44aa40a7801e))) (q (q (w 0x15fc14583790d36 0xb9c0f1823b00de 0xdec103803b053e 0x1924053833f067a) (w 0x394034805d0b02 0x50c0ff846d0172 0x1344547403b801e 0x11a42f1853f0c62)) (q (w 0x180202ec1430056 0x742398c6f064a 0x298a034c03b0286 0xec00780690aca) (w 0xd4448487d48077 0x174405801d103a 0x1bc71d86e680bb 0xfac1af81e308b2))))) (q (q (q (q (w 0xbf4269826f069a 0xde423680b901ca 0x3c01d857f00ba 0x3a01dc00f0aee) (w 0x16a43cf405d8aee 0x20743d383eb0ed2 0x269c2bf8a8f003a 0x6c05c805d0f56)) (q (w 0x50c015803b0f2e 0x90c16b403b801e 0x4ec30f406985f6 0x50c52482b5046e) (w 0x1412037c03b02e6 0x19143d540a7826a 0x1ebc32281868157 0x4205ac00f0076))) (q (q (w 0xa342e6869d0822 0x2e419e829f04e6 0x1d6c2bf8e290286 0x1c740c280310bd6) (w 0x294405c812d0192 0x12b425f84650a0a 0xc7c00784990976 0x17401d80bb016a)) (q (w 0x2eea05ac14300de 0x2adc54f863514a2 0x36ac18f803b016a 0x1bc18081eb00ba) (w 0x15fc246406f8286 0x3c03780bb02e2 0x2a2a037c03b00ba 0xac01d806f003e)))) (q (q (q (w 0xbca02ec05d0286 0x1bc163805d1036 0x17601d81430056 0xec00785770569) (w 0x2ae05587ae80df 0xd04019829f02bd 0x50a019c0bb0286 0x1740b180a703ca)) (q (w 0x15dc055806f0076 0x139a007c00f0076 0x3c1fb403b80f6 0x160c2fa80a680bb) (w 0x28c15082290156 0x1ae2037c143001e 0x2e6c05c409d813a 0xa1c14040a788da))) (q (q (w 0x1464113821f19de 0x50c00780a300de 0x28a037c143067e 0x39600780b58b06) (w 0xffc05c406f80de 0x1744164846d1b82 0xe0c2d5894b0c62 0x161c1088a8f0062)) (q (w 0x88c19b801f0dba 0xbc400780a30452 0x1bc18f83250646 0x812073c0e50286) (w 0x2c003801d010a 0x28c2c486cd19ca 0xc7c19180e7001e 0x3182042c14300de)))))) (q (q (q (q (q (w 0x2160a1808501ce 0x3c051857d003d 0x504332401f80de 0x14141a980ab0652) (w 0x1bc19283230afa 0x28c042801f01ca 0xca00fc143001e 0xbc42be8505013a)) (q (w 0x28c042806f064a 0xc40738143001e 0x318405d401f803e 0x3c051822300ba) (w 0x7c18f83230fb6 0x7e0a1806f0056 0xc7c19182d10fbd 0xc4400f800f0146))) (q (q (w 0x1c72019c14300de 0xc4400f80330afa 0x50c00780a300de 0xce2e38030803f) (w 0x8e00f805d0045 0x17400f821f00b5 0x28c0a180230446 0x4dc32e405b801e)) (q (w 0x8c11381e300b6 0x17400780a30286 0x7e048800f803e 0x1a7c011c00f0c79) (w 0x21ac18787d080b7 0xbac3d78767026a 0x3c08a854a80bb 0x216007842880df)))) (q (q (q (w 0x234a048c00f0609 0x2ae00788c70d22 0x52c0a6814913c5 0x39665b88c68177) (w 0x3c20b85d30e01 0x3c417c82d681cf 0x1afc03983dc81e7 0x3d61b08359071e)) (q (w 0x17e2075c0eb07ad 0x3c359824703e2 0x43e12b80308213 0xc208ac5c50061) (w 0x173401841218b92 0x50600783348247 0x181a0a1c5af04c9 0x3c3044145801e))) (q (q (w 0x57e007860482ab 0xc20b9c4250061 0x3c3134187885a 0x70e00786228353) (w 0xc20e3c25b0061 0x3c2d041cd84be 0x75e2d784e283ab 0xc20f1c5af1431)) (q (w 0x3c33141e5965a 0x7c6557803083d3 0x168a0f9c00f0ce5 0xd4c01841f9801e) (w 0x64e007819283ff 0x152a108c00f0d11 0x3c356421f801e 0x8ae00786ba8453))))) (q (q (q (q (w 0x1b4a116c76f0061 0x200401842358b5e 0x90e00789c0847b 0x1f52122cbb10061) (w 0x2f7c018424f8b5e 0x96e1c5803084af 0x1bf212ec5af1739 0x3c380425f801e)) (q (w 0x98e0078a1a84c3 0xc2132c9910061 0x333c018426f9472 0x9de67f803084eb) (w 0x2392140c9130061 0x16bc5cc4285801e 0xa865ea8030852f 0x5b2152cbd10061))) (q (q (w 0x3c166416d8b5e 0xac6007875e8553 0x1d9215ac00f13a1 0x16bc3b042b7801e) (w 0xb0e00787b6857b 0xc20f7c5af03dd 0x16bc69c42c5958a 0xb3600786e88597)) (q (w 0xa216cc5af0a8d 0x30401840298b5e 0xbce35280308183 0xc217bc8030061) (w 0x3c20e42fb8a82 0x41608280308603 0xf02182c00f0bb5 0x16bc3264309801e)))) (q (q (q (w 0xc7e007844e8633 0xc2097c5af025d 0x16bc0564323952e 0xca62d78530815b) (w 0x1ce2195cd870061 0x3c0e443358b5e 0xcde42980308393 0xc21a9c5af1791)) (q (w 0x3c47d43599182 0xd86007839886b7 0xa0a012c00f0049 0x3c04a4283801e) (w 0x1360268030812b 0xc21b7c5af1219 0x16bc5b6419b8336 0xb262d782c886e3))) (q (q (w 0x23a08fc11f0061 0x9c018408f801e 0xde62d783be804f 0xdb204fc00f013d) (w 0xdd4018436d8b5e 0x36e00780da86eb 0xc21c0c00f11ad 0xec40184295852a)) (q (w 0xace1598030870f 0xc21c5c4f70061 0x3c33643978a22 0xe76007847e8733) (w 0x17e2d7800f00bd 0xe2017c5af005d 0x3c14d4039801e 0xe8e2d7889c8537)))))))) (q (q (q (q (q (q (q (w 0xc2129c2530061 0x3c1a4402d805a 0xe962d7842a8693 0x2a21d5c00f112d) (w 0xfd4018400f801e 0x218c40f885e8063 0xec60c987508153 0x7a21d9c5d302bd)) (q (w 0x15ac64e43b5848e 0x35821dcc6370c6a 0x22241dec22b09ae 0x34ac29c43bf910e) (w 0xa0e1158a210506 0x9aa1e0c1930d69 0x332c413416382c6 0x20a2135c84f109a))) (q (q (w 0xf0e43188651996 0x4ca1e3c24701b5 0x10fc11a43c980ee 0x4ec3b94235891e) (w 0xc741a08c910797 0xa7c3cb81b1067a 0xf4639b85fd0cae 0x20f43cb8d6f0795)) (q (w 0x2aca1e8c73707a2 0x4f441482c9064a 0x24457e8b9b1062 0x1e5c25f80b91766) (w 0xb2639b83d1107e 0x1cdc16485550795 0x25ac10f42c98f2e 0x12fc39643d19736)))) (q (q (q (w 0x13fc31a43d58f2e 0x4f44148b33064a 0xf561ea87970e6e 0xf561ea8c950ee5) (w 0x20a21ebc23b0241 0x3d21ecc797027a 0xd64418819f093a 0x116441a82c5106e)) (q (w 0xd8c5d9864706b6 0x20cc04886d515fa 0x1e5c1ea883f0fb2 0x10fc22483eb0592) (w 0x2e4200882d18ca 0x3d626987370aaa 0x324404d81191515 0x1b2c239838907b2))) (q (q (w 0xf2c39b80f51752 0x104409040f58f2e 0x24457e86470233 0x9cc16485550172) (w 0x4ec3b9833d04fa 0x1e5c09e8829063a 0x326207ac73701ea 0xc3c1ba419f99ae)) (q (w 0xb2603582b6858b 0x2521e5c9010455 0xc0c3dd41098212 0x6143d143038f8a) (w 0x27418181350f32 0x4b405c802b07aa 0x29442568499074e 0x21220c2c4bf0976))))) (q (q (q (q (w 0xc0e0f483d1048e 0x193c0b5820f03ed 0x16da107c12b0546 0xa92151c4d91a82) (w 0x95c05882f7015e 0x95e2e883d68163 0x98620a843d04c1 0x78a152c37d09f9)) (q (w 0xab432b41e38c1e 0x3241e888af115a 0xf5636c809086fb 0x25020a0c3c10281) (w 0x291213fc33d04fe 0x153c1de43b18762 0x85610a82c88783 0x1db43c2800f0f19))) (q (q (w 0xb263ba87790f02 0x28c1ebc4870129 0xfd6064841a87b3 0x59415d8d010115) (w 0xd141d5890a82cb 0x13ea1d5c86f068e 0x15f440881710796 0xd2c1a2857910ea)) (q (w 0xd2c1a28a0487f7 0x100e09e879c87ff 0xeaa1e5c3cb07fd 0x20441e588750b0a) (w 0x1b0a1e5c5890757 0x13d41ed85910b06 0x8ac52789331442 0xd2c1a38345043e)))) (q (q (q (w 0x21d41e5886f0756 0xeac2c383fb10f2 0xd1e07e83a6868b 0x21621a5c70b04e9) (w 0xd14415802b0806 0x5960b2817e868b 0x1a0bfcbb307a9 0xc1eb41dd83ba)) (q (w 0x7c404980bf1bda 0x5f40ce81a30146 0x774003834b04ea 0xdaa001c02704ee) (w 0xc01580fb01ee 0xacc0898313062e 0xe07d80df0502 0x347a003c36d10b9))) (q (q (w 0xd6c6a5411380f6 0x4ec2aa878c82fb 0x142c0aa419d9b9a 0x53c53787f282ab) (w 0xd8446241dd8292 0x9d61a28aa283e3 0x136a13bc0f909b5 0xace13b8493095e)) (q (w 0x2dc1594187830e 0xace18784da816f 0x2de13b80b705d1 0x2de05b82b3045d) (w 0x1e1a13bc02b045d 0x7cc468813b1ade 0x1eac26d8839048e 0x61c05b885104ee)))))) (q (q (q (q (q (w 0xbc416a41879136 0x1f342aa878684ef 0x61c3d581350276 0xace0b883f4830f) (w 0x2412133c2670129 0xd14328434b868a 0xdb61a2865286d7 0x21d5c3450c95)) (q (w 0xd145d34001868a 0xf561a28ba48797 0x2a021ebc3451a85 0xd146b343db868a) (w 0x2361a2808c87f7 0xa6a1fcc34507f1 0xd14007429b868a 0x6661a28198801f))) (q (q (w 0x8a107c345041d 0x28c2958345901e 0xc19143ff9072 0x100e11d81e88007) (w 0x846108825703d1 0xda0f1c27d03c5 0x130424a403782c2 0xac1a3802b0752)) (q (w 0x5fe1ab817e84af 0x2e2164c2c90f0d 0x251c35183e902fe 0xea424b84950822) (w 0x11145db417f84ae 0x12bc248811d01b2 0x18040bf804b0752 0x1802025c17f00fe)))) (q (q (q (w 0xd0c269411d895e 0xea4025811d0922 0x97a025c17f00fe 0x5c41b6850d06ce) (w 0x214442687dd04d6 0x2bf4526407f878e 0x2e415080910822 0x3d427080090162)) (q (w 0x95c02581030b02 0x34c08486968163 0x28c06f80f50172 0x2c407e82570b12) (w 0xa3a08ec04b0206 0x5c403f817f8492 0x254426884f00ea 0x293c011869f0212))) (q (q (w 0x1a41074075843e 0x22cc42787cb0416 0x4ac03f81c90fee 0x114403a80cb019e) (w 0x25d432f8a4f023a 0x136c0588023043e 0xf4c2c0857b01ea 0x16240518257007a)) (q (w 0x12c08180fd01be 0x16c4090403d8b0a 0x87c11d896b149a 0x10fc224838103e6) (w 0x12e6b788d91142 0x54412a80df0589 0x8a41be89970afe 0xd6c462802b107e))))) (q (q (q (q (w 0x1a645080c51122 0x234c1c285851189 0xbd424c80690af6 0x12c1aa8c65153e) (w 0x2364015883f055a 0x4f43c68d6f10da 0x1ec40ce813b1b9a 0x2442d880108097)) (q (w 0xab4064838103d2 0xa9c5c381448023 0x1d609e879880d3 0x218a00fc01f0e99) (w 0x11416b407f9a96 0x74c0d4404585aa 0x283c44740b185fe 0x40e1d5864e819f))) (q (q (w 0x476190831d143d 0x5461af84610121 0x6a642f80f11081 0x27f20e4c237028d) (w 0x74e01187c90d3e 0x91c16183cf03d1 0x9f41398120841f 0xeac276864e8243)) (q (w 0x91c0d681b30b6e 0x11b436041b38296 0xbec236807884ab 0x294426987d30956) (w 0x128403c42578b86 0x95a135c5fd0e56 0x15f42c484db080a 0x95e2aa801b026a)))) (q (q (q (w 0xc638583b50061 0xed40f4823b0165 0x31843ba83410e16 0x47418783250446) (w 0x287c13d871e8167 0x2cc19f833d0446 0x3d409d80c304aa 0x180400d87290056)) (q (w 0x29f448740b384ae 0x30c2bf81d2823b 0x6c01580f5026a 0x74e05980a30aaa) (w 0x1eec11d82f1164d 0x67400781e90762 0x1ecc07a80c31296 0xac05980a30f8e))) (q (q (w 0x74c00d81350f96 0x1f4415684990aaa 0xb9401580f508da 0x6c2aa846b026a) (w 0x29440d38b94833b 0xb940ce84db046e 0x335c300419d8aaa 0x436341a7833a)) (q (w 0x14540b78369008e 0x29403183dd070a 0x1dec3c3828b051a 0x4ec06180950eda) (w 0x24436a82ad059a 0x121c22880230d3e 0xb3c23683eb10e6 0x18040cf81a709a6))))))) (q (q (q (q (q (q (w 0x6c05980a3033a 0x1f32000c02b01ea 0x25200dc7d300f2 0x107a023c1091b66) (w 0x600083a70aaa 0x57a031c2050145 0x5c12f40398072 0x6444754015802a)) (q (w 0x2ce0dd80a280f3 0x218a061cb9b1159 0x132c0be885b06b6 0x23641b0888e8277) (w 0xa920afc8ad1196 0x5f61c7836d1952 0x19644b5806908ad 0xf44155406991d2))) (q (q (w 0x25ac03480c2833b 0x30e4b5891700d3 0x3720d3c0d307f9 0x213206ec09115fa) (w 0x22e201dc8a50076 0x3c45341bb856a 0x81625f873a83a7 0x129a12ac579045d)) (q (w 0x1c1426c80e704c2 0x1241d5836d0df2 0x34406681f51232 0x28c10983d10256) (w 0x1d8c1db87b50b0e 0x25d41b189ed090a 0x8c0488183063e 0x1e6407884170272)))) (q (q (q (w 0x405c813d04aa 0x12609e87a309de 0x405c821907a1 0x132a024c04910be) (w 0x161c051891504da 0x2e403a80f10afe 0x33609e87a30002 0x7fc25f8c6509a5)) (q (w 0x3362c280cc81cf 0x1c14436816707cd 0x1cc3bb836d01ce 0xe4c229806d00ee) (w 0x3ac2bf88650e7e 0x19bc57e83631456 0x216c01180910306 0x1f8402483a709de))) (q (q (w 0x15e443381a910be 0x12600080b9019a 0x122039c59b0f35 0xdac34040498b0a) (w 0x124c208845680ef 0x52435e87fa819b 0x7fe169828e81cf 0x324c11a80fd0261)) (q (w 0xe9c07ec4af09a6 0x4c6000857f0092 0xe9c2578001176d 0x4c41d384af020a) (w 0x1262c2857f0092 0x107a082c2531015 0xa0c1df41318e76 0x319454f8e448433))))) (q (q (q (q (w 0x28a11ac4bf0aaa 0x13ac0e140818102 0x191c3cd41c389da 0x22b4121888e84a7) (w 0x95600080b91186 0x1e8a12bc0491a95 0x4f405c82570486 0x1e8a130c4cb0002)) (q (w 0x1d609e807501e2 0x2e418f84990261 0x98403a87a30002 0x4ac1ad4075827a) (w 0x98600080b902a2 0x2bf41308479057d 0x9ce00080b90122 0x319a130c39304c1))) (q (q (w 0x1d741c2861d0666 0xabc2ee803884f7 0x54423e845a8073 0x4f43c4428386be) (w 0x3440be85628517 0x9841ad83950256 0x293c04886d503ba 0x405c8419043e)) (q (w 0x9862bd84ca82fb 0xc1424181bb02fa 0x1d0420f847b0932 0xa9604883630326) (w 0xfac1c2833303a9 0x75628584bf09a6 0xd8c241817d0609 0xcc40e1417d8122)))) (q (q (q (w 0x1ec20e1c4ed09d6 0xe9c09e822f03aa 0xa2c15281930e46 0x12403a82570f6a) (w 0xd740fc824c83ab 0x3cc04680b10072 0x10643cc82f90e42 0x1d443a086b5060a)) (q (w 0x2374011865f0326 0x9ec10f8a4f0a16 0x1d04391813d0172 0x8bc0e180010326) (w 0x1ed414582a503aa 0x1d04391825700ea 0x1e8c02481930ea2 0x4940664039827a))) (q (q (w 0x12bc00080b901be 0xe340ba848e80eb 0xd7c22c812b02a2 0x24457e80010172) (w 0x95c39a808d895e 0x12bc0988039074e 0x5f201cc039074e 0x217c0d4824304e6)) (q (w 0x216c43188610172 0x2c602480010072 0x216c058808d10c5 0x23601c83a70092) (w 0x2e4058c41704a5 0xe40488afd10be 0x160404640cd8002 0x104c1c883f881e7)))))) (q (q (q (q (q (w 0x2ea4182848306ee 0x4c404883630932 0x224102886d0bde 0x142c0798865083e) (w 0x1c8c06682a510ce 0x2e442f81a90326 0xe9c43588610002 0xf4c024803910c6)) (q (w 0x12bc0984039811a 0xe61d3808d0072 0x53c3fb8749100d 0x36415c40498296) (w 0x13640d9408d8efe 0x87c39981f51232 0xce2066c02312ea 0x3ce10381ed04ee))) (q (q (w 0x33426c82710b6d 0xf5438280f31232 0x2ec0d3816f02d6 0x1ccc4ba865f053e) (w 0x7a409380e90cb2 0x91c023821f0046 0xac07a80d309de 0x3362c280010172)) (q (w 0x405c80110f31 0x2154066802b01ea 0xbf41a6414f819a 0x14241ab812e82a3) (w 0x7dc131852502d2 0x4be4288bef0eea 0x4bc6b781510c15 0x8c39186d512ea)))) (q (q (q (w 0x53c02381930122 0x34c06688451b66 0x405c802b01ea 0x2a7c20740478b0a) (w 0x11c06b40cd89a6 0xdac38282a2808f 0xb5407483d5035a 0x91c1618071008a)) (q (w 0x8c32f821f0e66 0x2802022c16f0292 0x3cc0228109024e 0xa7c011865f12ea) (w 0x69c12380d303d2 0x405c821f0cb2 0x11a022c02b01ea 0x4a438440478af2))) (q (q (w 0x5bc1ed819907f6 0x27c43e3818d0416 0x38407680bb03ea 0x87c32c80d3024e) (w 0x2e4011865f12ea 0x74a038c1b50002 0x7ec6f480bb1146 0x2e4069812701e2)) (q (w 0x3c44840e98002 0x99c3a68049110a 0x2444c180d301d2 0x1982076c0010172) (w 0x37c64984db00e2 0x405c80d307b2 0x3c69340718146 0x6ec02580490e9a))))) (q (q (q (q (w 0x12b425784db079a 0x1c41ac81510956 0x1d04051804701a6 0x2e404889830326) (w 0x161401580f50002 0x3b43a68888808f 0x2444c180d301d2 0xf32024c0010172)) (q (w 0x17d4038c60b0e9a 0x260c2c280470092 0x3d406980a30122 0x161c01580010172) (w 0x215a023c5790afe 0x1264256810b148a 0x37c649892d0f76 0x9d42098a4c81d3))) (q (q (w 0xe4c07783ed1216 0x3a442480eb0b7e 0x16144228db30e9a 0x1f7442580d30146) (w 0x64c3a88047109e 0xd8c57e86d51306 0x3d400080b90122 0x11c42885870056)) (q (w 0x69a023c5790afe 0x2e407a804502e2 0x2312022c02b0002 0x3e45f88b1001e) (w 0x3a60da83010176 0x5c41038af90519 0x534178800f086a 0x3a409380db0732)))) (q (q (q (w 0x8c4ba821f0cb2 0xaa2007c02b01ea 0x34c10740db871a 0x5c40ff830081d3) (w 0x2e4069812701db 0x8fc1a540f38002 0x33c0aa41098492 0x33e4458887111e)) (q (w 0x34c426835b1089 0xac00080f50172 0x1d44df4129808e 0x544067835b0e9a) (w 0x260c07a80b901a6 0x64c3a0809115fa 0x4be023802b0002 0x3840798c930f91))) (q (q (w 0x4bc243809501be 0x4a407a80b901a6 0xac00080230d3e 0x15dc2c080b5008e) (w 0x104c3c0892081c3 0xf24182856f00da 0x7741bb8499012a 0x391c06680f101d6)) (q (w 0x34c5488e67019e 0x2bf44c180010172 0x64c3a0809106c6 0xea066c21f149e) (w 0x260c06980cf06b6 0xee0c987410122 0x3d405c80d300e1 0x1604048898301c2))))))))) (q (q (q (q (q (q (q (q (w 0xea067c02b0002 0xa0c1d0403b9ade 0x121c04a88f102ee 0x2e406980cf0076) (w 0x2bf436a80e101ea 0xac00085810122 0x33e2bb80b5008e 0x3860a88227028d)) (q (w 0x414007867b0591 0x8c34f80c7008a 0x2e40698047019e 0x1cec01580f50002) (w 0x3e2c480a3095e 0x91413f860f03c9 0x1a5c0228105022a 0x3d45268411001e))) (q (q (w 0x162405180010172 0x8c34f809115fa 0x11c01580cf09c2 0x3ce2088454801f) (w 0x324c07e80f90542 0x11c270809115fa 0x2e4007802b019e 0x2a7c54940f98002)) (q (w 0x3844e78a91095a 0x162c01581510b72 0x402380cf001e 0x3e07c860101f2) (w 0x3f402b40e18af6 0x12bc1678a9f16ea 0x15e06780e1001e 0x180454382170391)))) (q (q (q (w 0x2152007c00f00ae 0x213442887990866 0x28c02281e480af 0x8610280210b12) (w 0x1ac1e286c10519 0x3c404a85890146 0x104402b80211cce 0x8c57e869f149a)) (q (w 0x67c04e80b90122 0xac27080f501b2 0x860678047001e 0xe34241842100a1) (w 0x12640fc835707d2 0x25403384010e76 0x3d4069800f0c16 0x404883630172))) (q (q (w 0x8601086010056 0x104414f83250061 0x115402b85b91a9a 0x3c6b7803b0146) (w 0x11c0488afd0042 0x3d400080b901a6 0x3b447840318056 0x1a7c05183d9090e)) (q (w 0xb4419b403b8046 0x3c46d680e906a2 0xec3948e67019a 0x2e40698031018e) (w 0xac27080f50002 0x840678047001e 0xa340ed8d808063 0x3534113829f13ba))))) (q (q (q (q (w 0x1246d9403b8b72 0x8c34f803b0146 0x2e4069809500ce 0xac07a80010c16) (w 0x13c627403b819e 0x9e416381a31866 0x16e46a6822712f6 0xec00e80710146)) (q (w 0x19c04889830042 0x182c05c80d3012a 0x3d4000800f0062 0x7601886010056) (w 0x12fc0888279058d 0x8dc23d8341067e 0x86393802b081a 0x49c478828302ed))) (q (q (w 0xfda018c0010172 0xc404a803b890e 0x15ec0488afd1cce 0x11c07a809d0042) (w 0x74007802b019e 0x9e4181832a8043 0xcfc0d181e7053e 0x8dc04c80970682)) (q (w 0x254033803b081a 0x405c80f501a6 0x182c00e802b0af6 0x1e8a007c00f0042) (w 0x7645689d707ea 0x86375869f0565 0x1eaa018c50b0509 0x28a01dc2b30a16)))) (q (q (q (w 0x6040514045844e 0x1260f581ca808f 0x28a027c1c10145 0x80c05140518446) (w 0x1c60f5808680af 0x28a03ec07d0145 0x7ac2c54087844a 0x27610080a28133)) (q (w 0x28a063c1fd0145 0x7ac36d40cd8e16 0x38612e80a2819f 0x28a074cc210145) (w 0x5ec05140ed8312 0x3e661980a281e3 0x28a082c26f0145 0x353405141119822))) (q (q (w 0x49e0f58a3c822b 0x2b206ac0d50145 0x69405140ad83d6 0x4be43d80a28253) (w 0x28a0a3c1eb1049 0x7ac2cf40198032 0x53e0f58e2a8293 0x28a0a8c52d0145)) (q (w 0xe9405141558b72 0x28e28980a282d7 0x2e20bac1eb07fd 0x3e416341778002) (w 0x34d432b88ca81f3 0x115a0bdc8cd1b12 0x32411d85d10232 0x1d0405c81f3028a)))))) (q (q (q (q (q (w 0x1ea40488afd0326 0xe600780388193 0x1da039c7ed00e5 0x52c0e881b90142) (w 0xa2414680410026 0x5c415b890f17ee 0x107a009c213010a 0x4c2020ca6305b6)) (q (w 0x93a03bc3a716ae 0x35bc6d683511212 0x217c01f8864810b 0x218c436886710b6) (w 0x2244047878c8143 0x52c073408f918a 0x6bc104890e81cf 0x4c6159879a8233))) (q (q (w 0xc644488b1b0d19 0x8ac480850b0bce 0xe40078910828b 0xe4007841e8073) (w 0xe657e819c801f 0x1f9c12f414b8122 0x314a0bec8c5119a 0xf0446c418186a6)) (q (w 0x27cc1d941899186 0x20dc46588cd01ca 0x3a072c1930e82 0xe8c4e9418d975e) (w 0x3c5d582ef01c2 0x22fc06d83788333 0x3a05bc00f016e 0x43c00740db84a2)))) (q (q (q (w 0x67e185800e821f 0x3a0d2c315001d 0x6fc00741a78626 0x6b60e2800e8353) (w 0x3a080c101001d 0xb8c00740ff81fe 0x6ce16f800e835f 0x3a07dc0fb001d)) (q (w 0x3dc00741b5861e 0x6e6173800e81ef 0x3a0ddc2eb001d 0xba400741bf85da) (w 0x70e18d800e8383 0x3a0e2c2ef001d 0x2cc00741c7838e 0x13e027800e8167))) (q (q (w 0x3a0e4c311001d 0x73400741cb861a 0x74612c800e839b 0x3a0e9c2dd001d) (w 0xc5c00741bd837a 0x76e170800e83ab 0x3a0eec9e1001d 0x33c00741e5969a)) (q (w 0x79e125800e819f 0x3a0f5ca1d001d 0x96c00741ed9782 0x386070800e83ef) (w 0x3a0fccb6b001d 0x2a6c00741fb98da 0x7fe671800e83fb 0x3a100ccfb001d))))) (q (q (q (q (w 0xa0400742038dfe 0x8266dc800e840b 0x3a060c0c1001d 0x49c007420f85e6) (w 0x85e191800e824f 0x3a111c6ef001d 0xaf40074225866a 0x4a6094800e844f)) (q (w 0x3a097c12f001d 0x2b44007424589f2 0x51e0a3800e848f 0x3a00cc019001d) (w 0x13400741498292 0x5460a8800e809b 0x3a045c08b001d 0xdc4007419b8336))) (q (q (w 0x9e013800e8497 0x3a08bc117001d 0x1324007424d86ea 0x9461a7800e849f) (w 0x3a129c295001d 0xe5c00742578716 0x96e4c4800e84b3 0x3a12ece2f001d)) (q (w 0x4b4007402d805a 0x5ae0b5800e825b 0x3a131c39f001d 0x2eac007405d80ba) (w 0x28e051800e84cf 0x3a137c2c5001d 0x90400742718776 0x5960b2800e8483)))) (q (q (q (w 0x3a001c003001d 0x24bc007411f823e 0xb040bc808a801f 0x11c01380628117) (w 0x20fa013c15d03c2 0x6fa023c8350782 0x4120aec23b05e2 0x6e2082c1d31506)) (q (w 0x22a20c0c1ed0302 0x2d40dfc88306fe 0x37441df41ed882e 0x2cc0b280a284e7) (w 0x12a40b9849282cb 0x9ee0e9829684ef 0x229a054c0a910c9 0x22a445288af0782))) (q (q (w 0xa06116810484ff 0x20e2141ca830065 0x1e0a023c837008e 0x20e2142c7850782) (w 0x20f441b883f00b2 0xa0e14181b88513 0x340d180930c01 0xca403283411492)) (q (w 0x2cc2558057018e 0x66407e892d01c2 0x5dc069814b0002 0x3605a808301ea) (w 0x5dc07080f313a5 0x2d4041809115fa 0x2a4069806880af 0x288410f80f502ee))))))) (q (q (q (q (q (q (w 0x3405a80830456 0x9440c0409380ae 0x6ac05a816b07ee 0x7c444340a98126) (w 0x8bc0508145114a 0x8ac510817701ca 0x15c04180b50152 0xfdc04981ab00ba)) (q (w 0x31c19f400d801a 0x9e407c405783b6 0x15c3008155022a 0x34c04a806701fe) (w 0x15e06f80f502ee 0x5dc069814b001a 0xe9a049c08301ea 0x7b422a40a981fe))) (q (q (w 0x3404983f70152 0x2441158afd1202 0x3604181770002 0x934000812d0209) (w 0x180463280368127 0x12ac04981c50ffa 0x9bc12b8277125a 0x712049c24d0396)) (q (w 0xa7c0f4823b0502 0x88c02880d30682 0x4b413781cb0126 0x5dc0008257049a) (w 0x18420f405189c2 0x4ec0bb40618386 0x24e07a817701a6 0x2d404180f500a2)))) (q (q (q (w 0x15e02b8051801a 0x23e419e827d0065 0x3b2019c1af03b6 0x554022812f020e) (w 0x9c407481b8808b 0x11430080f7036a 0x4cc033803304b2 0x15c048898301a6)) (q (w 0x2d427080f502ee 0x24c02880df001a 0x115405c400d8106 0x7c445e403388da) (w 0x11613f82730846 0x298c32d8ab70c01 0x15e127805188e6 0x15c5d980830295))) (q (q (w 0x24e0008177001a 0x73402080e90681 0x8f4208860f032a 0x24457e84710066) (w 0x20c06681f700ae 0x3600680010126 0x2dec68e803f1011 0xce6e08d311a2e)) (q (w 0x71201fc29102d9 0x93c1d3409383fe 0x34066c02b018f 0x36c13d81c681c3) (w 0x3a412881c081d3 0x3a605980b5001a 0xfc40cb82430535 0x494068809f090a))))) (q (q (q (q (w 0x5dc02284170256 0xa74048836315fa 0x9fc139822b1442 0xbe10f8733005e) (w 0x27a068c0530ef9 0xba036c06d07e6 0x9cc13f817701d6 0x2441b18afd1306)) (q (w 0x3a4000802d005f 0x2d404184e10356 0x27e070800d0032 0x3a604f82510375) (w 0x804135817d1141 0xbc410b816902f2 0x8840ff40eb8376 0x1f41204087810e))) (q (q (w 0x21c07580630102 0x8ec1b7806d01a2 0x3a400081bf038a 0x8ac10f89010e66) (w 0x38404f821700ba 0x3400c80b50106 0x2bf4022817680bb 0xa6404880bf0252)) (q (w 0x7fc08f82bb02c6 0x6ac05981650d9a 0x116006808b016a 0xca402a803f00c5) (w 0x45c0f0846d06f2 0x6ec0e281d103fe 0x24a01fc2170116 0x35bc3c74055822e)))) (q (q (q (w 0x4f409c813f0ed2 0x8ac51080a100c7 0x11410b803f00aa 0x34015805d0116) (w 0xfe1fb80b50106 0x28c2b981111521 0x2d4006810119aa 0xfc0ed81af0166)) (q (w 0x44468288fe80ab 0x232c38988bc80bb 0x18da036c54d0432 0x6ac041806d030a) (w 0x314c2e8800d0032 0xfc0ed80b3016a 0x27406a406d80aa 0x3402a806d005a))) (q (q (w 0x6bc02780b509c2 0x6244654055807e 0x17414f81ee80db 0xfc0d7804f001a) (w 0x174041802e80bb 0x640d580e100da 0x6602a80b5001a 0x6406082f7041d)) (q (w 0x2d4270800d00aa 0x661fb803f009e 0xbe06d81b3052d 0xfc01782510371) (w 0x3408b80b50032 0xbc00183a6805f 0xbe00680190056 0xcc0ad80f1083d)))))) (q (q (q (q (q (w 0x3401581a703aa 0xfc07d80f7016a 0x28409c801b0372 0x6401580e10106) (w 0x341158a21005e 0x1c940cb4033816a 0xdbc0f684b904aa 0x40bb80a9037e)) (q (w 0x1ccc019823b0106 0x8ac10f83631202 0x37c006802b0122 0xce01780b5007e) (w 0xcc0e3822d0505 0x2d4270800d005e 0x11200cc3f70032 0x1a017c0190106))) (q (q (w 0x1dc02b800780c6 0x2d4006802b0002 0xce00c803f01be 0xb2013c0270409) (w 0xcb4013815108da 0x7dc132800305ee 0x13840158033040a 0x3400c803f016a)) (q (w 0x11b40034027805e 0x9c0e3808301c2 0xfc06f80b50056 0x35c1fb800d0032) (w 0x3600783a6800f 0x8ac4a98487031d 0x30c40f181fa801f 0x241b98581029e)))) (q (q (q (w 0x50c1d180af000a 0x1c12d812d0392 0x9e0da88f88033 0xde2016caf7189d) (w 0xe2017cc1514a2 0xa404880b91766 0x91c01a8c4f005e 0x15240d6814302a6)) (q (w 0x6ac2c0800f0462 0xa60d486cd000e 0x1401380710059 0x1b3400782310052) (w 0x1c0d681a90b02 0x9ac3d8400f8356 0x9fc09a84a30f56 0x49c178801b007a))) (q (q (w 0xb1a013c1c1048e 0x53c024833b02c2 0x9c0e981430012 0x6ac003800f0132) (w 0xa7c20140278032 0x8246e486cc8053 0x1c440358284805b 0xc0438381f4805f)) (q (w 0xb406c8e73005e 0x640d58047004e 0x1c007822b12a6 0x3e003800f0132) (w 0x1945e58383012d 0x24457e819d17fe 0x2ecc12281e703ae 0x1c00480710462))))) (q (q (q (q (w 0x71405783730172 0x662c0824b000a 0x2e4c24c872b011d 0x9e243818703d6) (w 0x1ccc013813700a5 0x6c048821f0daa 0x2bc1b980b90032 0xbc4002823b0746)) (q (w 0x92c0e285810ffa 0x1c0f38227048a 0x25a002c00f03f2 0x125c03283e307ca) (w 0xf7a004c00914b6 0x405c805f03e6 0x91411880090946 0x92c06781fd0ffa))) (q (q (w 0x8ec11382f10512 0x1400781f9038a 0x9ac4534009800e 0x8543c5401980b2) (w 0x1a8466540279186 0x7aa016c8c5119a 0xb400c872b0932 0xa241658009004e)) (q (w 0x71417880cf0476 0x7e412282270496 0x1ccc1158901001e 0x260038005043e) (w 0x20fa00cc0190059 0x642514027805a 0x52411d82890596 0x89c12581c505e2)))) (q (q (q (w 0x8ac48081f9048a 0x14004821f0e66 0x1ff2002c00f000e 0x9140fe81c50e36) (w 0x32002c00f000a 0x150c05e400983a6 0x34ea006c0050012 0xa5a007c52b0342)) (q (w 0x3400480bd03be 0x44c0fa4009800a 0x222a006c2130d7a 0x8ac4a9800d0612) (w 0x3600385810986 0x201457e80d30235 0xf4200cc0f502ee 0x1af448789d707de))) (q (q (w 0x5dc11589530426 0x66003801901ea 0xb60d580050019 0x2dc01383c100fd) (w 0x4115890101ca 0x6840ba402f800e 0x5dc069802f0032 0x14003802d008e)) (q (w 0x2192004c0090356 0x218c435882909ca 0x218c098886a8033 0xb6003821f0cb2) (w 0x4f43d381b10025 0x196401680f5000e 0x8ac10f86b512a6 0xb607a81770326)))))))) (q (q (q (q (q (q (w 0xbe10683a30389 0x4019c0d30185 0x3d4017821f02ee 0x1fb2017c009000a) (w 0x640b889b70b02 0x8ac480886310d6 0xe610f8659001e 0xadc009807b0be5)) (q (w 0x5740f440138426 0x4c46182a70282 0x64c35a80d30b02 0x87c32c822b12a6) (w 0x14bc10980f502ee 0x352c63387b48027 0x1c8c003854f0426 0x4c07280270326))) (q (q (w 0x5dc07a800f0072 0x87c48086590002 0x1c004802f0456 0xf5c6fd4009800a) (w 0x254c18082b100f2 0x712009c1710456 0x8fc00980278356 0x34ec147823b0492)) (q (w 0x218c3f0886102e2 0x4e069821f0cb2 0x5c41e28d6f0f91 0x8ec013402f800e) (w 0x4fc017828f0d7a 0x5dc06980130272 0x1964115895301ea 0x4e1178007043e)))) (q (q (q (w 0x143c14783650211 0xf0c0b883c104be 0x218c430886d10ca 0x240028012804f) (w 0x155c0218102800b 0xc041de8025002a 0x218410e40098696 0xc041998191039e)) (q (w 0xd0420f8089056e 0xa7c2c682b7040e 0x8dc1198a1e8027 0x1ac13085010682) (w 0x53411f801300f6 0x5c4146828f053e 0x19640bb80f501a6 0xeba00ac007043e))) (q (q (w 0x34b41a088c3053e 0x7944628d310466 0x1d0400a807f025a 0x1600080050326) (w 0xac200ac1ab04cd 0x29d4115402582e2 0xe6065817e805f 0xf60cf81dd0679)) (q (w 0xf403f80150049 0x5600280f5000e 0x21b400980170011 0x21844b082d910ca) (w 0xa3c1998191029a 0x1fc0b88d3b0072 0x87c32c817701a6 0x542bb803d000e))))) (q (q (q (q (w 0x2607a800504d2 0x6940c28a9f0771 0x32004c0050012 0x1413381ab007a) (w 0x4b403f400d8012 0xf403f40138002 0x9c4334017800a 0x5dc0698d3b0666)) (q (w 0x1964115890101ea 0x5c0b88015043e 0x3407a8005007a 0xdaa00ac0070012) (w 0x143c0ac83650072 0x97c0db80e709d2 0x6435e8ccb0232 0xa1c0b8800f005a))) (q (q (w 0x540d2812d0026 0x87c4a989010cb2 0x3d4004800d0456 0x14134800102ee) (w 0x2141d34005800e 0x6340da88ce8013 0x443cd400d84ba 0x1d343cf400f90d6)) (q (w 0x4d43d887af0a66 0xcc10f40118036 0x50c12e80508027 0x1c00482630292) (w 0x3c07a40098afe 0x6f4056400f82ee 0x52407f818d0652 0x24007812d0022)))) (q (q (q (w 0x260c07a80d30002 0x15fc0c987510122 0x1f4a004c00702ee 0x1f12007c8af01c6) (w 0x229a008c7cb06c2 0x38c085810d148a 0x2ac3a6800f0022 0xd8c4c18001060e)) (q (w 0x5dc0c987510122 0x35bc0538e66801f 0x4020812d001e 0x24457e80f501a6) (w 0x2400381770afe 0x51c0ec82248023 0xcf414f81e90476 0x4b400781b504e2))) (q (q (w 0x400480110026 0x1c0bb80f501a6 0xcbc06340098afe 0x18c034400f8012) (w 0x34c10f8009001e 0x262bc817701ea 0x34c07f801f0799 0x37c003817701ea)) (q (w 0x34c00480050296 0x334004c17701ea 0x460158040801f 0x24457e80b110bd) (w 0x3c0bb80090056 0x4600880088027 0x56015857f00c1 0x5dc3f283610f51)))))) (q (q (q (q (q (w 0x15fc0af86cf0ba6 0x4f40bb81930e82 0xac00883a7002a 0x132c004800f0026) (w 0x462bc80090056 0xd7c00780dd1025 0xac008807f0996 0x1614004c1770012)) (q (w 0x1ebc01d8cca801f 0x5ec00d81350f4e 0x87c34f8a4f1b12 0x142c080ff0046) (w 0xac09680f5001e 0x5dc0008007018e 0x3ec0a740058012 0x2341048dc08023))) (q (q (w 0x126439d401384c6 0x2441b18afd16fa 0x24409841f02ee 0x37240094015800a) (w 0x3d406980a7011a 0x5da009c1770056 0x5e01580f5003a 0x3d4069801307a2)) (q (w 0x2bf434f80150056 0x1400780910046 0x15ec0048177000e 0x84c01740058012) (w 0x9441c382348013 0x3e00283a7083e 0x1e6c431802100e5 0x4c10d8d4a8027)))) (q (q (q (w 0x2ecc6b781b10f6a 0xe9c07a841f0996 0x1c2bf800102ee 0x1fb406282928027) (w 0x5dc000857f0f36 0x4f400487aa802b 0x6ac003804d00f6 0xe9c00a80050006)) (q (w 0x191a001c0130aee 0x2441088afd0822 0xeb2004c0050f36 0xf84381827502ce) (w 0xe4c1e585bf01de 0x34ec3d1816f0692 0x1a7c51580a500ea 0x2540f486d515fa))) (q (q (w 0x2440118183073a 0x4f43d287b10f52 0x3c3da80bb0012 0x2ecc6b7807b0362) (w 0xe9c07a841f0996 0xc002800102ee 0x239c0934009800e 0x140e380070336)) (q (w 0x2174062801e801f 0x1402680070f36 0x24000800f01be 0x9b43d140138006) (w 0x5dc09e80a90f52 0x37c002804d000e 0xc0048001001e 0x5c401840038026))))) (q (q (w 0x20a4433886310d6 0x161400140098f36 0x4e63a8bcc801f 0x1c007857b0011) (w 0xc1e9804d02ee 0x1ba004c041000a 0x1c0078d4b02e2 0x1040d880f502ee)) (q (w 0x1400183d3009a 0x16c15940038012 0x3e6e4832a8013 0x5619e80290371) (w 0x6630081b506f6 0x641318209001d 0x45d980f500ae 0x3e00280030056)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,215),(1,192),(2,115),(3,46),(4,4464575984431777832985),(5,98967590600843),(6,14698422429),(7,249),(8,8633873457648896270383),(9,4036605042224450003447567532436076900429135911),(10,869298093584474134),(11,93700901641142094992719919),(21,1581239),(27,64080743203950447631237265),(37,16913105020),(100,70730056198917588597014583),(122,1490998),(123,10537361555),(135,12148170866),(142,255032575083620988169172074518),(144,115461137539186),(145,1099002567986659442),(150,16980295873),(163,1053945678844493871),(171,124804368777350),(185,120410819158130),(187,86),(201,413),(207,12953559221),(217,12685041819),(218,12953559197),(257,129207314825355),(260,12953428113),(271,420),(273,981883686357368988),(276,416),(284,138555110105268),(297,134155116634226),(300,106115020177522),(311,106113409433714),(312,12953452701),(315,120410818691186),(403,136352395395252),(405,8043744285425212391538),(418,30790016876566),(428,1053963273781780594),(461,98967926145180),(593,16644276344),(621,16107405424),(686,15436316774),(768,1278096),(812,3449143),(882,13577366650333239574576),(982,563013732679901244),(1012,170975803129870),(1227,3416411),(1301,3416427),(1316,12953493680),(1352,16644751565),(1425,12765709907790410670109),(1497,14362787863),(1498,119861130453138),(1575,53199082445646305766228104),(1583,138553096478876),(1586,14228791441),(1648,124806650757288),(1826,136353804845256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546581 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x2c1cd80650135 0x31941aa80370712 0x824000800f1522 0x2e001800d0c02) (w 0x19c14f87e90519 0xd41188c4f0682 0x6cc091815719c2 0x5cc13b820301be)) (q (w 0xc9c11c800b04a6 0x4096800f1766 0x15740b886010412 0x3d4002857f001a) (w 0x6600380030056 0x81c0d5829f0239 0x67c5248259067a 0x5c40008bb3000a))) (q (q (w 0x1c001802b01ea 0x342ae80190037 0xd1200cc0030afe 0x88c1188341053e) (w 0x157410481710036 0x2ecc07a80070c02 0xc2bf802b0002 0x2ed4090401b8032)) (q (w 0x9bc19e832701ee 0x1400c801b036a 0x6600780030002 0x6e087819f028d) (w 0x8241ac84a90016 0x14003800d0c02 0x4a005c0190006 0x153c37287ad0416)))) (q (q (q (w 0xd0414f80c9051a 0xcac178818b0462 0x2a440258bb3064e 0x19640c9872309de) (w 0x136c1148a2b043e 0x1c00285790946 0x82401580f50032 0x317c72283eb0c02)) (q (w 0xc000812d0016 0x1804104801b001e 0x640018005000e 0x9c40088014801b) (w 0x34008c1b504de 0x2ecc07a8005000e 0x64001802b0002 0x1ea4591878e801b))) (q (q (w 0x2400b84010f3e 0x317c251855d1c8a 0x4b4548804b0c02 0x265c10f86590002) (w 0xac07a81770452 0x64005800d0022 0x140038bb3001e 0xc01580f50002)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h15 h16 h31 h55 h59 h61 h76 h79 h95 h97 h108 h111 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546581 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u119 Z1168 119),(R u112 Z2046 112),Z3086⟩,⟨⟨Z332,Z4103,Z332,Z332⟩,Z1341,(R Z2299 u61 61),Z3524⟩,⟨Z663,Z1510,(R u119 Z2627 119),Z3765⟩,⟨Z960,(R u98 Z1829 98),(R u127 (R u119 Z2846 119) 127),Z3910⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1211,Z2093,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z420 1),Z4123,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1397,Z2339,Z3582⟩,⟨(R Z721 u80 80),Z1540,Z2691,Z3823⟩,⟨(R u82 Z1009 82),Z1882,(R Z2884 u55 55),(R Z3929 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4050,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1241,(R u98 Z2148 98),(R u63 Z3266 63)⟩,⟨⟨Z516,Z4155,Z516,Z516⟩,Z1429,Z2374,Z3637⟩,⟨(R u16 Z788 16),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u119 Z2729 119),Z3858⟩,⟨Z1063,(R u98 Z1936 98),Z2948,Z3949⟩⟩,⟨⟨⟨Z287,Z4071,Z287,Z287⟩,Z1282,(R u108 Z2205 108),Z3341⟩,⟨(R u15 Z621 15),Z1481,(R (R Z2537 u97 97) u114 114),Z3716⟩,⟨(R u82 Z906 82),Z1764,Z2781,Z3883⟩,⟨(R u82 Z1113 82),(R Z1984 u55 55),Z2991,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4016,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1184,(R u112 Z2054 112),(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,(R (R Z1363 u31 31) u59 59),Z2309,Z3540⟩,⟨Z671,Z1526,Z2647,Z3787⟩,⟨Z967,(R u108 (R u98 Z1840 98) 108),(R u127 (R u119 Z2852 119) 127),Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1217,Z2103,Z3220⟩,⟨⟨(R u65 Z437 65),Z4129,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1402,(R u112 Z2356 112),Z3594⟩,⟨(R u16 (R u15 Z728 15) 16),Z1547,(R Z2696 u114 114),Z3829⟩,⟨Z1021,Z1893,(R u119 Z2895 119),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4055,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1251,(R u108 (R u98 Z2157 98) 108),(R u63 Z3273 63)⟩,⟨⟨Z522,Z4159,Z522,Z522⟩,(R Z1446 u76 76),(R u63 (R u15 Z2398 15) 63),Z3651⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R u1 Z1668 1) 34),(R u119 Z2742 119),Z3862⟩,⟨Z1071,(R u98 Z1944 98),(R (R Z2961 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨Z306,Z4076,Z306,Z306⟩,Z1288,(R u108 Z2252 108),Z3463⟩,⟨(R u15 Z630 15),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3722⟩,⟨Z917,Z1770,Z2789,(R Z3895 u76 76)⟩,⟨(R u82 Z1120 82),(R Z2006 u111 111),Z2997,Z3995⟩⟩⟩,⟨⟨⟨⟨Z88,Z4020,Z88,Z88⟩,Z1190,Z2064,(R u108 Z3117 108)⟩,⟨⟨Z395,Z4113,Z395,Z395⟩,Z1369,(R Z2324 u111 111),Z3553⟩,⟨Z704,Z1530,Z2655,Z3799⟩,⟨(R u18 Z981 18),Z1860,Z2871,(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,Z1225,(R Z2112 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4141,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1412,Z2361,Z3603⟩,⟨(R u15 Z742 15),Z1617,Z2707,Z3835⟩,⟨Z1032,(R Z1903 u97 97),Z2922,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4061,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1262,Z2170,Z3325⟩,⟨⟨(R u15 Z530 15),Z4163,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1455,(R u112 (R u108 Z2472 108) 112),Z3683⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),Z2756,Z3873⟩,⟨(R u18 Z1081 18),Z1955,Z2965,Z3959⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4081,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u18 Z1303 18),(R u112 (R u108 Z2261 108) 112),Z3488⟩,⟨(R u15 Z634 15),Z1500,Z2598,Z3737⟩,⟨Z935,(R Z1794 u97 97),Z2799,Z3900⟩,⟨Z1141,Z2017,Z3010,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4026,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1200,Z2077,Z3190⟩,⟨⟨(R Z404 u80 80),Z4119,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1390 u95 95) u123 123),Z2329,Z3575⟩,⟨Z717,Z1535,Z2673,Z3806⟩,⟨(R u82 Z998 82),Z1872,Z2879,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4046,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z1231,(R u34 Z2122 34),(R Z3229 u128 128)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,Z1421,(R u112 Z2368 112),Z3620⟩,⟨(R u16 (R u15 Z780 15) 16),(R (R Z1653 u80 80) u95 95),(R (R Z2722 u55 55) u61 61),Z3841⟩,⟨Z1048,(R u34 Z1911 34),(R (R Z2935 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1273,(R (R Z2195 u44 44) u59 59),Z3333⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4167,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R (R Z1471 u31 31) u61 61),Z2511,Z3691⟩,⟨(R u18 (R Z900 u2 2) 18),Z1751,Z2763,Z3877⟩,⟨(R u82 Z1103 82),Z1973,Z2972,Z3983⟩⟩,⟨⟨⟨Z319,Z4095,Z319,Z319⟩,(R u82 Z1325 82),Z2281,Z3495⟩,⟨Z651,Z1504,(R (R Z2619 u55 55) u59 59),Z3742⟩,⟨Z948,(R u34 Z1800 34),(R u127 (R u119 Z2837 119) 127),Z3904⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2033 u48 48),(R Z3016 u114 114),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4013,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u119 Z1171 119),(R u112 Z2051 112),(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z333,Z4104,Z333,Z333⟩,Z1343,(R Z2300 u61 61),Z3536⟩,⟨Z664,Z1515,(R u119 Z2632 119),Z3773⟩,⟨Z961,(R u108 (R u98 Z1836 98) 108),(R u127 (R u119 Z2847 119) 127),Z3912⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1213,Z2094,(R Z3199 u61 61)⟩,⟨⟨(R u1 Z421 1),Z4125,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1398,Z2349,Z3589⟩,⟨(R Z723 u80 80),Z1541,Z2692,Z3826⟩,⟨(R u82 Z1010 82),Z1886,(R u119 Z2888 119),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4051,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1242,(R u98 Z2151 98),(R u63 Z3268 63)⟩,⟨⟨(R u15 Z518 15),Z4156,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1433,Z2380,Z3639⟩,⟨(R u16 Z789 16),(R (R Z1658 u80 80) u128 128),(R u119 Z2730 119),Z3859⟩,⟨Z1064,(R u98 Z1937 98),Z2958,Z3950⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4073,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1283,Z2211,Z3349⟩,⟨(R u15 Z622 15),Z1490,(R (R Z2538 u97 97) u114 114),Z3718⟩,⟨(R u82 Z907 82),Z1765,Z2782,Z3884⟩,⟨(R u82 Z1114 82),(R u119 Z1987 119),Z2992,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4017,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1186,(R u112 Z2055 112),(R u108 Z3111 108)⟩,⟨⟨Z382,Z4110,Z382,Z382⟩,(R (R Z1364 u31 31) u59 59),Z2311,Z3542⟩,⟨(R u16 Z674 16),Z1527,Z2652,Z3789⟩,⟨Z970,(R u98 Z1841 98),(R u119 Z2855 119),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1222,Z2106,Z3221⟩,⟨⟨(R u65 Z440 65),Z4130,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1403,(R u112 Z2357 112),Z3595⟩,⟨(R u16 (R u15 Z729 15) 16),Z1551,(R Z2697 u114 114),Z3830⟩,⟨Z1023,Z1898,Z2901,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4057,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1254,(R u108 (R u98 Z2158 98) 108),Z3317⟩,⟨⟨(R u15 Z524 15),Z4160,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1447,(R u63 Z2399 63),Z3661⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1669 1) 34),(R Z2751 u125 125),Z3864⟩,⟨Z1072,(R u98 Z1948 98),(R Z2962 u123 123),Z3956⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4077,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u18 Z1290 18),(R u112 (R u108 Z2254 108) 112),Z3464⟩,⟨(R u15 Z631 15),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3724⟩,⟨Z922,Z1777,Z2793,Z3896⟩,⟨Z1129,Z2011,Z2998,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4022,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1191,Z2065,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z400 u80 80),Z4114,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1370,(R (R Z2325 u111 111) u125 125),Z3560⟩,⟨Z705,Z1532,Z2656,Z3801⟩,⟨(R u18 Z983 18),Z1866,Z2872,(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z146,Z4042,Z146,Z146⟩,Z1226,(R Z2114 u97 97),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4143,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1413,Z2363,Z3613⟩,⟨(R (R u15 Z750 15) u31 31),(R u16 Z1623 16),Z2710,Z3837⟩,⟨Z1037,Z1905,Z2932,Z3941⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1264,Z2185,Z3327⟩,⟨⟨(R u15 Z531 15),Z4164,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1464,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3684⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),Z2757,Z3874⟩,⟨(R u18 Z1083 18),Z1958,Z2966,Z3960⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4083,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u82 Z1316 82),(R u112 (R u108 Z2266 108) 112),Z3489⟩,⟨Z637,Z1501,Z2610,Z3738⟩,⟨Z937,(R Z1795 u97 97),(R Z2802 u114 114),Z3901⟩,⟨(R (R Z1151 u31 31) u55 55),Z2021,(R Z3012 u114 114),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1202,Z2080,Z3191⟩,⟨⟨(R Z405 u80 80),Z4120,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1392 u95 95) u123 123),Z2335,Z3577⟩,⟨(R Z718 u80 80),Z1536,Z2678,Z3808⟩,⟨(R u82 Z1000 82),Z1874,(R Z2880 u55 55),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4047,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1235,(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4151,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1424,(R u112 Z2369 112),Z3632⟩,⟨(R u16 (R u15 Z782 15) 16),(R (R Z1654 u95 95) u128 128),(R (R Z2724 u55 55) u61 61),Z3848⟩,⟨Z1051,(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4067,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1274,(R Z2196 u59 59),Z3335⟩,⟨(R (R Z561 u76 76) u79 79),(R (R Z1473 u31 31) u61 61),Z2512,Z3703⟩,⟨(R u82 Z901 82),Z1752,Z2767,Z3880⟩,⟨(R u82 Z1107 82),(R Z1979 u55 55),Z2977,Z3984⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4097,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u82 Z1328 82),Z2291,Z3496⟩,⟨Z652,Z1506,(R (R Z2620 u55 55) u59 59),Z3745⟩,⟨Z949,(R u34 Z1802 34),(R u127 (R u119 Z2840 119) 127),Z3906⟩,⟨Z1156,(R u112 Z2039 112),(R Z3017 u114 114),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1176 u95 95),(R u112 Z2052 112),(R Z3093 u59 59)⟩,⟨⟨(R Z348 u79 79),Z4106,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1344,(R Z2302 u61 61),Z3538⟩,⟨(R Z665 u79 79),Z1516,(R u119 Z2633 119),Z3774⟩,⟨Z963,(R u98 Z1838 98),(R u127 (R u119 Z2849 119) 127),Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4033,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1214,Z2096,(R Z3200 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4127,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1400,(R Z2351 u48 48),Z3591⟩,⟨(R u16 (R u15 Z725 15) 16),Z1542,Z2693,Z3827⟩,⟨(R u82 Z1011 82),Z1887,(R u119 Z2889 119),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4053,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1247,(R u98 Z2152 98),(R u63 Z3269 63)⟩,⟨⟨(R u15 Z519 15),Z4157,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1438,(R u63 Z2394 63),Z3641⟩,⟨(R u16 Z791 16),(R u34 (R u1 Z1663 1) 34),Z2733,Z3860⟩,⟨Z1069,(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4074,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1285,(R (R Z2222 u111 111) u123 123),Z3403⟩,⟨Z626,(R Z1494 u95 95),(R (R Z2539 u97 97) u114 114),Z3719⟩,⟨(R u82 Z910 82),Z1766,Z2787,Z3885⟩,⟨(R u82 Z1115 82),(R u119 Z2000 119),Z2994,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1187,(R u112 Z2057 112),Z3112⟩,⟨⟨Z383,Z4111,Z383,Z383⟩,(R (R Z1366 u31 31) u59 59),Z2320,Z3543⟩,⟨(R u16 Z675 16),Z1528,Z2653,Z3791⟩,⟨(R u18 Z971 18),Z1852,Z2859,Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1223,Z2109,Z3222⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1404,(R u112 Z2358 112),Z3596⟩,⟨(R u15 Z735 15),Z1552,(R Z2699 u114 114),Z3832⟩,⟨Z1025,(R Z1900 u97 97),(R Z2911 u128 128),(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4059,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1259,(R u98 Z2160 98),Z3318⟩,⟨⟨(R u15 Z525 15),Z4161,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1452,(R u63 (R u15 Z2401 15) 63),Z3670⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R Z1729 u2 2) 34),Z2753,Z3866⟩,⟨Z1076,(R u98 Z1949 98),(R Z2963 u125 125),Z3957⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4078,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u18 Z1297 18),(R u112 (R u108 Z2255 108) 112),Z3465⟩,⟨(R u15 Z632 15),(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3733⟩,⟨Z926,Z1790,Z2794,Z3898⟩,⟨Z1130,Z2014,Z3003,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4023,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1192,Z2067,Z3177⟩,⟨⟨(R Z401 u80 80),Z4116,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1381,(R (R Z2326 u111 111) u125 125),Z3572⟩,⟨Z706,Z1533,Z2664,Z3803⟩,⟨(R u18 Z985 18),Z1867,Z2873,(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z173,Z4044,Z173,Z173⟩,Z1227,(R Z2115 u97 97),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4145,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1414,Z2365,Z3614⟩,⟨(R u16 (R u15 Z778 15) 16),(R Z1628 u31 31),Z2719,Z3839⟩,⟨Z1038,(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4063,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1265,(R (R Z2191 u44 44) u59 59),Z3328⟩,⟨⟨Z554,Z4165,Z554,Z554⟩,(R (R Z1469 u31 31) u61 61),Z2488,Z3686⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2761,Z3875⟩,⟨(R u18 Z1087 18),Z1959,Z2968,Z3981⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4091,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u82 Z1319 82),(R u108 (R Z2273 u76 76) 108),Z3491⟩,⟨Z638,Z1502,(R (R Z2615 u55 55) u59 59),Z3739⟩,⟨Z938,(R Z1796 u97 97),(R Z2804 u114 114),Z3902⟩,⟨(R (R Z1153 u31 31) u55 55),Z2027,(R Z3013 u114 114),Z4006⟩⟩⟩,⟨⟨⟨⟨Z113,Z4029,Z113,Z113⟩,Z1208,Z2089,Z3194⟩,⟨⟨Z406,Z4121,Z406,Z406⟩,(R (R Z1393 u95 95) u123 123),Z2337,Z3578⟩,⟨(R Z719 u80 80),Z1538,Z2681,Z3809⟩,⟨(R u82 Z1007 82),Z1877,(R Z2881 u55 55),(R Z3926 u76 76)⟩⟩,⟨⟨⟨Z194,Z4048,Z194,Z194⟩,Z1236,(R u34 Z2134 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z510 u66 66),Z4153,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1425,(R u112 Z2370 112),Z3633⟩,⟨(R u16 (R u15 Z783 15) 16),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z2726 u55 55) u61 61),Z3849⟩,⟨Z1057,(R u34 Z1922 34),Z2946,Z3946⟩⟩,⟨⟨⟨Z275,Z4068,Z275,Z275⟩,Z1277,(R u108 Z2198 108),Z3337⟩,⟨(R (R Z563 u76 76) u79 79),Z1478,Z2513,Z3704⟩,⟨(R u82 Z902 82),Z1754,Z2768,Z3881⟩,⟨(R u82 Z1108 82),(R Z1982 u55 55),Z2978,Z3985⟩⟩,⟨⟨⟨Z329,Z4099,Z329,Z329⟩,(R u82 Z1329 82),Z2294,Z3505⟩,⟨Z653,Z1507,(R u119 Z2621 119),Z3756⟩,⟨Z951,(R u34 Z1811 34),(R u127 (R u119 Z2841 119) 127),Z3907⟩,⟨(R u119 Z1159 119),(R u112 Z2042 112),Z3071,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,Z2053,(R (R Z3094 u44 44) u59 59)⟩,⟨⟨(R Z352 u79 79),Z4108,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1355,Z2307,Z3539⟩,⟨(R Z666 u79 79),Z1520,(R Z2644 u123 123),Z3784⟩,⟨Z966,(R u108 (R u98 Z1839 98) 108),(R u127 (R u119 Z2850 119) 127),Z3914⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1216,Z2102,(R Z3201 u61 61)⟩,⟨⟨Z429,Z4128,Z429,Z429⟩,Z1401,(R Z2355 u48 48),Z3593⟩,⟨(R u16 (R u15 Z726 15) 16),Z1545,(R Z2694 u114 114),Z3828⟩,⟨(R u82 Z1012 82),Z1892,(R u119 Z2891 119),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4054,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1248,(R u108 (R u98 Z2154 98) 108),(R u63 Z3271 63)⟩,⟨⟨Z521,Z4158,Z521,Z521⟩,(R Z1444 u76 76),(R u63 Z2396 63),Z3644⟩,⟨(R u16 Z794 16),(R u34 (R u1 Z1666 1) 34),(R u119 Z2739 119),Z3861⟩,⟨Z1070,(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨Z300,Z4075,Z300,Z300⟩,Z1286,(R u112 (R u108 Z2250 108) 112),Z3462⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3721⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1768,Z2788,Z3886⟩,⟨(R u82 Z1119 82),(R u119 Z2003 119),Z2995,Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4019,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1189,Z2060,(R u108 Z3113 108)⟩,⟨⟨Z392,Z4112,Z392,Z392⟩,(R (R Z1367 u31 31) u59 59),(R (R Z2323 u111 111) u125 125),Z3547⟩,⟨Z690,Z1529,Z2654,Z3792⟩,⟨(R u18 Z972 18),Z1854,Z2870,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,(R Z2111 u97 97),Z3223⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1407,(R u112 Z2359 112),Z3602⟩,⟨(R u15 Z739 15),Z1606,Z2700,Z3833⟩,⟨Z1027,(R Z1901 u97 97),Z2912,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4060,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1260,(R u98 Z2161 98),Z3319⟩,⟨⟨(R u15 Z529 15),Z4162,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1453,(R u63 (R u15 Z2402 15) 63),Z3680⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),Z2755,Z3868⟩,⟨(R u18 Z1077 18),(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨Z310,Z4079,Z310,Z310⟩,(R u18 Z1299 18),(R u108 Z2257 108),Z3467⟩,⟨(R u15 Z633 15),(R (R Z1499 u95 95) u125 125),Z2594,Z3735⟩,⟨Z934,Z1792,Z2795,Z3899⟩,⟨Z1135,Z2015,Z3004,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4024,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1198,Z2076,Z3188⟩,⟨⟨(R Z403 u80 80),Z4118,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3574⟩,⟨Z715,Z1534,Z2665,Z3805⟩,⟨(R u82 Z997 82),Z1868,Z2874,(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z186,Z4045,Z186,Z186⟩,Z1228,Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4147,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1415,(R u112 Z2367 112),Z3619⟩,⟨(R u16 (R u15 Z779 15) 16),Z1643,(R (R Z2721 u55 55) u61 61),Z3840⟩,⟨Z1039,(R u34 Z1910 34),(R (R Z2934 u59 59) u61 61),Z3943⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1268,(R (R Z2193 u44 44) u59 59),Z3331⟩,⟨⟨Z558,Z4166,Z558,Z558⟩,(R (R Z1470 u31 31) u61 61),Z2499,Z3688⟩,⟨(R u82 (R u65 Z866 65) 82),Z1746,Z2762,Z3876⟩,⟨(R u18 Z1094 18),Z1971,Z2971,Z3982⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4093,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u82 Z1323 82),Z2276,Z3493⟩,⟨Z650,Z1503,(R (R Z2616 u55 55) u59 59),Z3741⟩,⟨Z941,Z1799,(R u127 (R u119 Z2834 119) 127),Z3903⟩,⟨(R (R Z1154 u31 31) u55 55),Z2030,(R Z3015 u114 114),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4030,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1210,Z2091,Z3195⟩,⟨⟨(R u1 Z417 1),Z4122,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1394,Z2338,Z3579⟩,⟨(R Z720 u80 80),Z1539,Z2682,Z3817⟩,⟨(R u82 Z1008 82),Z1880,(R Z2883 u55 55),(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4049,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1239,(R u108 (R u98 Z2145 98) 108),(R u63 Z3265 63)⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,Z1427,(R u112 Z2371 112),Z3635⟩,⟨(R u16 (R u15 Z785 15) 16),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u119 Z2727 119),Z3854⟩,⟨Z1058,(R u98 Z1932 98),Z2947,Z3947⟩⟩,⟨⟨⟨Z282,Z4069,Z282,Z282⟩,Z1280,(R u108 Z2200 108),Z3339⟩,⟨Z618,Z1479,Z2525,Z3706⟩,⟨(R u82 Z903 82),Z1763,Z2779,Z3882⟩,⟨(R u82 Z1109 82),(R Z1983 u55 55),Z2990,Z3986⟩⟩,⟨⟨⟨Z330,Z4101,Z330,Z330⟩,(R u82 Z1332 82),(R Z2297 u61 61),Z3506⟩,⟨Z654,Z1509,Z2624,Z3763⟩,⟨Z952,(R u108 (R u98 Z1827 98) 108),(R u127 (R u119 Z2843 119) 127),Z3908⟩,⟨(R u119 Z1162 119),(R u112 Z2045 112),Z3082,Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
