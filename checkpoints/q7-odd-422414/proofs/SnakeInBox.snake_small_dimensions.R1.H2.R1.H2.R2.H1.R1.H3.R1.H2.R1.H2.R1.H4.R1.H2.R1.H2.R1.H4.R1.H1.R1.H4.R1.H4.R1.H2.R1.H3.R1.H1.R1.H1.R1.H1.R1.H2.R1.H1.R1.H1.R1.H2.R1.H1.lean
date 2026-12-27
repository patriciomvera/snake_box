import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1965475 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1089973376486105234) (lf 129758144512170) (lf 141838208024582)) (node (lf 95667109314694) (lf 102816351084699) (lf 136905641238745) (lf 95667109314694)) (node (lf 3959660571) (lf 14027432139) (lf 131951059927056) (lf 3959660571)) (node (lf 1044936279962468488) (lf 14564368537) (lf 1044936279962468488) (lf 1044936279962468488))) (node (node (lf 13355835527) (lf 30790016876566) (lf 139104127393965) (lf 13355835527)) (node (lf 10403111059) (lf 95509714816837451367415836) (lf 16980541660) (lf 10403111059)) (node (lf 8117288054694580748428) (lf 1712209) (lf 136349911810076) (lf 8117288054694580748428)) (node (lf 1053944578930204810) (lf 121510263619740) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 5033385995) (lf 35737953542169) (lf 63228495937586) (lf 5033385995)) (node (lf 3691192343) (lf 6912794631) (lf 3309861) (lf 3691192343)) (node (lf 105563922038928) (lf 16309182611) (lf 138550948364346) (lf 105563922038928)) (node (lf 96218744414351) (lf 127008828350631) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 112711552966797) (lf 136901614280857) (lf 139104664576213) (lf 112711552966797)) (node (lf 101715631349911) (lf 15638077641) (lf 3178841) (lf 101715631349911)) (node (lf 127005875298439) (lf 1777875) (lf 127005875298439) (lf 127005875298439)) (node (lf 32439284424723) (lf 136905372803241) (lf 32439284424723) (lf 32439284424723)))) (node (node (node (lf 9799024774) (lf 7852236853) (lf 68727060930667) (lf 9799024774)) (node (lf 114909770817679) (lf 102816283967642) (lf 136905574121656) (lf 114909770817679)) (node (lf 102814874558611) (lf 14832771277) (lf 102264782405656) (lf 102814874558611)) (node (lf 102816082665643) (lf 136903762026649) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 84122371432583) (lf 100617327796375) (lf 1135039063399170220) (lf 84122371432583)) (node (lf 14161240211) (lf 4362534960) (lf 3219847) (lf 14161240211)) (node (lf 990879889489035404) (lf 663569) (lf 131953073193006) (lf 990879889489035404)) (node (lf 4094042157) (lf 753752) (lf 4094042157) (lf 4094042157))) (node (node (lf 11476787339) (lf 66524816023577) (lf 133605898215603) (lf 11476787339)) (node (lf 100615582834835) (lf 15503777927) (lf 3277107) (lf 100615582834835)) (node (lf 1482925) (lf 7852499029) (lf 136352327729216) (lf 1482925)) (node (lf 96218677297294) (lf 127008761233574) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 139279) (lf 136901614182553) (lf 139104933028021) (lf 139279)) (node (lf 119309428007061) (lf 8560262142083443769480) (lf 3244397) (lf 119309428007061)) (node (lf 1035927981128999046) (lf 1728711) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 11289920815357093109778) (lf 1117024664621465768) (lf 11289920815357093109778) (lf 11289920815357093109778)))) (node (node (node (lf 2617434119) (lf 12416622741) (lf 132507057873101) (lf 2617434119)) (node (lf 936836693155233928) (lf 68723839311931) (lf 68727329235005) (lf 936836693155233928)) (node (lf 102265051635850) (lf 14832738445) (lf 128653061865496) (lf 102265051635850)) (node (lf 129205167038635) (lf 8389369941) (lf 129205167038635) (lf 129205167038635))) (node (node (lf 92919001391241) (lf 100617260679318) (lf 132507057856721) (lf 92919001391241)) (node (lf 117108525670547) (lf 12953518240) (lf 3326211) (lf 117108525670547)) (node (lf 180238) (lf 132505178546321) (lf 131953610063926) (lf 180238)) (node (lf 15906218125) (lf 63229100089443) (lf 15906218125) (lf 15906218125))) (node (node (lf 13624500363) (lf 106115288719529) (lf 133605831098546) (lf 13624500363)) (node (lf 12282175639) (lf 5973286983) (lf 3178821) (lf 12282175639)) (node (lf 100617059377319) (lf 14295916693) (lf 1982578) (lf 100617059377319)) (node (lf 62126769446959) (lf 66528037642281) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 3154239495) (lf 9150449853405299277976) (lf 1135043461982617780) (lf 3154239495)) (node (lf 6789122479188201341064) (lf 13691871370) (lf 3187075) (lf 6789122479188201341064)) (node (lf 3825606697) (lf 1777753) (lf 3825606697) (lf 3825606697)) (node (lf 133603213615283) (lf 1925227) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 11208302727) (lf 31339772796951) (lf 130307900154029) (lf 11208302727)) (node (lf 1812127763) (lf 35738221977629) (lf 68726725247036) (lf 1812127763)) (node (lf 88521223397525) (lf 5369315398) (lf 100066027552796) (lf 88521223397525)) (node (lf 129204361715851) (lf 12839492372788570325020) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 900812294652502150) (lf 35737953558569) (lf 16175136976) (lf 900812294652502150)) (node (lf 954862087519248530) (lf 1745097) (lf 3244315) (lf 954862087519248530)) (node (lf 106113677861009) (lf 131955422724240) (lf 126456320278586) (lf 106113677861009)) (node (lf 216198623455920142) (lf 57181517430822) (lf 216198623455920142) (lf 216198623455920142))) (node (node (lf 112711552835723) (lf 136901614297257) (lf 13724918087124272185396) (lf 112711552835723)) (node (lf 1253401) (lf 14564270279) (lf 3342661) (lf 1253401)) (node (lf 127005875314855) (lf 16443482325) (lf 136354877866086) (lf 127005875314855)) (node (lf 62126769446929) (lf 136904835915977) (lf 62126769446929) (lf 62126769446929))) (node (node (lf 96216999387271) (lf 32989308665898) (lf 66528238960728) (lf 96216999387271)) (node (lf 7969822190145161576584) (lf 6241755211) (lf 100065222246416) (lf 7969822190145161576584)) (node (lf 15637749927) (lf 5973286937) (lf 15637749927) (lf 15637749927)) (node (lf 133602945163411) (lf 130307900334283) (lf 133602945163411) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 4094107701) (lf 129758144315562) (lf 1138823)) (node (lf 360314359609671692) (lf 12550815914) (lf 136905641238713) (lf 360314359609671692)) (node (lf 3959644179) (lf 14832738507) (lf 136349106503696) (lf 3959644179)) (node (lf 1400875) (lf 16711885001) (lf 1400875) (lf 1400875))) (node (node (lf 11208417415) (lf 30239925518358) (lf 1135039063399415980) (lf 11208417415)) (node (lf 12013723795) (lf 1581121) (lf 16980476124) (lf 12013723795)) (node (lf 990879889489084564) (lf 663629) (lf 138548935098396) (lf 990879889489084564)) (node (lf 1417261) (lf 138553297895580) (lf 1417261) (lf 1417261))) (node (node (lf 10403029131) (lf 66524816023605) (lf 134706483716307) (lf 10403029131)) (node (lf 3691175955) (lf 1468229558448218118) (lf 3326245) (lf 3691175955)) (node (lf 160532187676712) (lf 133055135768722) (lf 1572928) (lf 160532187676712)) (node (lf 11745444006) (lf 127558852821190) (lf 11745444006) (lf 11745444006))) (node (node (lf 918828891648401546) (lf 106115288604825) (lf 139104664576181) (lf 918828891648401546)) (node (lf 101715631349909) (lf 14027399305) (lf 3211609) (lf 101715631349909)) (node (lf 819750800968704134) (lf 14564352151) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 63225878470707) (lf 132506789159081) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 1006706695) (lf 12416622771) (lf 62129722712141) (lf 1006706695)) (node (lf 720655664502898824) (lf 35738222026805) (lf 136905573990584) (lf 720655664502898824)) (node (lf 102814874558603) (lf 15906513101) (lf 105563317338136) (lf 102814874558603)) (node (lf 96218878664843) (lf 136903761928345) (lf 96218878664843) (lf 96218878664843))) (node (node (lf 110510650499207) (lf 101167352135846) (lf 62129655578704) (lf 110510650499207)) (node (lf 14161436819) (lf 1581240) (lf 3227907) (lf 14161436819)) (node (lf 1812127759) (lf 7583965257) (lf 105565330604086) (lf 1812127759)) (node (lf 7315267629) (lf 753744) (lf 7315267629) (lf 7315267629))) (node (node (lf 13624270987) (lf 106115288719541) (lf 134156727894226) (lf 13624270987)) (node (lf 10268893331) (lf 126457260597382) (lf 3309875) (lf 10268893331)) (node (lf 12081004712) (lf 14564368595) (lf 1884262) (lf 12081004712)) (node (lf 35737416622125) (lf 1908841) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 3154255887) (lf 7084382990303170461848) (lf 1135043461982863540) (lf 3154255887)) (node (lf 101715631349897) (lf 1663051) (lf 3285391) (lf 101715631349897)) (node (lf 1384489) (lf 1728663) (lf 1384489) (lf 1384489)) (node (lf 102816619602099) (lf 1080992019110232232) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 4764917767) (lf 16443187381) (lf 132507057873069) (lf 4764917767)) (node (lf 936836693155217544) (lf 68723570860085) (lf 68727262249052) (lf 936836693155217544)) (node (lf 102264984453258) (lf 15906480269) (lf 131951596797976) (lf 102264984453258)) (node (lf 129204227498123) (lf 8389369933) (lf 129204227498123) (lf 129204227498123))) (node (node (lf 110511187435657) (lf 1515577) (lf 132506990739664) (lf 110511187435657)) (node (lf 99516339658901) (lf 12953518240) (lf 3350935) (lf 99516339658901)) (node (lf 88521223381137) (lf 131955422757064) (lf 136351656640566) (lf 88521223381137)) (node (lf 129753983303820) (lf 133606435250403) (lf 129753983303820) (lf 129753983303820))) (node (node (lf 7453250302387237781643) (lf 106115288719513) (lf 2007157) (lf 7453250302387237781643)) (node (lf 12282159251) (lf 5973352521) (lf 3195205) (lf 12282159251)) (node (lf 96218610196615) (lf 14832836821) (lf 2031736) (lf 96218610196615)) (node (lf 62125695688721) (lf 136905372803303) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 122887) (lf 1531963) (lf 2039929) (lf 122887)) (node (lf 7969714099905612644488) (lf 15705137290) (lf 3219847) (lf 7969714099905612644488)) (node (lf 3288670217) (lf 8120901717) (lf 3288670217) (lf 3288670217)) (node (lf 133602810945683) (lf 59380809351242) (lf 133602810945683) (lf 133602810945683)))) (node (node (node (lf 13355786375) (lf 31339772698647) (lf 139104396091597) (lf 13355786375)) (node (lf 3422740499) (lf 68723839311925) (lf 139104664527069) (lf 3422740499)) (node (lf 121506840682651) (lf 5369315342) (lf 102265050841116) (lf 121506840682651)) (node (lf 129205167022219) (lf 139103053717661) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 1138699) (lf 35737953558553) (lf 132506990739664) (lf 1138699)) (node (lf 1237015) (lf 1745101) (lf 3178789) (lf 1237015)) (node (lf 88521156264080) (lf 1728595) (lf 128655343566906) (lf 88521156264080)) (node (lf 26391433527310) (lf 128108608643271) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 95118293082253) (lf 136901614297241) (lf 139104933028083) (lf 95118293082253)) (node (lf 252215324504653832) (lf 15638012103) (lf 3342663) (lf 252215324504653832)) (node (lf 100617059360903) (lf 14832803989) (lf 136355548954736) (lf 100617059360903)) (node (lf 91882494582086001678942224) (lf 136904835915945) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 79174434898054) (lf 32989308665882) (lf 66528238960696) (lf 79174434898054)) (node (lf 7969822190145161560200) (lf 6241787981) (lf 105562780467216) (lf 7969822190145161560200)) (node (lf 12416524425) (lf 8120901657) (lf 12416524425) (lf 12416524425)) (node (lf 133603213598867) (lf 130307900334251) (lf 133603213598867) (lf 133603213598867))))) (node (node (node (node (lf 1204359) (lf 7852204085) (lf 129207784521898) (lf 1204359)) (node (lf 88520417992845) (lf 12550815898) (lf 136905641107641) (lf 88520417992845)) (node (lf 3959644171) (lf 15906480331) (lf 138548129792016) (lf 3959644171)) (node (lf 58827831894059) (lf 14564270233) (lf 58827831894059) (lf 58827831894059))) (node (node (lf 13356032135) (lf 101717107957927) (lf 1080994218401956012) (lf 13356032135)) (node (lf 14161207443) (lf 4362567736) (lf 3162371) (lf 14161207443)) (node (lf 990879889489084556) (lf 663625) (lf 105564793733166) (lf 990879889489084556)) (node (lf 3288703019) (lf 138553297830044) (lf 3288703019) (lf 3288703019))) (node (node (lf 11476770955) (lf 35737953443865) (lf 134706483716275) (lf 11476770955)) (node (lf 3691175943) (lf 15503794375) (lf 3309867) (lf 3691175943)) (node (lf 1417385) (lf 6241853525) (lf 126456722931776) (lf 1417385)) (node (lf 11745443982) (lf 127558852821158) (lf 11745443982) (lf 11745443982))) (node (node (lf 918828892453707914) (lf 136902151184553) (lf 134706483601589) (lf 918828892453707914)) (node (lf 119307817394325) (lf 15638143177) (lf 3244381) (lf 119307817394325)) (node (lf 1035927981531660455) (lf 1777863) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 63225610002451) (lf 136904835670185) (lf 63225610002451) (lf 63225610002451)))) (node (node (node (lf 1543626759) (lf 12148170901) (lf 13429788191944845393964) (lf 1543626759)) (node (lf 936828446616682632) (lf 35738222026797) (lf 136904768684216) (lf 936828446616682632)) (node (lf 85772310036618) (lf 14027432077) (lf 1245208) (lf 85772310036618)) (node (lf 129204361732267) (lf 1117012018828214424) (lf 129204361732267) (lf 129204361732267))) (node (node (lf 92919001325703) (lf 101167352135830) (lf 62129655382064) (lf 92919001325703)) (node (lf 10182981059645553156114) (lf 12953518240) (lf 3285391) (lf 10182981059645553156114)) (node (lf 213014) (lf 7583965201) (lf 1490998) (lf 213014)) (node (lf 11611234445) (lf 720976) (lf 11611234445) (lf 11611234445))) (node (node (lf 11476885643) (lf 101717107974297) (lf 134156727894194) (lf 11476885643)) (node (lf 100615582834823) (lf 1646665) (lf 3277117) (lf 100615582834823)) (node (lf 1368103) (lf 14832804051) (lf 1917034) (lf 1368103)) (node (lf 35737416622121) (lf 66528037642343) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 3154239499) (lf 9150449853405433594024) (lf 1117027414004367540) (lf 3154239499)) (node (lf 119309428072601) (lf 7181279307) (lf 3309941) (lf 119309428072601)) (node (lf 3288670247) (lf 1630359) (lf 3288670247) (lf 3288670247)) (node (lf 100617462112403) (lf 1117020816129196200) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 9597689991) (lf 16443154581) (lf 139104127639757) (lf 9597689991)) (node (lf 1204243) (lf 68723570860077) (lf 68727262249020) (lf 1204243)) (node (lf 1286173) (lf 8707854109071898132620) (lf 136349643374616) (lf 1286173)) (node (lf 102816082649227) (lf 6241755165) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 110512261177481) (lf 35737953558581) (lf 16175169768) (lf 110512261177481)) (node (lf 117108525703317) (lf 178126521466952) (lf 3178773) (lf 117108525703317)) (node (lf 106113677893785) (lf 114912656949392) (lf 138550679928886) (lf 106113677893785)) (node (lf 1433647) (lf 15705358563) (lf 1433647) (lf 1433647))) (node (node (lf 86321394720907) (lf 136902151184567) (lf 68727597867123) (lf 86321394720907)) (node (lf 12282159239) (lf 7047094345) (lf 3227973) (lf 12282159239)) (node (lf 127005338443943) (lf 16443449557) (lf 2064508) (lf 127005338443943)) (node (lf 62126769446957) (lf 132506789404873) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 385039) (lf 33539064487963) (lf 66528305946681) (lf 385039)) (node (lf 7969822190145161576596) (lf 1679437) (lf 83572547584016) (lf 7969822190145161576596)) (node (lf 12416524455) (lf 5973385241) (lf 12416524455) (lf 12416524455)) (node (lf 102816619585683) (lf 59380809351210) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 10134610055) (lf 30790016974886) (lf 139104396091565) (lf 10134610055)) (node (lf 10403094675) (lf 68723839311917) (lf 139104597410012) (lf 10403094675)) (node (lf 86322065875085) (lf 5369282574) (lf 1277980) (lf 86322065875085)) (node (lf 837765199746654346) (lf 139103053652125) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 2885804043) (lf 66524816023607) (lf 1990771) (lf 2885804043)) (node (lf 1677910035) (lf 14228750536) (lf 3195173) (lf 1677910035)) (node (lf 105563922071704) (lf 185823102918674) (lf 131953878499386) (lf 105563922071704)) (node (lf 26391433494542) (lf 128108608643239) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 112710479126669) (lf 106115288703129) (lf 136905641320661) (lf 112710479126669)) (node (lf 396347555212083220) (lf 13490512009) (lf 3162443) (lf 396347555212083220)) (node (lf 127005875364007) (lf 16443416725) (lf 138554572243056) (lf 127005875364007)) (node (lf 1466419) (lf 128108608430249) (lf 1466419) (lf 1466419))) (node (node (lf 95667176464522) (lf 32989308600346) (lf 66528238829624) (lf 95667176464522)) (node (lf 1269787) (lf 7315628109) (lf 1179664) (lf 1269787)) (node (lf 15637881001) (lf 12691900403601361141784) (lf 15637881001) (lf 15637881001)) (node (lf 837769598330101906) (lf 129207851638955) (lf 837769598330101906) (lf 837769598330101906))))) (node (node (node (node (lf 1204363) (lf 4094074901) (lf 1941613) (lf 1204363)) (node (lf 88520417992841) (lf 12550750362) (lf 136905574121688) (lf 88520417992841)) (node (lf 10404224881745549475850) (lf 13758980237) (lf 100065759117336) (lf 10404224881745549475850)) (node (lf 10994736874783114616842) (lf 16711884953) (lf 10994736874783114616842) (lf 10994736874783114616842))) (node (node (lf 7305658333200028598407) (lf 101717107957911) (lf 1135037413930401964) (lf 7305658333200028598407)) (node (lf 12013756563) (lf 4362567728) (lf 3187075) (lf 12013756563)) (node (lf 990878240020267148) (lf 925777) (lf 1425454) (lf 990878240020267148)) (node (lf 4094009387) (lf 6241853521) (lf 4094009387) (lf 4094009387))) (node (node (lf 10403045515) (lf 66524816023593) (lf 134706483585203) (lf 10403045515)) (node (lf 10256632912558071889926) (lf 13490512007) (lf 3211569) (lf 10256632912558071889926)) (node (lf 1482921) (lf 7852466261) (lf 131954281152576) (lf 1482921)) (node (lf 11745411214) (lf 127558852591782) (lf 11745411214) (lf 11745411214))) (node (node (lf 1171471) (lf 136902151184537) (lf 139104933028053) (lf 1171471)) (node (lf 119307280490633) (lf 15638012041) (lf 3318163) (lf 119307280490633)) (node (lf 1035923583082487942) (lf 1777815) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11289920813158069854226) (lf 1117024664621465800) (lf 11289920813158069854226) (lf 11289920813158069854226)))) (node (node (node (lf 4764852231) (lf 16443154611) (lf 139104396091627) (lf 4764852231)) (node (lf 936836693155233932) (lf 35738222026781) (lf 2072701) (lf 936836693155233932)) (node (lf 102265051635858) (lf 15906611405) (lf 126454038577176) (lf 102265051635858)) (node (lf 102815948431499) (lf 1810525) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 110512261111943) (lf 101167352037526) (lf 62129386946608) (lf 110512261111943)) (node (lf 86321931657363) (lf 1581216) (lf 3293443) (lf 86321931657363)) (node (lf 213006) (lf 132505178579089) (lf 126456051843126) (lf 213006)) (node (lf 15906218155) (lf 1859683) (lf 15906218155) (lf 15906218155))) (node (node (lf 13624369291) (lf 136901614297269) (lf 134156727763122) (lf 13624369291)) (node (lf 10268893319) (lf 5436416071) (lf 3350935) (lf 10268893319)) (node (lf 56628540203047) (lf 16443416787) (lf 1966192) (lf 56628540203047)) (node (lf 35737416622097) (lf 62129454243913) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 122891) (lf 9150418326558640242840) (lf 1135041812513849524) (lf 122891)) (node (lf 119309428007049) (lf 1486246156249423882) (lf 3252619) (lf 119309428007049)) (node (lf 3825541159) (lf 118761350283414) (lf 3825541159) (lf 3825541159)) (node (lf 133602945179827) (lf 1117024664621220008) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 10134560903) (lf 1499191) (lf 139104127639725) (lf 10134560903)) (node (lf 1812111379) (lf 68723570860061) (lf 68727262117948) (lf 1812111379)) (node (lf 51131384569883) (lf 5436432399) (lf 138548666662936) (lf 51131384569883)) (node (lf 129205167055019) (lf 8389369885) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 900812294115631238) (lf 66524279136309) (lf 16175169744) (lf 900812294115631238)) (node (lf 954862087250813074) (lf 1679561) (lf 3277079) (lf 954862087250813074)) (node (lf 106113677893777) (lf 131955422757008) (lf 1523770) (lf 106113677893777)) (node (lf 26941189316623) (lf 16242229475) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 95118293049483) (lf 101717107875993) (lf 66528306159701) (lf 95118293049483)) (node (lf 819738705199775878) (lf 14027399367) (lf 3293509) (lf 819738705199775878)) (node (lf 100616656707719) (lf 14564368533) (lf 131956831289446) (lf 100616656707719)) (node (lf 62126769446953) (lf 132506789404841) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 96216999387275) (lf 33539064422427) (lf 66527500640313) (lf 96216999387275)) (node (lf 7969822186296669536392) (lf 5436448843) (lf 95667175669776) (lf 7969822186296669536392)) (node (lf 11342766217) (lf 8120901705) (lf 11342766217) (lf 11342766217)) (node (lf 133603213631667) (lf 59380809154602) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 11208351879) (lf 30790016974870) (lf 132507057627309) (lf 11208351879)) (node (lf 12013707411) (lf 68723839311901) (lf 16980541676) (lf 12013707411)) (node (lf 720662262378037388) (lf 4966629390) (lf 131951865233436) (lf 720662262378037388)) (node (lf 1053937981860438154) (lf 138553297895628) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 2885902347) (lf 66524279136281) (lf 63779392602162) (lf 2885902347)) (node (lf 1677910023) (lf 1630279) (lf 3260709) (lf 1677910023)) (node (lf 105563922071696) (lf 16309199059) (lf 136351925076026) (lf 105563922071696)) (node (lf 25841342136334) (lf 128108608413863) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 112711552868493) (lf 136902151184565) (lf 136905641320629) (lf 112711552868493)) (node (lf 396347555212083208) (lf 14564335817) (lf 3342675) (lf 396347555212083208)) (node (lf 127005338427527) (lf 9003002018649834406036) (lf 138555109113976) (lf 127005338427527)) (node (lf 32439284441139) (lf 136905372803273) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 95667176464518) (lf 32438948806682) (lf 66527433523256) (lf 95667176464518)) (node (lf 1946378259) (lf 6241755149) (lf 126453501706256) (lf 1946378259)) (node (lf 15637749897) (lf 16711885013) (lf 15637749897) (lf 15637749897)) (node (lf 1089971177462849682) (lf 129758144512202) (lf 1089971177462849682) (lf 1089971177462849682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74e0e981d90a49 0x74c27b81d109f5 0x13de16f82bc83a7 0xf34292c37b0a1d) (w 0x156c1bd85128ac3 0x149629285588ac7 0xaf22b2c3b30785 0x139c2604567870a)) (q (w 0x15a615a814309ae 0xfba2b5c1750459 0xc5415e456d82f2 0x15c605384508adf) (w 0x103426a84ef09d1 0x56c117440d856a 0x110c1ff44e9819a 0x15d60e882a88ae7))) (q (q (w 0x10ba2bbc0c90459 0x7ec004457988ee 0x15f611e821c8af7 0x59a2bfc21308e1) (w 0xb2a2c0c025058a 0x10d42a7458385ae 0x100a2c2c4070812 0x7f22c3c1c50096)) (q (w 0x6bc24f45898416 0x163614882a48b17 0x113a2c7c3870919 0x9740a5459188b6) (w 0x12a4271837c8b27 0x138e13185928953 0x70a2b3c3810acd 0x1c087459382ba)))) (q (q (q (w 0x62c0e2410f8222 0x16560ae82308223 0x52a2cbc3870915 0x12b4264459982f2) (w 0xad20f4c4bf03d2 0x12cc26144ad89a2 0x11c0e444b38286 0x29c11280090987)) (q (w 0x13260c482870506 0x1662268c45b0915 0x1666245848d08be 0x166e142804d0505) (w 0x100a2cec1970385 0xecc200459f832e 0x168e20d84368b43 0x16960aa83d7078d))) (q (q (w 0x12a615a84a909a5 0x134e148828f0a45 0x130e0ca84c3050d 0x10e2291c20d0171) (w 0xb841f645838b06 0x8b21f6c437086a 0x10e22d3c0c903ea 0x10a22d4c2df05ca)) (q (w 0x52413745ab8616 0x73c15445ad828a 0x16c610582848b5f 0x425d84f10949) (w 0x115c23e45b38286 0x16d61bd847c88af 0x21abc3570171 0x1452252c4a7094a))))) (q (q (q (q (w 0x6fa253c23b047a 0x8fc2da45b7829e 0x13402784048b73 0x10dc17083348b77) (w 0x12c20245bd886a 0x8f415445bf8092 0x170e20784008b83 0x7122e2c3590741)) (q (w 0x114c25045c7832e 0x172e207849c8b93 0x9ea2e6c35508d9 0x94415545cf83c6) (w 0x10ce1ea84328ba3 0x128a2e9c14f0439 0x13c426e45d586b2 0x14a40e7850089bb))) (q (q (w 0x1522278c1b503a2 0x15ac0b34529847e 0x17660a282708baf 0xfaa2edc20b04d5) (w 0x1776243848b02fa 0x77e0ef81e10b65 0xaf20f0c1f70461 0xaec1d24035806a)) (q (w 0x7dc14243a38746 0x177e1ac844a874b 0xf961f28383090d 0x1786243817d0915) (w 0x11420f4c1e90285 0x7b411645e383ee 0x179e22a847c8bcb 0xa922f4c3b30895)))) (q (q (q (w 0xc9c18d45eb853e 0x6c16e80388bdb 0x17be1e984388037 0x10e22f8c1350559) (w 0x17ce124847f0796 0x17d6004818b0295 0xa0a2fbc15f02aa 0x1a409745f9841e)) (q (w 0x17f6080812c8bf7 0x17fe1e6837b08fd 0x24c04780150071 0x180e03a812e8c03) (w 0x10aa302c1f70899 0x10aa195c3cf0656 0x1a40984607864e 0x182e19283ac8c13))) (q (q (w 0x8ba306c37b0751 0xad2307c15704ae 0xc841d544d989b2 0x184e12c848c8c23) (w 0x59a216c3270859 0x8ac11681470046 0x296052822c8c2b 0xf6c1e281750919)) (q (w 0x135626a82b48c2f 0x15b61e1856d0791 0x127230cc3d3090d 0xdc41d4449d88b6) (w 0xfaa30ec38f0c37 0x114c24b461f82f2 0x117c0f7844e8c43 0xad626b82b48c47)))))) (q (q (q (q (q (w 0x112c228820f08e1 0x18960d5840c89af 0x127a313c32f086d 0xc8421b462988b6) (w 0xffc02882f08c57 0xe3c1d5462d8802 0x18c615f831c8c5f 0x8aa319c23b0551)) (q (w 0x122a31ac22d0046 0x27c291463784aa 0x183e066860e8a47 0x2257c4af0001) (w 0x12ac00044b18962 0x12ae25d81428003 0x50a25dc4bd0285 0x13040a144bd897e))) (q (q (w 0x12ee27984ba8287 0x1352000c4ef0001 0x13ac25e44bf89de 0x12be27384ae897b) (w 0x12c215ac4e70569 0x89c2c444b1899e 0x133e18784368983 0x8b226ac04d033d)) (q (w 0xd342ef436386c6 0x11341a7845089cf 0xa7614e84b289d7 0x113a259c45d0c31) (w 0x56413844ef88e2 0x52a279c1e1045a 0xffa2efc25f04ca 0x6bc2144619880e)))) (q (q (q (w 0x7c0044639880a 0x18f6204842a8c77 0x125c11984530915 0x190614882a68c7f) (w 0x128a321c2530be1 0x3c16146458836 0xe6c1ce82bc801f 0xeaa324c4a30c8f)) (q (w 0x18ac1d5464b864e 0x115622a84928c9b 0xf44217817108f5 0xb141ea83c287a3) (w 0x194620384368c9f 0xf0a329c20f0509 0xb8421a4655858a 0x9341164657886e))) (q (q (w 0xc6c00783188cb3 0xc661d984d6801f 0x112a32dc3b307fd 0x197e1aa865d867e) (w 0x11f232ec4610cb9 0x4dc15946618b92 0x1996231844c8cc7 0xe6625f84e50731)) (q (w 0x10ac21782fd0c49 0xbe41f944bf879a 0xb6c1e243f385fa 0x15fc30a44e58792) (w 0x15cc2e5461588e2 0xc0c3164573881e 0x127a2e5c3b30cb6 0x42c1434625888a))))) (q (q (q (q (w 0x125a334c19b0ccf 0x644143466b88ea 0x19be0fb822a8cdb 0x58a338c2550555) (w 0x19ce1e283c3004a 0x8c4117820b0401 0x8cc1b8848a8ceb 0xaf233bc2a50752)) (q (w 0xdfc15e467987be 0xf6432a43838706 0xe2c1c482bc8cab 0xac613382b08713) (w 0xe2e1a9830909ed 0xaf227bc4170945 0xc9c1d6467b882a 0x123233fc3710cfb))) (q (q (w 0x11a4250468184ce 0xa1c05381fe8d07 0x186617586188d0b 0x17ba343c1f50461) (w 0xefc1b746898642 0x1234245822f069e 0x122a345c25b01a2 0x7ac142468d849e)) (q (w 0x1a4607e812c8d1f 0x18f2349c4150945 0xc8421c4695864e 0x1a661b283c28d2f) (w 0xa0a346c45f0d19 0x112a34dc1f70322 0x7c4227469d86c2 0x107424f469f88be)))) (q (q (q (w 0x1a8e20882bc8d43 0x131a352c1af0339 0xaf20edc1db0976 0x105c24f44bb869e) (w 0x1a9e15c83a0898f 0x1162354c0fd025d 0x8241a382b509da 0xcfc22e844a856b)) (q (w 0x126415a8492868f 0x7dc2eb81e0856b 0x124e1eb843488b3 0xd0a0f9c1f3089d) (w 0xb942b6434b8696 0x15ec14244ed8786 0x1aae06580f28baf 0xe0a356c4690915))) (q (q (w 0x30410f46af8836 0x1ace0ca82868d63 0x14ca35ac1830375 0x65c14446b78492) (w 0x1aee1d984048d73 0x12c235ec2490549 0x125a35fc103020a 0x81614d82a5040a)) (q (w 0x125e0e581cd0955 0x1b0614582410549 0xa1a361c079038d 0x5541e246c5832e) (w 0x100418282f08d8f 0xa12365c4050d93 0x27409446cd83f6 0xb9c30046cf824a))))))) (q (q (q (q (q (q (w 0x5a2368c09302fe 0xecc31c46d382f2 0x5540e146398cb6 0xa1c05382828dab) (w 0x1b660a283ec8daf 0x7f236dc0a30011 0x1b76228844b041e 0x16ca2b8c3410ae1)) (q (w 0x76432046df834e 0x1b8e0ae822e8dc3 0x58a372c1af0869 0x1b9e1e183c902f2) (w 0x1a9620286a507fd 0x128424f830f0741 0x18ce0e886328dd3 0x1bae00f80210791))) (q (q (w 0x1a8a376c4210945 0xefc0b346a38b52 0x1bc622d86048ddf 0x116c1c18415093d) (w 0x1bd6263814a8de7 0x1bcc24585e10416 0x1012379c45b089a 0x4c2182c401060a)) (q (w 0x104c20046f780ea 0xa1c02782f08df3 0x16240c88305080a 0x1784245820b0296) (w 0x113422580ab0d3a 0x70c023863a8d3b 0xa1c36b863b838a 0x11b237ec1890df7)))) (q (q (q (w 0x1bfe251849f06b2 0x15fe22684eb0afd 0x10d421c830b084d 0x82c112826c884f) (w 0x2a4227470182ea 0x1c160ba81c28e07 0x1b62236c5d508d9 0x105c20045d5883a)) (q (w 0x6241434707831a 0x1c2e10582828e13 0x1432235c46d08d5 0x10d2236c55306f6) (w 0x56c118470d881e 0x14741cb85548e1f 0x24418680648e23 0x103c0cf430d8116))) (q (q (w 0x3e41ab80f08e27 0x1c56187842486af 0x1b3238bc1970d95 0x1c5425046cd8e06) (w 0x57c0e34703893e 0x54c36146eb8dd6 0xb8421883328e2b 0x8c0e344318616)) (q (w 0x1c6e36d8719803a 0xe8238ec22f0456 0x1c7e1ac86470612 0xce237cc18d0df1) (w 0xcd219bc337056e 0x13414243398576 0x70a2fcc20f0bf2 0x1240d04721835e))))) (q (q (q (q (w 0x5143828723838e 0x1c7c251472582ea 0xf4c21a471f893e 0x1ca619882bc8e4f) (w 0x1cae20883d50579 0x802396c34108a1 0x1cbe10784470156 0x70a398c20f0455)) (q (w 0x28c10040498092 0xdba399c22f0456 0x1cde1a887358596 0x1ce601680cf01f1) (w 0x71a39dc1990b0d 0xd5435140498092 0xd5624684270912 0x109a351c179038d))) (q (q (w 0x5540a5473d87c2 0x65436d473f876a 0xa9a36dc285050e 0x3543874741851e) (w 0x1cf60a2873c8e1f 0x1fa345c37f0d15 0x1b3203ec07d0006 0x4dc157407f83f6)) (q (w 0x1d0e0d784248d9b 0x1d1627584710899 0xaaa3a3c15b0ce9 0xca428247498496) (w 0x1240d781a08a0b 0x92c0a5474b8386 0x5340e3474d84a2 0xc04178474f80ce)))) (q (q (q (w 0x5740a883ec8ea3 0x12403d81c68ea7 0x7bc0fc85f48eab 0x1d5e026863a8beb) (w 0xfbe1e284e507dd 0x10a23acc0d30011 0x432182c401060a 0xb9c01c475b8142)) (q (w 0x1d7e05082848ebb 0x8b226ac4d50509 0x7dc2bf476181a2 0x1d9620e84a28ec7) (w 0x52a3b3c1af0505 0x12f4266476983d6 0xa1c027810c899b 0xf3423d404f8dae))) (q (q (w 0x1db60cb86fa8ed7 0xa0a3b7c0bf0961 0x34c116477183ee 0x19bc011822c8ee7) (w 0x1da4116477583ee 0xdba3bbc02302ae 0xf1a054c2cb0152 0x11ba3bcc3b50592)) (q (w 0x1dca3bdc1f703d6 0x5643b4477d83ea 0xf223bfc22d045e 0x9640a5478186da) (w 0x9ac2454783849e 0x95c0a8822e8f0b 0x1e26080851c8f0f 0x116c244478b825e)))))) (q (q (q (q (q (w 0x1e3e1d8854a8f1b 0x97c132841d0295 0x177c15547918556 0x240b480488bbf) (w 0x10d424186a08f27 0x1e463c885df0556 0x18a3cac60d0a11 0x1e5e09481230086)) (q (w 0xc00f81a10389 0x19960f886648f33 0x61a3cdc23b0549 0x61e13c827b007e) (w 0x223cec3130851 0x223cfc0cb019e 0x8b401185f90ebe 0x1e8610782130456))) (q (q (w 0x74e27881d30a8d 0x70a278c00703f9 0x113a3d1c283044a 0x5242ec47a583ee) (w 0x1e9e0ae87208bb3 0xa723d4c153038d 0x1e42bd429d8536 0xfda3d5c049038e)) (q (w 0xe4426c47ad8306 0xddc30547af8726 0x1cce21e87328c17 0xaf23d8c1950505) (w 0xbf420647b389ca 0x1ed60cc81c4881b 0x19ac1d447b78b7e 0x414252466b854a)))) (q (q (q (w 0x9ec10c812c8f73 0x1ef619483aa8f77 0x17c23dfc067038d 0x1c8c36a47c184ba) (w 0x117c12f848a8f87 0x1f1e06284a48f8b 0xa5e14b810104f5 0x191a3e4c20b0555)) (q (w 0x1f2e20e84a30cae 0xb8e17382e30871 0x1282173c01f0da5 0x31409847cd88b6) (w 0x40c08284a500e2 0xa9415387bb092e 0x1c411a82a480e3 0x16a418782bc80e3))) (q (q (w 0x86c09847bb886e 0x6fc09582228f9f 0x1ee608187b88fa3 0x30c3e347d38956) (w 0x1f5605581fc8f8f 0x1eca3ebc40f086d 0x1eea3d9c3b308c2 0x107c33c47bb86a6)) (q (w 0x1ca220fc4370872 0x1ca620f8679865e 0x1b8c11580490e35 0x84c24f471b82ba) (w 0x1c76024871c8fb3 0x191a3edc3b10881 0x13443c687cd05ca 0x10ce198843285cb))))) (q (q (q (q (w 0x10e23d9c4150f65 0x19223eec3d50662 0x443dc44338866 0x1d40df812f0262) (w 0x1f7e0be84348c93 0x10d23f0c1d10c81 0x6407b435586aa 0x60c0a681b88fc7)) (q (w 0x3f405d8287045e 0x199a0dcc12f0262 0x6b40934667832a 0x425c81068fcb) (w 0x41e0d782868003 0x6dc25cc1c70a4d 0x10e20dbc067029a 0x1f9414347e787c2))) (q (q (w 0xa8626682a08fcb 0x12aa266c3e106a9 0x1cc00047e9846a 0x188433b47eb80de) (w 0x19de38883aa8c43 0x1fb619483270a01 0x8ba3f7c5f90295 0xf6c1e347f182f2)) (q (w 0x1fd608d82848fe7 0x7123fbc3290759 0x1adc28347f98312 0x14a428546b7894e) (w 0x5440e344a7894e 0x1a0c3e681fe8a53 0x122a3fdc1090236 0x18a234c46904c2)))) (q (q (q (w 0x2bc0cf8127082a 0x128c0ff81af000e 0x28c07b47fd8f9a 0x134423381ff0a46) (w 0x11a401882690bc2 0x3da0ffc4690296 0x52a3ffc03104d2 0x191415e48018bc2)) (q (w 0x119c1ef86471007 0x16ba402c48b091a 0x201e0e781b90466 0x202612b824d0295) (w 0x8b23d0c7a1093d 0x1ff414248099012 0x5240d786848ffb 0x135626a82828d0b))) (q (q (w 0x1ae0e7806b0375 0x202e281823d09f1 0x10b2406c3e30871 0x41c37f442d83a2) (w 0x1bfe142814b03ee 0x180a407c257049a 0x192c2a7481181fa 0x205640885269027)) (q (w 0x149c40bc1d30375 0x1e7c318836e9033 0xcd415d846f088e 0x20641ef84370642) (w 0xe1c293818300ea 0x6bc1c3858f0916 0x5241438285031e 0xd74291446f902a)))))))) (q (q (q (q (q (q (q (w 0x1c4432688128c63 0x11bc08381330c9b 0x1fb41d5446f902a 0x10dc18483349033) (w 0x49c40c881b8cae 0x20540838287035a 0x4bc07e87e4903b 0x149c03a881d071e)) (q (w 0x1f9609f846f01c6 0x147e28f829f0ab9 0x1b5c04680470219 0x147c21b81af0362) (w 0xa942ba83ab0642 0x18ac28f481d8a86 0x41c15285750756 0x1c442a18527103a))) (q (q (w 0x8cc07587e50266 0x1aa414340eb88de 0x13f40e7846f8d6a 0x147e2a1852700ea) (w 0x18ae13082690295 0x73c2d787cf0379 0x1406580a88d6b 0x194c0a540a9821a)) (q (w 0xf4c3f780a90ca7 0x122c40983e107be 0x1c4431583870b1e 0x2a6075851f0266) (w 0xeac075c32909f9 0x154c2e0852c8a3f 0x1f3e2a184fd039e 0x154c28e823d0bd5)))) (q (q (q (w 0x1f9614f866a8bd7 0x15542f585190a66 0x1f3c09987110a86 0x13fa054c5270152) (w 0x60c0df814f0bde 0xc8409780fd050e 0x13e228cc6b50756 0x146440c45eb8f7a)) (q (w 0x69c15045198a4e 0x1d428c85ea834f 0x1ef427d42a18a4e 0x1ff414342a18542) (w 0x60c207881689f7 0x1fec3b3828309aa 0xa841c784a309f6 0xe1c234813f00ea))) (q (q (w 0x13f2150c0a90a4e 0x90c0d344fb8d6a 0x16bc15381bb048e 0x13ec27c8533039e) (w 0x1d408a8543091e 0xa842938273027e 0x45c09741a78152 0x1d4153864b022f)) (q (w 0x1a143b342a183a2 0x32c04e87fe89f3 0x166c142810d0296 0x2761c3846903fe) (w 0x192c1c784f90945 0xe1c2ba823309a2 0x10dc19783a083ff 0x1a8420e846709f3))))) (q (q (q (q (w 0x7fc2a144678eca 0x27604e84670a9e 0xa8429041ff8266 0xa862968575047a) (w 0x10743b2835909f1 0xcbc2e244678d42 0x103c3eb84a3093e 0xa1c36b810c865f)) (q (w 0xa6415244f9833e 0x13e401d84a50956 0x77410f80c3018a 0x72c0e6832f09aa) (w 0x14742a9823d0552 0x153c29684670a4e 0xa662a185270542 0xa62150c23d0549))) (q (q (w 0x2a40d3813303fe 0x1f8c0b340a98a4e 0x5e41c3868b016a 0x96c2c780d1045e) (w 0x4fc245877b016b 0x2a412d8761070e 0xefc40283ea834f 0x2d41a1836f0b02)) (q (w 0x4fc0fb822f02f2 0x1d841c380d10b1e 0x2a412d85a7034e 0xefc1a1836e816b) (w 0xa40b3868b034f 0x8bc0bc863101ee 0x3442c781f70916 0x2d40998761070e)))) (q (q (q (w 0x2d6054825b0b4e 0x1d415482330371 0xa9c03a81168373 0x60c0a681be822f) (w 0x1d440384fc83ff 0xcbe2a180a90a4e 0x155227cc2330549 0x1c442a9851d0fca)) (q (w 0xeac0bc869689f7 0x20243b48257045e 0x184421c451988ce 0x74428c854e8b03) (w 0x1cdc15e41b98372 0x10e42b3833101ee 0x183c117877f02f2 0x20243b4803104ae))) (q (q (w 0x7442a787650c8a 0x6e41c7851d022e 0x202208bc52701a2 0x45c27d41b98ed2) (w 0xcbc09980a9016a 0x14141d540a98a86 0x4bc3dc8496816b 0x4bc13b81ba822f)) (q (w 0x73c3208554865f 0x13f435a852c89f7 0x94377450580ea 0x8bc397817906de) (w 0x96c3b0858f0916 0x149c1c3850501a2 0x14661b983988a0b 0x16be0a68233045d)))))) (q (q (q (q (q (w 0xeac1d682ff0a31 0x123c19480830c16 0x20e0e7855309f6 0xbfe0de85af0551) (w 0x14dc282808309f9 0x454054852700ea 0x1d43c54083827e 0x149c282c53709f7)) (q (w 0x20c09980a90a33 0x7fc14340838a86 0xa1a054c0fd045e 0x1408641ff831e) (w 0x6b408f45af8006 0x83c0a545c5850e 0xc00281128bd7 0x18461f0848c8c1f))) (q (q (w 0x1bb22bbc0a70aed 0x1d42374645873a 0xb3c16146858a4e 0x6fc18f831b029e) (w 0x426d81830082 0x9cc14f829d050e 0xfc000429d81fa 0x86410d83970fa2)) (q (w 0x4bc14e82a50c42 0x9cc09880c3018a 0x1a2418d421980ea 0x40a780410a96) (w 0x2740c18115037e 0x3f42968273050e 0x30c0628555025e 0x153c27e81310432)))) (q (q (q (w 0x74429380750a5a 0x149c34281cd039e 0xd740d38166813b 0x3d40bc801903ee) (w 0x169c2c7848b01f2 0x34412d822f045a 0x2760418387013a 0x154a0d3c3d70871)) (q (w 0x1f2c233409d813a 0xec38984328433 0x4540a780010a96 0x60c10c8299037e) (w 0x3f414e82870aaa 0x1bdc06180c5025e 0x149c03a8273054a 0x153c0e784fd0a5a))) (q (q (w 0x8f42e081cd03a2 0x27423985270a5a 0x155414d84bc8433 0x8bc063880f096e) (w 0x60c0df814d0022 0x4bc07e8099050e 0x11bc37b81cb039a 0x11cc10b807501b2)) (q (w 0x4ba063c52701a2 0x34415282330152 0x8642938075018e 0x7dc404409d813a) (w 0xcbc06281168153 0x149c14580750dee 0x14dc29380710a6e 0x1bbc1b740718a5a))))) (q (q (q (q (w 0x3e439781790032 0x163c3b0848b045e 0xe1c03880d104b6 0x7bc3b040718aa6) (w 0x20c03840c7849a 0x9dc3244071813a 0x1d41978497025e 0xbdc17740838516)) (q (w 0x614009831f063a 0x137432487b9020a 0xa9c1218497025e 0x20c03a82a50dee) (w 0x27403885270a6e 0x166c31a80088027 0x105c178840280e3 0xf12041c6450322))) (q (q (w 0x2a204ec17d02ea 0x9a430840a98d36 0x8662088626822f 0x162201ec03d095d) (w 0x9de225844d0156 0xa6622587d50899 0x6fa14ec6250505 0x4c2a142c380ea)) (q (w 0xb3e0ee82228027 0x9fa177c6190c0d 0xaac00942f78306 0xcbe09a82ae863f) (w 0xaaa1cbc101025d 0xabc009443384ce 0x4e4388851e88cf 0x1412233c32f08ce)))) (q (q (q (w 0x11be0098527065e 0x1d9225bc34106dd 0xaac271841d1036 0x128c3548106897b) (w 0x1fb403a83ab071e 0x4e425e831f09c6 0x4c2378527055e 0x11be09c82ae863f)) (q (w 0x19da25ec2630555 0xc7c23344dd8fda 0x94c15540138026 0xace09c82b2863f) (w 0x119e0a484630e05 0x169e142859b0219 0x1bfa308c6990c2d 0x1414128824b1022))) (q (q (w 0x1fb230bc6710556 0x18661d682af026e 0x1914366841d0b79 0x14fa2dec6190296) (w 0x11b42de461986f6 0x4c125825504a2 0x13d22dec617036a 0xeac194850306f6)) (q (w 0x16f415544f58752 0x93c35645bd8a86 0x1aec0d7865a8c2f 0x145c1bd855e8c43) (w 0x189e38883a88c4b 0x13f2284c6190a11 0x189c3fb86198d9a 0x9540da801308da))))))) (q (q (q (q (q (q (w 0x1fb41d642558556 0x191636687108c6b 0xeac324c3270ac5 0x9542a1465b8752) (w 0xd6c05b42558b7a 0x1fda2dec11f024a 0xe7a342c4fd08da 0x35400446898612)) (q (w 0xa5c290468b81a6 0x4ba34bc53f0abe 0x1b603681bf007e 0x52a0dfc3cd08fd) (w 0xf5c213469984a2 0x3242f246b5828a 0x17962fe851c8193 0x14fa151c2a304a9))) (q (q (w 0x5fc3ae45fd8f2a 0x1bbe0d8879c8d77 0x7fa0e9c1b503a5 0xf6c30841ff8216) (w 0x1bfe051875e8c23 0x1e4a041c1ff0105 0x1e442664703828a 0xce615c8338899b)) (q (w 0xab2389c1af0295 0x1a64155472f8496 0x1cde0ae83ee8d33 0x712171c2e3006d) (w 0x94438d475d831a 0x1dee1e686068ebf 0x122391c7230385 0x7e43b9477f82a2)))) (q (q (q (w 0x1e5603b87b48f27 0xa140fac1f50011 0x2bc09980f08f3b 0x1ef619f844e8f6b) (w 0xf208fc133023d 0x6940978143001a 0xa9413e8243048e 0x36147812d0e82)) (q (w 0x70a01ec5a30579 0x104c36c41a582a2 0x91e359879c8487 0x1282052c0ab0149) (w 0x4041cc427d841e 0xb6416e80f68203 0xf8c01a82e885b3 0x168e0a08796806b))) (q (q (w 0x146a3a0c4e7073d 0x11843de47cf853e 0x1f46088814a8f7b 0x8ba3eac1f90e59) (w 0xb6c16547e38bb2 0x17842ed844c8fcb 0x129c29545db8916 0x1fbe3a58436894f)) (q (w 0x12e603380750971 0x1fee098806909f9 0x1a2235ec2910d79 0x30430447fd8672) (w 0x1ffe29684fd0a1a 0x1aa402c23d0b19 0x1ae2a184fd030a 0x61615b82b9073d))))) (q (q (q (q (w 0xe7c267c309099d 0x22403c3b509ce 0x1d02404c07903f2 0x1d062e583b3061e) (w 0x19ac2a9863f0549 0x18fe1c785430522 0x1a262f784b30d11 0x90c3a6c74d0555)) (q (w 0x140518734901f 0xea4197846c902f 0x1b4240dc3a3071e 0xc2409b843b0562) (w 0xe7c28f8311061e 0x206c34483b509ce 0x13d2188c3a3071e 0x16240fe86630f82))) (q (q (w 0xd341ac844f102e 0xe3c40784cf073e 0xc443a081850746 0xad20c2c2730c7e) (w 0xc8419183250ca2 0x61423983ab0752 0x184a0c2c43d071e 0x6142aa42b587c2)) (q (w 0xc461a081fc830b 0x1d8221dc0a30981 0xeec22544c184b6 0x97c1884589890e) (w 0x18dc245844b089a 0x153c193862e8623 0x153a0c2c1850c27 0x18740c2462f864e)))) (q (q (q (w 0x18de03a81ba830b 0x127a31fc46d0751 0x52c11884450f4e 0x3443c3815d0e6e) (w 0x1aaa328c013018e 0x26c13d4663815e 0x1e24147800d025a 0xa3e2a9800d8a3a)) (q (w 0x24c3cc80550011 0x4cc33187cb0fde 0x153c27e80130066 0xc84193832908da) (w 0x191c13983ab0752 0xe3c2a1828f0067 0x103c32b428f830a 0xc3c32e83a08caf))) (q (q (w 0x1a9a2e5c5cb0766 0x342a146a7856e 0x1c7c21b400d8aa6 0x195c2a746ab881e) (w 0xe6c15e83ab064e 0xe3c006839b873a 0x1642006c28f030a 0x1ba2147c36b0876)) (q (w 0x16241b7443b869a 0xa3c22d843b0b13 0x1ba221dc27309a2 0x116c21d83b50cba) (w 0x9542ba854e8877 0x162c0e185918a4e 0x9dc112820b0296 0xf7c1ec83b5089a)))))) (q (q (q (q (q (w 0x1784139843b0c8e 0x116c24384d10466 0x18a213bc185001a 0x1a9c2e585dd081e) (w 0xf7c409443b88b6 0x121c13b843b0c8e 0x6141c7800d08b6 0xf043a58434801b)) (q (w 0x7f4051836f0776 0xe8427387bd0f92 0x13ec2934277899e 0x114213bc27304ee) (w 0xed436e843b902e 0x9de353827304ee 0x9dc1a684cf0741 0x6143558185001a))) (q (q (w 0xca13bc6130d4e 0xe6c0c28277071e 0xce0c2838f04ee 0x52c390871f0fdd) (w 0x139c1da875f02ba 0x1a9c3a484cf0742 0xa8e151852684ef 0x1aac0c2827304ee)) (q (w 0xe3c40986a7030a 0x52a13bc033001a 0xe6e2e887490f96 0x612273c6570c8d) (w 0x9dc019800d0736 0xcc13b86430cb6 0xdba019c00d071e 0xeec15e834d051e)))) (q (q (q (w 0x18a41da830f07b2 0xc4412f814b098e 0x116c26884870bc2 0x614139800d0066) (w 0xce11982aa801b 0x113a006c61d0019 0x1d42db418586c2 0x15142db852a84ef)) (q (w 0x6240a5428f80ea 0x46c3fa828703e2 0xe6e33385d68623 0xe0a263c0c10ded) (w 0x1b0a27dc689099e 0x424004458b82be 0x42e1cd810b0b6f 0xe3c28f439b8b16))) (q (q (w 0xe8c00685370736 0x58406a81e08737 0xe9402685b68a3f 0x174628f85b78ee2) (w 0xddc19182050ad1 0xeac0e681cb06e6 0x154c29685c10752 0x13ec29385370ba2)) (q (w 0x341c785550a86 0x72e403839b0746 0x4bc06180c50001 0x53c03a806d0dee) (w 0x7c40a54001822a 0xe942d6406d89aa 0x1b415782ab0236 0x201a036c6b50026))))) (q (q (q (q (w 0xc4415741cd89f6 0x14dc40386b500da 0x7341d181cb001a 0x72e1b581e080db) (w 0x18da0e6c1550fe5 0x1024216439b83a6 0x7fe0ff814a89f7 0x174629884c70a25)) (q (w 0x184a30ec11b055d 0x98c2f8406d80da 0x18de0ca80088be3 0x167e18783030b3d) (w 0x1b4c03b87fd0871 0x70c0e281530012 0xaba321c2430296 0xd643d246898fea))) (q (q (w 0x9dc29846c3869a 0x18ec2e242778aae 0x17840fd83110296 0xd6c1ac869f089e) (w 0x167c1cf8383069a 0x17843c24311832e 0xd6e1a683590d3e 0x133c368c64b0a79)) (q (w 0x19b630e866c8da7 0xd341ac869f1001 0x1eea34fc4cf073e 0xe2e336869f0716) (w 0x1432321c1970c85 0x7ec32180130d62 0xd6422781dd03e2 0x14b4267839f069a)))) (q (q (q (w 0x150c11e88130e82 0x3429b806d071e 0x1ac2321c5530a5a 0x17c4155850d0466) (w 0x113c0ee81f10296 0x19b41cf834d06b2 0x190c409852d099e 0x14dc03683a3071e)) (q (w 0x42934643801a 0x4a000c5370b3e 0xe7c1c1835b0622 0xe8c3a0854b0002) (w 0x14b4006853700da 0xe2c2a740018c86 0xe3c32180010c96 0x3429b806d0746))) (q (q (w 0x192c267854e8003 0x4361839f071e 0x14da000c00d0a6e 0xe3c369406d801a) (w 0x103c3684311801a 0xc441d08359093e 0x15ea188c001071e 0xf5c2c0438b8092)) (q (w 0x1ef40f886a10296 0xe3c26783a106b2 0xe3c409806d0002 0xc24353803c86b3) (w 0xd641da865d0742 0xd661c788130002 0x1aaa1cfc5cb0001 0xd6430980010d4e))))))))) (q (q (q (q (q (q (q (q (w 0x624390829c86b3 0xf541ee84670296 0x42c0af86eb0ef2 0x73c3ee84fc853b) (w 0x4c32d86b70552 0x16020e7c29d0a4e 0xe3c2ea814b07c6 0x73c40983b50cca)) (q (w 0x1b41ac80010c8e 0x131c28641cf871e 0x149c009829d8a5a 0x4c32b865a8747) (w 0x191c1c781cf0eda 0x150c000835900da 0xd0422385a6839f 0xf7603a831c86b3))) (q (q (w 0x22415f81c70a4e 0x5d421c83c70642 0x1ef40f8814b07ae 0x16b409d84cf0742) (w 0xe3c32d82af0556 0x119e000806d039e 0xe84184803d0cb5 0xe3c23383b50cba)) (q (w 0x138a01ec6a70002 0xf400982ab0dfa 0x13d201ec06d039e 0xf41c782af026e) (w 0x73c01e832f039e 0xd0437f8734807b 0xa142d3838d0b5e 0xccc04643098f7a)))) (q (q (q (w 0x10c2018047061e 0x1a9c143804f021a 0x11141fd849e809f 0xc0c18783fe88cf) (w 0x13a271c65d0742 0x4ec37a82ab02f6 0x7ec157844508ce 0x138c353830903e2)) (q (w 0xe7c355876d0026 0x403681cf0d4e 0xfec3ec404f807a 0x5e401343098cca) (w 0x112c1b0836b05d2 0x1f4233862d0936 0x46c09b8287066e 0x52c15782c7005e))) (q (q (w 0xe7434481f10af6 0x1db433484e70c8e 0x73c01e804f0106 0xd6a01ec00100da) (w 0x13e22d86e906a6 0x178403ec6fd0295 0x13c1c384690026 0x401e845b00da)) (q (w 0x16242d780d6809f 0x1a9c37485dd069a 0x99c38982870dae 0xe0c26885e104be) (w 0x13c3c8849f061e 0x401e845b00da 0x176c37d8012809f 0xf641ef8743076a))))) (q (q (q (q (w 0x20e22d8383090e 0x105c1fd870b0295 0xb941f280830de6 0x20e323845b073a) (w 0x97c389861d050d 0x191c17283e50106 0xf422d804f0c52 0x1dc201ec00100da)) (q (w 0x13ca027c3a5009a 0x34c086408383ee 0x1e8402785d70106 0xe84187851f0ca2) (w 0x13c08640838d86 0x20c1da87d5074a 0x1b0c00083a1099e 0x1762041c03d00da))) (q (q (w 0x1c3c3ba819f0026 0x20c2db8771009e 0x20e01e806d03ee 0x208dc00d0622) (w 0x46c32386d10cae 0x20c000800d071e 0x7840ab84588237 0x1e840cd814b0d16)) (q (w 0xc3c181859f0806 0x1a6c36185cb0742 0x9c20e7c001007a 0x78405481570612) (w 0x16dc3b880d50eea 0x4041811b039e 0xc7c2fe4083807a 0xe3c006803d0106)))) (q (q (q (w 0xf041c6836e801b 0x1f543438253076a 0x169c1ac877d01a6 0x1b0c0fb86e90d4e) (w 0x7dc00080830d12 0x1a62054c03d001a 0x1a6c0e787f50e5e 0x20c00681f70152)) (q (w 0x13c004400d807a 0x116c3d283410a3e 0x1e0c1b184d0809f 0x1e9402783b50d36) (w 0x1b422d86f103ee 0x6000803d001a 0x36118870f0eb1 0x88a01ec1c50a4d))) (q (q (w 0x11742f0404f829e 0x20e00f816880db 0x712054c1690ea9 0x1c12069c1c305ce) (w 0xde426c411b87f6 0x84c135414f86ea 0x93c398848a839f 0x7b60f6877284cf)) (q (w 0xb96046805b0279 0x123424583df0975 0xc26180833285cf 0x12c2187c0bd0961) (w 0xc6c3d783118082 0x1abc1aa431f8756 0xf8412c82b5086a 0x5bc36f42b5828a)))))) (q (q (q (q (q (w 0x6ec04c803f0022 0x80c098812f037a 0xfe17280908023 0x461548011054d) (w 0x2f406e80970259 0x5be02e8566812f 0x24a0ddc0070ead 0x45a073c12101ce)) (q (w 0xc0c17842038712 0xc0e37281c485cb 0x14da1a6c6b7094d 0xc0431643538bca) (w 0xb94251430187fe 0x103c2e183ff00a2 0x9640a8871c80a3 0xd662bc82a885cb))) (q (q (w 0x242015c02b0125 0x1232048c0790052 0x12520e7c487039e 0x20c0e1435b8812) (w 0x26c0f44083838a 0xa9410e82210536 0x26e15481d703aa 0x10e20eac3cd0c79)) (q (w 0x81c2d941d78cf2 0x3740b9800b0352 0x4c406f82a9012e 0x25e1d986ca8017) (w 0xa0a005c00b0549 0x19c09840dd8312 0x7a60f1827e81bf 0x81e15581890f45)))) (q (q (q (w 0x8e414687d3025d 0xaa415380c5046a 0xa2c25542358262 0x9ee09587c704f6) (w 0x4b410f87b90fd1 0x1bc03981df04f6 0xaa411a828d0472 0x21c07a41df854e)) (q (w 0x7436d423581ee 0x2ec0984239808e 0xc02141c06704f7 0x3540fa429b8b56) (w 0x65411481c881ab 0x35606a823901aa 0x149a0fac34f0685 0x2ec37b40d581aa))) (q (q (w 0x122a06ac0d50473 0x2044143434f8c36 0xd2c0fa848a86c7 0xc26170830883eb) (w 0xd2e0cd85bb050d 0x94412582070295 0x92e1d883f4840f 0x81e15582070545)) (q (w 0x1d241c4c00108d5 0xeb21cfc49f0946 0x1dec29e43a188da 0xd2408043d98a72) (w 0xbec23e812f05aa 0xe84324847f0752 0x94c0e2806707b2 0x10743d381af0466))))) (q (q (q (q (w 0xe7c203874d0556 0x1482080c48f040e 0xb5603386cd072e 0xb54281832d0741) (w 0x10740d7855b038a 0xaac12982070a7e 0xe2424f41018202 0x1d3408084a30292)) (q (w 0x544128871c8203 0x1c6c129863e840f 0x153c23681be84a3 0x1c741f6823304a6) (w 0x154216ac54b0e42 0x101c1da84550afe 0x6fc2a787530486 0x8cc129822508da))) (q (q (w 0xaac128854b0aaa 0x154c103825105aa 0x1b3434241bf8202 0x6fc15582530e22) (w 0x52a080c6710202 0xa8c3a48101040e 0x1d43fc85268203 0x6242ef41bf80ce)) (q (w 0x5443914207838a 0x35411742438296 0x12fc32540d58456 0x96406a4251864e) (w 0x934064415782ae 0x94e13284cc8193 0xd2055c0ab102d 0x104c2c340358572)))) (q (q (q (w 0x51412942a3831a 0xd6198803484a7 0x128a16ac2b707cd 0x4cc04542fb8e26) (w 0x1742b380f28117 0xa4142808b023a 0x17ec03384fd0266 0x8ba08ec0cf025e)) (q (w 0x1d74293432d86da 0x14da198c06700ea 0x50409143498f12 0x1ae035854c8713) (w 0x171a1cbc78b0a6d 0x16fc0e2439f8b7e 0x1bac3db800887b3 0x103e2f483b30682))) (q (q (w 0xc121cfc39f0e2d 0x15940cc85a10e56 0xc641a083690012 0x1bac0a4846508c6) (w 0xf5c36343198766 0x1d1222ac6f90296 0x1db4383809709e2 0x11540a58737031a)) (q (w 0x46c21a44598766 0x10dc3a884028237 0xa8e209818d0546 0x106c2bd87bd0579) (w 0xb14164874b0092 0x16940aa84350d6a 0x10a4316440387ae 0x1044180843688cb))))))) (q (q (q (q (q (q (w 0x69c19083dc88cf 0x52c1eb8565057e 0x18b422a84130a4e 0x1d417f43dd8576) (w 0x6c01f81d305ff 0x4c293810104aa 0x16fc1a5845903fa 0xdb41788145000e)) (q (w 0x15b431c84290666 0xd1c27582b907ba 0x74e15d862d0cba 0xdbc178c2390a4d) (w 0xc2df82cb038a 0x197421481af0d96 0x74c15d862d067e 0xdba1eec65f0572))) (q (q (w 0x10a600182cb0472 0x10a40ce44558d96 0xdba214c1b508aa 0x1c7400482270042) (w 0x149c0a8877f038e 0x2ac19f81f70852 0x197c15c84eb03a6 0x18b41ee84130296)) (q (w 0x30429642bb8576 0xe7c1d143dd8a1a 0x74c05582bb0dba 0xcfc275865f0572) (w 0x154c2dc852c83a7 0x940e342bb8a1a 0x33c1b784298042 0x11660ca86fa88ab)))) (q (q (q (w 0x2ac00984550012 0x114c1a386dd0576 0x13ac055833f0896 0x11f2243c65f0572) (w 0x143423685430492 0x10a4165449b8aa6 0x126c00980d106de 0x197c15c84870202)) (q (w 0xcfc2258453068e 0x57402480088853 0x4c37587d5090f 0x5f4136449b8852) (w 0xf140e3807b046a 0x19ac26987ce84db 0x1a5c2a184a78aaa 0xdc09987110977))) (q (q (w 0x55438080f701ea 0x1b7400380a304da 0xae400986eb0936 0xd1c27581dd0cbe) (w 0x197419f844b06ba 0x16c093426d8852 0x114c1a382ba86bb 0x9b419f849b8896)) (q (w 0x43c0218128897f 0x1af429b40438226 0x43e12a85550a1a 0x43c29386eb090d) (w 0x9b425f87d50aa6 0x9b621483470cba 0xcfc13681010935 0x1c4c21a8818890f))))) (q (q (q (q (w 0x1ec0e381c5077e 0x1c440a2801308de 0x68436a446f865e 0x121c009846f0296) (w 0x1400380a306de 0x197c13681010dba 0x74c19f84eb0cba 0x11642bd41d38852)) (q (w 0x13ac0e984290dd6 0xd8e0c7836284db 0x7dc13680130575 0xd1c225845303a6) (w 0x1f20e9c33f09d6 0xda41e486e702aa 0x9b60fb81d309ae 0x52a15dc1550715))) (q (q (w 0xcfe3b2841b0926 0x111c16284ed06dd 0xd1e00084a1057a 0x14c2214c23f08f9) (w 0x11be1bd84290cfa 0x121e23784c70a65 0x114c286846f0aa5 0xadc2b683690896)) (q (w 0x7ec0fb80d7068e 0x193c19f82bc88df 0x9b40e9800108de 0x112c240836e84db) (w 0x52c37e86e6867f 0x149a237c1f70c22 0xd8e1df84c306c6 0x11bc1b186fd0ce5)))) (q (q (q (w 0x9b4308814b0af6 0x1bf4009426d83ee 0x4c15d826d0296 0x304167426d84da) (w 0x7dc29683c9029a 0x1bac00982c90a1a 0x1a542a7426d84da 0xaee2a683cb0aaa)) (q (w 0xaea167c7670945 0x11441b483c307a6 0x25a15dc001059e 0x11c415d85bb0322) (w 0x5e40a58285059e 0x11341b483c30792 0x74c000826d08a2 0x1b9c0c5863a84db))) (q (q (w 0x71215dc60f0226 0x10ac2a7404b8096 0xcdc18a84070fda 0x1b9c025805300ee) (w 0x52c1e5800300b2 0x12e1e483c302f2 0x22029c3dd0261 0xaec37585f70096)) (q (w 0xdac2268483045a 0xf4c0e98655057a 0xf241e181790296 0x9b4228834106d2) (w 0xa74293404b8002 0x8b402583a280b3 0xf0c1b5844d0906 0x9c2025c45106d2)))))) (q (q (q (q (q (w 0x4042ca822d0026 0xdcc20585688577 0xc9c1e88607046e 0x14b42a7847b08f2) (w 0xf542a682378aa6 0xaf21b1c3cb059a 0x52c0d183630dda 0xda41e483c302f2)) (q (w 0xf0c1e481790576 0x1d1427b836b06d2 0xf240bc814b0096 0x11341b484530786) (w 0x12e0e9800108a2 0x50215dc1270a09 0x49c0948047011a 0x6c4218851906c7))) (q (q (w 0xf4608080130002 0xf44093804d0365 0x1aec28c80570002 0x58400481d3016e) (w 0x57400981590296 0xf0c1a081fd0792 0x586136804b06d2 0x10841f78229068d)) (q (w 0x116c2518145083a 0x120c19643d18002 0x1232196c3c50792 0xf0a1eac365077e) (w 0x8941ea83c3867e 0xcb6225832d0452 0x2740ac8781045d 0xcb423883d10296)))) (q (q (q (w 0x584225804b03a6 0x149c243850c813b 0x128a196c1a10daa 0x5fc07b832d0f66) (w 0x116c229814b07ae 0x139415e86ed078a 0x5f4376814a82ff 0xf2415e836502fe)) (q (w 0x74c00084e5078a 0x1b74051809f000e 0x112c025826d013a 0x193c401417f82c2) (w 0x67404b832c8793 0xcb60a281550026 0xcb40a586ed068d 0x422d817f0792))) (q (q (w 0x1c225845303a6 0x58404e86dd0146 0xe5a0bfc04b04da 0x2140d9432d80ce) (w 0x14da042c07b0382 0x1e2413f41b384f2 0x60c0d681270a6e 0x2160008085038a)) (q (w 0x6c40e281270659 0x9ac15780850e26 0xa92042c1630002 0x58e29b854309a6) (w 0x58c030c061024d 0x8cc00080850d02 0x7060c68096810b 0xd941df808507a9))))) (q (q (q (q (w 0x14dc2698542810b 0xabc09081b304d7 0xc540e180890306 0x1c840e3807b00be) (w 0x141202fc2f30002 0x402f852700c2 0xe401f839a80bf 0x4c29380810556)) (q (w 0x25c0e083090306 0xf4c241805f0c42 0xaf41e18085078a 0x135c30886550296) (w 0x15c404f80a302fe 0x27436e8005000e 0x12c0ee81610896 0x18b201cc1d304da))) (q (q (w 0xc6a01fc05d0dde 0x12e2a7832705de 0x1760a5818d0105 0x17e318872d0171) (w 0x17435180670095 0x12e01c83cb0746 0x206189830707fd 0x2161b8862f0759)) (q (w 0xd0421d4089891a 0x44c0938676812f 0xadc0408097016e 0x1214134862f08ca) (w 0x51418281990112 0x74c000839f00ba 0x9da044c69d0072 0x8cc132828f0aea)))) (q (q (q (w 0x25e0a283050306 0x189a04ec4f10339 0x7ec14080b7024e 0xdc41b08451013a) (w 0x11940408097091a 0x74c0008145060a 0x22429380130072 0x153c03a85ec812f)) (q (w 0x1a941758527013b 0x2e60a581910326 0x2e420282eb0139 0x12c0448527012e) (w 0x226388865a8097 0x2dc2328081024e 0x1b2c00981910502 0xa641a0834b073e))) (q (q (w 0x12c3a2847109ae 0x52a025c1d30002 0x18540c8809782ae 0x7dc30286cb0012) (w 0x23c1cd409d8696 0x16ec2df8127027a 0xa6c232819d0102 0x2dc08085270002)) (q (w 0x12c3ea809d0026 0x2060c181d30072 0x4f415b86010735 0x44c09383010c5a) (w 0x5140c981ad035e 0x149c00081830102 0x27400980b70202 0x74c01c804b0faa)))))))) (q (q (q (q (q (q (q (w 0x101c216854e8103 0x149c12a80810802 0x1d740a540818096 0x12c1cb80670a52) (w 0x44a04ec081073e 0xfc09340b98b76 0x2dc04e81230282 0x1f5405c81d30002)) (q (w 0x12c0808081073e 0x6341ec86ca807f 0xfc06887870296 0x19da01fc04b0102) (w 0xba40a083210f2e 0xe0c01782c7006a 0x1405b8253057a 0xf840e980130002))) (q (q (w 0x119c31684130296 0x7ec228402f807e 0xd4342404b8682 0xaf426b82c706c2) (w 0x6740258009005e 0x104c0a581d30d96 0xfc00984670c5a 0x2062d18504805f)) (q (w 0x40cd80450575 0x1c05b85bb0a4e 0xbe0e9802f0026 0x10e419080750635) (w 0x74c15e83e30a4e 0x119c31684130296 0xbc20282eb007e 0x183c2de8676805f)))) (q (q (q (w 0x1ec0318141000a 0xc8433c8199038e 0x12343f3870502ea 0xf8c2d4820304a6) (w 0x74c14c82bd08e2 0x104c0a5802f073e 0x11601f84670c5a 0x2412b80790d09)) (q (w 0x1dfc3ea82b50e3a 0xbc0228151038e 0x119c31684130296 0x5f43f8402f807e) (w 0x1cf426b836b084e 0x1bdc293403f828a 0x18e12182f0808b 0xbc0a2866f045e))) (q (q (w 0x1d8c1218590813b 0x2e60a2823304b2 0x1d42a781d10379 0x5340a8852704aa) (w 0x4860e9802f007e 0x2720abc1cb0bc5 0x4841b58451044e 0x27405c822e813b)) (q (w 0xbc0e9803f0242 0x15c16b8362807f 0xaf204ec0090596 0x27430782c700c2) (w 0x2dc08080390002 0xfc00d87d503a6 0x121412d816306de 0x74c22584d70296))))) (q (q (q (q (w 0x8cc0ab803f0202 0xe241cb401b845e 0x24089806700f2 0x4040008049038e) (w 0x74c12d80b70b22 0x55c11782330faa 0x276174856e80c3 0x6840d68015066e)) (q (w 0x1d2c179800900f2 0x4c02481c70386 0xda4030827107d2 0x74c000801b06c2) (w 0x1f54080802f0072 0x6e1178157007e 0x9c41f6874b0025 0x2e6093839680c3))) (q (q (w 0x70c0898067035a 0x48a090c049038e 0x1d41cb81618086 0x48429387290282) (w 0x52c030825b016e 0xe40e980010036 0xfc08087d5005e 0x44a00dc22f02ae)) (q (w 0x7240224047808e 0x49c089804d008e 0x5040898122809b 0x13402bc05b00ae) (w 0x2ec0ab81010002 0xfc0a587d5016e 0xd4c00d80d103a6 0x6e0ab801b0176)))) (q (q (q (w 0x136114836b08a1 0x14640ad81110011 0x6c01f87d50296 0x153a030c39700ce) (w 0x1252088c54b03aa 0xeb4152812188ea 0x150c2c283290522 0x55e2a9853709fa)) (q (w 0xeb415284070241 0xfa419482910db2 0x14dc0a584fd0a86 0x15542a681570aa6) (w 0x165c2fa81c500ee 0xe42268009044a 0xfc08087d5005e 0x48600d801302b6))) (q (q (w 0x163c22387e506dd 0x11c412d84c1070e 0x74c009815b0242 0x48600d804d0072) (w 0x714093818b0225 0x55e03b80088227 0x5040ab80570225 0x40402b815b0252)) (q (w 0x59c30781268253 0x40a580570252 0x6c01f81010072 0x74c09080b700c2) (w 0xb0c29340578faa 0x243b8815b0306 0x59a030c14d03fe 0x18408685af0f62)))))) (q (q (q (q (q (w 0x6c02b81f7074a 0x6e01c87d5007e 0xc8419b808b0ced 0x20c0d781ad013a) (w 0xfe0a281cf028a 0xcdc01f86cd0ced 0x6bc0d6809d0642 0x51400083030106)) (q (w 0x2dc08984dc807f 0x20c0d6808d0002 0xd8401f861f05c2 0xa6423880050dba) (w 0x9400182f30dfa 0x7c0e9802f02ca 0xe400d81690032 0xe4c2544057828a))) (q (q (w 0xeac1d683450aaa 0x15c030c0d90fda 0x11cc04181ad011a 0xfc30f82e1059a) (w 0x11c400286dd06c2 0xc17986fd0532 0x5a400c801f004a 0xbc00d814502ca)) (q (w 0x18202bc1d30072 0x6c14c847108e6 0x19da030c2cd03a6 0x1400080b70226) (w 0x107c19081c5035a 0x1bf414c847100ae 0x5140b28169003e 0x22e0e9801b0072)))) (q (q (q (w 0x2761dc82d10951 0xeac1d683450a96 0x22c06c81138796 0xb9c20f82f50642) (w 0x11cc01f848300ae 0xa6436e847106c2 0x7c01282f30dfa 0x5a400180050032)) (q (w 0xe40e9814d02ca 0x7e0a2801b005e 0xfaa012c4730225 0xfe01c814500c2) (w 0x153c28b863d0a21 0x1e7c1a0833e80af 0x71c03b80790e06 0xb6c02b8013007e))) (q (q (w 0x514017803907d6 0x6c14c8471003e 0x163201fc3cb03a6 0x14b429b85430436) (w 0xbd401285550262 0xf7c15e84b90556 0x120c00f8039007e 0x74c00d829908e2)) (q (w 0xfe25c8052804b 0x6c00f802501b2 0x15e2b88046804b 0x18600f84b9072d) (w 0xa642388433007d 0xfe00f81d30036 0x22e002800700f5 0x44e0a08123016e))))) (q (q (q (q (w 0xd04093809f08a1 0x402d807902ae 0x1fbc3f6412180ae 0x38c2c780250642) (w 0x70c0d68125024e 0x71c02b81210226 0x11c400f802f0002 0x1840e9801b0532)) (q (w 0x27c396401f807e 0x15c402140b7816e 0x18400081410246 0x7c00980b7007e) (w 0xc9c012404383a6 0x1b741b081cf0a9e 0x4c01f81450ae2 0xa642388729003e))) (q (q (w 0x49c021801b03a6 0x4c05b804300b6 0x74c0008061003e 0x5041ae813c803f) (w 0x4ec3948812804b 0x6b413781270e22 0x401282870556 0x2dc00f81450036)) (q (w 0xac15e402583a6 0xc8421b83150fda 0x63c00482f30756 0x17143888287035a) (w 0xbc0008107004a 0x74c05b801f0096 0x3f40df812e804b 0x20a012c01f004a)))) (q (q (q (w 0x7c01280130312 0x7e00d8039028a 0xb442a582c1063d 0x18243fb831d0132) (w 0x3ac27e80690bf6 0xae01c80258aaa 0x71c02480790011 0x12c0158013007f)) (q (w 0x12c01f80588057 0xe4012801b0056 0xae0ba82aa804b 0x26c088823b0951) (w 0x19f41938695079e 0xe4c2a5852d0a86 0x192c2a685550722 0x5e4213802b0a9e))) (q (q (w 0x52c0a68273087a 0x6c0178039004a 0xcac2a54025803e 0x14dc14a82930ad2) (w 0xe441c9840906b6 0x5ac2aa864b0a9a 0x52a015c14b0a9e 0x114c238802b0e7a)) (q (w 0x6c00f80250532 0x6e01c81d3005e 0x71406981d70115 0x1e00381a1003f) (w 0xd143e382ed0959 0x1fec1fb80258c16 0x19e420383ab075a 0x5e421c84350642))))))) (q (q (q (q (q (q (w 0x60c0d0803b0092 0xeb4012831a8057 0x1dc19087fb0756 0x2403384390076) (w 0x70c0e280d302a6 0x143400980070056 0x153429685530b72 0xa6422d81d30296)) (q (w 0x43b280390036 0x12741f640078036 0xe40008145083a 0x19e440640258036) (w 0x4040402b857a 0x52c01580130202 0x149c05b84a30836 0x74c00082430026))) (q (q (w 0x172400380250036 0x1282003c01b0002 0xbe00d80258002 0xfe00980d10f0d) (w 0xbfc021c1d10a9d 0x514121852704aa 0x1860a2800700c6 0x59c05b860f0575)) (q (w 0x74c0e280130a4e 0x128c0d887130072 0x6c03080010296 0x74c05b80b880c7) (w 0x40a584a30362 0x15c033801b00c2 0x150c0ec83588103 0x154c27e83270cfa)))) (q (q (q (w 0x40409281330a9e 0x15c04083970002 0x52c25181b100ce 0x6c00380610f9a) (w 0x4c3f140578002 0x40402b81c500c6 0x1f340a584a30e26 0x15e00d80610002)) (q (w 0x2ec026874b0089 0x6c00084a300ae 0x11f42b0847a809b 0xd3402bc54f0aa6) (w 0x116c01c845300c3 0x134003801b0532 0x6ac11b840c80c7 0x192c1938607085e))) (q (q (w 0x15640db809c8103 0x204168860b063a 0xc9c303842f05fa 0x266325867d068a) (w 0x19f404c84770aa5 0x151c11e855a8133 0x26604c809b8a62 0x153c2a9876b0a95)) (q (w 0x18c06c8099013b 0x116c01c8453091e 0x1c00d804d0532 0x18c019809c80c7) (w 0xa64229845b0072 0x1e00d8007009a 0x4c13187070295 0x114c155823300ae))))) (q (q (q (q (w 0xe400d80070532 0xddc1b980808067 0x1362a2867d079a 0x19f41bb837304a1) (w 0x26c026823d0a5e 0xfc4247809d0aa6 0x6c019829908a6 0x153a019c039000e)) (q (w 0x149433e404d8ef6 0x9242ff40578aae 0x154c026805680c7 0x101c20b814b007e) (w 0xcc34980510c5a 0x1c02880390002 0x6c00386f30036 0xce00087cc800f))) (q (q (w 0x18cc28a404d8036 0x15e299855b0a92 0x4fa040c63b0511 0xb401380f300f2) (w 0x2040ca800902a6 0x1c02581d300be 0xbc223836906d6 0x19c09740818026)) (q (w 0x54c01680fd004e 0xdac040810b050a 0x111c003801306d2 0x17c42d34081805e) (w 0x111c003804b0102 0x17fc2a34081805e 0x2662a285490a16 0x168a04dc3dd0259)))) (q (q (q (w 0x51420d82bd006a 0x2761bd867c806b 0x26e14280fd0135 0x1492075c23f0bfd) (w 0x140a085c47d0ed6 0x11f2085c10b0bf6 0x42e085855b0ac6 0x111c00380810135)) (q (w 0x15ac0f04081805e 0xdac01784470102 0xb5c19a402f800e 0x10d421c841b0cf2) (w 0xaf418584a28103 0x11541c5409b85ae 0x44622880070026 0xb2c15b834b0849))) (q (q (w 0x3f408541138006 0x26c088808d050e 0x13401c81d30002 0x6c119844b08a6) (w 0xc4c20a819f000e 0xb1c01082bd038e 0x74c04081130af6 0x6c00384510072)) (q (w 0x8cc10f852c8137 0x178c22881dd0176 0x128c04d836f000e 0x40ba817d02f6) (w 0x26e01781450036 0x42e228857b000d 0xbc00980cf08b2 0xb5421240cf800e)))))) (q (q (w 0x67c143875b006a 0x1ac42894035828a 0x14404c85750a62 0xd3429384a3006a) (w 0x415581c70302 0x13422881dd0036 0x2dc1b6809b0072 0x74011800303a6)) (w 0x178c06780d7002e 0xe003804b005e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1990877),(1,8966135552097964597399),(3,133605830901940),(5,3246919721736663646218),(6,824256600089084042),(7,1468229558985113672),(8,35737349513230),(9,1425561),(13,138554774405300),(15,72846267088918502475907219),(18,16980541683),(21,1085484072120426641),(23,8966135552100045062313),(25,16980582643),(28,133606166773940),(30,11409670190),(31,12282306713),(33,131945757810735),(34,1425430),(35,102264984453263),(36,11745411211),(37,133605830910099),(38,136905506963636),(39,463901001544753174),(41,12215058446),(43,74962256118053583631351855),(44,12215238808),(46,8671005642625423630504),(47,74055672586945935891988629),(48,74962256289195869043097716),(49,544997684231544857),(53,1053947875585122351),(54,1121529912375287977),(56,842274297670418578),(62,102816418226344),(63,134156727574675),(64,1139543212446875847),(65,1035927981598785704),(66,1966297),(68,1135043461646614680),(69,9866182799),(72,7674633752569162375303),(75,9187320822455069933703),(77,8966135552098300231849),(78,8121098265),(82,116010826260627),(84,8486322025257118072966),(85,1035946674974253203),(90,138548129792092),(92,8117405146635222220814),(99,133602945179801),(100,100617461899411),(105,1049465169229766826),(106,102816686727334),(110,102816284008621),(111,1171478),(115,4462667441650463633521819805425804),(117,544997684231462937),(128,1581239),(131,130304678666394),(133,8966135548799429460102),(135,9297996783295820406831),(137,594282856198314895566318174347),(139,1121528812863299737),(141,72846451646455971801587881),(142,6899884010622975795226),(143,5792971277609987088524),(161,222104838832168),(167,224306345377817),(171,788210208870621318),(176,8117405149934361149586),(183,977367441071022221),(194,134156727820466),(195,90068884541281916531621932),(210,100617059385513),(211,132506654998697),(219,3288653839),(220,6899906536868456636566),(221,11745321099),(230,1121523314097250473),(233,133605831123124),(237,33851841631294956146851856),(239,35738087776304),(240,1094477526070509718),(244,517946396431958042),(246,101167352160403),(249,1099011913835520147),(250,1121529362283692178),(255,842272097640358027),(258,68725651284021),(259,1121502422638125198),(268,132506923409553),(282,65288783350142316842197135),(284,1237039),(289,8633913996644156039340),(291,842273747377537158),(293,517973337956999210),(297,136905372475561),(298,12281446447),(307,1121515066753458342),(309,1135012671697158205),(317,1237006),(318,139102986346675),(321,1237135),(331,68723436568605),(334,12215058479),(336,66524816048183),(337,132506923163821),(344,136902150979737),(345,106115221364881),(359,1139531664554606765),(364,7416487435122425118868),(369,1085459878837821574),(370,136901480013993),(379,94012204007450),(381,1139531664084787368),(390,51989713904173907562283144),(391,1841985993033465862),(392,1842013481092661254),(396,74962440815207044082999471),(406,12483526799),(407,12953297049),(408,15772000271),(412,14295900304),(420,12483526683),(422,1116998272919207993),(423,136905573728348),(425,12483526678),(426,9298280541963551178924),(427,455616342022563348727372857480),(449,16711885004),(459,12483526670),(460,4575211411229903487004),(463,129207784399023),(464,16644243536),(465,1491118),(494,12215058455),(498,136905573867689),(502,1117025214578606248),(505,58830449516621),(513,8966203115991402406057),(519,1099011915513651375),(531,1135039612953886892),(532,544999332492271641),(537,16711688345),(555,544998782736703544),(556,12550791307),(564,1139547609419391129),(565,1117027414004564148),(566,16644243545),(587,1747432393037717551),(590,1139547611231781084),(594,213856219643910),(595,9297996768450332819521),(597,213308745809960),(598,213310893555784),(599,222652312666118),(600,224851335921670),(601,9187573055923462799573),(603,1094493469995614355),(605,76171477085575591450345522),(606,12953395353),(608,136901480038553),(612,6899915550115495256198),(617,1134992872366907451),(618,1053945129088696492),(620,224306009833544),(628,828762948495417479),(631,76171477315273469722001586),(635,139103993299117),(636,12415672380),(637,563012083009462319),(644,1116994972370542650),(652,12483674268),(657,116560246309013),(660,100617059377294),(689,1117024659184681049),(691,14564294809),(692,3099395317540793450536),(697,76473524293741835720483018),(699,828762947153240211),(701,1094477525801844870),(702,544971292731129894),(705,1085495068981780614),(709,127005338247303),(710,68723839295544),(711,136904768422041),(713,127005875364010),(714,1040432131183337622),(715,136905573728409),(716,9187573042176412975271),(717,12550815883),(718,129205167055014),(723,102816283852946),(724,16175014089),(728,102816753819802),(730,66528238567449),(736,66524816007216),(740,16980344949),(742,1117027414004408500),(743,517946946456313882),(744,1080963976328511535),(745,463901551636135983),(748,1116998273120706712),(752,136905573990569),(753,1094498968359362743),(755,563016481593032760),(757,134702188298408),(759,136905372786896),(761,8892267458776856535065),(764,134702725243019),(765,213009),(769,385050),(772,180241),(773,991305),(774,8120926233),(779,1139547609419407541),(780,12953296912),(781,1777756),(785,1121529911972389045),(786,1135043455740772441),(789,136901614207129),(791,1966161),(794,16107307096),(795,842269349062525062),(797,96218677207186),(799,16644243548),(800,68723839295536),(802,138551418298461),(806,16913367196),(809,1103484724587069594),(812,824258249557745814),(816,1139531660124684344),(817,7969714102104837218440),(819,102816082534539),(826,8929061901822569136274),(827,16912711760),(829,1139541013624946888),(830,925784),(831,1777777),(833,139104932823221),(834,16644243600),(837,12282159242),(838,1121529912375042229),(839,102816619602074),(840,1269782),(849,128104850071694),(852,1269774),(854,1139547609419415733),(856,30790016974873),(857,102816082509963),(858,1135039612953878697),(860,1058448728716075162),(863,224854087524358),(864,35738087759897),(866,129205167055002),(868,1058470170870497418),(870,12953297041),(871,990879889489027212),(880,563012080190840849),(881,1040432681274695830),(891,385046),(893,12550791338),(894,12550791341),(898,101716571013289),(900,102816082665626),(902,139104396075240),(904,16912711773),(905,130304208887976),(906,96218610016391),(908,11745288327),(909,127005942538415),(910,101167352111270),(912,130303873360038),(914,1053944579802652841),(915,136905372827879),(916,1121528812594897041),(921,6863017558368784269427),(922,8486475166888049688710),(924,7969822195093433688199),(925,129758144094347),(927,8634098642579275219111),(931,73146875099735434166681735),(935,11744370703),(944,101167352135833),(948,842273747646120104),(949,544999334170386488),(950,15772115119),(951,1841985993033531402),(955,6899911046515666509959),(956,1053969871388590215),(964,10469466139),(966,1139547611231748280),(967,126451555590243),(969,133603012305043),(970,129204361502859),(973,35738154885145),(974,842273745968119942),(975,10268893322),(979,1067480117562171565),(980,96218609991815),(981,8965959891371196465297),(982,94015492808778),(983,224308761436232),(986,55616380669045303061651592),(987,129207784300683),(988,213858971246598),(991,11745411087),(992,106115020071065),(993,70730683680983610035609766),(994,1121529912375124149),(998,139104933011676),(1000,810744151469572235),(1001,2176950012070290743302),(1003,139104396075216),(1005,517972787932577842),(1007,132506990354601),(1008,563012080190840879),(1010,128108541304966),(1013,261224173362364431),(1014,16107307089),(1020,102816082665614),(1021,1179670),(1023,12215058576),(1026,563016478237351991),(1028,73448995856160250357997706),(1029,9150404794861318774800),(1033,1966172),(1034,1425563),(1036,16107307100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1965475,get4 s1965475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1965475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x44c2bd80210f51 0x20200bc4a3028a 0x5c20d82bd07c6 0x6c00bc0010946) (w 0xdbc01c800708a2 0x760e9802f0006 0x8e28785d30a0d 0x8c35885b50a65)) (q (w 0x149c1558023869a 0x114c22881dd003a 0x13400385e30896 0x76017809b0072) (w 0x5a01ac021038d 0xdbc00e80130072 0x1c01784510006 0x432001c1d30036))) (q (q (w 0xd84085401788b2 0x11f433e855a803b 0x106c09f80f10466 0x54c013856700f2) (w 0xd9c1b8801d005a 0x128c026845306ca 0x112c02f80010036 0x5c143819503a6)) (q (w 0x1c025800306c2 0xa040748126802f 0xc4c1f386fb0302 0xb40a985670836) (w 0x12f400b8667003a 0x11440268039070a 0x6c251800306c2 0x109200bc0070002)))) (q (q (q (w 0x5c1c682b70b52 0x13400381d3073e 0x6c2518003028a 0x11f402b40178002) (w 0x762938013069a 0x156428a80c1009d 0xaac119847d0a66 0x7741b885a9003a)) (q (w 0x1c2f1844b08a6 0xd8422885270072 0x74c00b8013071a 0x8a001c003009a) (w 0x149c15584a108a6 0x5e0ee81f704de 0x4c00b82cf0295 0x6240fb8082802f))) (q (q (w 0xc00b814b059e 0xe400d8007009a 0x180c29340038002 0x1bf440a8286800f) (w 0xc841d040178296 0x5c0c483a28037 0x61200bc1f70296 0x374003401d890a)) (q (w 0x52c00b828501fa 0xdbc05d8352800f 0x162c1e080090682 0x7409d81c70fa2) (w 0xaac157806704de 0xed40038101072e 0x38425b40178006 0xcb415787d10012))))) (q (q (q (q (w 0x1c1e0815f0556 0x71a00ec003076a 0xe042774023865a 0x74011402786c2) (w 0x5c2198027000e 0x1b3419787fe802f 0x17200bc101002e 0xc00b801d8766)) (q (w 0x40414e40178202 0x5c00980238a4e 0xbe30d836e802f 0xed419681c70782) (w 0x28c0018449003a 0x5c080800703fa 0xe600385190e22 0x4d40d681c50045))) (q (q (w 0x1b3409181270116 0x7f4053809f0072 0x1c0a58001002e 0x3841b740178202) (w 0xaf413780ed058a 0x110c23083b50556 0x12843e684170842 0x40400b82af0946)) (q (w 0x5e001814b0002 0x7141e0828306dd 0x1c4c39084430ace 0x4c25184a10842) (w 0x4001814b076a 0x13615085528073 0x1b84148854f0e4e 0x14b429b854309fa)))) (q (q (q (w 0x6ec004404f8aaa 0x4cc02d86cf024a 0x13c2c5864d00a3 0x1441cb4057876a) (w 0x402b872102be 0x1460338013076a 0x14dc2a188050aa5 0x39424685550a5a)) (q (w 0xe5c093812501c6 0x19c028808b0c76 0x6c439081c5077a 0xed400080570e26) (w 0x1c00b80130072 0x4c00e80030296 0x8ec2c6401d8006 0x14dc2a1850d0a5a))) (q (q (w 0x1c00e80170aaa 0x154c1bd86608073 0xe43e6834d0a1a 0x760008017003a) (w 0x105c1da871b0089 0x111411680bb0946 0x43e685d90942 0x116198812e8073)) (q (w 0x131426581e7030d 0x2fc25284af092e 0xfc40d183310262 0xa443608103020a) (w 0x14dc2a180450c82 0x85c21e850d0aaa 0x1632022c3b50072 0x1460ae871d0466)))))) (q (q (q (q (q (w 0x153c394837f0965 0x14429387e100d6 0xecc29b85530a86 0x13ec2a740518aaa) (w 0x43c29340578a9a 0x14423985d90e36 0x2e201cc039008a 0x6b4164836f01d2)) (q (w 0x11c02481c30012 0x71c22481f900ce 0x40ae85950dc6 0x1cd2022c0d10026) (w 0x130423880270572 0x3441a081f9089e 0x5c00e8039008a 0x9e001814b000e))) (q (q (w 0x11e06884f90459 0xdbc15f87ed0639 0x10642b380470892 0x9c00481570e76) (w 0x70c0e2815b00ce 0xed40c682a301a2 0x7401c8013008a 0x1c001814b002e)) (q (w 0x5c2a185370522 0xed427b8555000e 0x5c00e8039008a 0xc000814b000e) (w 0x1a2c4048230800f 0x5e00381510a52 0x70c00ec3fb0945 0x1ed2013c0030002)))) (q (q (q (w 0x1161cb80398196 0x712023c5c900c1 0x11403384a307f6 0x1c540048001008e) (w 0x5d43c6870d02ee 0xc1d9802702f2 0x1db40038795002e 0x1163b68396804f)) (q (w 0x4cc367816f0cc5 0x402280530062 0x1e5438a8009002e 0x11b433e4045800e) (w 0x51401c867f0b32 0xe6003817702ea 0x1c4415b82cb005d 0xdbc16b8332805f))) (q (q (w 0xbc0328567011a 0xe4186813d0196 0x11403381c702ee 0x241a083b3028a) (w 0x1c3ca80030e2a 0x34a017c54f004e 0xe621b843907f6 0x1634065845d0699)) (q (w 0x14dc2a1836f06be 0x41d683710aaa 0xae416580b10682 0x11600387150056) (w 0x19da023c37f00d9 0xdbc05086b9008a 0x9c00483410156 0xc8438a82b90596))))) (q (q (q (q (w 0xbc10c802b0072 0x1e5400b80030766 0xdc41d64027800e 0xbc01c8321004e) (w 0x1e5400180170766 0x11c1f2867a802f 0x1c000845b093a 0x154c0ec85c0804f)) (q (w 0xae2a1852d0a9e 0x13fc280880b0ed5 0xecc2a1802b0a06 0x401384a108a6) (w 0x1b12015c0170006 0x76432085370d52 0x15542a784fd00d2 0xae00b802b0a86))) (q (q (w 0x152c28680630aa5 0xeb2017c0030766 0x150c3f6802f0ac6 0x1c015803f05ca) (w 0xfec3ef402b802e 0xbe0a881a50e3a 0x155411e858d0a6d 0xdbc2b9852d0aa6)) (q (w 0x11600083ad06e2 0x150c38c8021032e 0x1240e383fd00f6 0x2ec11140218386) (w 0x1460ee844906de 0x1ae4227836b0089 0x18ec16f852d00a2 0xfe4208801f066a)))) (q (q (q (w 0x160c2a1847107f6 0x5e40a9870d086a 0xe419c8021029a 0xecc003802b005e) (w 0xd5200bc0170006 0xc1f080270236 0x5a00fc007028a 0xbc01c801f0642)) (q (w 0xc1d980070056 0x5c00983a0802f 0x110c13d836e803f 0xe0c15e85e105ae) (w 0x10e421a841100ea 0xf8400b85270006 0x7e00f8007008e 0x5e40be8239045d))) (q (q (w 0xc8400b85270872 0xe8a00fc007003e 0x150a00fc01f002e 0x1d42a180110086) (w 0x5e00f80170a4e 0x7e25080570aa9 0x95400f84a10d69 0x78422282430a4e)) (q (w 0x5640a280010462 0x1c0018017076a 0x111400f82548043 0x5f4024822b0a4e) (w 0xdb434583c707ae 0x1c00081590042 0x7e0018017076a 0x1232010c1b500b2))))))) (q (q (q (q (q (q (w 0x9e1ed81cd06ca 0x4b410f82750a11 0x8ec06083ad054a 0xae2a7850d064e) (w 0x14cc283809d0a61 0x1c9401385430056 0xed400380210a4e 0x8600f8003002e)) (q (w 0xddc14883f30731 0x8f433e82a5068a 0x153c31785530756 0x45429b852d0a9a) (w 0x9c2a187bf072e 0x84009872502aa 0x5c1da8007075e 0xdba010c01f0006))) (q (q (w 0x6041a083bb010a 0x1e7c2c580310012 0xed400381550092 0xd5a015c003002e) (w 0x1124142402f827e 0x1ce41b780f70232 0xb4017863506e2 0xac03d808b0592)) (q (w 0x8402481c70f3e 0x1c00b83b502aa 0x1fb41d0402b8006 0x142a015c02b005b) (w 0xbe098852b0182 0x19c018c6a90509 0x843d58039838e 0x1c00b83b502aa)))) (q (q (q (w 0xc2015c02b0006 0x1243bc80670af6 0x84015817d038e 0x5c1da800702aa) (w 0x55401c402b8006 0xd942f084450042 0x1c00b83b5039a 0x42010c0030056)) (q (w 0x149c2e8802f03a2 0x1d400f80210026 0x1352008c0210a4e 0xae2508021888a) (w 0x1c00884030745 0x5c00183b5003e 0x5f400d84388023 0x4400382530556))) (q (q (w 0x5e0088007097a 0x5141da873f0f85 0x4425e80068037 0xbe1558010803f) (w 0x4017801d0e09 0xa7200ec003000e 0xbe0808527003e 0xe200ec01d0022)) (q (w 0x128401584450e7e 0x7400381450002 0x6c011402b8006 0x1c001801d0056) (w 0xba00ec01f0022 0x4400180070036 0x122401380208037 0xed40a283db04ca))))) (q (q (q (q (w 0xc00380110036 0xabc09b802c8037 0x7c00b801b0112 0x71a00dc01d0022) (w 0x149c1b880670b32 0x51414e867d0262 0x76132810107ba 0x143400e80eb0aa5)) (q (w 0x404296854b0a9e 0x1c008801f002e 0xe001801b0766 0x157a003c4630941) (w 0x1552008c45f08c6 0x6e00080178942 0x1f0409c87110169 0x145c3128428803b))) (q (q (w 0x4429a82ad003a 0x114c22f821308c6 0xaaa008c0030036 0xea200dc0030426) (w 0x1434247837b0c8a 0x1fea00ec6850aa6 0xea41ee8711026e 0x1f1412f8371055a)) (q (w 0x442478003003a 0x7c414b8536803b 0xacc27e401f83ba 0xd042d383490bf6) (w 0x97428e801f089e 0x169a00fc0030f82 0x7c008402180fe 0x169a008c01b003a)))) (q (q (q (w 0xd9c07d401b8682 0xdac07c401d81e2 0x854106844f06c2 0xda00ec003003a) (w 0x1e7c00280f5070a 0x83c0a385f90b4e 0x84c010401f842a 0x7c400d402183e2)) (q (w 0x7c227401b8006 0x7c4010801d0036 0xb8c40c401b8006 0xdc407a8719003f) (w 0xc0a382150752 0x4fc00e87110026 0x51c00f40218022 0x540e3401f8006))) (q (q (w 0x108c02740158032 0x5405482e3081e 0x5240a3801d0042 0x4fc00d80130006) (w 0x5400f40198022 0x113c1b0836b01e6 0x64109820b0422 0x4fc00980030e22)) (q (w 0x118c01240158022 0x204a00ac003002a 0x2402483bd084e 0x1c440a483b50b16) (w 0xfec1f688128033 0xc0a3840f0106 0x6e01287110026 0x76001834103e5)))))) (q (q (q (q (q (w 0x4c001801b0031 0x6600e8025002a 0x11340ee81f10975 0x1c4400880030032) (w 0x9842cb4019804a 0x154a00cc0030032 0x71a00dc543094e 0xed41b782350782)) (q (w 0x169c1a0804b0196 0x84c10780150036 0x1c441d48371042a 0x64231801308be) (w 0x71a00dc0110006 0x3dc11a802902d2 0x6c18c87950f3e 0x118c38883a906e2))) (q (q (w 0x6422f8213042a 0xc0a38013002a 0x400387110c7e 0x13e424540158006) (w 0xc22f844f06c2 0x82c1a74019802a 0x1c44001845f0032 0x150200cc0150066)) (q (w 0x6e269851b053e 0x6400d81f10b4d 0x5422f801d0066 0x5600885430006) (w 0x143200cc04d0a59 0xa4400c85970f36 0x14b42a185550a6e 0x83c00080070022)))) (q (q (q (w 0x6e001820b03e2 0x76096811d07b9 0x7e28b85f30ab9 0x4242cd801d0011) (w 0x5400d828501fa 0x117c2cb850c802b 0x163400c879b0466 0x150c2aa85370522)) (q (w 0x4400080070a5a 0x18fa003c0150006 0xc1b0868d018e 0x124400f4011800e) (w 0xc841d3832708fa 0x442a982a50742 0x84c2508233018e 0x40f7836b045a))) (q (q (w 0x1c00183610d1a 0x4600381010a86 0xd4c02a8691024d 0x1c405d868b0d0a) (w 0x84c10a8793045a 0x31c008844f0c46 0x4001800703de 0xffc38984048003)) (q (w 0xeb419287ae8007 0x6ac25540078752 0xa940b88499040a 0x1d401e4011854e) (w 0x8ec2a1401580ce 0xec429c40198a1a 0x143a3401b8a76 0x1f4a00ec0cd000b))))) (q (q (q (q (w 0x4cc073401f8d82 0x8e06f81c68043 0x53a012c20b0b29 0x8242b44027861e) (w 0x11ec0d482d306e6 0x150a015c2a508fe 0x42a8402d8202 0xbe1c186ac8003)) (q (w 0x802018c7f90371 0x10f41a14033887a 0xf621e83b68073 0x19d2021c43d0b99) (w 0x10f42354045887a 0x12e21e81f4808f 0x72002c43d0009 0x1e3c1fa401d887a))) (q (q (w 0x13e351814a809b 0x352014c02901f1 0x1460a4824f0eee 0x25a029c0bd0edd) (w 0x1bf429b405180a2 0x4e415840558b1a 0x16608a834880af 0xbe341839d005d)) (q (w 0x1761cf83bd0b39 0x1b8a02fc79f0469 0x1da40064025804a 0x164c0ae8189032a) (w 0x18634781fe801b 0x14b430486190031 0x154a031c0d907ba 0x642938067040e)))) (q (q (q (w 0x1bdc0988353047e 0x18c06c83dd0a5a 0x8843a785268033 0xf7429686f70262) (w 0x36a00cc0d90032 0x7c25a8173015a 0x16436081030f72 0x6a40ad82470a6e)) (q (w 0xaa4152802306ea 0x3f408085430016 0x1c1bc87ae8017 0xbc14685550022) (w 0x12c4252851d0fd6 0x162008c07300de 0x7b400480110d66 0x12bc0a181a30296))) (q (q (w 0x8cc033852901fa 0x9242a982450482 0x4c403780730016 0x56c0808543025a) (w 0x4600c86f70a4e 0x2428e80610a6d 0x4404a80ff0206 0x14a409680fd02b6)) (q (w 0x1bdc293813100ce 0xd9c13340118032 0x354117801f8e66 0x8cc12485530022) (w 0x149c03780730016 0x150c37b8131025a 0x2e00080190202 0x4622b83230731)))))))) (q (q (q (q (q (q (w 0xa4430683ad0c16 0x154c236853700b2 0x8cc12785b1054a 0x3f4080854301b2) (w 0x182c2f380108047 0x11b4124860d075a 0x1552008c0d90aa6 0x122c0178371000e)) (q (w 0xd2402c86bf0022 0x8b40f585eb0a6e 0x150c0a381490046 0x2ec00080190202) (w 0xeaa008c00b017e 0x8e191831b05f2 0x18bc21b810700a1 0x14dc18d879d0642))) (q (q (w 0x9c01d81050082 0x3f405f80d908da 0x1afc003402f8256 0x107408385550a6e) (w 0x10dc21c83e10296 0x153c19085f30aa6 0x8c017867d075a 0x150c07e812b0022)) (q (w 0x2c05f80190202 0xbe026854c8023 0x1f5c0ae8183080e 0x15540e381c5086e) (w 0xeb4003854f0642 0x185c17d40078cfa 0xe3c1c980150aaa 0x11b401383230756)))) (q (q (q (w 0x14a4029800706e2 0x180c033806f0a4e 0x2c05f8011025e 0x1e000801901b2) (w 0x57437180d5003d 0x1434009825b0002 0x294025400b800e 0x163c1c387e506de)) (q (w 0x4c068825b09d2 0x1c000800b0a1a 0xd2417b801a8017 0x4cc01881c50f2a) (w 0x3d407b8037010e 0xe400482b906a2 0x13a419d80a50882 0x240ff80328023))) (q (q (w 0xb6404f8523041a 0x441b782cb0572 0x43b084e903ba 0x4601f80d10026) (w 0x5400cc62f0639 0x13240dc401b8872 0x6e15f801a803f 0x19c034808d09f9)) (q (w 0x6c0d684390032 0xb2c16b82dd0296 0x6615f824d0fca 0x4c00c815b0069) (w 0x4c03e80048033 0x16000803f01a2 0x14dc2a682750fb5 0x4bc2a182a50a96))))) (q (q (q (q (w 0x150c02a85548037 0x543898047093e 0x40a5833b0036 0x1b2200dc1010026) (w 0x6c001818d0f6e 0xdbc002801f0296 0x44119824d0032 0x4c0058001007a)) (q (w 0x47a001c03f01a2 0x1ec13580af014e 0x127c0d6801d008a 0x340e38049008e) (w 0x40400082a50b26 0x1b8c119815d005a 0xfc2ca814b0f4e 0xc00980d1004a))) (q (q (w 0x15dc00440038016 0x84048807701de 0x4cc02d808f0126 0x4c250871109fa) (w 0x16021814b071e 0x1c4427e813302c1 0x19640f5820d04fa 0xca41c780050192)) (q (w 0xdc41d683a90642 0x4068803f0006 0xe003850d0016 0xf2c10e816d0055) (w 0x1704142843903ba 0x882002c321047a 0x71c2a1814d047a 0xdf41ca851d065e)))) (q (q (q (w 0x261a284e1095a 0x8cc099879f0051 0x87c28e86b30c6e 0x79407f8537050e) (w 0x2425287b9012a 0x1bc039812b09fa 0x1434009806700d2 0x3f41b88001000e)) (q (w 0x30c18884d88013 0x4c4011831b018a 0xeac1d683450012 0x77c0db82228013) (w 0x1a8c329400b83c6 0x1c24315858f0b2e 0x15c2a1800b0a6e 0x19c034812b09fa))) (q (q (w 0x182c1688553063a 0x143400980fd0012 0x261d68001000e 0x11a407a81330e21) (w 0x163c2cb804f042a 0x4c3fc862b0026 0x1534125800e8017 0x1db417c82fd0306)) (q (w 0x154c30584d90df6 0x1c28680130016 0xdc41d583450002 0x5a005c4db075a) (w 0x173c21f849108a6 0xcf4005853703c6 0xd141c7800109fa 0x2ec2fd83ad0756)))))) (q (q (q (w 0x4bc033812d0186 0x30c03784b109be 0x24096812f018a 0x14b2004c0030a5a) (w 0x69c0a5400b8006 0xe7c0c1802e801b 0x3e203803d01a6 0x16c400282b30a85)) (q (w 0x154c21b8107001a 0x1619084fd0bde 0x4bc18b87ad0029 0x1742a6800501fa) (w 0x101c21c8323001e 0x18bc1908329086e 0x7a40c18014800b 0x5b40ed400d825e))) (q (q (w 0x17042be828b051a 0x2cc02f400f8542 0x6bc31581c70092 0x17bc06981690e26) (w 0x2442a98387022e 0xcbc0998543001e 0x14dc0f1800d0f12 0x13f421b8439000a)) (q (w 0xc9c194800b0c5e 0x4c0da80090642 0x400380030a1a 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h39 h45 h55 h59 h61 h64 h88 h94 h95 h107 h111 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u15 := (R (R (R Z3971 u45 45) u79 79) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u48 := (R (R (R Z4124 u45 45) u109 109) u112 112)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s1965475 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1286 u81 81),(R (R Z2748 u119 119) u125 125),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z352 u79 79) u103 103),Z1490,Z3111,(R (R Z352 u79 79) u103 103)⟩,⟨(R u15 Z621 15),(R u98 Z1932 98),Z3914,(R u15 Z621 15)⟩,⟨(R Z1021 u88 88),(R u107 Z2253 107),(R Z1021 u88 88),(R Z1021 u88 88)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2799,(R u65 Z127 65)⟩,⟨(R u65 Z443 65),Z1525,(R (R (R Z3226 u94 94) u125 125) u128 128),(R u65 Z443 65)⟩,⟨Z719,Z2011,Z3959,Z719⟩,⟨(R Z1074 u81 81),(R (R Z2377 u109 109) u112 112),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨(R u1 Z212 1),Z1406,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u1 Z212 1)⟩,⟨(R u15 Z518 15),(R u39 Z1765 39),Z3495,(R u15 Z518 15)⟩,⟨(R (R Z828 u79 79) u112 112),(R u107 Z2106 107),Z4064,(R (R Z828 u79 79) u112 112)⟩,⟨Z1167,Z2636,Z1167,Z1167⟩⟩,⟨⟨Z293,Z1436,Z2997,Z293⟩,⟨Z597,(R u98 Z1837 98),Z3725,Z597⟩,⟨Z963,(R u111 (R u107 Z2197 107) 111),Z963,Z963⟩,⟨Z1247,Z2691,Z1247,Z1247⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1306 18),Z2755,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z388,(R (R Z1499 u95 95) u125 125),(R (R Z3119 u123 123) u128 128),Z388⟩,⟨Z650,(R u98 Z1942 98),Z3924,Z650⟩,⟨Z1051,Z2265,Z1051,Z1051⟩⟩,⟨⟨Z172,Z1381,(R Z2805 u114 114),Z172⟩,⟨(R u65 Z450 65),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z3320,(R u65 Z450 65)⟩,⟨(R Z723 u94 94),(R u48 (R u39 Z2020 39) 48),Z4030,(R Z723 u94 94)⟩,⟨(R u18 Z1087 18),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1413,Z2958,(R u65 Z232 65)⟩,⟨Z541,(R u107 Z1792 107),Z3559,Z541⟩,⟨(R u82 Z910 82),(R u34 Z2134 34),Z4077,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1440,Z3004,(R u39 (R u15 Z309 15) 39)⟩,⟨Z607,Z1850,Z3813,Z607⟩,⟨(R Z967 u81 81),(R u111 (R u107 Z2207 107) 111),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z1260 u17 17),(R Z2695 u114 114),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1328 82),Z2782,(R u1 Z102 1)⟩,⟨(R Z404 u88 88),Z1504,Z3196,(R Z404 u88 88)⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1949 98),Z3935,(R (R Z668 u79 79) u109 109)⟩,⟨Z1058,(R u48 Z2341 48),Z1058,Z1058⟩⟩,⟨⟨Z184,(R (R Z1393 u95 95) u123 123),Z2897,Z184⟩,⟨Z492,(R (R (R Z1657 u88 88) u95 95) u128 128),Z3327,Z492⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z2056,Z4046,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1121 82),Z2499,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1425,(R (R Z2964 u123 123) u125 125),(R u65 Z239 65)⟩,⟨(R u107 Z548 107),(R u34 Z1801 34),Z3632,(R u107 Z548 107)⟩,⟨Z948,(R u98 Z2152 98),(R (R Z4130 u45 45) u109 109),Z948⟩,⟨Z1191,Z2665,Z1191,Z1191⟩⟩,⟨⟨(R u15 Z317 15),Z1446,(R Z3017 u114 114),(R u15 Z317 15)⟩,⟨Z612,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3866,Z612⟩,⟨(R u18 Z981 18),Z2223,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1268,Z2700,Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1344,Z2789,(R u65 Z117 65)⟩,⟨(R u1 Z417 1),Z1512,(R (R (R Z3201 u61 61) u64 64) u190 190),(R u1 Z417 1)⟩,⟨Z698,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3944,Z698⟩,⟨Z1065,(R Z2354 u45 45),Z1065,Z1065⟩⟩,⟨⟨(R Z191 u66 66),Z1399,(R (R (R Z2910 u88 88) u119 119) u128 128),(R Z191 u66 66)⟩,⟨(R Z510 u66 66),(R u98 Z1736 98),Z3445,(R Z510 u66 66)⟩,⟨Z820,(R (R Z2062 u103 103) u112 112),Z4059,Z820⟩,⟨(R (R Z1150 u31 31) u151 151),(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R Z1150 u31 31) u151 151),(R (R Z1150 u31 31) u151 151)⟩⟩,⟨⟨Z283,Z1429,(R Z2989 u50 50),Z283⟩,⟨Z565,(R u98 Z1827 98),Z3641,Z565⟩,⟨Z952,(R u98 Z2160 98),Z4156,Z952⟩,⟨Z1202,Z2681,Z1202,Z1202⟩⟩,⟨⟨Z332,(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z3092 u59 59) u64 64) u188 188),Z332⟩,⟨Z616,(R u34 Z1910 34),Z3901,Z616⟩,⟨(R u82 Z1000 82),(R u48 Z2241 48),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1277,Z2732,Z1277,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1299 18),(R (R Z2750 u119 119) u125 125),(R u65 Z24 65)⟩,⟨(R (R Z377 u16 16) u136 136),(R (R (R Z1495 u94 94) u95 95) u125 125),Z3112,(R (R Z377 u16 16) u136 136)⟩,⟨(R u15 Z630 15),(R u98 Z1936 98),Z3916,(R u15 Z630 15)⟩,⟨Z1023,(R u107 Z2257 107),Z1023,Z1023⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2801 u114 114),(R u65 Z128 65)⟩,⟨(R u65 Z446 65),Z1606,(R (R (R Z3227 u94 94) u125 125) u128 128),(R u65 Z446 65)⟩,⟨(R Z720 u94 94),(R u48 (R u39 Z2013 39) 48),Z3960,(R Z720 u94 94)⟩,⟨Z1076,(R (R Z2378 u109 109) u112 112),Z1076,Z1076⟩⟩,⟨⟨(R u65 Z225 65),Z1407,Z2946,(R u65 Z225 65)⟩,⟨(R u15 Z524 15),(R (R Z1770 u33 33) u43 43),Z3496,(R u15 Z524 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2115 u97 97) u109 109),(R (R Z4069 u45 45) u109 109),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R Z2641 u119 119) u123 123),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R Z296 u66 66),Z1437,Z2998,(R Z296 u66 66)⟩,⟨Z603,(R u98 Z1838 98),Z3726,Z603⟩,⟨(R Z964 u81 81),(R u107 Z2200 107),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1248,Z2692,Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1316 82),Z2756,(R u1 Z89 1)⟩,⟨(R Z400 u88 88),Z1501,(R (R Z3120 u123 123) u128 128),(R Z400 u88 88)⟩,⟨Z652,(R u98 Z1943 98),Z3925,Z652⟩,⟨Z1052,Z2269,Z1052,Z1052⟩⟩,⟨⟨Z174,(R (R Z1389 u95 95) u123 123),(R (R (R Z2880 u55 55) u64 64) u184 184),Z174⟩,⟨(R u65 Z452 65),(R (R (R (R Z1654 u88 88) u94 94) u95 95) u128 128),Z3321,(R u65 Z452 65)⟩,⟨(R u15 Z735 15),(R u48 Z2028 48),Z4035,(R u15 Z735 15)⟩,⟨(R u18 Z1089 18),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1421,(R (R Z2959 u123 123) u125 125),(R u65 Z233 65)⟩,⟨(R u107 Z542 107),(R (R Z1795 u97 97) u103 103),Z3560,(R u107 Z542 107)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2145 98),(R (R Z4127 u45 45) u109 109),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1184,Z2647,Z1184,Z1184⟩⟩,⟨⟨(R u39 Z310 39),Z1441,(R Z3013 u114 114),(R u39 Z310 39)⟩,⟨Z608,Z1852,Z3823,Z608⟩,⟨Z970,(R u111 (R u107 Z2209 107) 111),Z970,Z970⟩,⟨Z1262,(R Z2696 u114 114),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1329 82),Z2783,(R u1 Z103 1)⟩,⟨(R Z405 u88 88),Z1507,(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z405 u88 88)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1950 98),Z3936,(R (R Z670 u79 79) u109 109)⟩,⟨Z1059,(R u48 Z2343 48),Z1059,Z1059⟩⟩,⟨⟨Z185,Z1394,(R (R Z2906 u119 119) u128 128),Z185⟩,⟨Z497,(R (R (R Z1658 u88 88) u94 94) u128 128),Z3328,Z497⟩,⟨Z814,(R (R Z2058 u103 103) u112 112),Z4048,Z814⟩,⟨(R (R Z1126 u88 88) u94 94),Z2525,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩⟩,⟨⟨Z244,Z1426,Z2965,Z244⟩,⟨(R u107 Z554 107),(R u34 Z1810 34),Z3633,(R u107 Z554 107)⟩,⟨Z949,(R u98 Z2154 98),(R (R Z4131 u45 45) u109 109),Z949⟩,⟨Z1192,Z2678,Z1192,Z1192⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1447,Z3071,(R u39 (R u15 Z318 15) 39)⟩,⟨Z613,(R (R (R Z1904 u97 97) u103 103) u109 109),Z3868,Z613⟩,⟨(R u18 Z982 18),(R u48 Z2235 48),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1271,(R (R (R Z2721 u55 55) u61 61) u181 181),Z1271,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1349,Z2793,(R u65 Z118 65)⟩,⟨(R u1 Z420 1),Z1513,Z3220,(R u1 Z420 1)⟩,⟨Z701,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3945,Z701⟩,⟨Z1069,Z2374,Z1069,Z1069⟩⟩,⟨⟨Z194,Z1400,(R (R Z2911 u88 88) u128 128),Z194⟩,⟨Z512,(R u98 Z1739 98),Z3488,Z512⟩,⟨(R (R Z825 u79 79) u112 112),Z2064,Z4060,(R (R Z825 u79 79) u112 112)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2623,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z287,Z1430,Z2992,Z287⟩,⟨(R (R Z586 u16 16) u140 140),(R u98 Z1828 98),Z3651,(R (R Z586 u16 16) u140 140)⟩,⟨Z960,(R u98 Z2161 98),Z4163,Z960⟩,⟨Z1205,Z2682,Z1205,Z1205⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z3093 u59 59) u64 64) u188 188),(R (R Z348 u79 79) u103 103)⟩,⟨Z617,(R u34 Z1916 34),Z3903,Z617⟩,⟨(R u82 Z1010 82),(R u48 Z2242 48),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1280,Z2733,Z1280,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1303 18),(R (R Z2752 u119 119) u125 125),(R u65 Z25 65)⟩,⟨Z381,(R (R (R Z1496 u94 94) u95 95) u125 125),Z3113,Z381⟩,⟨(R u15 Z632 15),(R u98 Z1937 98),Z3917,(R u15 Z632 15)⟩,⟨Z1038,(R u107 Z2258 107),Z1038,Z1038⟩⟩,⟨⟨(R u65 Z130 65),Z1369,(R Z2802 u114 114),(R u65 Z130 65)⟩,⟨(R u65 Z447 65),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z3317,(R u65 Z447 65)⟩,⟨(R Z721 u94 94),(R u48 (R u39 Z2016 39) 48),Z4019,(R Z721 u94 94)⟩,⟨(R u18 Z1077 18),(R (R Z2379 u109 109) u112 112),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1411,Z2947,(R u65 Z226 65)⟩,⟨(R u15 Z529 15),(R u107 Z1780 107),Z3524,(R u15 Z529 15)⟩,⟨(R u82 Z906 82),(R u34 Z2128 34),Z4073,(R u82 Z906 82)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R Z2642 u119 119) u123 123),(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),Z1438,Z3001,(R Z298 u66 66)⟩,⟨Z604,(R u98 Z1839 98),Z3745,Z604⟩,⟨(R Z965 u81 81),(R u111 (R u107 Z2201 107) 111),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1251,Z2693,Z1251,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1322 82),(R Z2778 u50 50),(R u1 Z99 1)⟩,⟨(R Z402 u88 88),Z1502,(R (R Z3122 u123 123) u128 128),(R Z402 u88 88)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1944 98),(R (R Z3930 u45 45) u109 109),(R (R Z666 u79 79) u109 109)⟩,⟨Z1053,(R Z2275 u112 112),Z1053,Z1053⟩⟩,⟨⟨Z175,(R (R Z1390 u95 95) u123 123),(R (R (R Z2883 u55 55) u64 64) u184 184),Z175⟩,⟨(R Z484 u2 2),(R (R (R Z1655 u94 94) u95 95) u128 128),Z3324,(R Z484 u2 2)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u48 Z2031 48),(R (R Z4040 u45 45) u109 109),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1108 82),(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1423,(R (R Z2960 u123 123) u125 125),(R u65 Z237 65)⟩,⟨Z546,Z1799,Z3602,Z546⟩,⟨Z917,(R u98 Z2148 98),(R (R Z4128 u45 45) u109 109),Z917⟩,⟨Z1187,Z2652,Z1187,Z1187⟩⟩,⟨⟨(R u15 Z314 15),Z1442,(R Z3015 u114 114),(R u15 Z314 15)⟩,⟨Z610,(R u39 Z1855 39),Z3848,Z610⟩,⟨(R u18 Z971 18),(R u111 (R u107 Z2214 107) 111),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1264,(R Z2697 u114 114),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1334 82),Z2787,(R u65 Z115 65)⟩,⟨Z406,Z1509,(R (R (R Z3199 u61 61) u64 64) u190 190),Z406⟩,⟨Z671,Z1955,Z3938,Z671⟩,⟨Z1063,(R u48 Z2344 48),Z1063,Z1063⟩⟩,⟨⟨Z186,Z1395,(R (R (R Z2907 u88 88) u119 119) u128 128),Z186⟩,⟨Z498,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3412,Z498⟩,⟨Z815,(R (R Z2059 u103 103) u112 112),Z4049,Z815⟩,⟨Z1129,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1129,Z1129⟩⟩,⟨⟨Z275,Z1427,Z2966,Z275⟩,⟨(R u107 Z558 107),(R u34 Z1811 34),Z3635,(R u107 Z558 107)⟩,⟨Z950,(R u98 Z2157 98),(R (R Z4132 u45 45) u109 109),Z950⟩,⟨Z1197,Z2679,Z1197,Z1197⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1453,Z3087,(R u39 (R u15 Z320 15) 39)⟩,⟨Z614,Z1905,Z3895,Z614⟩,⟨(R u82 Z998 82),(R u48 Z2236 48),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1273,(R (R (R Z2722 u55 55) u61 61) u181 181),Z1273,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2794,(R u65 Z125 65)⟩,⟨(R u65 Z437 65),Z1515,(R (R Z3224 u125 125) u128 128),(R u65 Z437 65)⟩,⟨Z702,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R Z3951 u45 45) u109 109),Z702⟩,⟨(R Z1070 u81 81),Z2375,(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨(R u1 Z206 1),Z1401,Z2912,(R u1 Z206 1)⟩,⟨(R u15 Z513 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3489,(R u15 Z513 15)⟩,⟨(R (R Z826 u79 79) u112 112),(R (R (R Z2086 u33 33) u43 43) u45 45),Z4061,(R (R Z826 u79 79) u112 112)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2624,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z288,Z1432,Z2994,Z288⟩,⟨(R (R Z588 u16 16) u140 140),(R u98 Z1829 98),Z3661,(R (R Z588 u16 16) u140 140)⟩,⟨Z961,(R u98 Z2163 98),Z4164,Z961⟩,⟨Z1235,Z2683,Z1235,Z1235⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z3094 u59 59) u64 64) u188 188),(R (R Z350 u79 79) u103 103)⟩,⟨Z618,(R u34 Z1922 34),(R (R Z3908 u45 45) u109 109),Z618⟩,⟨(R u82 Z1011 82),(R Z2247 u43 43),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1282 u81 81),Z2745,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1305 18),Z2753,(R u65 Z28 65)⟩,⟨Z384,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z3118 u123 123) u128 128),Z384⟩,⟨(R Z643 u45 45),(R u98 Z1938 98),Z3923,(R Z643 u45 45)⟩,⟨(R Z1046 u17 17),(R u107 Z2259 107),(R Z1046 u17 17),(R Z1046 u17 17)⟩⟩,⟨⟨Z139,Z1370,(R Z2804 u114 114),Z139⟩,⟨(R u65 Z449 65),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z3318,(R u65 Z449 65)⟩,⟨(R Z722 u94 94),(R u48 (R u39 Z2019 39) 48),(R (R Z4024 u45 45) u109 109),(R Z722 u94 94)⟩,⟨(R u18 Z1081 18),(R u48 Z2446 48),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1412,Z2948,(R u65 Z231 65)⟩,⟨(R Z536 u43 43),(R u107 Z1781 107),Z3546,(R Z536 u43 43)⟩,⟨(R u82 Z907 82),(R u34 Z2131 34),Z4075,(R u82 Z907 82)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R Z2645 u119 119) u123 123),(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1439,Z3003,Z300⟩,⟨Z606,(R u98 Z1841 98),Z3756,Z606⟩,⟨(R Z966 u81 81),(R u111 (R u107 Z2203 107) 111),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1259 u17 17),(R Z2694 u114 114),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1323 82),Z2781,(R u1 Z101 1)⟩,⟨(R Z403 u88 88),Z1503,Z3177,(R Z403 u88 88)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1948 98),Z3934,(R (R Z667 u79 79) u109 109)⟩,⟨Z1057,Z2329,Z1057,Z1057⟩⟩,⟨⟨Z177,(R (R Z1392 u95 95) u123 123),(R (R (R Z2884 u55 55) u64 64) u184 184),Z177⟩,⟨Z486,(R (R (R (R Z1656 u88 88) u94 94) u95 95) u128 128),Z3325,Z486⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z2053,Z4044,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u82 Z1109 82),Z2488,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1424,(R (R Z2961 u123 123) u125 125),(R u65 Z238 65)⟩,⟨(R u107 Z547 107),(R u34 Z1800 34),Z3613,(R u107 Z547 107)⟩,⟨Z935,(R u98 Z2151 98),(R (R Z4129 u45 45) u109 109),Z935⟩,⟨Z1190,Z2653,Z1190,Z1190⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1444,(R Z3016 u114 114),(R u39 (R u15 Z315 15) 39)⟩,⟨Z611,(R (R Z1877 u33 33) u45 45),Z3854,Z611⟩,⟨(R u18 Z972 18),(R (R u107 Z2220 107) u123 123),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1265,(R Z2699 u114 114),Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1341,Z2788,(R u65 Z116 65)⟩,⟨(R u1 Z411 1),Z1510,(R (R (R Z3200 u61 61) u64 64) u190 190),(R u1 Z411 1)⟩,⟨Z681,(R u39 Z1962 39),Z3939,Z681⟩,⟨Z1064,(R u48 Z2345 48),Z1064,Z1064⟩⟩,⟨⟨(R Z190 u66 66),Z1398,(R (R (R Z2909 u88 88) u119 119) u128 128),(R Z190 u66 66)⟩,⟨(R Z509 u66 66),(R u98 Z1735 98),Z3427,(R Z509 u66 66)⟩,⟨Z817,(R (R Z2061 u103 103) u112 112),(R (R Z4055 u45 45) u109 109),Z817⟩,⟨Z1135,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1135,Z1135⟩⟩,⟨⟨Z281,Z1428,Z2968,Z281⟩,⟨(R Z559 u79 79),(R u98 Z1826 98),Z3639,(R Z559 u79 79)⟩,⟨Z951,(R u98 Z2158 98),Z4154,Z951⟩,⟨Z1200,Z2680,Z1200,Z1200⟩⟩,⟨⟨Z329,Z1455,Z3091,Z329⟩,⟨Z615,(R u34 Z1906 34),Z3900,Z615⟩,⟨(R u82 Z999 82),(R u48 Z2240 48),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1274,(R (R (R Z2724 u55 55) u61 61) u181 181),Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2795,(R u65 Z126 65)⟩,⟨(R u65 Z440 65),Z1516,(R (R (R Z3225 u94 94) u125 125) u128 128),(R u65 Z440 65)⟩,⟨(R Z718 u94 94),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3957,(R Z718 u94 94)⟩,⟨(R Z1072 u81 81),(R (R Z2376 u109 109) u112 112),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨(R u1 Z211 1),Z1404,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u1 Z211 1)⟩,⟨(R u15 Z517 15),Z1746,Z3493,(R u15 Z517 15)⟩,⟨(R (R Z827 u79 79) u112 112),(R u107 Z2093 107),Z4063,(R (R Z827 u79 79) u112 112)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2630,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z289,Z1433,Z2995,Z289⟩,⟨(R (R Z590 u16 16) u140 140),(R u98 Z1836 98),Z3706,(R (R Z590 u16 16) u140 140)⟩,⟨Z962,Z2166,Z4167,Z962⟩,⟨Z1236,Z2690,Z1236,Z1236⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z3096 u59 59) u64 64) u188 188),(R (R Z351 u79 79) u103 103)⟩,⟨(R u15 Z619 15),(R u34 Z1923 34),Z3912,(R u15 Z619 15)⟩,⟨(R u82 Z1012 82),(R u107 Z2252 107),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1285 u81 81),(R (R Z2747 u119 119) u125 125),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
