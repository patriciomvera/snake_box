import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s1968157 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524816023577) (lf 134156727894226) (lf 9518817198302440800262)) (node (lf 1204243) (lf 15503794375) (lf 3293443) (lf 1204243)) (node (lf 121506572230805) (lf 14564352199) (lf 105563585773596) (lf 121506572230805)) (node (lf 61026184060943) (lf 1044962122311188646) (lf 1597536) (lf 61026184060943))) (node (node (lf 11208417415) (lf 103366643826858) (lf 8121147507) (lf 11208417415)) (node (lf 117108525703317) (lf 58829174317131) (lf 3227973) (lf 117108525703317)) (node (lf 4362346525) (lf 16711885001) (lf 16643981347) (lf 4362346525)) (node (lf 62126769446953) (lf 4501501009324950700106) (lf 16107044942) (lf 62126769446953))) (node (node (lf 13624270987) (lf 12953559197) (lf 136905573990584) (lf 13624270987)) (node (lf 48932092846103) (lf 43435743043599) (lf 3187075) (lf 48932092846103)) (node (lf 106113677861009) (lf 6510321741) (lf 12214362166) (lf 106113677861009)) (node (lf 16308920467) (lf 16175177933) (lf 136355146301546) (lf 16308920467))) (node (node (lf 3154239495) (lf 680003) (lf 1056891) (lf 3154239495)) (node (lf 237595) (lf 114912656949392) (lf 85772107743256) (lf 237595)) (node (lf 126456052375686) (lf 106994141370980030466244642) (lf 128655343566906) (lf 126456052375686)) (node (lf 1499191) (lf 4722875450107657584688) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1204363) (lf 106115288719513) (lf 2007157) (lf 1204363)) (node (lf 10403094675) (lf 1646665) (lf 3178773) (lf 10403094675)) (node (lf 8117288054694580748428) (lf 1728711) (lf 10469769244) (lf 8117288054694580748428)) (node (lf 495421800352890894) (lf 66528037642343) (lf 15704342595) (lf 495421800352890894))) (node (node (lf 84122371432583) (lf 1548349) (lf 7986896951) (lf 84122371432583)) (node (lf 3691192343) (lf 112163810721930) (lf 3162439) (lf 3691192343)) (node (lf 6509830169) (lf 136903761928345) (lf 11677491246) (lf 6509830169)) (node (lf 132504104607889) (lf 130307900334283) (lf 15704342624) (lf 132504104607889))) (node (node (lf 7453250302387237781643) (lf 576496490458251296) (lf 1007731) (lf 7453250302387237781643)) (node (lf 101715094462613) (lf 495439394686681102) (lf 95667175669776) (lf 101715094462613)) (node (lf 417827) (lf 14832803997) (lf 12214640694) (lf 417827)) (node (lf 133603213598867) (lf 7584211023) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 96216999387275) (lf 1728707) (lf 1007727) (lf 96216999387275)) (node (lf 3959644171) (lf 16309182611) (lf 105563317338136) (lf 3959644171)) (node (lf 129205167055019) (lf 133056612294850) (lf 12885450816) (lf 129205167055019)) (node (lf 531455546046595094) (lf 132506789224625) (lf 531455546046595094) (lf 531455546046595094)))) (node (node (node (lf 1105927) (lf 16711688377) (lf 16712114419) (lf 1105927)) (node (lf 12013756563) (lf 15638012103) (lf 3260709) (lf 12013756563)) (node (lf 8117414157133615890572) (lf 1777753) (lf 133051376877596) (lf 8117414157133615890572)) (node (lf 96768768655502) (lf 132506789404873) (lf 16241279043) (lf 96768768655502))) (node (node (lf 1138699) (lf 12953559227) (lf 66528440164409) (lf 1138699)) (node (lf 10268893331) (lf 14027432139) (lf 3318163) (lf 10268893331)) (node (lf 53328528777241) (lf 8255152155) (lf 11677769774) (lf 53328528777241)) (node (lf 1466419) (lf 129758144315562) (lf 16241279077) (lf 1466419))) (node (node (lf 112159850864778) (lf 106115288670369) (lf 1007675) (lf 112159850864778)) (node (lf 6789122479188201341064) (lf 62128917192783) (lf 9664225296) (lf 6789122479188201341064)) (node (lf 1368103) (lf 576514084792107088) (lf 133053121708086) (lf 1368103)) (node (lf 2007219) (lf 7449960495) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 1679555) (lf 8658034785) (lf 1187857)) (node (lf 102814874558603) (lf 14564368595) (lf 126454038577176) (lf 102814874558603)) (node (lf 128655344124075) (lf 958565) (lf 126456722931776) (lf 128655344124075)) (node (lf 101167352037526) (lf 132506722107568) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 2617434119) (lf 549472143847866394) (lf 16712114389) (lf 2617434119)) (node (lf 1243039678521843730) (lf 15638143177) (lf 3277117) (lf 1243039678521843730)) (node (lf 1745010702) (lf 53332287234073) (lf 639011) (lf 1745010702)) (node (lf 35737416622121) (lf 136355080093896) (lf 786510) (lf 35737416622121))) (node (node (lf 11476770955) (lf 1548475) (lf 4722911483302723125304) (lf 11476770955)) (node (lf 12282159251) (lf 15906513101) (lf 3244397) (lf 12282159251)) (node (lf 53330676293649) (lf 67076383981594) (lf 133052584837166) (lf 53330676293649)) (node (lf 12282388627) (lf 13429720636300764741676) (lf 133056342933606) (lf 12282388627))) (node (node (lf 3154255887) (lf 106115221553312) (lf 16376496316) (lf 3154255887)) (node (lf 7969822190145161576584) (lf 62128917192777) (lf 128652524994576) (lf 7969822190145161576584)) (node (lf 127005338427527) (lf 576514084523606048) (lf 13087752250) (lf 127005338427527)) (node (lf 1548437) (lf 1974385) (lf 1548437) (lf 1548437))) (node (node (lf 6493974569610265067656) (lf 1745101) (lf 8657838145) (lf 6493974569610265067656)) (node (lf 102264984453258) (lf 16443449557) (lf 136349643374616) (lf 102264984453258)) (node (lf 4094009387) (lf 128108608643271) (lf 136352327729216) (lf 4094009387)) (node (lf 66524816023607) (lf 4501537041969656250418) (lf 66524816023607) (lf 66524816023607))))) (node (node (node (node (lf 1138823) (lf 12953526455) (lf 134156727894194) (lf 1138823)) (node (lf 3422724115) (lf 13490512007) (lf 3326211) (lf 3422724115)) (node (lf 121506840682645) (lf 14564352151) (lf 10469531676) (lf 121506840682645)) (node (lf 495422350444281894) (lf 127558852591782) (lf 1597541) (lf 495422350444281894))) (node (node (lf 13356032135) (lf 103366643826842) (lf 8121147495) (lf 13356032135)) (node (lf 1237015) (lf 7181295691) (lf 3260741) (lf 1237015)) (node (lf 6509830173) (lf 14564270233) (lf 100067235512366) (lf 6509830173)) (node (lf 106114751783057) (lf 4501501009324950700074) (lf 16241279054) (lf 106114751783057))) (node (node (lf 11476885643) (lf 1548445) (lf 136904768684216) (lf 11476885643)) (node (lf 3246879176145877778452) (lf 495439944778072134) (lf 3219847) (lf 3246879176145877778452)) (node (lf 88521156264080) (lf 6510321693) (lf 13087719478) (lf 88521156264080)) (node (lf 102816619585683) (lf 131957302051020) (lf 133057014022256) (lf 102816619585683))) (node (node (lf 5301723143) (lf 811075) (lf 1056887) (lf 5301723143)) (node (lf 3959660571) (lf 1728595) (lf 95667712540696) (lf 3959660571)) (node (lf 1400875) (lf 133606435250403) (lf 131953878499386) (lf 1400875)) (node (lf 65424767508519) (lf 132507057856721) (lf 65424767508519) (lf 65424767508519)))) (node (node (node (lf 1597579) (lf 136902151184567) (lf 1675403390463279188) (lf 1597579)) (node (lf 10403111059) (lf 7047028745) (lf 3277077) (lf 10403111059)) (node (lf 8117414157133615939732) (lf 1728663) (lf 126454307012636) (lf 8117414157133615939732)) (node (lf 97318524510375) (lf 66528037642313) (lf 15705071722) (lf 97318524510375))) (node (node (lf 110511187435657) (lf 35738222026797) (lf 7986798647) (lf 110511187435657)) (node (lf 3691175955) (lf 1679437) (lf 3211591) (lf 3691175955)) (node (lf 4362346513) (lf 1117012018828214424) (lf 13087653934) (lf 4362346513)) (node (lf 105564995960976) (lf 130307900334251) (lf 16107044960) (lf 105564995960976))) (node (node (lf 86321394720907) (lf 576496490189815840) (lf 8255332411) (lf 86321394720907)) (node (lf 88520954929289) (lf 1712209) (lf 100065222246416) (lf 88520954929289)) (node (lf 811043) (lf 14832738461) (lf 126456051843126) (lf 811043)) (node (lf 1515699) (lf 7584210991) (lf 1515699) (lf 1515699))) (node (node (lf 96216999387271) (lf 1859779) (lf 974959) (lf 96216999387271)) (node (lf 221195) (lf 1089987672217763986) (lf 13087473688) (lf 221195)) (node (lf 129204361715851) (lf 827491) (lf 13087801408) (lf 129204361715851)) (node (lf 101167352135846) (lf 132506990739664) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 2617319431) (lf 16711622809) (lf 16443662549) (lf 2617319431)) (node (lf 14161240211) (lf 14564335817) (lf 3309861) (lf 14161240211)) (node (lf 2147696662) (lf 66526963769429) (lf 136349911810076) (lf 2147696662)) (node (lf 96218677297294) (lf 136904835915977) (lf 16241942642) (lf 96218677297294))) (node (node (lf 5033287691) (lf 106115557187741) (lf 4722911483303528562776) (lf 5033287691)) (node (lf 100615582834823) (lf 14832738507) (lf 3162467) (lf 100615582834823)) (node (lf 53330676293661) (lf 8255004699) (lf 126455514972206) (lf 53330676293661)) (node (lf 63225878470707) (lf 129207784521898) (lf 16643981413) (lf 63225878470707))) (node (node (lf 112160656171146) (lf 106115490054320) (lf 16443613405) (lf 112160656171146)) (node (lf 7969714099905612644488) (lf 53331750412305) (lf 9664315408) (lf 7969714099905612644488)) (node (lf 56628540203047) (lf 436899747296051232) (lf 136351656640566) (lf 56628540203047)) (node (lf 1548473) (lf 7449927759) (lf 1548473) (lf 1548473))) (node (node (lf 88520417992841) (lf 1745091) (lf 8658034753) (lf 88520417992841)) (node (lf 85772310036618) (lf 14832804051) (lf 128653061865496) (lf 85772310036618)) (node (lf 128654538793098) (lf 1892455) (lf 128655746220096) (lf 128654538793098)) (node (lf 100617260679318) (lf 1990771) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 11208302727) (lf 549472143847800858) (lf 2040053) (lf 11208302727)) (node (lf 86321931657363) (lf 14564270217) (lf 3350935) (lf 86321931657363)) (node (lf 1318945) (lf 66526963769369) (lf 15435874339) (lf 1318945)) (node (lf 35737416622097) (lf 136355549880520) (lf 827470) (lf 35737416622097))) (node (node (lf 13624254603) (lf 12685107357) (lf 136905641238745) (lf 13624254603)) (node (lf 12282159239) (lf 15906611405) (lf 3285391) (lf 12282159239)) (node (lf 88521223381137) (lf 67076383916058) (lf 136351119769646) (lf 88521223381137)) (node (lf 16308953267) (lf 16175177963) (lf 136354877866086) (lf 16308953267))) (node (node (lf 5301739535) (lf 1597507) (lf 16376365244) (lf 5301739535)) (node (lf 7969822190145161560200) (lf 62128917192721) (lf 131951059927056) (lf 7969822190145161560200)) (node (lf 127005875298439) (lf 1859683) (lf 12482887738) (lf 127005875298439)) (node (lf 2007229) (lf 70926084186161) (lf 2007229) (lf 2007229))) (node (node (lf 7674638247921714299016) (lf 116561924391106) (lf 3162371) (lf 7674638247921714299016)) (node (lf 1286173) (lf 16443482325) (lf 95667980976156) (lf 1286173)) (node (lf 7315365933) (lf 128108608643239) (lf 639043) (lf 7315365933)) (node (lf 66524279136281) (lf 134706483716307) (lf 66524279136281) (lf 66524279136281))))) (node (node (node (node (lf 1204359) (lf 12416639129) (lf 134156727763122) (lf 1204359)) (node (lf 5570256915) (lf 15503777927) (lf 3350935) (lf 5570256915)) (node (lf 121508719763613) (lf 1777863) (lf 13087506460) (lf 121508719763613)) (node (lf 495422350444281870) (lf 127008761233574) (lf 15435874371) (lf 495422350444281870))) (node (node (lf 7305658333200028598407) (lf 103366643761306) (lf 8121147447) (lf 7305658333200028598407)) (node (lf 1677910035) (lf 129206375243915) (lf 3293509) (lf 1677910035)) (node (lf 2214797329) (lf 16711884953) (lf 102266258800686) (lf 2214797329)) (node (lf 132504104607919) (lf 4501501009324950503466) (lf 16643981390) (lf 132504104607919))) (node (node (lf 13624369291) (lf 1581121) (lf 1121530463204868280) (lf 13624369291)) (node (lf 3246879176145877778440) (lf 495439944778072078) (lf 83572547584016) (lf 3246879176145877778440)) (node (lf 105563922071696) (lf 53332555767837) (lf 12214452278) (lf 105563922071696)) (node (lf 133603213631667) (lf 7584211051) (lf 136355548954736) (lf 133603213631667))) (node (node (lf 5301985295) (lf 1630403) (lf 1056879) (lf 5301985295)) (node (lf 3959644179) (lf 12470512450370236071954) (lf 100065759117336) (lf 3959644179)) (node (lf 58827831894059) (lf 128658297348290) (lf 133053390143546) (lf 58827831894059)) (node (lf 531455546046693414) (lf 132507057856689) (lf 531455546046693414) (lf 531455546046693414)))) (node (node (node (lf 1597587) (lf 136901614297241) (lf 16712114419) (lf 1597587)) (node (lf 12013723795) (lf 14027399367) (lf 3293461) (lf 12013723795)) (node (lf 8117414157133615939724) (lf 1630359) (lf 128653330300956) (lf 8117414157133615939724)) (node (lf 96768768688294) (lf 108807751456828358694338600) (lf 16107044931) (lf 96768768688294))) (node (node (lf 109960827576454) (lf 35738222026781) (lf 2039929) (lf 109960827576454)) (node (lf 3691175943) (lf 6241755211) (lf 3342663) (lf 3691175943)) (node (lf 6509830161) (lf 8255152203) (lf 11677581358) (lf 6509830161)) (node (lf 131953275027600) (lf 129758144512202) (lf 16241279072) (lf 131953275027600))) (node (node (lf 112710479093899) (lf 106115557171377) (lf 1007723) (lf 112710479093899)) (node (lf 101715631349911) (lf 53331750412365) (lf 102264245534736) (lf 101715631349911)) (node (lf 368681) (lf 121510263619740) (lf 128655075131446) (lf 368681)) (node (lf 1548467) (lf 7449960551) (lf 1548467) (lf 1548467))) (node (node (lf 95667176464522) (lf 11953940565911115726914) (lf 70376932425838) (lf 95667176464522)) (node (lf 483355) (lf 1744981) (lf 10201186328) (lf 483355)) (node (lf 129205167022219) (lf 860261) (lf 12885540928) (lf 129205167022219)) (node (lf 101167352135830) (lf 132506990739632) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 1543626759) (lf 136902151184537) (lf 2007283) (lf 1543626759)) (node (lf 14161436819) (lf 15638077641) (lf 3326245) (lf 14161436819)) (node (lf 2147696654) (lf 53332287332377) (lf 11677319203) (lf 2147696654)) (node (lf 1450033) (lf 136905372803273) (lf 16643981379) (lf 1450033))) (node (node (lf 9597722763) (lf 12953559227) (lf 4722911483303528562744) (lf 9597722763)) (node (lf 10268893319) (lf 15906480331) (lf 3309923) (lf 10268893319)) (node (lf 53328528744465) (lf 67076383981642) (lf 128654538260526) (lf 53328528744465)) (node (lf 11289920815357025861650) (lf 1941613) (lf 128658296356966) (lf 11289920815357025861650))) (node (node (lf 112160656195725) (lf 106115490054304) (lf 16443613373) (lf 112160656195725)) (node (lf 7969822190145161576596) (lf 62127843434513) (lf 9664462864) (lf 7969822190145161576596)) (node (lf 100617059360903) (lf 576514084792107040) (lf 105565599039546) (lf 100617059360903)) (node (lf 1515669) (lf 7449927727) (lf 1515669) (lf 1515669))) (node (node (lf 114909770817679) (lf 1679561) (lf 8657969249) (lf 114909770817679)) (node (lf 102265051635858) (lf 16443416787) (lf 131951596797976) (lf 102265051635858)) (node (lf 128655344099466) (lf 4353927054535982596166) (lf 131954281152576) (lf 128655344099466)) (node (lf 1515577) (lf 67627817787443) (lf 1515577) (lf 1515577)))) (node (node (node (lf 10134610055) (lf 549471593488007194) (lf 16712114389) (lf 10134610055)) (node (lf 10268876947) (lf 15638012041) (lf 3178821) (lf 10268876947)) (node (lf 2214830105) (lf 16711885013) (lf 16107044899) (lf 2214830105)) (node (lf 62126769446959) (lf 1925227) (lf 15435874382) (lf 62126769446959))) (node (node (lf 10403045515) (lf 12953559197) (lf 136905574121688) (lf 10403045515)) (node (lf 819738705199775878) (lf 15906480269) (lf 3309941) (lf 819738705199775878)) (node (lf 106113677893785) (lf 1810525) (lf 102266795671606) (lf 106113677893785)) (node (lf 12550824083) (lf 132507057873101) (lf 131957099724906) (lf 12550824083))) (node (node (lf 3154239499) (lf 581699) (lf 15839494332) (lf 3154239499)) (node (lf 1269787) (lf 132505178579089) (lf 133050571571216) (lf 1269787)) (node (lf 100067236438150) (lf 63229100089443) (lf 12483035194) (lf 100067236438150)) (node (lf 2007189) (lf 4722875450107926216784) (lf 2007189) (lf 2007189))) (node (node (lf 7674638256168252850316) (lf 1630279) (lf 3187075) (lf 7674638256168252850316)) (node (lf 51131384569883) (lf 9003002018649834406036) (lf 100066027552796) (lf 51131384569883)) (node (lf 1433647) (lf 127558852821190) (lf 1597518) (lf 1433647)) (node (lf 35737953443865) (lf 134706483716275) (lf 35737953443865) (lf 35737953443865))))) (node (node (node (node (lf 1597575) (lf 16711622839) (lf 133605831098546) (lf 1597575)) (node (lf 10134659219) (lf 1035937878814244998) (lf 3244303) (lf 10134659219)) (node (lf 6936696433977169445004) (lf 1777815) (lf 10469621788) (lf 6936696433977169445004)) (node (lf 495422350444249102) (lf 1908841) (lf 15436636262) (lf 495422350444249102))) (node (node (lf 1122313) (lf 102816283967642) (lf 7986896999) (lf 1122313)) (node (lf 1677910023) (lf 128656552321218) (lf 3342661) (lf 1677910023)) (node (lf 4362346521) (lf 136903762026649) (lf 105564793733166) (lf 4362346521)) (node (lf 132503030849681) (lf 4501501008774590709802) (lf 15435874400) (lf 132503030849681))) (node (node (lf 13624500363) (lf 576496490458316832) (lf 8255332459) (lf 13624500363)) (node (lf 88520954929301) (lf 495439944778039310) (lf 85771570872336) (lf 88520954929301)) (node (lf 105563922038928) (lf 53332555702301) (lf 12214599734) (lf 105563922038928)) (node (lf 133602945163411) (lf 7584211047) (lf 136355683172466) (lf 133602945163411))) (node (node (lf 81605370723237347941498886) (lf 1663171) (lf 1007735) (lf 81605370723237347941498886)) (node (lf 221203) (lf 16309199059) (lf 102264782405656) (lf 221203)) (node (lf 102816082649227) (lf 133056343859394) (lf 136351925076026) (lf 102816082649227)) (node (lf 531455546046693398) (lf 132507057660081) (lf 531455546046693398) (lf 531455546046693398)))) (node (node (node (lf 106662426919046) (lf 12953526425) (lf 136905641320661) (lf 106662426919046)) (node (lf 14161207443) (lf 14564270279) (lf 3178789) (lf 14161207443)) (node (lf 8117414155484147122316) (lf 118761350283414) (lf 131951865233436) (lf 8117414155484147122316)) (node (lf 96768768688270) (lf 136905372803303) (lf 16107724912) (lf 96768768688270))) (node (node (lf 109961364447366) (lf 1423171021246398492) (lf 66528440295513) (lf 109961364447366)) (node (lf 100615582834835) (lf 7315628109) (lf 3162451) (lf 100615582834835)) (node (lf 6510092321) (lf 6241738779) (lf 11677728814) (lf 6510092321)) (node (lf 131954281685136) (lf 129758144512170) (lf 16643981408) (lf 131954281685136))) (node (node (lf 112710479126669) (lf 106115557105825) (lf 8255266875) (lf 112710479126669)) (node (lf 101715094462601) (lf 53331750412361) (lf 105562780467216) (lf 101715094462601)) (node (lf 1315106069726691362) (lf 53332555800657) (lf 131953610063926) (lf 1315106069726691362)) (node (lf 1466517) (lf 7449960527) (lf 1466517) (lf 1466517))) (node (node (lf 95667176464518) (lf 1646787) (lf 8658034801) (lf 95667176464518)) (node (lf 102814874558611) (lf 7852433429) (lf 10201333784) (lf 102814874558611)) (node (lf 102266259726474) (lf 893029) (lf 12885688384) (lf 102266259726474)) (node (lf 828762948696850582) (lf 132506990543024) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 4764852231) (lf 1531963) (lf 16443662549) (lf 4764852231)) (node (lf 7748434236364146507923) (lf 14027399305) (lf 3162419) (lf 7748434236364146507923)) (node (lf 2147663886) (lf 66526963769417) (lf 12214255651) (lf 2147663886)) (node (lf 35737416622125) (lf 131957033582792) (lf 16644595832) (lf 35737416622125))) (node (node (lf 10403029131) (lf 12685107357) (lf 4722911483303528431672) (lf 10403029131)) (node (lf 12282175639) (lf 14832771277) (lf 3211625) (lf 12282175639)) (node (lf 53330676293657) (lf 50583038410778) (lf 131953073193006) (lf 53330676293657)) (node (lf 12550856883) (lf 62129722712141) (lf 131956831289446) (lf 12550856883))) (node (node (lf 1171471) (lf 106115489988768) (lf 16376496348) (lf 1171471)) (node (lf 7969822186296669536392) (lf 62128917192781) (lf 126453501706256) (lf 7969822186296669536392)) (node (lf 127005875364007) (lf 576514084792041504) (lf 12482797626) (lf 127005875364007)) (node (lf 2007225) (lf 7449731119) (lf 2007225) (lf 2007225))) (node (node (lf 97317584773257) (lf 1745097) (lf 8657969217) (lf 97317584773257)) (node (lf 102265051635850) (lf 14832836821) (lf 133051108442136) (lf 102265051635850)) (node (lf 1053944579064422538) (lf 4353927054535982596134) (lf 133053792796736) (lf 1053944579064422538)) (node (lf 35737953558553) (lf 64329148424243) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 11208351879) (lf 103916399648939) (lf 2007253) (lf 11208351879)) (node (lf 10537345173) (lf 1663051) (lf 3195205) (lf 10537345173)) (node (lf 2214830097) (lf 14564368537) (lf 16241279011) (lf 2214830097)) (node (lf 62126769446957) (lf 61030076604459) (lf 15704342606) (lf 62126769446957))) (node (node (lf 11476787339) (lf 1581245) (lf 136905574121656) (lf 11476787339)) (node (lf 1253401) (lf 61028331806795) (lf 3252619) (lf 1253401)) (node (lf 106113677893777) (lf 6510321749) (lf 105565330604086) (lf 106113677893777)) (node (lf 16308986035) (lf 15906726093) (lf 133056611369066) (lf 16308986035))) (node (node (lf 5301723147) (lf 614467) (lf 134156258083004) (lf 5301723147)) (node (lf 3959660571) (lf 132505178546321) (lf 136349106503696) (lf 3959660571)) (node (lf 126455515504774) (lf 106994141352965631956762658) (lf 126456320278586) (lf 126455515504774)) (node (lf 1098981675520901268) (lf 4722875450107926020144) (lf 1098981675520901268) (lf 1098981675520901268))) (node (node (lf 7674638256168252850312) (lf 12027736542807803314182) (lf 3227907) (lf 7674638256168252850312)) (node (lf 121506840682651) (lf 1777875) (lf 102265050841116) (lf 121506840682651)) (node (lf 26941189349391) (lf 127558852821158) (lf 786499) (lf 26941189349391)) (node (lf 66524816023593) (lf 133605898215603) (lf 66524816023593) (lf 66524816023593))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172616883c90585 0x172e1e383c90b39 0xdd22e6c29304f5 0xf2c29943758846) (w 0xf5429b45cf8b6e 0x6122e7c5cf078e 0x66c12545d180b2 0x175607681128ba7)) (q (w 0x17142d5831b09e9 0x17661b1837c8baf 0xd62191c32304f5 0x114423645db825e) (w 0x108c1e3846c8bbb 0x17860fc81e48bbf 0x178e133826b0759 0x12e22f2c1f503d9))) (q (q (w 0x9b41dc84a1097e 0x12860b481928773 0x2ce059815503e1 0xeb225cc2cb06b1) (w 0x67412545e787f6 0x17ae1a1850e8bd3 0x17b616d813506b1 0x17be1e283cd0b6d)) (q (w 0x4bc2f8c0ed0229 0x108c212854a8be7 0x154c21585ba8beb 0x5940c245f78bea) (w 0x4bc09584d48bf3 0x17ee0e4800e8257 0xec224bc4c1092d 0x45a2fec18f0082)))) (q (q (q (w 0xfaa2ffc1290152 0xc9422146018776 0x181620684048c07 0x1572303c3bb0759) (w 0x11e42ae46098476 0x15ac007460b8aaa 0x183e2c0800e8c1b 0x632191c31f0645)) (q (w 0x2407a461182ae 0x6c410c40f581ee 0x1694212854481ef 0x18562a1800e8c27) (w 0x110230bc15703e5 0x7e42d74619864a 0x9b230dc5470ade 0x121424a461d893a))) (q (q (w 0x10342204485829e 0x187e11a8222892b 0x188611180430441 0xec2311c3c107d5) (w 0x10842bb462582d2 0x10942bc46278af2 0x10942d746298a7e 0x694129462b8a8e)) (q (w 0x18be20684028c5b 0x10f2318c363075d 0x11d42d74633881a 0xf041f7463588de) (w 0x15bc23885788c6f 0x11e423985ae8c73 0x11c42a946398c72 0xe3c29b463b8a8e))))) (q (q (q (q (w 0x7340f5463d8a66 0x113422885608c7f 0x161c1e3858e8c83 0x18fe0ab863e8c87) (w 0x64a322c1570705 0x8b42b2464782ae 0xf5c2b646498a22 0x9ac1c2464b8a4e)) (q (w 0x14ac007464d84ca 0x19462be800e8c9f 0x16ea329c0e10a11 0xe6232ac5a708e2) (w 0x195e1f783ed052a 0x19661e683c70b79 0x18d42d584710b89 0x8c40db82208cb7))) (q (q (w 0xa4c14c83f08cbb 0x19860d982188cbf 0x612331c31b086d 0x74c1114665832a) (w 0x58c0c446678396 0x19ae1c384348cd3 0x214dc29b0059 0x198a23dc47d08f6)) (q (w 0x58c10d447d83f6 0x19b60d881e68cc7 0x92a337c229048d 0x7e427c4671832a) (w 0x59429d467383ee 0x7e429346758ace 0x1141d946778a46 0xa5417040458086)))) (q (q (q (w 0xeca170c3ed07de 0x92a020c03f0082 0xeec1d7467983f2 0x5440b181928cf7) (w 0x19fe17d834c8cfb 0x61a340c3bb08ad 0x2a40f3468382a6 0x79a343c1fb0d0b)) (q (w 0x76c22b46898366 0x8fc22d468b88ba 0x1a3e1c883ea8d1b 0x127624e84c1095d) (w 0x60a257c23508b5 0x7ec2bc469182ca 0x1a5617b827a8d27 0x9ea1ccc39907d5))) (q (q (w 0xe5c21e469785e6 0x1a6e1ad83a08d33 0x95a34ec409086d 0x7ca34fc25903a6) (w 0x71411346a1838a 0x1a96114845c8d47 0xd62353c2f908ad 0x74c0f646a985b6)) (q (w 0x44a355c1c50446 0x109423e46ad81ba 0x1abe0e2840688fb 0x11b2358c1b903d9) (w 0xd8c20046b38842 0x1ade0e984408d6b 0xb1235cc473048d 0xfc235dc3c905a2)))))) (q (q (q (q (q (w 0x4f412a46bd871e 0x1b06076833a8d7f 0xa8c361c0e10675 0xa8c1d346c5889a) (w 0x7440ed82208d8f 0x1b2e02d81148d93 0x11b2366c3d708d9 0x71420146cf8846)) (q (w 0x10040e884068da3 0x1b5616883dc8da7 0xd8c36bc4170801 0xc3c18f84e28db3) (w 0x31236dc0a30152 0x1b6c271831b03f6 0x6c420246dd8a46 0x1b8611f82548dbf))) (q (q (w 0x19b420bc4170809 0x148c21286e10cee 0x1b7418f830f0196 0x1b6414386db004e) (w 0x149a013c5230a56 0x9c08d812f0dc2 0x19b420240278a5e 0x2a418782f90197)) (q (w 0x1b7620486de8cdb 0x109400480bd0cd9 0x2f629184e303f6 0x13ec336c0e10225) (w 0x13ea371c0a10dbf 0x46c09180db0142 0x1b9e11185248dcb 0x1b8c06d813b0dbd)))) (q (q (q (w 0xbec06546e38dca 0x4bc36f804b0212 0x324066820f0a4e 0x148c21286e303ea) (w 0xb4c16240c98a5e 0x16c08b40cb80b6 0xc3c0678026819b 0x1b6414380bd063e)) (q (w 0x4b408b40278a56 0x9c06484c900b6 0xc7c297830f0db6 0x1b6414380bd0a46) (w 0x1102013c52d0a56 0x101418e80bd8396 0xeec29b40c9881e 0x324013853a819f))) (q (q (w 0x42623a80ce804f 0x1b8236fc24104a9 0x149c27186e3841e 0x44c08d812f0252) (w 0xd52374c52f0db6 0xe2406746eb8686 0x1ba429140cf86ea 0x14ac143802701ba)) (q (w 0x12c02440278db2 0xd0c264805709f6 0xeac1aa86cb022a 0xbe4292840101da) (w 0x14b4297830f0d56 0x1a8e0b686a28d57 0x28c18783110d55 0x1a8c29280ed0226))))) (q (q (q (q (w 0x2dc18f830e8d47 0x1a8c355c12909c6 0x14bc013852b050e 0x1ba616783588d47) (w 0x10140e285dd0a49 0x1bb6051830f05f2 0x44a377c31b06a9 0x14b41e984230dda)) (q (w 0xa1c35186ab01ba 0x14ac29780c90a76 0x9e01386d90a66 0x13ec351c2090dbd) (w 0x4bc09184e30a4e 0x33a355c11b0252 0x42429740cf86b6 0x138a013c0270213))) (q (q (w 0xea436b46ed8252 0x89a013c0270753 0x1b5e2fd84070756 0x1bc618f80b1061d) (w 0x44c29280dd0dad 0x1bc427181290baa 0x3c143852f0db6 0x5ba36bc52b004e)) (q (w 0x1b6e20383b30bf6 0x1b5c29181c7082d 0x9c00786db06c6 0xf4c23640278a56) (w 0x9e1d48026838f 0xd0c1d4c23b09f5 0x101236bc45b082f 0xcf436b46db8376)))) (q (q (q (w 0x1bc611986be8daf 0x1b5c1aa46f3841e 0x83c37246d78826 0x1324293831f0052) (w 0x4a4096812f09c6 0x1b5c29246e58a5e 0x1b5e1e984230bba 0x9f420980cf0801)) (q (w 0xc6c27180b5061e 0x14bc37286d70622 0x9e29683d3004e 0x138a067c4a704d9) (w 0x90435f44a781aa 0x324013853a8daf 0x9e36c81090a66 0x14dc2e7838906e9))) (q (q (w 0x42605b84e28193 0x91a064c0c90a65 0xb2c1ab46e5826e 0x1b561c486d48deb) (w 0x4dc1aa46f787a6 0x1bee33b84388df3 0xd4237ec2d107bd 0x840af46ff8622)) (q (w 0x9ea380c1eb03da 0x9e2958027077e 0xd5a381c0ed0671 0xa7c19a47058246) (w 0xbfc20886988e0f 0x14cc01384230a76 0x114411c85248e13 0xbd4179845b08da))))))) (q (q (q (q (q (q (w 0x14ac23a83bf04f6 0x1c242e78537004e 0xd42384c3bb0a5e 0x23c0f6470b85a2) (w 0x1ade35b845a8e1b 0x103413d82f105e6 0x1c3e2958027077e 0xdf2388c42f07b9)) (q (w 0xc2401347138736 0x1c241b1870f0e26 0xc261c7843c804f 0x1bfa013c3bb004d) (w 0xcf41a8470985a2 0x1c5620684568e1f 0xd2c27d813106a9 0x87238bc715067a))) (q (q (w 0x8c187471981da 0x1c7605481128e37 0x1b6a38fc4750a5d 0x1c2c29647218822) (w 0x1a6419e83110a5e 0x9c38f840d0e2a 0x1294136471f8a6e 0x108c23784328e47)) (q (w 0x1c3c22e44338712 0x1c3c20b83508e1f 0xb4423684510a4a 0x11bc2e785330846) (w 0x5b41d847258a6e 0x2d4058800f054a 0xd841ba827d061e 0x9b425284b1096a)))) (q (q (q (w 0xc6c18b831309c6 0x114429287250622 0x14c428a852908da 0x108c23783f30a56) (w 0xaac29b85cf0712 0x14bc296839d0a66 0x14ac13d871f0a76 0x4a41aa4375804e)) (q (w 0x12960e6845888df 0xb1228ac40d080a 0x9c28a45cf80b6 0x3841d485248a2b) (w 0xcb416243a981da 0x11741d48114865b 0x14bc264812d00b6 0xe6415b82dd0a5a))) (q (q (w 0x14ac13d80270a2a 0xc441aa437586ea 0x127624e826c8a2b 0x4b429381a90991) (w 0x1144360471f825e 0x1144071833a8d83 0x101401384a48e4b 0xbf2393c375081e)) (q (w 0x11c15442fd8142 0x422394c3af075a 0x42629386770402 0x115a33bc4710a5d) (w 0x1c1427d472b867a 0xb4422b8349067a 0x195a382c6770a6e 0xcf41ab472d8e3e))))) (q (q (q (q (w 0xe64165872d08ae 0x104c29d86770e0a 0xdd4393852f0a5a 0x87c0b74375804e) (w 0x19de36c8374843f 0x101c023821f08b9 0x19dc13d82b30c62 0x9c1b183ad0a56)) (q (w 0xe3c1f5421f86ea 0x101e0fb824a86eb 0x19de0f6802103d5 0xd9a36cc20b0881) (w 0x9a4175436784d6 0xaa613382a885d7 0xa9a143c265050d 0xdc420542a784ce))) (q (q (w 0x102e23c85da86e3 0xe3213fc25d04fd 0x5240da436d86da 0x6d613082e48293) (w 0xd82172c14b06bd 0x11c423e414b8296 0xd8623a85ec86bf 0x18fa1c6c4750d51)) (q (w 0x11e41aa424d849a 0x17b623a86f688fb 0x231fc4710e1d 0x120c00044818902) (w 0x623f80008907 0x53a23fc48f029d 0x124c0a7448f8922 0x124624f826c829f)))) (q (q (q (w 0x12ca136c4a304d9 0x130425444938982 0x12462618490893f 0x123a000c4bf0001) (w 0x12ec136448f8976 0x1236258848c84db 0x1c8a240c4b10901 0x126c24144a38962)) (q (w 0xb9613182e48907 0xb920a5c2630295 0xdac0a542e586d6 0xdae13583648297) (w 0x3a24dc26b001d 0x161c007425b84b6 0x12c62c9800e8953 0x3a259c58f001d))) (q (q (w 0x165c00744bb8a0a 0x13062c5800e897f 0x1b2a261c4250bc1 0x11342364505825a) (w 0x1aa615183348bc3 0x5ca37bc2bb07dd 0x10c07947058086 0x3b410c470f8446)) (q (w 0x1c9e1e785e08e47 0x91a397c3cf08d9 0x1cbc29a47318402 0x103e20783088e67) (w 0xfba16ac2d50b9d 0x109423645cf8ce2 0x1cde10782548e6b 0x1ce60d882e30809)))))) (q (q (q (q (q (w 0x88239dc3b50d35 0x179239ec2230e0a 0x8d422e45e58362 0x1d06142864e8e7f) (w 0xce23a1c42908d9 0x1124236474581c6 0x1d261da83dc8e8f 0xf243a5c4490d65)) (q (w 0x42410084a68e9b 0x11b2084c52703ea 0x7c00744a78792 0x1d4611887368e9f) (w 0x92a3a9c0e10229 0x1084253475583ea 0x11b23abc5370a76 0xa8c16147598896))) (q (q (w 0x1acc29d475b879e 0x1d7625385368d67 0x1d723afc1d308b5 0x28c08947618892) (w 0x1d9622483348ec7 0xf0a3b3c2090d7d 0x9ec209872b004e 0x1a8c27147698a56)) (q (w 0xd6409781290a4e 0x1bb637683588d47 0x129c21286a30a45 0x14dc168834309f6) (w 0x14dc16883510a76 0xacc1d646a38a5a 0x105c0b783ae8ed7 0xcf4395845d07f6)))) (q (q (q (w 0x1dbe20a872a8edb 0x1cec20047718782 0x9ec20982e70e56 0x11f23b9c52b0ee2) (w 0x8fc29387758266 0x115c22c834b09f6 0x6d23bbc4150782 0xb9c36d41b5893a)) (q (w 0x1ddc24ec27b0826 0x1cbc21285230ee6 0x14e429583cf0546 0xfec15283ac8db7) (w 0x1a02395c72b0eda 0xd8c1fd8399056e 0x1c1e38383ac8edb 0xb9c13d872b0eda))) (q (q (w 0x14d4013821f05c6 0x14e429d852b0db6 0x1172351c52d0d46 0x1c4a20bc33d082e) (w 0x18c41b1816d0e82 0x18c610f82e9004e 0x1a0236dc70b0a6d 0xeb41598741882a)) (q (w 0x1de6013852b0e52 0xfec3b686970d01 0x105c36d86978ef2 0x149429a8027043e) (w 0x14ac3518451089a 0x1cca351c5390a5a 0x5c13f47338776 0xf2416285c9002f))))) (q (q (q (q (w 0x1d3429d477b85a2 0x1ace22486b28e9b 0x14d43bec3bb0d15 0x14dc3bfc6b3079e) (w 0x14b43c0c33d0e9a 0xb2c38f83ee8f07 0xeec38fc35106aa 0x14dc35983cf0a6a)) (q (w 0x14b42978783094e 0x1a8c224853b0842 0xcf434546a38a5e 0xd2c13d47838776) (w 0x1e1e22e87858692 0x4bc27d85270482 0x11623c4c52b0246 0x92c114810903ba))) (q (q (w 0x6540d485270492 0xb2c16983ef0992 0xeec3c4410986ae 0xea43c384fa8f17) (w 0xcec1d4c52b01c2 0xeec3c581088f1b 0xf241e785370a6a 0x14ec29687810e96)) (q (w 0x1e0617183348213 0xb441da871108d9 0xd8c17187068e23 0xa8c3c64707843e) (w 0x14cc383c7070a6a 0x1c443c5c46d0846 0x1e3634d84008e23 0x9ec151841305ce)))) (q (q (q (w 0xed401383c10a6a 0x1c4429b878b0a56 0xb0419b47118a5a 0xea408a80c90583) (w 0x14b429d86310f12 0x14d410f82e3004e 0xcdc3b68778866f 0xaac25184b50296)) (q (w 0x9c10f82e704f6 0x114422685250a6a 0x14a4298852b0e22 0x14e429d8313062e) (w 0xd8c3bc43378212 0xf3c29985370a6a 0x1c4629683d30792 0xa8c23684230ef5))) (q (q (w 0x9c29a844d0edb 0x1cac10f4779862e 0x14d2395c5390ed2 0x1494228872b0eda) (w 0x14e429b8779082e 0x14c41a084910956 0x105e18b83130a52 0x1cae20982e705f9)) (q (w 0x1cac3b4c77104f5 0xcf41a184fb082e 0x42429c8711066e 0x14ac351831b09c6) (w 0x426296853b0a5e 0xcde29787090a6d 0x105e22487570a59 0x1a8e24884ab0ef5)))))))) (q (q (q (q (q (q (q (w 0xe2e351838b07b9 0x1134151875d0846 0x14c41da80270a6a 0xb441e4853b0a52) (w 0x129a1eec5390a6e 0xf743b746a388a2 0xd0419f84170a72 0xcde296852f066e)) (q (w 0x112429d84210e65 0x105e121845887bb 0x7ba353c2f70d4d 0x73411f86fb016e) (w 0x38c37341ef83a6 0x74415f833b01ba 0xe1c0f784590c7e 0x13ec1d683eb06f6))) (q (q (w 0xcac1a582b3056e 0x14d4353827b0d16 0x1d2c1e983cf0a66 0x14ac210844907ba) (w 0x7be188853b0a5e 0xa8c20982f10f19 0xf0429a827b089a 0xf7629583b5004e)) (q (w 0x1a9c13d83110eed 0x14e4388852b07ba 0xcdc296852f03de 0xf3c3a541ef8212) (w 0x1c441ee852c8c7f 0x1a9c3b443dd8a72 0xcf43bf853907ba 0x14ac084833703de)))) (q (q (q (w 0x12ac00b41098a5a 0xd3c24882c50586 0x83c35f41ef862e 0x4bc29383378482) (w 0x9d413b868b069a 0xc6c27181090776 0xe441be43dd8a76 0xf741ab46e78502)) (q (w 0xf7408d835687bb 0x13ea1eec3cf0a6a 0xe44084813b0d86 0xafc16983eb0992) (w 0x14dc1dd83dd0596 0x14d41e985330e9a 0xc6c27186b3079e 0x6a412b43dd8a76))) (q (q (w 0xfac1c881088d87 0xd441aa82cb0236 0x14cc3a685370776 0x1acc1e7853507a6) (w 0xcf43bf410987ba 0x4263a685370212 0xf7608487070a71 0x1aae29186ab06ad)) (q (w 0xb4429d875d084a 0xd8c37346b38a6e 0xa4414683ea8df7 0x1c4437d8532851b) (w 0x14d4359846d07a6 0x1c1e08485390e5e 0x1c261f7829507d9 0x1272388c6fb004d))))) (q (q (q (q (w 0x7b224ec52b0782 0xc3c1ff872f840a 0x14e424e86e70502 0xe1224ec0b70a66) (w 0xba4327828502b6 0xeb4394821f054a 0xa9629583630df6 0x148c24e83dd0a65)) (q (w 0x1acc3838423084a 0xc4429d831b09c6 0x5c16143dd8212 0x8240d54017858a) (w 0xfac1ff82df03da 0x1c241c886e7061e 0x2dc24e83dd051a 0x108c21285330a46))) (q (q (w 0x42429c83110e0e 0x1acc29d831b09c6 0xfc2161c70b0357 0xf0413d43dd8352) (w 0x1ace29582ed093b 0x6d2152c7110549 0xcec19a80850d66 0x1b9a042c5290a62)) (q (w 0xb3c16680850d36 0x11ac0d583b506a2 0x148c15285350546 0x14ec2118533084a) (w 0x14e416185370e0e 0xb0c29b871f0212 0x1ccc29b40858356 0xd8c1d641ab894e)))) (q (q (q (w 0xa7c1518535036b 0x14a4298853303de 0x1172161c33f0682 0xcf40d583358486) (w 0x6ae042834309f6 0x14dc161834f0e91 0xa8c0f742c38a72 0x148c16182a50a6a)) (q (w 0x108c212842f0a66 0x14a429881ab08d6 0xd0408485390a76 0x10020f7c085067e) (w 0x1b9c3b942a585ce 0x14d415183a106b6 0xa92161c3b50e22 0x11ac16142a58826))) (q (q (w 0x6ac2118533010a 0xcd408485390a76 0x2141a184fb067a 0x12ac16880168587) (w 0xcd629485310922 0xd3e0dd84150805 0xa8c29a84ab86c6 0x14cc29c8289066a)) (q (w 0x14d4151838a8513 0x14c41da8289004e 0xd0408485390a52 0x108c2358085067e) (w 0x14ec0d584250a46 0x426161853705a2 0x117412085db0a4d 0xb0c084853705a2)))))) (q (q (q (q (q (w 0xcf41a184fb03de 0x4bc1234085810a 0xe14148837e8213 0x7be16883588357) (w 0x91a144c2350449 0x179c34042c383ea 0xacc39443358776 0x8920dac363036a)) (q (w 0x1802113c227039a 0x100a1c5c2930532 0xd8c2edc415037e 0xed420a84568bcf) (w 0x14dc2f385330bda 0x1144292853b0e82 0x112429c844d0a6a 0x1a5c10f45ed810a))) (q (q (w 0x116234bc3bb0a56 0x3c411243fb87f6 0x3220b6c16d0d37 0xaac25184b50296) (w 0x1b6c13d83170626 0x14ac10f863105ce 0x149429d85290a62 0x14e4226853508a2)) (q (w 0xb0408a40c98892 0x3243c483a905c6 0x14e410f80270d2e 0x21422685350892) (w 0x88a064c5ed067a 0xc3c1fe80a30d5a 0xe2c396872908b2 0x9d429583bb051a)))) (q (q (q (w 0x193a0a5c23b0bce 0x25a155c0b50162 0x193c2fd80ef0136 0x138c155830f0506) (w 0xb441a883110636 0x14ec295814b0a6e 0x5b42248539067a 0x9dc13a834d0476)) (q (w 0x113429a85ed0192 0x25e04284510a4a 0x14da0a5c3fb0e51 0x52c1da83bb0daa) (w 0xd34299823b012e 0x32413a82770bce 0x149429c85350bda 0x11a42288449089a))) (q (q (w 0x21629d852b010a 0x45a04bc7050445 0x7140f540c98146 0xa0e15182c48297) (w 0xd5a042c0850a5d 0x109c0e342ab85a2 0x82c12941c78a66 0x8e011815c8583)) (q (w 0xdf2189c3c108ad 0x7c2011c37f0046 0x4521d4c1f30396 0xc7413d43fb81ba) (w 0xc9c13d44b58642 0xadc2e643278652 0x1e2425c453185ee 0xeec1c7838b07d6))))) (q (q (q (q (w 0x81c21f44b98622 0x8e422d45cd8836 0x1d1c29c45ed8836 0x1a5e10384408c63) (w 0x6dc11146ad883a 0x106c18446b3846e 0x116a382c0850dab 0xd0c27d841b0486)) (q (w 0x1c143b04707867a 0x10a435547118a72 0x14dc16887070e22 0x21429785390e0a) (w 0x1aae29c8449038e 0x18f61e983c90c79 0x10f2318c3c90c61 0xe3c36d47058836))) (q (q (w 0x1c1e0db81ec8db7 0x13ec121874908bd 0xb44385833d0686 0xe1c21d838f0a6e) (w 0x214235852f0622 0xc44376445f8d56 0x188c29b46ed864a 0x117c37682cb05a2)) (q (w 0x21435584b50a5e 0x18f4236445f8a56 0x188e04285390892 0x21431884b90a6d) (w 0xc141be44b98d56 0x117c31184b906d2 0x71c29786ab0a56 0x87a0e3c5390892)))) (q (q (q (w 0xc062ec828f0602 0x87a22fc4110d2d 0x148a10fc29905fe 0xc04299842b0b9a) (w 0xc0622f821f843e 0xe4c01381b50e29 0xc0429140278a56 0x10f401385330856)) (q (w 0x2140e3840d043e 0xc0636d8532843f 0x100225cc2ff0801 0x1be429345338f02) (w 0xb4c29b84c907ba 0xf761a882cb05a2 0x13ea23ec13708f9 0xcf41a1845b0486))) (q (q (w 0x12e2180c3010993 0x12e6295837306ca 0x8a412086e50a4d 0xcf41a1845b09f6) (w 0xc0421f83dd03ea 0xc4419284e30972 0x14bc0e38085081a 0x1d2422c4301843e)) (q (w 0x110423582d103a6 0x71c206843d070e 0xd9429943dd810a 0x14ac1ee8537071e) (w 0x10f429a82a308ce 0x132404281c7081a 0x2140e38301081a 0x88a10fc21f0a5e))))))) (q (q (q (q (q (q (w 0x6fc2024301838a 0x1c5c27143658822 0x14ac25a8325077e 0x71c04283110a5e) (w 0xf3c10f85e087bb 0xf761ee84b98a6a 0x1c5422c823b0699 0x9dc3a484c9881a)) (q (w 0x1494013869904ea 0xe1c22684510a6a 0x11b41ec840d087a 0x18f410f852f05a2) (w 0x71c1ee840d087a 0x74c22c4027810a 0x14dc25c83bb043f 0xf742068441004e))) (q (q (w 0x57a013c085038e 0x106413d4085871e 0x110c1068022838f 0x12e6076811887bb) (w 0x121213bc2770699 0x9520cfc19f0342 0x82c12a41a1827e 0x13ee159869489c7)) (q (w 0xeec1c586a704f5 0xf761c783dc8a4b 0xfe2299c3930879 0x9c29645358362) (w 0x188e1098440804f 0x1a2a178c2f105d5 0x107c13d46318782 0x17ee2fd82228c7b)))) (q (q (q (w 0x116a34ac41b0881 0x1a9e11f86978836 0x9ec11f82bb08b1 0xbdc29582990876) (w 0x114c108843e8877 0x149c353843b07d6 0x14dc238853b08f2 0xf040e3443b88ea)) (q (w 0xe5411f845d08b6 0x106c22241c78a56 0x106c22c46a78422 0x94a36dc23f0d57) (w 0x8fc36d83e50422 0x11e4293843b0d4e 0x11d429b84710a76 0x1a9e11f845c8877))) (q (q (w 0x9ec10882f9087d 0x14c40e386a70782 0x11e4293852b0526 0x11d429b84710a76) (w 0xbec13d46a78876 0x71c11f82b708b2 0x71e295829507c6 0x844222845504a5)) (q (w 0x1a9c0e386db07ce 0x14ec23c85270876 0x14bc23a853708e2 0x115c298843c838f) (w 0xf8e0d98684852b 0x11621f3c41508b5 0x71c013443b882a 0x71e16d8356804f))))) (q (q (q (q (w 0x23e010808f001d 0x154a222c44d0a99 0xc441ac44558402 0x14de37784e48a57) (w 0x45229dc1a70995 0x67412446a780ca 0x39407484828dcb 0x65c0cc847e8ddb)) (q (w 0x39c075848088ff 0x1c461a187748df3 0x53a31bc2dd0c6d 0x153a0cbc1970332) (w 0x153414983c90c02 0x6662a28299079e 0x1014149c1cd08b5 0x15341e785448e2b))) (q (q (w 0x148c282853a8e2f 0x13f42a283d701c2 0x1494318834b0a8e 0x1c5c1dd83ef0a86) (w 0x153c1e485448a77 0x15c08a453b8a76 0x1c7e03581908c63 0x14f4394c0ed0a09)) (q (w 0xac426585470c4a 0x153c29d82dd0572 0x1cb61eb85230792 0x153c29d85310d01) (w 0x1cb413d82f90792 0x63a0ccc5430332 0x5a411242f9834e 0x6660cc85448a77)))) (q (q (q (w 0xdee1bd83e90321 0x6420ccc1990e2d 0x6fc11043e9834e 0xebc15a82a88e2f) (w 0x72411142b58766 0x1cce23c846c8e5b 0x22608680890221 0x882150c2a10749)) (q (w 0xe62048c2250122 0xa8c19d47418576 0xdc625e83708e9b 0x61a25ec1650745) (w 0xe1c1f0475782a2 0x1d86046800e8ebb 0x7c23b4c167044d 0x5741c2476d82ae))) (q (q (w 0x15740b285a88edf 0x1dce14283848ee3 0xd320b7c16f0765 0x116c22c87758576) (w 0x60e0a881828eef 0xfaa3bcc38f06fd 0xefc25243eb872a 0x129413484b4894b)) (q (w 0x2f420684030802 0x134a05ec40d0806 0x45a252c06500b2 0x1dfe054877b80ca) (w 0x133a0f7c47503dd 0x141a3c0c56f025a 0x4ac3c0478981be 0x1e06032856c8257)))))) (q (q (q (q (q (w 0x1e2e26e81a30aed 0x63c0c6803d0e9d 0x1d3e1128091007b 0x8823c6c2d306ad) (w 0x16823c7c1cb03a6 0x138216dc2d305b6 0xfb23c8c5130636 0x5540f947938776)) (q (w 0x169416984de8f2b 0x1e6620684588f2f 0x5a43cdc2bb0785 0x75c3c7845b08b2) (w 0x1e7e11c82208f3b 0x95215ac1690569 0x10123d0c2310f1e 0x116a3d1c72d0126))) (q (q (w 0x95a3d2c4590f36 0x1e7412a47a7846a 0x6423cec1a50462 0x1ea63b0801d0042) (w 0xbec3c282b70699 0x110414c83968f57 0x10c11147ad887e 0x1ebe0e881db0d92)) (q (w 0x94a3d8c02b01a5 0x11e412547b3846a 0x11643d5845c8f6b 0x1ede1c783ec8f57) (w 0x11623a2c4510e89 0x11623dcc41b0472 0x8fc31647bb8776 0x1efe0e9843e8f7b)))) (q (q (q (w 0x116a3e0c4a50309 0x9ea3dfc41b0f7e 0xa3c2ec47c385be 0xd8c05e428f8532) (w 0x1f1e0da845c8f8b 0x7aa3e4c2030dc1 0xfc0c647cb83a2 0x17f60b585fc807f)) (q (w 0x14201fc03f0321 0x47438e4051857a 0x8541198254857b 0x1f3e15c83b08f9b) (w 0x151206dc09f01b5 0xf442fc47d180ca 0xda613583688bf3 0x13ea047c269011d))) (q (q (w 0x4f43e644fb84ce 0xdc61fa83708f9b 0x1caa1fac0bb0f29 0x11d4155431f863e) (w 0x12f622784bc8e57 0x1cc2253c475094d 0x11cc2e7473188e2 0x1b4001806e8b9f)) (q (w 0xebc02382a880db 0xd2418f4047875a 0x7260e487a280df 0xb5218fc3d10979) (w 0x4dc39842d58792 0x1cc623b85e8897b 0x6000848700cd 0x153a033c1d704a5))))) (q (q (q (q (w 0x8fc12944878776 0x5d23d1c2030f2b 0x94a0bac18d007e 0x5440c847d38406) (w 0x1f5e0e681ec8fab 0x1eb200ec01d03e1 0xf23ecc1f102ae 0x6ac1cd47db8086)) (q (w 0x80c12a41ab86fe 0x1f7e1c7843e8fbb 0x10fc3f0c1d103d9 0x1f9604580f28fc7) (w 0x88a3dec2030f79 0xeec39f47e78116 0x1fae05b81ec8fd3 0x6aa3f6c00501e5))) (q (q (w 0x62c12941ab82ae 0x126232ec2310cba 0x5a43a7448f891e 0x1fbe05384828933) (w 0x8823f8c06b0325 0x840f647f3838a 0x1c1a3fac1c50296 0xd741d147f78042)) (q (w 0xdac14283828ff3 0x106417b84408ff7 0x1ff61d983c28833 0x7aa00ec01f0039) (w 0x2e40f647ff836e 0x200e0ab81ea9003 0xc1c22181d70611 0x8e41114805871e)))) (q (q (q (w 0x20261c78022900f 0x94c22c83e5087d 0xc7e1ae831e9017 0x202e11f841b1015) (w 0x1662406c40d087d 0x113c10d480f8546 0x198622586609023 0x882409c2a30d81)) (q (w 0x8444054815846a 0x5440b1818c9017 0x112c2238560902f 0x206e21585b89033) (w 0x20760d9842903cd 0x151240fc47108d9 0x1352141c54d0506 0x16ea410c1250252))) (q (q (w 0x1742411c55302a6 0x91a412c3d102ca 0x3a413c1f7024e 0x18e2414c0b1016a) (w 0xf5c2cc482b8836 0x16b2417c52f105b 0x11b42258831882a 0x20ce415855d105e)) (q (w 0x76c3d787e7001d 0x75c0f581ed0042 0x1084418483583a2 0x6742d588050b5e) (w 0x20cc2cc8065030e 0x1c04297856f105e 0x7440f681eb02a2 0x20ce2c0883503ae))))))))) (q (q (q (q (q (q (q (q (w 0x61a41bc0650b31 0x20ee1eb883980ca 0x175241ec41b0cb5 0x76c41982550236) (w 0x75c0e881ed0146 0x20ce2c088350aba 0x10942d684110b5d 0x1124418483f8852)) (q (w 0x151c41f846c9063 0x11b2420c8311066 0x20b4236484387aa 0x20cc2a3883f0a5e) (w 0x46c3bd852e905b 0x16640ed81d704aa 0x1afc3a98508907f 0x16441f80a909de))) (q (q (w 0x46c41985470a5e 0x20f40d484d504aa 0x75c1298831105a 0x20ac420452f83b6) (w 0x16408b46bf8a5e 0x1afe41786be80b3 0x20b61eb83d10b3d 0x19760db865d03d5)) (q (w 0x1972417c1a304ad 0x714202465d8406 0x20ce228833a9063 0x1d260b18749075d) (w 0x88a18bc3170dd1 0xabc1dc46e9837a 0x1040b5818e855f 0x3a6074847a8083)))) (q (q (q (w 0xee620882110881 0x9ea208c1510985 0xb7416f8327081e 0x72c316440f8d7a) (w 0x1024335483d839a 0xa7414b83f08cd7 0x34400d829a852f 0x20fe0e981d901aa)) (q (w 0x582420c47308d9 0x90c1f34161803e 0x6cc2258722908b 0x211e20486808e47) (w 0x94a424c40d08b5 0x10ac421484b841e 0x197c15d827a909b 0xf94011465f87de))) (q (q (w 0x39607280e8909f 0x622074c21104a9 0x11e4421485180ca 0x18402e84809087) (w 0x1e643cd884880bb 0x12061dd83ee80c3 0x198232fc2f70cbd 0xb743e1479b8452)) (q (w 0x214e05185d48f87 0x1db40f5803f0f51 0x75c10f47a982ae 0x215638487aa843f) (w 0x1e1242bc15702e9 0x125440688490532 0x216633787aa8533 0xfc242dc2df0d1d))))) (q (q (q (q (w 0x173242ec39105be 0x106c3d245cd871e 0x1e1e42d878690bf 0x21860e681d303d5) (w 0x7ca431c0650be1 0x55c3b688658396 0x17bc32c85b490cf 0x19660fc82468bdf)) (q (w 0x21a62df83cf0b45 0x43a435c1b10985 0x66c33c405180a2 0x1a6e0b3869a90db) (w 0x8ba437c11b0ec5 0x1cac2a7422f891e 0x1fc60b487f0891f 0x1102438c78d0995))) (q (q (w 0xf142d0487383a2 0xe3c2a743c5879e 0xb4426d48758a96 0x167216dc2db09a6) (w 0x88a43bc3d707aa 0x1932082c10501fe 0x153a43cc00702ba 0x1154272487b83de)) (q (w 0x1a4c27444558ce6 0x20b423646738ce6 0x110a43ec0270d27 0x106c311487f871e) (w 0x112422685be8c47 0x1172441c46d1103 0x22163c2827b0782 0x1702341c3d50d05)))) (q (q (q (w 0x1362443c5c50776 0x144226dc4db0776 0x7e42f448898dd6 0x8e441a84589117) (w 0x1a7634e8458906b 0x22362cf84470b45 0x168237ec19d0df9 0xf5c41683cb0776)) (q (w 0x224616d8356911f 0x15ca449c44d0b3d 0xcf428a48958bc2 0x169443684d28a2b) (w 0x168244cc545112f 0x168a44dc3d70796 0x1d4a44ec5450e86 0x1d4c280489f80ca))) (q (q (w 0x143a451c7811143 0xa1c18748a581c2 0x140588093114f 0x225c2b648a981e6) (w 0x1e3426748978a8a 0x22b619286229157 0x136c300866b08b1 0xd5c22682cb09b2)) (q (w 0x7e421283d908da 0x8ec438878d09be 0x9c44888ab07ae 0x221a335c027112e) (w 0xb1437e82a30cf2 0xed41eb82d30336 0x17a42f084da8cf3 0x19e426f81f9084a)))))) (q (q (q (q (q (w 0x19e619e845d07ae 0xf5c14186fd090d 0x19e426582d3076a 0x11b2141c33d08ba) (w 0x18a4169832d865a 0x19ac1eb8283099e 0x514252823b112e 0xa0e45680270236)) (q (w 0xa0c243c8ad0c71 0x18e443685ae8507 0x15bc2a384d5115a 0xa0e013811b0506) (w 0x92415580fd0229 0x2272155c19d00ca 0x1a9a33cc5a30892 0xd1406746a7914a))) (q (q (w 0x20a406b4345868e 0x87c3d781dd00ee 0x216c18887ab07de 0x223c2ce869d08b2) (w 0xd1e2be85a507aa 0x10ea34ec2dd0901 0x11b444986fd8776 0x169421283470cf2)) (q (w 0x17a42d0866f0a8a 0x15142b685a503f2 0x144a1a3c6390236 0xaae2f481f90556) (w 0xaac33cc75309f9 0x1c9c28642ab80ca 0xb7433f485b884a 0xeec240845d08b2)))) (q (q (q (w 0x7e4125819510b6 0x9c44f867f8a26 0x19415586a70cf2 0x9c31c88a3004e) (w 0x216e3a985128557 0x196433c486d80ca 0x8a4451806510da 0xaae01386390556)) (q (w 0xd1c155889f0a11 0x9c141813b115a 0x10c412542838236 0x15f44478834868f) (w 0x8140db87ea8cf3 0x1cbe0e2872e90db 0x2dc39748718b46 0xa0e4368282912f))) (q (q (w 0x452451c0df0229 0xc9c31141818302 0x22960dd81ec864f 0x102a455c64108d9) (w 0x167a457c4cd05a6 0x1772458c5a10902 0x1d5c0f848b387ae 0x1e34212832c8eaf)) (q (w 0x22d616983d708f2 0x10bc19a83e10ac5 0xcf4196830f0ac2 0x159413e829f0546) (w 0x1d2c16382c506ae 0x14f405b88af0622 0xb4c4568567116a 0x156c26683d70336))))) (q (q (q (q (w 0x9f623c84a50236 0x1faa14fc4a50be5 0x226219ac20d10e6 0xa7c13e442f88f2) (w 0x166213ec283004e 0x9f42f9c55d10c6 0x9f614180270236 0x22662ad889f09fd)) (q (w 0x8b4124817f0435 0x1943c4850708a2 0x144a0bfc5f108f2 0x22623c4c4fd084a) (w 0xa0c013811b02fe 0x46c2f9827d0276 0x1faa13ec283004e 0x91c07bc1f501ee))) (q (q (w 0x15543c085f08be7 0x46c141802704fa 0x16d40b684a884fb 0x9ac132837c8507) (w 0x22d60df873c915f 0x1e1a3dac12f0f69 0x22de11d83bb10f2 0x1fb245cc3bf064d)) (q (w 0x28c45240038006 0x229633a85c08fdb 0x226c1c782130c05 0x9c1eb83d50b3a) (w 0x223c3d588b09177 0x8a40ca84d310ba 0x7e4123824b0ba6 0xf2c09784790a8a)))) (q (q (q (w 0x16742be889b07a2 0x19e41eb85a507aa 0xf2e01383d71176 0x20ea2e9c7550929) (w 0x11e40f1c24b03c6 0xcb43954679825e 0x64334475585a2 0x45406e86f9044a)) (q (w 0x1cca00cc197022e 0x1bc13d46698cf2 0x21743c385c70782 0x154c2cb85f70852) (w 0x137c155823b0e66 0x6540ce85c50336 0x16941e5812f0cd2 0x19a64568553004e))) (q (q (w 0x19e623380650ea9 0x11740da88231075 0x11e41148679110e 0x16942cb83cb025e) (w 0x171c22685c1004e 0x92445686690892 0x1eaa33cc12f08f2 0x120438482ab0476)) (q (w 0x66c2e2888709be 0x170433c8195033a 0x4bc0138669089a 0x19a645685970b4a) (w 0x144c08a80dd0d65 0x4bc2d280650ea6 0x19a645680270cd2 0x1ed233cc4250e65))))))) (q (q (q (q (q (q (w 0xeec42c46f983f2 0x22c42d084d305be 0x1be40ca819d0336 0x7e433c8893089a) (w 0x134e2be812f08f2 0x21c237cc4210b45 0x21c23aac0b70892 0x1d5439980b70842)) (q (w 0x1e1a269c4d30a8a 0x153224ec85d093a 0x5ec0bc82e50746 0x18741178493116e) (w 0xcfc265854f09fa 0xb4c16882cd0686 0x1084218840b06aa 0x85c39985f50846))) (q (q (w 0x150428b854903fe 0x4bc18b824b03f2 0xcb41ab417b88f2 0xb4437e854e85cb) (w 0x11342a8854d05ca 0x7e40bd874b08ce 0x19409784790496 0x1dca0bdc229004e)) (q (w 0x5440a985b706c6 0x1cb40b184b30312 0x5b408a80dd044a 0x4bc35385bd0b86) (w 0x21520b6c22900ca 0xa0c1dd8481000e 0x193424e42838b6a 0x19ac396806f0506)))) (q (q (q (w 0x11e433f84c68507 0x19343c342e5825e 0xa0c44085b90776 0x5440a982e50cd6) (w 0xcc411281630312 0x11e43a9811501ba 0x8a4032842d025e 0x1134224816d0336)) (q (w 0x5ec0ca819d0cf2 0xf2c334802709a6 0x1bc43c849c82db 0x1ccc2fa84210aa2) (w 0x8a4216812f0556 0x132c0ce854f032a 0x134c0bd819b02da 0xa0e01383cb0cd2))) (q (q (w 0xb743d5826b008d 0x15341dd84810e12 0x153c2658283089a 0x6540ce819b02da) (w 0x19a4269822902f6 0x19620b6c0270796 0x620bdc12f08f2 0xaac11d8065025e)) (q (w 0x66c2658549085a 0x4bc28b85410492 0x134c0b6817b08f2 0x21b401383cb0cd2) (w 0x5b645685a48033 0x4bc45688630acd 0x5b6013801902da 0x1faa0bdc3250669))))) (q (q (q (q (w 0x1e1a141c2050376 0x1ccc155c89b111e 0x10940bf88430b3a 0x156c2be842f0a8a) (w 0xb76114842d025e 0x218c1eb86790a79 0xb7609782dd05cb 0x11e42a281f90211)) (q (w 0xb7609782dd05ca 0x11e42f486fd0ac5 0x14f42b281f90cde 0xb7432084510892) (w 0xb760978479004e 0x1d5a172c3d70e65 0x156c1eb80b703ea 0x19409784790496))) (q (q (w 0xb9401343178ab6 0x1bc2ac849c85cb 0x108c210855f0aca 0x66c2b184cd05ca) (w 0x226418b8195033a 0x9c16e812f0ab6 0xaac2ce43178452 0xa7e2be83d5053e)) (q (w 0x1ccc21082830b45 0x8a4097817f053e 0x4bc18b8863004e 0x9c00c816d05ba) (w 0x18dc2ac827a82ff 0x157c2b2885d00de 0x133417284230842 0x9242b181950336)))) (q (q (q (w 0x11e42ad88990dca 0x422037c027025e 0x1bc076847901ee 0x640b682dd02fe) (w 0x1124141856480df 0x5b416e806f08a2 0x11cc44540198032 0x3de35f845880df)) (q (w 0x1352084c63908d9 0x6740cd85ab081e 0x11b20b6c581032a 0xc3a0bfc3d703c6) (w 0x5b42d641e3850a 0x10ac21485af0b4e 0x121c236416d884a 0x1e1214fc59907ae))) (q (q (w 0x14242f6843d0726 0x16b40908325081a 0x10a40bf85af0b4e 0xa7c23184250856) (w 0x151c2ae85990b02 0xc8c311810882ff 0x5b42d584d50c6e 0x5fc0ca819d0336)) (q (w 0x16641eb85810a8e 0x212084c019004e 0x21606c81f10036 0xc9410686030b56) (w 0x5fe05b863908ee 0x642ae886d0211 0xa7e19285d28213 0xa7e14f861b0495)))))) (q (q (q (q (q (w 0x6fc22c83ab0441 0x142430486bf0bb6 0x11842ae829f0242 0x11342d484490b5a) (w 0x1eaa14fc0190212 0x120438482ab8472 0x6742d582dd8776 0xa7a172c581032a)) (q (w 0x16b42d482e5112e 0x15740848449089a 0x16a2084c019004e 0x16ba14fc7c50bf2) (w 0x16b2172c5470e6a 0x169c172829f0e86 0x166403283d70d06 0xa7e243854708a2))) (q (q (w 0x16b2172c6cf0b4d 0xf5c18bc2830e96 0x5ec0bf85af0b32 0x424013827d053e) (w 0x5b4459417f8032 0x5b418b854682db 0xf5c31186390b5e 0x16ac31b83230b32)) (q (w 0x66c26a8195033a 0x64084817f0b02 0x22e43dc4019804e 0x5b61e885e08213) (w 0x16720bfc82d1105 0xf54447857d0f8e 0x8dc283429f87ae 0x15140fc85a4862f)))) (q (q (q (w 0xcc61a1872a865b 0x100a19ac1330a0d 0x60c0f843a38396 0x16641eb86908307) (w 0x8841fe84588797 0xe9c1d08163076a 0xe621d0c35b06d2 0x11c1d682750562)) (q (w 0x84c40643d18776 0xeec14a860087fb 0x1f142bb4295871e 0x149a216c449081f) (w 0x15c42b9844d109a 0x14fc4268570885f 0xe243a481888863 0x15e41e8857505a2))) (q (q (w 0x15c40a983d5017a 0x11242bb856d0a7e 0x4262b581088313 0xe1c1c487930ae9) (w 0x15e40c38377032a 0x15540c4835b0212 0xf542b7878108a2 0x14fc2b881530856)) (q (w 0x14fc293842f0862 0x15d2084c4870032 0x15b41ee81898d76 0x1034184818886b7) (w 0xa8c192835b06d2 0x15b42b981090ade 0x62600c85270f02 0x18a4293816d0ae5))))) (q (q (q (q (w 0x11b20b6c0190312 0x10a420741898c96 0x424216853f0312 0x6221adc01902da) (w 0x176c2aa41898c52 0x11242bb836308a2 0x42400c835b0312 0xe3c1fe416d82da)) (q (w 0xda441582948313 0x11d42ba81891012 0x15bc084816d0c72 0x1252084c0190ad6) (w 0xf54367416d864a 0xf5421387468313 0x15dc2b880190a4e 0x8340b642958032))) (q (q (w 0x1cbc2aa416d8212 0x6242b8435b88a2 0x15e405b835b0a4e 0x64084829502da) (w 0x626091850082db 0xc9405b80850c05 0x15bc23a8575041a 0x4240b686390032)) (q (w 0x59438c408584fa 0x5ee0bd810882db 0x155213ec1230cd9 0x15b214ac1c502da) (w 0xa542bb435b8c7e 0x18e43f581b106b6 0x149c084817b0af2 0x1b1214ac019089a)))) (q (q (q (w 0x81414a435b8686 0xa5600c85730212 0x15dc31c864b0e8d 0x6600c817b0c4e) (w 0x21400c84ab0211 0x3c43064019852a 0x10a4213854a810b 0x42440d85508213)) (q (w 0x16fa14ac87d02f7 0xdde40c8565089e 0x1b1a14ac8810529 0xd742d0838988c2) (w 0x11d42b1847502ca 0x95408d86a687a3 0x16f41e882350f9a 0x202c2d085c30b6e))) (q (q (w 0x16921e8c475105a 0x19d41ae84710712 0x12940c3438988e2 0x1ecc0ca81a9030f) (w 0x17042e3838907ab 0xf4432d86551046 0x9c416801908e2 0xf6c18f4389852a)) (q (w 0x16ac2a381530796 0x5040c3431f9016 0x8d43d98255032a 0x151c0a9831f0aba) (w 0xd743638598863f 0xf542ae435d82ca 0x54c18f865b06ba 0x16a42a385ad0b4e)))))))) (q (q (q (q (q (q (q (w 0x6414a84610712 0x11b214ac027105a 0x83c14a431f86ee 0xddc43e42958032) (w 0x10a4456855286bb 0xf2e1ae83898842 0x202c15182d50a9d 0x10a42a9854d0996)) (q (w 0x220444e817f0842 0x643a88141105a 0x94a0bfc3cb004e 0x3b410d82290cca) (w 0x10942e3821500ca 0xddc2b2816506ba 0x1544013882d0032 0x86e0bf85bf0b46))) (q (q (w 0x86c379835b0a21 0x640bf85a30b7e 0x16b4223874282ff 0x20b40bf85a90a8e) (w 0x202c2e0417f804e 0x1c942b1421b8b7a 0x20ca1aec50f0bd6 0x159c28980e30686)) (q (w 0x16921aec35d1016 0xd721e5c5a11016 0x11c410d82a3066e 0x11c41e5801908ea) (w 0xd760bf801908ea 0x16b40d9846102d9 0xd742d485470aba 0x16820b6c17f004e)))) (q (q (q (w 0x216c1aec80b0d4e 0x1d4408d8141094a 0x5fc013847508e2 0xf2e00c816d0de6) (w 0x202c2d582a305a9 0x213c3d942d58b32 0xb5432d80f7041e 0x8d43a8814109aa)) (q (w 0x5b41e585a906d2 0x3de00c829502fe 0x12544068329072d 0x22aa0b6c2151016) (w 0x5b42fb8027105a 0x21420bfc01901ee 0x54c2e085a50cea 0x5fc32a84710c76))) (q (q (w 0x9c416801902da 0xf9421d416d81ee 0x3dc11f884b0046 0x62011c01902da) (w 0x2d40f1417f847e 0xb9c20281c10936 0xd3415383230092 0x116c22c82bb00aa)) (q (w 0x4f41358171082a 0x3d40bf86e30282 0x1b8c09e814100da 0x5b407b80190046) (w 0x640bf87368047 0x1a4c3a9878882db 0x14ac24a417f894a 0x50416d817f042a))))) (q (q (q (q (w 0x8c0b6811b027a 0x8e07b80270032 0x5b6091812d098d 0x144a011c6410045) (w 0x9c25285671146 0x46c09e814106ba 0x8c23a84710dc6 0x1702011c0270032)) (q (w 0x8d445a417f889a 0x6407b80230383 0x78e3a985068047 0x8560e681db0805) (w 0xa5618582ff01a9 0xb562b181650b79 0x50428484a51145 0x1574371811b027a))) (q (q (w 0x8e01180270032 0x6401181c101ed 0x8c10487948047 0x1c6c00740f78032) (w 0x12413982f705e6 0xaec02a82a7069a 0x6e40e8845b08b2 0x2dc3f580f503e2)) (q (w 0x1b5c07b824f02e2 0x1b8c0a0806d0412 0x94a024c0190046 0x1942ad4055835a) (w 0x129405b875680db 0x1ecc12a81950282 0x824013882d046a 0x8e02480190046)))) (q (q (q (w 0x62024c1410ea1 0x1d4c27f40f78dc2 0x4f408d81718be2 0x640a08027094a) (w 0x109440f40f781ee 0x3da0e0c5450b4a 0x95a07bc019041e 0x22a41114209827a)) (q (w 0x7443d7838f072a 0x186430183250462 0x11c43cb424f8de2 0x35c188835506a6) (w 0x3cc13a87e7005a 0x46c1118003069a 0x1ebc20f81dd03a2 0x116412a833d0a5e))) (q (q (w 0x12411a83bb08ba 0x8c07b824f0de2 0x8e00c820f0032 0x95412981410359) (w 0x8c07b8019046a 0x142200cc019041e 0x10543d24023823e 0x13d409b85748093)) (q (w 0x1124228856481ef 0x4bc09484e8823f 0x9ce22884e6849f 0xa9e2a784250b89) (w 0x14f2194c44909ed 0x46c3ee435388a2 0x18843f281ec86bb 0x13821e5c1b70446)))))) (q (q (q (q (q (w 0x50a1e8c1290246 0xf5612a82530352 0x16921edc6eb0a0d 0x227c1eec4ed0636) (w 0x1940b843fd8f22 0x168a1edc3db02e3 0x16943a5866d0fda 0x80c1e581710a0e)) (q (w 0x5c411a83da82e3 0x5c60be801907fa 0x116c22c831d0ee9 0x5c411f841b0db2) (w 0x80c11f83d482e3 0x11343a643cb9136 0x641e5817087b7 0x5f400c83d102fa))) (q (q (w 0xf2e18d856682e3 0x1c041b4830d06f9 0xf940e8841503da 0xf9622e845b0efa) (w 0xb4c26f831b0989 0xff61aa835707ba 0x202c1fe833d07c9 0x4fc0be8019035a)) (q (w 0x80c120825304aa 0x5c4120835d02e2 0x1acc2f8855482e3 0x93c3c0811501ba) (w 0xd760be801902e2 0x22821f2c2070d29 0x5c43c0824f06ba 0x139a1aec17d0032)))) (q (q (q (w 0xb442eb43cb8796 0x103e1aa835707ba 0x107e09681290989 0x10b627681310a0d) (w 0x10be27a81310a1d 0x682218c72b0ae9 0x9e419541a18482 0x2e405d849a888f)) (q (w 0x108421185b8889f 0x121e21184de88e7 0x1372249c4270b8d 0x16ea169c5a305a6) (w 0x170a249c4730926 0x1be42d2449d8e56 0x167421385a28957 0x134e2e884de898b))) (q (q (w 0x1702057c0af0d61 0x81c3f145178846 0x23604687e68a57 0xaba297c1d30fad) (w 0xa7c41642af86de 0xdbe2388436853f 0x1d4a1d0c39d0741 0x6b43e944378246)) (q (w 0x17542ae454b847e 0x16ee13484008b73 0x172c2db83d30b41 0x1ea22e8c46d0b97) (w 0x16622e9c1570c9a 0xb22ebc5a707a6 0x8c26a402d852e 0x69434f402382da))))) (q (q (q (q (w 0x47608e8508852f 0x1d122efc5df0b4d 0x1b7a2f4c2190e72 0xf3c2ce45f58406) (w 0x135e36584d68c03 0x2002304c0e307b5 0x55c3ff41c38386 0x186e2ef85aa8c33)) (q (w 0x18de2aa813709cd 0x21231fc44d0ae5 0x216091850101de 0x156a325c4490b45) (w 0xb9c202464d8bba 0x1966228855485cf 0x15b20c4c12f0311 0xa6c0684665825e))) (q (q (w 0x4bc042429b81aa 0x19a6097860c810b 0x130217cc06905f1 0x156a335c4a9079a) (w 0x1c3233ac55f07a6 0x7441494095812a 0x180630085b48527 0x18041e683d30b3d)) (q (w 0x91c2f282188c03 0xb9e20982e68bcb 0x2072143c291050d 0x1154125441383ea) (w 0x19fe1d184408cf3 0x36220ec41d0611 0x11a0eac0d303aa 0x10942a646838776)))) (q (q (q (w 0x19ce339853e8d23 0x1a4e1e283c90b79 0x1672353c4250e4d 0x1c0a358c5a50846) (w 0x10ac39346bb85c6 0x16a440786c08d8f 0x13ba1fec3fd0daf 0x166220fc41f1042)) (q (w 0x4bc2b946658cca 0x49c27746df8b52 0x3a611e80e88dc3 0x1752348c6910b81) (w 0xf3c2b946eb8152 0xadc37b46f18ada 0x1bde15b87408de7 0x15c237cc2e50b5d))) (q (q (w 0x167a2bcc5790846 0x1a42349c3c50d26 0x4fc26b47019026 0x143a26bc5f50236) (w 0x1512386c5bd0c12 0x1faa38cc59d0856 0x4a4395471b841a 0x1cbe21185b68e5b)) (q (w 0x1b02399c24f06a9 0x1cd62d482a3067a 0x85c45547378b32 0x145e28b85b48e73) (w 0x1a422dac863004d 0x190423687890c12 0x4cc3c44609842e 0x18aa3a0c62b0c52))))))) (q (q (q (q (q (q (w 0xcc615387890662 0x16a4284880f0e49 0xa9c395862a8e4b 0x15bc09085088e93) (w 0x18e439c474d8312 0x1d5640985168ea7 0x1d5e10b86410e05 0x1dce2cc83cf0b51)) (q (w 0x190419d839f1021 0x167c11680ed042e 0xbec2f4439f8a0e 0x69c42e86f304f6) (w 0x1b2c28684d9045a 0x20b4013839f079e 0x190419e87390de2 0xe7e0768639042e))) (q (q (w 0x8b425e85f309d9 0x15b42d285070c26 0x18e4304459f8c72 0x69c0ba45f388d6) (w 0x12f4279801902ae 0x14342e084d9045a 0x3b43658813042e 0x15cc1ad850082eb)) (q (w 0x1b5c2cf85f302ea 0x85c320833d073e 0xb0c3b6417581da 0x12f42768019016e) (w 0x16942838613045a 0x103a161c6390ada 0xb0c198839f8506 0x5d434987390dae)))) (q (q (q (w 0x1ac20bac639067a 0x180439c851707b6 0x18e419e80ed02ea 0x28c35d830e82eb) (w 0x3b410b86410226 0x180432642c38502 0x85c19e87850586 0x2172161c1750c72)) (q (w 0x13643c28517834e 0xf3c01380ed0d96 0x5d43a98693105a 0x180423642c38586) (w 0x18e410b86410586 0xd5414183dc8587 0x167e19e85990c26 0x3b419e83db0d21))) (q (q (w 0xe4432285b48be7 0x1c022f9c5f30502 0xcf43c285f3073e 0xe7e31c859f0e6a) (w 0x1d522f9c72f0b89 0x5d4161859f073e 0x122161c639067a 0x643a685170486)) (q (w 0xe7e09586d7049e 0x1b4a304c1a70e11 0xe7c1b5875705c6 0xb0c3a6833d0f0a) (w 0xe7e1dd87088587 0xd32322c5d705c9 0x6d41b182bb054a 0x114c35d86b4854b))))) (q (q (q (q (w 0x1936228833d036a 0x114431c85af0c8a 0x9d413b46458586 0xeec37a839884ef) (w 0x174435dc277067a 0x195a37ac2a508a2 0x1bd232bc3bb034e 0x1cac2db46f58c72)) (q (w 0x1cac2e244238846 0x1ac435d84238846 0x18e419e82a50dea 0x1aee22887028b6f) (w 0xc2c0e780d7081d 0x1ad420181cb053a 0x1bec14084530bb2 0x18e419e81b506c6))) (q (q (w 0x16dc1a5834904f6 0x105a14ec2c30c8a 0x18e42e883bb082a 0xb8c35d441788a2) (w 0x214c2ecc30f0ba3 0x167c21183bb051a 0x9ec31c833d082e 0x19142db834b0692)) (q (w 0x142214ec29d0586 0x1a433444178e8a 0x11442bc846c8847 0x18261dd86088af3) (w 0xd8c22983a301b5 0x4bc2bc40db836a 0xac30480db0b96 0x9ec322824f0032)))) (q (q (q (w 0x4ac3a6834b0692 0xb0c14e811b0c72 0x11d423c857481b7 0xc2c0e58604853b) (w 0xbcc0e987768587 0x10f41d18379061e 0xde624a82c3081a 0xde42bcc36b0745)) (q (w 0x15e21bcc40d092a 0x12541bc87850726 0xde606d840d087a 0xa9434c83bb043d) (w 0x15e6206849504ee 0x15e43c282910bb1 0x125421e82c306f2 0x36e19e80db081a))) (q (q (w 0x86a1bcc8130c25 0x1b5c23885a51026 0x166423885a48bb3 0x229423885a88c13) (w 0x59610b802702ca 0x191632d889b0bb9 0x1bcc1a6883d05cd 0xd6c30946b5834a)) (q (w 0x1ce431586910f12 0x9c41685d90d77 0x1ad61ec833d0d6a 0x36a37ac36b0da5) (w 0x8fc3d546b58d6a 0xa9437dc3bb0732 0x9dc06d86b50e03 0x196c34986ba8d6b)))))) (q (q (q (q (q (w 0x17dc32d85dc8d77 0x1c0e35d82a50b96 0x4f41fe46b58d6a 0x69412b811b027e) (w 0x36c35a8241067a 0xe0c010815c827b 0x1bd41c88281061e 0xcf409e85d10f0a)) (q (w 0x36c19e85d90d6a 0x20bc20f402187b2 0x196c207813d8236 0x1a4c32d87388503) (w 0xff41bc869087fb 0x16aa010c33d0042 0xcf414085990d46 0xa0431543798cb6))) (q (q (w 0x1bf419b833d06f2 0x6840d643798482 0xd8c22983a304a6 0x9c32285f7036a) (w 0x6b612086fd06f2 0x8606d86b50042 0x9c36b85d902e1 0x6d61ec833d0f7a)) (q (w 0x6d21bcc47102e1 0x103a0dac2770e02 0x196c36b83a387a2 0x1be22e8c283067a) (w 0xe8c22885cb0cb6 0xa9432d833d0506 0x36c01081b50ba2 0xe8e1ae86d6836b)))) (q (q (q (w 0x1ef40138245067a 0xcf42ec80db0042 0x1bf22e8c0db07b2 0x36c2e885f78482) (w 0xa0439a45d1836a 0xcf409e83fd0b3e 0x90432d80210ece 0xff62e880db036a)) (q (w 0xcf41fe83a3004d 0x196c01080db048a 0x4fc41743a38ba2 0x167e1b181aa87fb) (w 0x3b426b86cb090d 0x167c2e5846d0d62 0x9043b3813d07fa 0x135a09ec4510cb6))) (q (q (w 0x1664076864d0d9e 0x9c44d835d0b5e 0x91422883a3027a 0x196c06d8021036a) (w 0x8606d83b90ba2 0x1bda06dc3350ad9 0x13b20dac277054a 0x86219ac56d08fa)) (q (w 0x8b417184330dba 0x16ac20b85a701c6 0x11442d7856f0a12 0x8b614785de8433) (w 0xa9e309870b054d 0xa940da85b70431 0xd34188833d02ea 0x5d6010874d05ee))))) (q (q (q (w 0x1b5c1c5828f0c35 0x1ccc22886390b5e 0x1e1431c8311067a 0x840ba834b0646) (w 0x14941a581b482eb 0x114415282e48433 0x16ac1e4865b0b5e 0x8439b85990432)) (q (w 0xa3c1168784851f 0x16bc10c865b0b56 0x8b622880210e6e 0x5d400c81a50cbd) (w 0xd3415b82770656 0x1aea147c02105ee 0x9dc195828f0506 0x107a147c02105ee))) (q (q (w 0xcf41aa811b0d86 0xcf42ec82410622 0xf64147822d0042 0xa3c1a5832302ea) (w 0xa9c23642e58042 0xa9e32d869308a2 0xa9c1ae8281004d 0x90419182e50cb6)) (w 0xc4419e828f0696 0x8b40ba82450042 0x503 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(1,10470252679),(11,98531513041699641599017032),(12,1425561),(14,101167351849095),(16,1094496219983003707),(17,10470162465),(19,1425454),(22,1085464276884332678),(30,7158129430352400441490),(31,96768768655499),(32,1058470169058599051),(34,129207784136843),(35,129758144512204),(36,133606770819260),(40,586850076478031976435410927754),(42,8855306453475109748880),(44,25840670916625),(46,14942159963120948363279),(48,1121529913986072764),(51,134703127953584),(54,102258474082319),(55,4464621008333423632416),(66,7084391982655930638369),(68,8117414157133615882380),(70,103366643605651),(71,116009685147786),(72,103366643761299),(74,116010826260627),(75,8633923006042299809963),(87,101167351931027),(89,828762948495417479),(94,136905507037410),(100,10133700622),(101,495449290626908177),(102,43432856961041),(103,15052993570294320398402),(109,864776896872300577),(114,14351864159359312551942),(116,136902150979741),(122,12483526811),(123,8855301930079440609313),(130,995398333932773533),(132,126456051982451),(142,85768349687833),(143,16241868923),(149,12886081569),(158,5030639293108926975840258406719547),(164,1378164162030886930),(165,1094477526137757862),(167,1819509227992186914),(176,126456052375695),(178,9150638998538911440939),(182,85771571437601),(183,8670987639222433071242),(184,869295341987176495),(186,9150679556778444193851),(189,133056343490679),(191,136355146326136),(192,499926499827384346),(193,55617339886204340199088170),(195,648578822702489638),(196,105563586043937),(203,14905419607257471377442),(204,119309226336310),(207,15089945614032249954338),(208,106115221397649),(213,9150666051479267631279),(214,5030639291597253196997005726163003),(218,614091710621479316022558736540),(224,9150404782769711095886),(225,102816686727315),(227,4722875442960026304529),(228,1099011912359174291),(234,972865490711134344),(241,85767141720078),(247,508960090113040416),(260,869298093987963033),(266,16309305533),(268,74962367019223549319258306),(269,1053948423730757738),(271,1933497),(275,12550750362),(278,9150679556778443407419),(279,30225396254375692260884508),(294,8523265060698026549423),(295,105563317608481),(301,80273610948675),(310,14794739153262386675778),(313,102264782938136),(315,14832705692),(318,6509797398),(319,1468229558448218118),(320,9150679563927081730107),(321,16308953241),(323,128108541304966),(324,106115422830746),(326,132506990485703),(329,1802419),(330,950360687183601812),(331,132504104591520),(332,9187573030082053603485),(333,55616491349509745386061958),(334,131954281291873),(335,133603280150575),(336,36876296268389994860224554),(338,8966176092743699808412),(340,13691871370),(341,1062964424447901883),(343,32947139713123221101887532),(346,1058470169796796554),(350,30238516133913),(352,1121502422705299632),(353,136905506627735),(361,1089950282312065105),(362,8855491099955487432747),(365,131951059804241),(366,1085496715833204912),(368,1085497266260017296),(371,16309199026),(373,133055135768722),(376,133055471313042),(380,1085463728873414795),(382,73752592536779443454320793),(384,1094478076094898330),(388,1121530463808970968),(393,134156593627341),(395,103916398821404),(399,8929278076251399962734),(401,119310703411353),(403,136902889455769),(404,133051108515864),(406,1116992768381034553),(408,74962256073003291491557408),(410,7084234324780316819534),(411,12953297049),(418,123314123386407213708361757),(419,38690090875711259589083168),(423,16309305527),(425,102266796204086),(429,58830382293021),(430,824229107063062575),(431,544999333096251417),(432,508960090112598033),(434,136905506832571),(435,16242229475),(436,16242262243),(437,15705358563),(438,13282196222757367775272),(439,4464643554371925901368),(440,1819521877275213875),(442,1121528814205984976),(443,133056611958907),(444,869295341517414447),(445,72846377854976078946623630),(452,100065826758771),(454,508960090112655377),(460,9150670557827942711496),(463,132506923376816),(464,68613477081142128366411850),(468,12282282134),(482,16107036779),(485,9150422813660022513722),(488,85772108308513),(490,8892199941622528704664),(493,58830046748698),(494,1116976276981882958),(497,4353949547791953354777),(498,16711876791),(499,16309256380),(500,1085463728604979342),(501,1121528814205796553),(506,100617260753031),(509,10402136078),(510,869298093920854161),(515,4722659247085215547417),(517,53332220182593),(519,74962255937879908031365152),(520,752167662586880050),(521,833229156942012438),(524,136904030462136),(526,1121528813870317781),(527,10201727009),(529,475421870977296535680889659425),(534,702645111263707169),(535,8855139800492855271457),(536,72542633163501801642131488),(539,6509797390),(541,16309387452),(546,128655075270710),(547,1117012018358452376),(551,124806851911818),(554,1116992773347090489),(559,136905506881719),(567,576514084792107033),(569,133056342990967),(573,14351864145614343323654),(575,14315123796898765725730),(576,132506923434160),(577,15089733908562725388294),(578,1842027226129039394),(582,3318037),(583,72542264228620327451017248),(584,14499591248083033849922),(585,136355684073591),(586,136905506881720),(587,3186995),(588,8670843516337842946223),(589,124804368777350),(590,73148867037304135663345696),(591,3187015),(592,1058448728514674830),(593,14942313105852063088706),(594,9664061455),(595,549504033309335631),(596,1035908187906162790),(597,136355683164238),(599,134155184119995),(600,1089951383434608754),(601,1080944184179867760),(602,136903761952962),(604,3959603214),(605,702641815480746012),(606,544988885588344857),(607,1116972981198831736),(608,1053922586415644778),(609,544971292731129894),(610,133056342974542),(612,9187573053173408563387),(617,74958714018892668828246058),(621,1067432284041068560),(625,1121502422705299616),(637,121510599155912),(642,53331615760401),(650,995414823251222560),(651,1085494517279613073),(658,1085496717376848066),(661,136904768413846),(663,12685074582),(664,121510599205058),(665,1121530463137759433),(666,6604483882421463040082),(667,450656118203935247728965500960),(669,1058449279075868826),(677,1080970025723347088),(700,75264598447097911931584668),(730,95662813700128),(732,102261024096278),(733,134156727894211),(740,508960089509019718),(741,16108011631),(742,136905372786871),(743,72846488431799445993488416),(745,1040432681274704047),(746,3959685142),(747,15435948128),(749,16309305531),(750,70376663924795),(752,70376663924843),(753,15839617219),(754,3712052378170168827653900531400730),(755,133606435250363),(756,604188185916227081013293195290),(757,1080949679992873053),(758,16711909563),(759,131957100691567),(760,3959685134),(761,1117024664419229808),(762,106115154313373),(763,1094507216374341789),(764,481917598943272974),(765,73449401725068866288173190),(766,1062978716488294539),(767,53330005139470),(768,15705358447),(769,136904768422041),(770,136905506832562),(771,132506923581642),(772,16644055118),(773,105565599572026),(774,864771402066083904),(775,80273610948704),(776,1040432131049119914),(777,136351656632398),(778,819735405792378934),(779,1040432131183337622),(780,1040434330609311919),(782,14315123807345938333762),(783,106115422896282),(784,103366643826827),(785,16711876761),(786,1062978718233223343),(787,1117025761380720704),(788,1116998272918937664),(790,1085473625686343855),(791,136905506963634),(792,9596829722),(793,136905507012824),(794,16644055153),(795,7084387477404552478753),(796,16644571265),(797,136351656714294),(798,134703866249410),(799,128655746359360),(800,15704998011),(801,131956831969391),(803,1040432130981970062),(804,8929061886975671803965),(805,16241352782),(807,783706608773414958),(808,80273610948686),(809,10469769243),(810,136354877939814),(811,9150670557278186627217),(812,105565599522880),(813,16644964481),(814,106115422937263),(815,8892326058356624605360),(816,517946946456313882),(817,770182610516664346),(818,12885540897),(819,12550873242),(820,7084207325725359611937),(821,8634112134683976319087),(822,2147721238),(823,851250702679736352),(824,797207507151290400),(825,9150449851754151936057),(826,126456320352314),(827,101167352135815),(828,74960116115567355575533600),(829,132506923581610),(830,96216797241383),(831,1121530463943147736),(832,134156593750236),(833,132506923581644),(834,531455546046693401),(835,545000429789265945),(836,4353949547791953354774),(837,1933532),(838,16376365249),(839,1085497268072218825),(840,1117021362663121002),(841,16108044399),(842,16711876792),(843,16711909564),(844,9187577558973267247304),(845,846779546028187787),(846,1085496716571312273),(847,12953452704),(848,1094477526070509718),(850,15839494205),(851,576527279938199607),(852,549497984585973839),(853,16712040636),(854,136903694917815),(855,1094498968359362743),(857,102816619405466),(859,136905574023384),(860,544971293066723360),(862,1121528813870252208),(863,16443097184),(864,6174621755),(866,58830046748701),(867,576519583088369719),(868,16443203754),(869,43432856993809),(870,576527830432210991),(872,1099011914909311159),(873,16309305554),(874,136905372786904),(875,128649303654459),(876,1121530462130938039),(877,16712040641),(879,128655746220065),(880,83569326694433),(881,12953321625),(882,4722875425365692899360),(883,132506655146185),(884,103366643630227),(885,32439284269081),(886,15089733922307694616582),(887,4722911471757045268505),(888,128655746261056),(889,132505983885488),(893,74962293205222906528284865),(895,977351494393888848),(897,614091710584522762635405656123),(898,16712007896),(899,102816686727318),(902,72544182955727367248142395),(903,6936818042713121456274),(904,53332220059677),(905,9150666051479267770566),(906,134156727845074),(907,133603280773290),(908,126456051982414),(909,136901480038553),(910,30238717460505),(911,792729752825897095),(912,136905506832567),(913,63225945612343),(914,1053928081154867259),(915,70376663900239),(916,53331616030737),(917,508960090381475872),(918,508960090381475865),(920,508942495779250208),(925,8744779075131332714570),(926,1053945679448522926),(927,129757137608891),(928,9150449851754420822049),(929,576527830231138359),(931,70376663965806),(932,74962256072982948714504224),(933,70376865292398),(934,12886179873),(935,7158183480145401471146),(936,106115422748825),(939,128649035137083),(940,576525631207882811),(941,58829241442374),(942,8596759261230744076336),(943,16376365241),(944,873796744135131270),(945,10133700634),(946,63228093284426),(948,102816082509963),(949,1062978719844114637),(950,1040432681274695830),(951,8523413684433464967302),(952,1053944573828915243),(953,15704383584),(955,134154647208092),(956,1121528813870399654),(957,43433863675926),(958,16175161564),(959,355814610286411801),(961,16175161437),(962,121509458231453),(963,72846488535422377852641425),(965,8929021365024385925136),(966,4722803382616336891921),(967,12550873258),(969,132506923630768),(972,136905507045564),(973,851243555451494426),(974,869297544299405472),(975,12550815914),(976,106115422830752),(977,12953510064),(979,106115422879904),(980,8523269561548874842287),(981,1062964424447901884),(982,1121530463741853880),(983,16443203723),(984,65289410570967669760229521),(985,106115422945456),(987,1121528814205984944),(988,16712040635),(989,134156593750204),(991,16712007900),(992,648578822702489642),(993,1085484072456175761),(994,136905507037415),(996,12953510048),(997,134702523932838),(999,1058460825156141226),(1000,100059182391311),(1002,96768768458791),(1004,75264635363083714307678358),(1005,7158129430351393734795),(1007,1121530463808970936),(1008,134702523932822),(1010,85772310077578),(1012,1085496717578084539),(1013,101167352135833),(1015,123615100178949695544115210),(1016,8670811983992216232071),(1017,1094478076094898346),(1018,1094477526137757831),(1019,842274297670328455),(1020,36876480744838482845556778),(1021,1053969871388590215),(1022,8855504632750777385130),(1023,102816686727334),(1024,101167352135827),(1025,1040432681274720431),(1026,136905372786839),(1027,12550815898),(1029,16712081601),(1030,136905507012792),(1033,58830046748731),(1034,106115422896298),(1035,96768767647783),(1039,549505682912428129),(1042,481917598943272977),(1043,576496490458308633),(1044,106662896787594),(1045,16443244673),(1046,15704383535),(1048,1099011913835569335),(1050,129755392729271),(1051,6442835983),(1052,495439392941662246),(1054,132504104624303),(1055,6973621448971180490896),(1056,549505682912428097),(1058,16309256349),(1059,132506923532405),(1060,136905506914492),(1066,8892393607952049078448),(1067,8634116660276856488111),(1070,1085494517279621265),(1071,136905305702588),(1072,12685074598),(1073,43434669105184),(1074,101717107851414),(1075,127005875363990),(1076,133056611369071),(1077,806210858115325990),(1079,10805764122),(1081,136903694680243),(1082,9187527987483609186358),(1083,15435948079),(1085,72542264228618128427761696),(1087,1121528813870317752),(1088,16242262139),(1090,8892285516613189861533),(1092,73145768047359493426315296),(1094,133056611442766),(1095,15905710127),(1096,8855085744102180618272),(1097,15704481870),(1098,8633940988001189216320),(1101,16107036719),(1105,32437740740622),(1106,9150639005139001606187),(1107,8486475166888049688710),(1110,2039961),(1111,15571148995),(1114,1094503364929478830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968157,get4 s1968157 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968157 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcac0da82830e05 0x8417b8277069a 0x4f4013428f8502 0x149432d81ad06ba) (w 0x8b4140828f0696 0x4f60ba82450042 0xdac20082e30ead 0xadc206833d06ea)) (q (w 0x4f417b834d0576 0xb4407b41758042 0xa741aa835101b6 0x1c94192831102ea) (w 0x36e19e8021027a 0x17a207bc42d06a9 0xb44217417581c6 0x3de07b835506a2))) (q (q (w 0x3dc23a870d0b41 0xcf439280db1016 0x8409e83250622 0x8409e83210f0a) (w 0x3de228817481b7 0x11441d880ed0cc5 0x1ddc15d82b30452 0x4f420682f7069a)) (q (w 0xc843c280db0042 0x162a010c021027a 0x3b422983ad07b6 0x9a4133857d0802) (w 0x8619e802104d6 0x15b42b986c50a01 0x156c19e86c481b7 0x4f601084ff0ac2)))) (q (q (q (w 0x19e20bac69b0bf5 0xf7419a41ad832a 0x56438f422d8b32 0xa3e077800e8503) (w 0x1a9c29e42a781e2 0x159c172c55b0ac2 0x56c05d86a085ef 0xc04021828e866b)) (q (w 0x5641c243518fe6 0xa3c0ba4285850a 0x3bc32841758d36 0x59c00740ef81e2) (w 0xaec159862481e3 0xbcc17d8830851f 0x6740a988388717 0xd96179836482a7))) (q (q (w 0xbda1d1c72b0ac5 0x1b1c2af42f78c16 0xd6c2ad43b98ac2 0x13fc099851487b7) (w 0xc241d144178aba 0xcf427f8133082e 0x103430585550aba 0x1e1425a8532885b)) (q (w 0x10341dc842d0696 0x14f42ad860b05ee 0x11c417242f78042 0xb96010855d0ace) (w 0x1582216c72d09cd 0xf6e01084ff07b6 0x1e1425a85330771 0x158c23a83db0696))))) (q (q (q (q (w 0xbdc172840d1016 0x842ae853d0ab6 0xcf40da83a285cb 0x157427f81330ab6) (w 0xeec1d141b58042 0xbec17381cd08b2 0x13fc09981b5069a 0xb942ae855b067a)) (q (w 0xe7a0dac0210aaa 0x15742b384710ce2 0x1e1409783a305ef 0xcf42aa81f9036a) (w 0x159c29e82e50ab6 0x10da0dac0210aba 0x9dc37d406d80da 0xe8c17281b5054a))) (q (q (w 0x156c19e84ff0246 0x207a17dc0210aba 0x32c09686cb0666 0xff400c842c8667) (w 0x158c1e48333099a 0x6d417d82410bee 0x156c19e8567084a 0xb94010855d0a7a)) (q (w 0xeec3378798836b 0x4cc24a869903ea 0x157413b84ff082e 0xbee3058555081a) (w 0x84c1ca86370745 0x1e1425a8495087a 0x157419e82fb0696 0x1a6217dc7c5081a)))) (q (q (q (w 0x103419e82770dfe 0x202c2b182d108ea 0x84414c43338aba 0x1f1417d83330482) (w 0x842ad82e5036a 0xb963938572836b 0xbee28986c50b81 0xcce15b82bb0b9d)) (q (w 0x13b41dcc0a904f9 0xd340df82e687b7 0x16941968333082f 0x10b60da874d0ada) (w 0xbec20b81f90665 0x1d3419e80db067a 0x70206dc42d036a 0x70634985991126))) (q (q (w 0x1c9c2de872b0b51 0x16a217dc639067a 0xbec393850d0266 0x4ce31c82e50c72) (w 0x70409987410e91 0x13f206dc0db067a 0x15142a6854706b6 0x1cc42d040db81b6)) (q (w 0x1cac2d74133865a 0x123c2a341c180de 0x128402b81e285cb 0xd3417381b10822) (w 0x15141ed8019051e 0x78e2cc85a50a0e 0x9dc1dd82ab0731 0xa3e14784168557)))))) (q (q (q (q (q (w 0x143c2d583b909e9 0xa3c01380190382 0x78c15582e5067a 0x36c15281b5067a) (w 0xaac21841c18e9a 0x1d342b7856d067a 0x36c15281b50382 0x16bc03785aa81b7)) (q (w 0x706097854680df 0x54e2d381530b55 0xa143fd83910091 0x5d611d817502b2) (w 0x66c42e85e109b1 0x1154125882d032a 0x1a4415183a083c7 0x20b437381e308ce))) (q (q (w 0x78c207806e83c7 0x154c29b854680df 0x9c00c822d00de 0x1be31c823b02ea) (w 0x1bc0f1c36b0bb5 0xcf40da80db0f0a 0x5d60ba81e280df 0x640f1c12f0dc1)) (q (w 0x6d43c2806f02ea 0x5a438b406f81b6 0x101a147c23b045b 0x4cc276839f032a) (w 0x6b41cf41338a8a 0xb942078152835b 0x78c14f8133035a 0xa3c01380190bce)))) (q (q (q (w 0x1e1431c833d00de 0x1be06d81b50476 0x18a431c86f11129 0x13a4127877e8267) (w 0x4cc11680270032 0x1bc2b6853f0ade 0x1be0da80db0476 0x205206dc44d09e5)) (q (w 0x105a099c2350e1e 0x8d41ea82510de6 0x95c0d288b482a7 0x8d4024823502a6) (w 0x18b20a9c1b500de 0x78e11a81ad841e 0x8d40a980190092 0x1e120a9c1b500de))) (q (q (w 0x22d40da815302ea 0x54e0da806f046a 0x5d60b481bf1029 0xc174808d114d) (w 0xb9c11181330656 0x6413b81bf046a 0x6d403782a502ea 0xeac10f413382a6)) (q (w 0x41412a81758bb6 0x4cc0df8235102a 0x1be0da806f02a6 0x10341b282390eed) (w 0x1812099c06f036a 0xe541e1415385fe 0x6fe20684b5087a 0x6fc05e83ab0f1d))))) (q (q (q (q (w 0x8ec3c2834b0532 0x4cc1a583490992 0x1a3a037c1b500de 0xb7c1e786e70e76) (w 0x4cc1b5834e8267 0x15841e780cb099a 0x155409783a30aba 0x1e142ae85610546)) (q (w 0xcf42ad8641027a 0x1aa2065c06f0042 0x10c3f94133889a 0xaec41a413d8602) (w 0x32c0dac38b069a 0xfd40b941bf80de 0x8ec1a887f3027a 0x1bc06581c5037e))) (q (q (w 0x1b603680268197 0x13341d184ff0cae 0x13fc15280e10d96 0x4bc2ad80cb067a) (w 0x6fe01085550aba 0x2dc3f583ff061d 0x11c0fa820109ce 0xeec17b8219051a)) (q (w 0x1574097856700de 0xd2c3c283a30042 0x15542ae812f037e 0x32c010833d0ab6) (w 0x6d60da806e808f 0xd443f981750fe9 0x32c02381b50476 0xf2c237404780de)))) (q (q (q (w 0x1574238828309ce 0x840378567067a 0x6d408287c88197 0x1bc02380cb038a) (w 0x32e362855a808f 0xa4418782e30265 0x12d424a843d0586 0x32c27f834b0f0a)) (q (w 0x11c206833d0ac2 0x117a065c0210ab6 0x15e2082c34b096a 0x11c0d384810a62) (w 0x4142ae84ff00da 0x1b6010806f008e 0x1b434c82ff0e41 0x4bc07086cb099a))) (q (q (w 0x13fc2ae8277054a 0x156c2aa80cb020a 0x11c206806f0042 0x125418181ec80db) (w 0x10340e28831040e 0xaec11f87988197 0x32c03686d9096a 0x11e0378047081a)) (q (w 0x162a036c4710d4d 0x165c2c0806d075a 0x100430a8453081a 0x99c2be85590d5e) (w 0x1c134800b001a 0x86010804704d6 0x11e21284290b8d 0x11c2a884210aa5))))))) (q (q (q (q (q (q (w 0x16941e785c080db 0xcec15f835680df 0xfd405c800e8197 0x1e3c0f6410583e6) (w 0x202c2e14133836e 0x16ea0dac47502eb 0x5840c741bf84d6 0x2a43364161831a)) (q (w 0x4fc0a0851109ee 0x22b402341418236 0x33606684dc838b 0x49c054877b0b45) (w 0x9ea0f9c1c509ee 0xfc415c84b5083a 0xe3c28b81a70f6e 0x7cc01380470b26))) (q (q (w 0x33a0bdc1e102f6 0xd620f9c3150632 0x118c125421988c6 0x67c0f9422d824e) (w 0x7dc2d6822d0a3e 0x16c42c881c509ee 0x1cac156801684a3 0x67c168846b095a)) (q (w 0x170c116851f024e 0x71427b81f70b5a 0x9442d8842b0b46 0x71427b85ad0632) (w 0x170c16883590b86 0x49c2d1846302f6 0x3342d681c509ee 0x13dc05485a3024e)))) (q (q (q (w 0x49408b4017838a 0xaf20bdc05b019b 0x84412c419f81c2 0x15dc03280270f16) (w 0x5c0a08576845b 0x8b42ff85ac8283 0x13dc2d180470282 0x5ec26e8017038a)) (q (w 0x71427b80a90b46 0x5c2e68550802f 0x50602b8116808f 0x1f2c220417b8c8e) (w 0xbd417541c5840e 0x9460dc8800845b 0x118c0b8819d0aed 0xa0e2d680170aa2))) (q (q (w 0x168a146c17d0031 0x304125428f80ca 0xa3427b828f022e 0x118c0b88577025e) (w 0x3062d680170aa2 0xc6c146c01909ed 0xd1c2e342918b8e 0x118c0b88577025e)) (q (w 0x50a14cc0170aa2 0x74438d429f8fd6 0x1f82152c0170aa2 0x32400b85510416) (w 0x16b415284f70252 0x5c2a885770db2 0x138c08d838c854b 0x164c3d4878b049a))))) (q (q (q (q (w 0x16b42318171004e 0x5c2a885770416 0xb041b0878a849b 0x15dc0b8802703b6) (w 0x16b400b855108c6 0x10fc188832509ee 0xc441268321072e 0x15442bb820b07b2)) (q (w 0x16c2d1424d802e 0x76c160878b054a 0x16b42318171004e 0x5c2a885770db2) (w 0x1ca42b2424d849a 0x124c3d486190f16 0x164c2d68171004e 0x154423185770b46))) (q (q (w 0x15dc101824d002e 0x1ea2126c0170aa2 0x6942c984930406 0x5c4013824d0b86) (w 0x16b400b855108c6 0x9340ba42a58aee 0x14420bac577054a 0x14140a380df020e)) (q (w 0x73c2b28441064a 0x7b40e681b703a2 0x137409585a30192 0x3c01e82f9006a) (w 0x164c0ba82450b5a 0x15440c7805702aa 0x5c2a88251002e 0x1bcc0878888806b)))) (q (q (q (w 0x73c2208311096a 0x118c2c981cd03a2 0xf62d68175025e 0x5d409785d50ac9) (w 0xf40f680a30b5a 0x3c0b380390086 0x15440aa859304a2 0x12c201ac035002e)) (q (w 0x7c400e80398172 0x154401a8191007e 0xedc1504035802e 0x44c03186ed019e) (w 0xc64233846b022e 0x16442d885a3062a 0x58c2e185ad0a3e 0x37e168840a807b))) (q (q (w 0x15942df803d0b46 0x5040c7816702d6 0x93c05d80b90962 0x13dc2d68175048a) (w 0x28c00b8551016e 0x1eb201ec0350b86 0x7b401a824d83a2 0x154401e85930f52)) (q (w 0x2ec01c4035802e 0xc443ae84428073 0x11ac23182d101be 0x16b40ba8035032a) (w 0x16c064403d8b46 0xf42e181a709ba 0x5d409780350b46 0x1e14088403d8b5a)))))) (q (q (q (q (q (w 0x164c1248649009a 0x12d40a3817508c6 0x12c41ca8441064a 0x14ac0e881cd039e) (w 0x164c0d381b704a2 0x5d40978195048a 0x7c40aa81ed0b5a 0x5c2a8803d006a)) (q (w 0x7b43b6824c806b 0xd400b8551007a 0xd600b8551040e 0x45a01ec0a50905) (w 0x13605180b7049e 0x5d412285ad0eda 0xd4249864700ae 0x1542064c0170aa2))) (q (q (w 0x9142d68017009a 0x15c064886502ea 0xd424981570c8e 0x124a026c0170aa2) (w 0x5c2a8803510ce 0x16c0d384dc8193 0xda408b81ab0b46 0x2dc0b5803f049e)) (q (w 0x13406480a30072 0x154401a849302ae 0x5d412285ad002e 0x5d409785ac806b) (w 0xd406085388073 0xd41478538809b 0xe601c80a3022e 0x154423581790305)))) (q (q (q (w 0xe401a8539002e 0x32610c85ac8183 0xe400b81f10aa1 0x3943fb856481bf) (w 0x37c0af801108fe 0x147c2c885b103ea 0xd429c80170aa2 0x460ca86bd02ea)) (q (w 0x13c25a86ad04f5 0x57c00d801f00f6 0xd400b85510b26 0x6c10380de8037) (w 0x4412380fd0a22 0x5c2a88463072a 0xfc40ca86bd02ea 0x128c0cb4011832a))) (q (q (w 0x21741e0827b05da 0xd54008849307de 0x147c2c885b10b26 0xd429c817508c6) (w 0xb3416782d30596 0x6542d680c90b46 0xd429c8065022a 0x17e411740118b46)) (q (w 0x9242d68485068a 0xd429c817508c6 0x6e2d885910a3e 0x7fc27b83270b8d) (w 0x7e0ba859303fa 0x7c00d81790309 0x11ac231824b0492 0xd429c806502ea))))) (q (q (q (q (w 0xb3c1dd83c10b7e 0x442d680c90b46 0x118c35282488037 0x4400d833d02ea) (w 0x462d6846306aa 0xe4103887303d9 0xc4400b85510926 0x11c14c401b8022)) (q (w 0x7e01a85390b5a 0x81438388630ac9 0xc6c27b80390b46 0x14e42d686bd0b8e) (w 0x4400f8195006a 0x6e00b85510036 0xc442d6841d0521 0x1340cd84dd0f86))) (q (q (w 0x5d401a85390022 0x154200fc5930036 0x7c24980170d5a 0x1340cd84dd0f86) (w 0x164c00883110036 0x4601a853902ea 0x1214067833f06a9 0x5c0fe828c802f)) (q (w 0x118c28f85910b62 0x30401a81750b5a 0xd429c828303ea 0x16b406482d705b2) (w 0x5d439880110b86 0x442e180350a72 0x170c0ba84630dca 0x5e01a85390022)))) (q (q (q (w 0x442e182830099 0x4bc00b80350a72 0x168a008c5ad02ea 0x83c12c40178d9a) (w 0x7e00487da8037 0x170a01ac0650591 0x164c0ca819d05ba 0x144201cc11f1102)) (q (w 0x1bbc2e340478476 0xeec3be87b9067a 0x11c40da85c6809b 0x3260db879e8183) (w 0xe1205dc0bb0c19 0xd742b740cf82ae 0x396355863881bf 0xdac10a86610aed))) (q (q (w 0x90c28080e30452 0x3f433183b081fb 0x110428084fb01c6 0x76c0e982430d16) (w 0x18e4230837507d6 0x394114856f053a 0x1a2c298844081c7 0x18e407ec1db03a6)) (q (w 0x7b20a3c0e50ad6 0x1104071853f060e 0x76c0e981cd0aaa 0x18e407281470472) (w 0xd9c1d686d681c7 0x74c22084fb0042 0x115c11c833d0c16 0x16ac1f5837508b2)))))))) (q (q (q (q (q (q (q (w 0x18e4071847908ee 0x1162072c6390836 0x160431c882b01fa 0x38e07280e308f2) (w 0x1e1419e86c50a11 0x10f40e9839508b6 0x20ac25a85810882 0xf041dd85a90b02)) (q (w 0x18e407184770b56 0x229a072c5990ade 0x188417980030fca 0x155413d8785100e) (w 0xc2421e8813072a 0x15ac1e084b50ada 0x38c14e83bb0ae6 0x39423c86390396))) (q (q (w 0x20ac0e9845b067a 0x3f425a844081fb 0x15ac1e086391056 0x39423c80e3053a) (w 0x39620d86b681c7 0x16a207ec2b30551 0x158a0a3c4d5104a 0xe3c457415f8366)) (q (w 0x5e60eb87ca82eb 0x162a0c1c4550ce5 0xfec11241858bc6 0x93c093856e8337) (w 0x67616582c4824f 0x6d61dd85e30f55 0x11b20e7c40d0cfd 0x38c36a83e50e32)))) (q (q (q (w 0xd9c10f849483b7 0x76c30083bb03e3 0x3f434041ff8daa 0x5ac20d83bb075a) (w 0x21dc29681ff0cf6 0x3f636a81db0c02 0xeec0f880bd0c95 0x223205ec0fd0daa)) (q (w 0x3f405e836b039e 0xcb42b640bd8daa 0x73e10880e281fb 0x1fa0edc1690d91) (w 0x116203fc06b0052 0x5820f8c2390d92 0xeec0f841ff82d2 0x640a1420582d2))) (q (q (w 0x8460fd836e841f 0x15da10ac1f90d71 0x1a40d742198892 0x1aba01fc03f0326) (w 0x52c0ab808f06d6 0x42047c16702d2 0x4ec3d8414b884e 0x1184026828c8327)) (q (w 0x2204224811f02fa 0x1363258449093a 0x66a117c6c908b5 0x22040cdc1690472) (w 0x9362d6812f023e 0x8842e3886b0aa1 0x5a411c85ed0192 0x93402b84a102a2))))) (q (q (q (q (w 0x170a064c11f1102 0x11841da83bb07be 0x192a126c88108d2 0xa0e2e1825185a2) (w 0x1df4440428d8b5a 0x11c22e428d851a 0x11841ab824d0686 0x3240138039023e)) (q (w 0xe614685ad025e 0xe410c824d0e7d 0x170c2d68251023e 0x220401c82190fd2) (w 0x6540334047823e 0x86411a84af008e 0x126201cc11f0072 0xd5a023c5930472))) (q (q (w 0xe419e85ad08c2 0xcf402685ac80cf 0x19a01cc039004e 0x22040f883bb0506) (w 0xe2026c11f0b5a 0x220408f804d02d2 0x6409483288073 0x1e2a026c0390b5a)) (q (w 0x862033c137026a 0x19c27b86e3025e 0xe408d804d008e 0xe6440811f0b5a) (w 0x11e06b807301a9 0x197a01cc4490071 0xeec0c2404d8a62 0x12a4321866b079a)))) (q (q (q (w 0x93c09384ee80cf 0x32615887ce80e7 0xe1208fc47502e1 0x8b42204127861a) (w 0x1e4095413585e2 0x47c32740798236 0x188404684b30c1e 0x19dc32e82351016)) (q (w 0x47e0db820b03da 0x183c3278379097d 0x7b408f8621011a 0x197411a81b70cee) (w 0x17bc40f408d8406 0x11cc1b383af06ee 0x7ac401862d0316 0x105410f87a303a2))) (q (q (w 0x47e11f808d08b2 0x68c08d84711121 0x8fc31687c90f46 0x80c0f58293067a) (w 0x99c13887fc826f 0x114c028418584d6 0x50c045808703be 0x3c0dc80af03da)) (q (w 0x17bc16d83de80a3 0x68c0ca8471077e 0x18b43d1813702ae 0x47c11f83b50406) (w 0xec087829e810f 0x7741b383b3008a 0x50a01dc45b082a 0x114c0ef8103018e)))))) (q (q (q (q (q (w 0x224201dc1ed0076 0xf0c01d8293067a 0x55c08d8471010e 0x18b40c5818500a2) (w 0x1e8c0d1813702aa 0x47c11f87c90406 0x170c2e58758810f 0xc7a01dc03b0376)) (q (w 0x17cc01d85ef0092 0x61402880870ac6 0x4dc0aa81570316 0x80c3d1862d0346) (w 0x47c11f84710f92 0x71c26f403b811a 0x18b40d1865b0b8a 0x1f2410187a30236))) (q (q (w 0x21bc0f640498076 0x1f24024833d0526 0x159c076823f0406 0x67201dc03b011a) (w 0x2342dc40498546 0x1d62028c11b0146 0x16b40a583c70c6a 0x6ec2d385ab0fb2)) (q (w 0x7b43b6883d03a2 0x157410187c900a2 0x1f6401d4051811a 0x1440f6883d03a2) (w 0xec02840878406 0xec18383e48077 0x2294269403b810e 0x9c0b8847108ca)))) (q (q (q (w 0x1440a3855c80a3 0x1e8c40581950352 0x14601d808d004e 0x7ac2328151030d) (w 0x6a435f81d102e2 0x8fc3d187bb032a 0x14401d8203004e 0x594238855c80a3)) (q (w 0x202c3044087914a 0xefc20c834c8117 0x152c22c845b0342 0x196c11f841b10be) (w 0x2be02882030076 0x31e26a847109bd 0x8f42fa813f00a9 0x5c42cc40558406))) (q (q (w 0x40e01d80af004e 0x7241b583350935 0x220409e81d70da2 0x43c04781ec821f) (w 0x8e444087f30e7a 0x113436f408f8c82 0x10c3ce8172821f 0x8d440a82570446)) (q (w 0x43e320811b021e 0x38a060c0c101c5 0x202c05e40af815e 0x47e40580e2817b) (w 0x7a045c08b01c5 0x11d40e3401f8016 0xd61eb8034826f 0x37a033c00700cd))))) (q (q (q (q (w 0x119406540df815e 0x91407182488197 0x19e0058066827b 0x1e6209fc2470c7d) (w 0x8e413d845b0576 0xf9a0a3c40d0726 0x91c11488810042 0x11120a5c10f08c2)) (q (w 0x52e0a5808f03f2 0xba40aac4150809 0xe19b800282cb 0x220400181650981) (w 0x205411a82230086 0x43c38e40038c82 0xc06d808f088a 0xe0a5863f089a))) (q (q (w 0x11841148235027d 0x1dda021c1f50c82 0x12d402188490696 0xdac0a38633101a) (w 0x5fc317840d04d6 0xb9c08780030c82 0x37411140039102 0x190411c86410006)) (q (w 0x46c03288a28007 0x15428481030f92 0xec01381710aba 0x14432d808d0077) (w 0x234057803a8087 0x13ba01dc0431016 0x32a021c3d1023a 0x100a028c46901c2)))) (q (q (q (w 0x15601083630526 0x8402a86810b95 0xd0c0284055882a 0x90c11f850d0dbe) (w 0x1dcc1e7841508b6 0x3da02ac02100aa 0x8e4283855b0686 0x105422d82290486)) (q (w 0x15602a85990042 0x3e407a80370221 0x2361988612806f 0x1d32047c0ed0ab5) (w 0x1712057c11b021a 0x36e2a7857503f2 0x39207ac5f10ab9 0x3de010829302a6))) (q (q (w 0x40e20a80210d19 0x10140e981d90529 0x43e010829308b6 0xc2c06b4111882a) (w 0x8438a40d785fe 0x35c0ec845a823b 0x843af8021023a 0x1de0888077082a)) (q (w 0x40c03b8145021d 0x5140884077882a 0x234236410f8206 0x3c0b583130006) (w 0xac014818f04f6 0xc2c17480d7008e 0x10140e981d905fe 0xa4c22d80f705ce))))))) (q (q (q (q (q (q (w 0x1d3407180550042 0x43c03b80190206 0x18a2001c415037e 0x38c23680e3048e) (w 0x196203bc2290306 0x1dc1a98273104e 0x116c11c822901c6 0x1d3402a8021082a)) (q (w 0xe07b80030206 0xa01bc0370215 0x1d7a001c021108a 0xc2c0f6805583ae) (w 0x55400181bb0042 0x8a001c0030376 0x164a010c41f066e 0xfa011c5590896))) (q (q (w 0xf3c286403f82d6 0x38407684fe80ef 0x1de03b8506811b 0x124a06bc77d0c01) (w 0x99c1d940f78006 0x1af2081c16904d6 0x1832087c7b70572 0x11b2058c0b1016a)) (q (w 0x1dac34141118de2 0xc01c411d8776 0x38c238821a827f 0x183409084ba828f) (w 0x52e3c684c68243 0x54e2d680c108d9 0x5a02cc0a900b1 0x5e29c80110072)))) (q (q (q (w 0x5e00b80c10b59 0x322008c01102a5 0xef408783750316 0x3261cf81b48183) (w 0x13dc2bb878b0035 0x46c094812f025a 0xe4008401b802e 0x144411b85648023)) (q (w 0x21a429d80e101da 0x4400b80ed0aca 0x62c1bf401781ba 0x54e29d822506d2) (w 0x6c0aac7830195 0x170c434801708d2 0x16b400885a30792 0x5e01e81f28023))) (q (q (w 0x1fc200dc0c90901 0x1e3c401403d82b2 0x1552064c169036e 0x15c05180c90972) (w 0x32601d86170c8e 0x15ac064816b0209 0x133a064c03b02ae 0x2dc03484e9019a)) (q (w 0xea400e80a30ec2 0x3240ab856b0396 0x7632380570076 0x5ac0dc80bb0751) (w 0x3240ab803b003a 0x71200ec03b0a4e 0x149c0ab80bb860e 0x189c08840c98076))))) (q (q (q (q (w 0x55c07183a90192 0xec293801d1102 0xf2427a401d8006 0x33600180108193) (w 0x44619f83410c39 0x11d427c880b09e9 0x16c2a2415988e2 0x16c2d241658996)) (q (w 0x11d42a3417189be 0x564277417f8a9e 0xb5423a877082b3 0x21e01380871016) (w 0x51e2d48475028d 0x21e0be808701c5 0x217a0c1c7a101c5 0x21a0c2c65b046a))) (q (q (w 0x38a0c1c1630306 0x83a0c2c087030a 0x1ecc0d4829301fe 0x1e3c0718289102a) (w 0x5f40b18183030a 0x5640714087810e 0x65423287c082b3 0x60e07180870352)) (q (w 0x6160c1885f0cb5 0x61407181cb04a5 0x15742388566830b 0x6160e68184830f) (w 0x63e2c084710b2d 0xfba0cec23f01c5 0x11841d241a190aa 0x22c04382a308ca)))) (q (q (q (w 0x1241f741b5828e 0xed40c1806508ca 0x1260458147036a 0x157204bc0971029) (w 0x3b40c1c56308ea 0x38c0be8185012e 0x60c0d9821d0092 0x184008808708c2)) (q (w 0x5f40c280970092 0x22bc2c3406181c6 0xec024817e810f 0x1602030c06101c6) (w 0x18204bc58f08ea 0x196a030c0e3047e 0x162024c0610092 0x12d434a4059824a))) (q (q (w 0x1241df81cf00c3 0x38c36d811f012e 0x16400c8158823f 0x31c01d863b02fa) (w 0x38c0ce801b0352 0x126024811f0cb6 0x196c0d2818f0341 0x1660718049004e)) (q (w 0x9c0d2863100f5 0x1f5203dc0e30092 0x14c0f4807b00ea 0xbc30f862101ba) (w 0x1bac0548281030e 0x18ec23187850286 0x46c0fa818f0076 0x20f41e081a504ae)))))) (q (q (q (q (q (w 0x38c0d681590c5a 0x16432d8049004e 0x201c3608186805f 0x95c13b82a301fe) (w 0x20f40d2801b028e 0x196c024802701c6 0x196c017808b067a 0x38c31681d708b6)) (q (w 0xbe32d8049004e 0x58c00187f90021 0x1184017865502c2 0x6c0a3803b08ca) (w 0x12401380e3034a 0xe32d8059076a 0x38c001880b10bd 0x1260e78002805f))) (q (q (w 0x11641df809700c1 0x38c001880b0836 0x38c11f8049005e 0x89a017c46d0007) (w 0x742b8404982d2 0x3a41e8405381be 0xc3a140598236 0x1ee20487ba80eb)) (q (w 0x92a045c3f306d1 0xc1aa40978006 0x38e0018438818f 0xf7a074c0030869) (w 0xc1ab40ff8006 0x49600183e0823f 0x1c9a0a1c3f306cd 0xc3a541478006)))) (q (q (q (w 0x586369801082b3 0xd720bfc0030bb9 0xfcc24941838006 0x61e1f984c4830b) (w 0x17920c7c3f30955 0xfcc036419d8006 0x686001878c80db 0xe20d4c0030e8d)) (q (w 0xfcc09a403987e6 0x8e1f98022826b 0x54a001c0030295 0x10ec008414b87e6) (w 0x54e213802e8023 0x18020d6c3cf005d 0x47a0dac693071e 0xf3c2b041b98596))) (q (q (w 0xf0431e41bb8ab6 0xba0dfc45d08b6 0x4320e2c1870c02 0xba044c08901f2) (w 0xc4406340f98332 0xc441a180c6821b 0xc9427285470262 0x6640d4413189fa)) (q (w 0x4c609881a980da 0x151a0e3c275088d 0xff400c41c98246 0x7060e0853f0482) (w 0x7060e081c909f9 0x70427281290a8d 0x132c09685468383 0xd0c03b412d8382))))) (q (q (q (q (w 0x706334858080ef 0x4f2074c1f901d1 0x84095413d8452 0x1c00581c08043) (w 0x150c25a806c800f 0x17c207cc03901f2 0x148c29e812d0fa2 0x151409681ee8383)) (q (w 0x150c13c88850a9e 0x8ec188854704ea 0x70607c81310382 0x3e4098834b0bd9) (w 0x21ec0d3810e8263 0x3e409881c68393 0x4c419281a88263 0x15140e481648263))) (q (q (w 0x14f40bf8109025a 0x6642a380f90262 0x4b42f881c10622 0x5fa07cc1310a7a) (w 0x4c429e80f900da 0xf242b140f98332 0x9bc1cd80868263 0x7606f801c810f)) (q (w 0xf601e849b0569 0x95a06fc1030931 0xd0c08f41038466 0x157411487228333) (w 0x70621480cc8353 0x6b62bd844d035a 0x71e12f825d0069 0x1d920e4c23701bd)))) (q (q (q (w 0xeec22e8011067a 0x6b42c4826104be 0x8dc39185568023 0x460088229019a) (w 0x4fc1a18051005d 0x70400885030246 0x14a2008c57f0af6 0x211c0744035806a)) (q (w 0xfb41cf83870f0a 0xf242bd40e98776 0x442c6813f005e 0x17242bd40118382) (w 0x98413183f8835b 0xf4c2bd41cd819a 0x54c06641cf8b0a 0x73e0e78585027e))) (q (q (w 0x16320e3c1c70af5 0x10842ca8779035a 0x55c2bf825f04ba 0x1504066839d0116) (w 0x73c0e385290022 0x5060518140835b 0x6c40b186170c8e 0x97c0d681cd074e)) (q (w 0xec2b4812f04c6 0x73c2bf80110a82 0x15ea0d6c1c70a52 0x14d20d6c1ad079e) (w 0x11ac066826104c6 0x96c0b5817a839b 0x185c05183f50172 0xec2b4812f039a))))))))) (q (q (q (q (q (q (q (q (w 0x14a400885410afe 0x6b42c481cf038e 0x16341f484d08173 0xb242e4805b00ae) (w 0x97c12e857b02f7 0x442a081570afe 0x2e40e781c70a52 0x97c12e817a8173)) (q (w 0x15ec234857f02ae 0x442a080b9039e 0x97c12e857b006a 0x14fc21380528023) (w 0x45201ac1c1019a 0x1fba029c05f01d6 0x1ba205cc011014a 0x8e400d417b846e))) (q (q (w 0x4de09c8136835b 0x4e6112817b01e1 0x1efa08ec11d0ef9 0x1143b4417b871e) (w 0x1acc2854045856a 0x42407680e10abe 0x4742e5410981ba 0x71e0a186010383)) (q (w 0x31a0e6c1a30ae9 0x158a0e7c5eb085e 0x120a0eec4290d12 0x4413641eb8022) (w 0x7e6008849083e3 0x172101c01108f5 0x44157405d8022 0x7ce00881f28417)))) (q (q (q (w 0x442000c0110001 0x4400b41118022 0x5e09785748023 0x14200ec03b0039) (w 0xe40a940518246 0x48e3b181ec8073 0x36404d80290965 0x26e02a813b01aa)) (q (w 0x26c004809f006d 0x2a427a80a30276 0x2a40ee409b8a9e 0xfdc19c40d983ee) (w 0xdc40a480eb0682 0x123424b820303e2 0xbbc04c84890916 0x30c14580130106))) (q (q (w 0x38c0f48129018a 0xc6c054868506be 0x16940fd84ec8027 0xf5c14b80268107) (w 0x30e0d381cc8133 0x31632883c90965 0xba035c06b0845 0x12c33440e3806a)) (q (w 0x93c08d807d00fe 0x1f6095806b0312 0x58203fc1690edd 0x4ee00782690936) (w 0x8e007802300e9 0x3c01183cf0af9 0x181c06241498982 0x99c24d80230292))))) (q (q (q (q (w 0x5bc0bb4023801e 0x126c0118543019e 0x4ec007826704ca 0x38433381228047) (w 0x6dc01d812101e6 0x181a062c4bb0046 0x77a079c49b04ce 0x17b420d82070202)) (q (w 0x8dc11180f30e26 0x33c0b981b7018a 0x3c132826f0936 0x1fc42f40c58046) (w 0x1fe11c826502ea 0x181c0ae839b0701 0x51c2be40cf82d2 0x165c06784c1084a))) (q (q (w 0x994137849b00fe 0x31430a800f04ce 0x3c03380238046 0x12a401c813a801f) (w 0x153a007c00f0046 0x34007402382be 0x25a006c10507ea 0xd2c030400f83ea)) (q (w 0xba030c2430d2e 0x72c00640678842 0x18440ab85d302d6 0x43c25a830880ff) (w 0x33e098855a818b 0x5d408784b510fd 0x406086869481e7 0x1af2082c1430381)))) (q (q (q (w 0x43e06681c70372 0x4862a283e309d9 0x37c06780ed0196 0x11ac10381d30426) (w 0x226c013869303ea 0x4fc0668101021e 0x15602a80608203 0x43e19e857d0a0e)) (q (w 0xf242c780550bd5 0x48e1a1833d021e 0x75c06241318202 0x4c406b80f302ea) (w 0x47a062c101067a 0x43422040f385b6 0x1a4c0ed81690f1e 0x40644d80270246))) (q (q (w 0xf9431181f50241 0x32c06383110d2a 0x33a090c46b01da 0x33409181210202) (w 0x76c3004101827e 0x40408686d50882 0x6942b6800f0243 0x3e08080c5032a)) (q (w 0xe3c295871d0a89 0x13b4402802710ee 0x3c013801910ee 0x3e080813f0196) (w 0x4843ef8877004d 0x199c18b822303a2 0x8dc0a541218202 0x5a400181b50c02)))))) (q (q (q (q (q (w 0x89c1eb8027034e 0x3c06e80e10242 0x3e0628101019a 0xc1425a80c10705) (w 0x6ec1eb80270daa 0xe3c0ba80ed011e 0x2f608680bc818b 0x40409f80c50196)) (q (w 0x50c08e400f801e 0x3340078601018b 0x304045400f8202 0xc1425a838306fa) (w 0xe3c0ba80cd0daa 0x4361eb810e8183 0x43401380c101ad 0x404007833d0686))) (q (q (w 0x16ac0608026801f 0x16642eb83c907ae 0x1b2c26a400f801e 0x20a402340d78d3a) (w 0x17f4170837b03b2 0x1e4c00d8481043e 0x13bc19183bb023a 0x3b40d980d70d0e)) (q (w 0x151c2cc8581019a 0x6b42ae404780fe 0x3c2d7846b008e 0x1dcc1eb80270bae) (w 0x11e2cc83c90b56 0x135402d819b01e9 0x16ac0138047034e 0x1dcc2cc83c907ae)))) (q (q (q (w 0x21840bc87ba808f 0x19f410e405b82ae 0x5c40b281b30986 0x15b206bc11500ae) (w 0x3d607680d702aa 0x33407a805b0189 0x16e023800f027e 0x3160ab812710cd)) (q (w 0x180437880ed01ae 0x6940d3805b0116 0x16e007813f019a 0x35e1e4850509b5) (w 0x3d62b680fd012d 0x13d41df83230135 0x90c06c81e70d16 0x8c06180db067a))) (q (q (w 0xf2406585eb0a9e 0x11ac06681a301ea 0x3b43498195042e 0x16c2e58373010e) (w 0x8e09f800f008e 0x32c19e80d70d15 0x6642834087878a 0x6cc34384ed066e)) (q (w 0xb6c04385a50a8a 0x4fc0668023035e 0x3b4023800f08d6 0xfc227402380b6) (w 0x55c0d58867007f 0x172c34980230076 0x1e1a011c00f00b6 0x45428384a5027a))))) (q (q (q (q (w 0x21dc44d8711111e 0x85c1eb808f0afa 0x21e0d9868680b7 0x169402d801d0a8a) (w 0xf5c43b84ed07ba 0x65401180270032 0x11c007846b019a 0x60c0c0805a803b)) (q (w 0x169404780870a8a 0x641eb84ed07ba 0x85c23580cd004e 0x16e42b86008047) (w 0x55c04dc6310321 0x85c066805b020a 0x3c023801d0046 0x904104405b81da))) (q (q (w 0x30e2ba84f50bd6 0x1bc4286833709e5 0x30e19e80c30efa 0x35e26188170439) (w 0x11ac0d980870186 0x32c1a183cf0792 0x7409f802301da 0x21e02380cd001e)) (q (w 0x30e2a7877d0a99 0x21c03787830b89 0xf3c065833d0186 0x11c02d80ed0792) (w 0x15b2037c13f001e 0x15140d985a501ae 0x7d40a881e4810f 0x8a40b18253031a)))) (q (q (q (w 0x21c0d98661043a 0x16c076806f0a8a 0x4fc066801d0046 0x76023800f08d6) (w 0xc5c28380ef0445 0x16e0f181448047 0x20fc0eb804d08b5 0xb402d829b01a6)) (q (w 0xcc19d402d8afa 0x27401680710002 0x44c0cf80a309da 0x5f428c813f022a) (w 0x204023834301f6 0x9f2016c01d0ab6 0x11c078802d015a 0x26c00e855b0afa))) (q (q (w 0x11434982390e9e 0x742ad857d050a 0x8c410a856c805b 0xb404580df0452) (w 0x156c00785a5019a 0x7fc300402d803a 0x742ad81e1005a 0x3c40de8022805b)) (q (w 0x1d3c0458601050a 0x15f4016831701be 0xb6066801d0ab6 0x88c14281bd01e1) (w 0x8dc04586010e9e 0x37407085070392 0x32019c0cd0afa 0x18440ab8167036e))))))) (q (q (q (q (q (q (w 0x50c02082b4808b 0x151402280418c02 0x156c0668033005a 0x6b444d402d803a) (w 0x156c0168027105a 0x8e406f402d803a 0x32a019c3d7004e 0x88c06e82a700ee)) (q (w 0x8e43a780f1037a 0xcc045858b050a 0x9c1e78047027e 0x104066802d07ae) (w 0xb41eb8027019a 0xf2c10884e68067 0x3a42aa40418ace 0x15642358041066e))) (q (q (w 0x1eea020c53d0ace 0x23402084090486 0x6ec03f87830196 0x9c01980cf0cea) (w 0x3c09f802d07ae 0x682016c01d008e 0x9c0d384cd0f06 0x33c2ad81bb07ae)) (q (w 0x8e414281388067 0x5a4045858b0006 0xf3c06681a7044e 0x3741eb802700a2) (w 0x74019813f0196 0x1a4a001c02d008e 0x3340e380030092 0x9c00e802d0066)))) (q (q (q (w 0x11c06580dd07ae 0x62c0064003827e 0x6dc11c82210c42 0x11c00e802d0066) (w 0xdbc114807a801b 0x13b41ee84bd0402 0x340138019105a 0x3c2d2804708d6)) (q (w 0x36001803b0ada 0x5a425081410265 0x1a4c44d802702ae 0xb4019800d0b96) (w 0x1692006c047003a 0x1061148545042a 0x10602082310ad9 0x226c01381a301e5))) (q (q (w 0x2022c047005a 0xf405580150062 0x6bc09b811503ce 0x6c402280fd0ada) (w 0x14ec110809101ba 0x168401381690082 0x11ac2e586931136 0x11c00e802d0066)) (q (w 0x342a28519001e 0x69407a40018006 0x3c001802d032a 0x4a000c001001a) (w 0x13b404180a904fa 0x342a280010032 0xc2cd85190b4a 0x74023800f08d6))))) (q (q (q (q (w 0xe37381be8003 0x22c300858b0472 0x419e80cd0f06 0xb4023801d0066) (w 0x8ec117400d879e 0x3434985eb02d2 0xcc1e483d7004e 0xcf4023801d005a)) (q (w 0x5a4117400d8002 0x117444780270d26 0x18041428022801f 0x3c1dd82930116) (w 0x8ec22e888f004e 0xcf41a1800d0a0e 0x7401680330002 0x712000c0cd008e))) (q (q (w 0xd0c283823b0006 0x16642be813f067a 0xba001c0cd0116 0x409f80cd031e) (w 0x8140018599017a 0x61c060818e8007 0x156c000817f019a 0x1e140df40038006)) (q (w 0x4fc017400d8486 0x151404580c4801f 0x4e06681870852 0x314103803f0ed9) (w 0x151401d81570026 0x3340c38429031e 0x409f8003005e 0x53c0fe80968007)))) (q (q (q (w 0x14642cd822b032e 0xbc21485450306 0x400c84ed0ab6 0xc01380cd027e) (w 0x29402e819d0b32 0x15140c185190146 0x156c047802f0852 0x4fc000801909da)) (q (w 0xc0138599019a 0x156c2f8808f0226 0x1ebc18384408027 0x70c0ad86510e0e) (w 0x4e10380130ffe 0x33400980390b39 0x21042d240138002 0x3340c18013031e))) (q (q (w 0x9c2cc8001027e 0x1d42a240038006 0x409f80cd0006 0x4e07382028007) (w 0x142a00ac001001d 0x760bd858700aa 0x1df4006808b0dcd 0x165c2898185019a)) (q (w 0x3342108427003a 0x171402a81ce801b 0x3406684210b1e 0x2fc063833d0686) (w 0x3600181ef002a 0xb1408f832f0229 0x82c07f401d85a2 0xdb409240238eb6)))))) (q (q (q (q (q (w 0x12dc13f8023029a 0xd0408881f9093e 0x18c1688319062a 0x8e168811f003a) (w 0xd04008c0110225 0x55c28d8109023e 0x9c01181950322 0x15c032805f00c6)) (q (w 0x108421382d1003a 0xd0402f8010803b 0x3ac0094011858e 0x44424f827f0022) (w 0x29c08b40118632 0x54213801100c6 0x3406680010006 0x4407285208023))) (q (q (w 0x341888421067a 0x4608f80cd002a 0x7cc02980b90225 0xc0068011059a) (w 0x7ac03181168027 0x4c07580e70172 0xc00882cd03e6 0x17342904011801a)) (q (w 0x74008851d0a36 0x109c0018001001a 0x3606680150842 0x392008c8750e09) (w 0x3403680f9067a 0x1cac06680150852 0x1b407c80110006 0x542138429001a)))) (q (q (q (w 0x2ec3b6400d819a 0x14bc3bb401182ae 0x18420d8307063a 0x16cc2c1820707ca) (w 0x10a400685490842 0x42006c0cd002a 0x1382009c019041a 0x34275843700c2)) (q (w 0x44013800300ca 0x13c200ec2070026 0x25409a40238072 0x180c1928287061e) (w 0x6405b820d0166 0x4066801d0046 0x3dc017401d801a 0x8e00e8001027e))) (q (q (w 0x8c00c80b710cd 0x8c0ac84f88047 0x3400080cd003a 0x8e03a84e4803b) (w 0x8c00a83890199 0x4fc000800d003a 0x81c008400d819a 0x10842d385af0023)) (q (w 0x1d42a38015084e 0x34066813f0002 0x34001855d0b6a 0x343598652802b) (w 0x16ba00ac01501ba 0x5408a401d80ce 0x8e03a8546802b 0x13bc3bf80150a8d))))) (q (q (q (q (w 0xc0138019106e 0x442d34003801a 0x4fc066802f084e 0x7400680030002) (w 0x34000813f019a 0x334000800d0046 0x199c2ae4001827e 0x46412a80dd01da)) (q (w 0x68c0138837047a 0x964209855c8007 0x4b405480030206 0x10c277841f0076) (w 0x95a001c11b00e6 0x3608d87a70352 0x46076879b0199 0x1dcc1e4801b0b55))) (q (q (w 0x4fc008802f0b32 0x12643b9802e8023 0x33400180190b02 0x1d34008855d046e) (w 0x33409f8001001a 0x1dcc03f85d6801b 0x33400080030032 0x4fc0068547005e)) (q (w 0x151c00985ae801b 0x109c21484210b4e 0x4606680010006 0x69c2d583c9001e) (w 0x3400c80210b32 0x33400080030022 0x6f404282228007 0x4002811b0ea2)))) (q (q (q (w 0x62c03c40058006 0xc141918025009e 0xa406881d50f1e 0x19a4003809f016a) (w 0x843a8806b0e9a 0x6400180010236 0x1d443a64005800a 0x408d80050d36)) (q (w 0xcdc0b640058032 0x46c12b80078346 0xf2409780e2801b 0x199409f81a7002e) (w 0xc00c800d0256 0xbf413d400f8002 0xc8c06a819303ae 0xdc085804f0126))) (q (q (w 0x4ac002811b0112 0x2c42b5874d013e 0x40018019001a 0x4ac0c98784800b) (w 0x15ac058874d013e 0x4bc0028019001a 0x5a008c0010006 0x14008804d094e)) (q (w 0x4fc09780350ad6 0xc00c800d0cca 0x9ea002c00f0002 0x2bc15b802b0142) (w 0x7c03e8079020e 0x2c004804b00d2 0x1d34095800f000a 0xc000811b001a)))))))) (q (q (w 0x90c3a640058032 0x1c08d869e8013 0xc00280090032 0x4a427c40058002) (w 0x1c0ac80cc800f 0xc000807300b2 0x2640644007800a 0x46c09484ed000e)) (w 0x400280730006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h15 h31 h45 h79 h84 h86 h90 h95 h107 h109 h119 h123 h125 h126 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s1968157 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1413,(R (R Z2959 u123 123) u125 125),(R (R u1 Z18 1) u2 2)⟩,⟨Z406,(R u107 Z1780 107),Z3325,Z406⟩,⟨Z704,(R u107 Z2198 107),Z3946,Z704⟩,⟨Z1139,(R Z2643 u119 119),(R Z4086 u112 112),Z1139⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1495 u95 95) u125 125),(R u63 Z3019 63),(R u65 Z128 65)⟩,⟨Z498,Z1855,Z3635,Z498⟩,⟨(R u15 Z780 15),(R u107 Z2257 107),Z4013,(R u15 Z780 15)⟩,⟨Z1200,(R Z2721 u181 181),(R Z4110 u103 103),Z1200⟩⟩,⟨⟨(R u65 Z233 65),(R u126 Z1542 126),(R (R Z3120 u123 123) u128 128),(R u65 Z233 65)⟩,⟨Z575,Z1971,Z3866,Z575⟩,⟨Z820,(R u45 Z2331 45),Z4036,Z820⟩,⟨(R u90 Z1271 90),(R u126 Z2793 126),Z4160,(R u90 Z1271 90)⟩⟩,⟨⟨(R u15 Z317 15),(R u34 (R u1 Z1668 1) 34),(R u63 Z3232 63),(R u15 Z317 15)⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R Z2059 u103 103) u112 112),Z3918,(R u45 (R u15 Z622 15) 45)⟩,⟨(R (R Z967 u81 81) u84 84),Z2513,Z4060,(R (R Z967 u81 81) u84 84)⟩,⟨Z1341,(R Z2884 u184 184),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1426,Z2965,(R u65 Z28 65)⟩,⟨(R u65 Z437 65),Z1799,Z3412,(R u65 Z437 65)⟩,⟨Z719,(R u111 (R u107 Z2207 107) 111),(R Z3952 u112 112),Z719⟩,⟨(R (R Z1155 u31 31) u151 151),Z2652,Z4093,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨Z172,Z1500,(R u63 Z3031 63),Z172⟩,⟨(R u15 Z518 15),(R (R Z1900 u103 103) u109 109),Z3642,(R u15 Z518 15)⟩,⟨(R u15 Z784 15),Z2269,Z4020,(R u15 Z784 15)⟩,⟨Z1228,Z2732,(R Z4136 u112 112),Z1228⟩⟩,⟨⟨Z244,(R (R Z1630 u31 31) u160 160),(R u63 (R u45 Z3136 45) 63),Z244⟩,⟨Z594,(R (R Z1984 u47 47) u167 167),Z3900,Z594⟩,⟨(R u18 (R u1 Z838 1) 18),(R u126 Z2374 126),Z4042,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1280,(R u63 Z2814 63),Z1280,Z1280⟩⟩,⟨⟨Z329,(R u98 (R u65 Z1694 65) 98),(R u63 Z3238 63),Z329⟩,⟨(R u15 Z632 15),(R u107 Z2106 107),Z3925,(R u15 Z632 15)⟩,⟨Z1064,(R (R Z2539 u81 81) u114 114),Z4065,Z1064⟩,⟨(R (R Z1366 u31 31) u155 155),Z2904,(R (R Z1366 u31 31) u155 155),(R (R Z1366 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨Z88,(R u90 Z1433 90),(R u90 Z2995 90),Z88⟩,⟨(R u65 Z449 65),(R u98 Z1828 98),Z3493,(R u65 Z449 65)⟩,⟨Z723,Z2223,Z3958,Z723⟩,⟨(R (R Z1180 u95 95) u119 119),Z2679,Z4097,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z194,(R u90 Z1527 90),Z3081,Z194⟩,⟨(R u107 Z542 107),(R u98 Z1932 98),Z3756,(R u107 Z542 107)⟩,⟨Z790,(R u45 Z2286 45),Z4026,Z790⟩,⟨Z1235,(R (R Z2750 u119 119) u125 125),Z4147,Z1235⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1649,(R u63 (R u45 Z3140 45) 63),(R (R Z296 u66 66) u86 86)⟩,⟨Z612,Z2019,Z3904,Z612⟩,⟨Z917,(R (R Z2456 u47 47) u176 176),Z4047,Z917⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u63 Z2821 63),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z353,(R u98 Z1731 98),(R u63 Z3270 63),Z353⟩,⟨Z652,(R u98 Z2145 98),Z3934,Z652⟩,⟨(R (R Z1071 u81 81) u86 86),(R u34 (R u18 Z2561 18) 34),Z4073,(R (R Z1071 u81 81) u86 86)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2910 u119 119) u128 128),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1470 u31 31) u157 157),(R u126 Z3003 126),(R u1 Z102 1)⟩,⟨(R (R Z484 u2 2) u26 26),(R u98 Z1839 98),Z3602,(R (R Z484 u2 2) u26 26)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2241,(R Z3993 u103 103),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1187,(R (R Z2697 u84 84) u114 114),(R (R Z4105 u103 103) u112 112),Z1187⟩⟩,⟨⟨(R u65 Z226 65),(R u126 (R u90 Z1533 90) 126),(R Z3096 u188 188),(R u65 Z226 65)⟩,⟨(R u107 Z554 107),(R u98 Z1943 98),Z3813,(R u107 Z554 107)⟩,⟨Z797,(R (R (R u45 Z2299 45) u47 47) u173 173),Z4031,Z797⟩,⟨(R u90 Z1264 90),(R Z2778 u62 62),Z4155,(R u90 Z1264 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1657 u95 95) u128 128),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u15 Z308 15)⟩,⟨Z616,Z2028,Z3913,Z616⟩,⟨Z962,(R (R Z2460 u47 47) u176 176),Z4052,Z962⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2859,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z400,(R u98 Z1739 98),(R u63 Z3274 63),Z400⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z2157 98),Z3938,(R (R Z670 u79 79) u109 109)⟩,⟨(R u18 Z1081 18),Z2623,Z4077,(R u18 Z1081 18)⟩,⟨Z1401,(R Z2938 u185 185),Z1401,Z1401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u90 Z1421 90),(R (R Z2960 u123 123) u125 125),(R u65 Z24 65)⟩,⟨(R u1 Z414 1),(R u107 Z1781 107),Z3327,(R u1 Z414 1)⟩,⟨Z710,(R u107 Z2200 107),Z3947,Z710⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2645 u119 119) u123 123),Z4089,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1496 u95 95) u125 125),(R u63 Z3023 63),(R u65 Z130 65)⟩,⟨Z512,(R u45 Z1866 45),Z3637,Z512⟩,⟨(R u15 Z781 15),(R u107 Z2258 107),Z4017,(R u15 Z781 15)⟩,⟨Z1216,(R Z2722 u181 181),(R Z4111 u103 103),Z1216⟩⟩,⟨⟨(R u65 Z237 65),(R u126 (R u90 Z1545 90) 126),(R (R Z3122 u123 123) u128 128),(R u65 Z237 65)⟩,⟨(R Z588 u140 140),(R (R Z1979 u47 47) u167 167),Z3868,(R Z588 u140 140)⟩,⟨(R (R Z825 u79 79) u112 112),(R u45 Z2333 45),Z4037,(R (R Z825 u79 79) u112 112)⟩,⟨Z1273,(R (R Z2802 u86 86) u114 114),Z4162,Z1273⟩⟩,⟨⟨(R u15 Z318 15),(R u34 (R u1 Z1669 1) 34),(R u63 Z3233 63),(R u15 Z318 15)⟩,⟨(R u45 Z628 45),Z2064,Z3922,(R u45 Z628 45)⟩,⟨Z1023,Z2525,Z4061,Z1023⟩,⟨Z1350,Z2897,Z1350,Z1350⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1427,(R (R Z2990 u26 26) u62 62),(R u65 Z30 65)⟩,⟨(R u65 Z443 65),(R u34 Z1815 34),Z3417,(R u65 Z443 65)⟩,⟨Z720,(R u111 (R u107 Z2209 107) 111),Z3955,Z720⟩,⟨Z1156,Z2664,Z4094,Z1156⟩⟩,⟨⟨Z185,Z1502,(R u63 Z3036 63),Z185⟩,⟨(R u15 Z524 15),Z1905,Z3644,(R u15 Z524 15)⟩,⟨(R u15 Z785 15),(R Z2275 u112 112),Z4021,(R u15 Z785 15)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2733,(R Z4137 u112 112),(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨Z275,(R (R Z1631 u31 31) u160 160),(R u63 Z3137 63),Z275⟩,⟨Z596,Z2011,Z3901,Z596⟩,⟨(R u18 (R u1 Z840 1) 18),(R u126 Z2375 126),Z4044,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u63 Z2815 63),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z332,(R u98 (R u65 Z1695 65) 98),(R u63 Z3241 63),Z332⟩,⟨(R u45 (R u15 Z633 15) 45),(R Z2115 u109 109),Z3927,(R u45 (R u15 Z633 15) 45)⟩,⟨Z1065,(R u34 (R u18 Z2551 18) 34),Z4066,Z1065⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2906 u119 119) u128 128),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u90 Z1436 90),(R u126 Z2997 126),(R u1 Z91 1)⟩,⟨(R u65 Z450 65),(R u98 Z1836 98),Z3495,(R u65 Z450 65)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z2235,Z3959,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2681,Z4098,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z207 1),Z1529,(R Z3092 u188 188),(R u1 Z207 1)⟩,⟨Z546,(R u98 Z1936 98),Z3765,Z546⟩,⟨Z793,(R u45 Z2296 45),Z4028,Z793⟩,⟨Z1248,(R (R Z2752 u119 119) u125 125),Z4149,Z1248⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1654 u95 95) u128 128),(R u126 Z3220 126),(R (R Z298 u66 66) u86 86)⟩,⟨Z613,Z2020,(R Z3906 u103 103),Z613⟩,⟨Z935,(R (R Z2457 u47 47) u176 176),Z4048,Z935⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u63 Z2823 63),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z384,(R u98 Z1732 98),(R u63 Z3271 63),Z384⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z2148 98),Z3935,(R (R Z666 u79 79) u109 109)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2594,Z4074,(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2912,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1471 u31 31) u157 157),(R u126 (R u90 Z3004 90) 126),(R u65 Z117 65)⟩,⟨Z486,(R u98 Z1840 98),Z3613,Z486⟩,⟨Z777,Z2242,Z4005,Z777⟩,⟨Z1190,(R (R Z2699 u84 84) u114 114),(R Z4106 u103 103),Z1190⟩⟩,⟨⟨(R u65 Z227 65),(R u126 Z1536 126),Z3111,(R u65 Z227 65)⟩,⟨(R u107 Z558 107),(R u98 Z1948 98),Z3823,(R u107 Z558 107)⟩,⟨Z814,(R (R (R u45 Z2300 45) u47 47) u173 173),Z4032,Z814⟩,⟨(R u90 Z1265 90),(R u126 Z2781 126),Z4156,(R u90 Z1265 90)⟩⟩,⟨⟨(R u15 Z309 15),Z1659,(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u15 Z309 15)⟩,⟨Z617,Z2031,Z3914,Z617⟩,⟨Z963,Z2488,(R Z4053 u103 103),Z963⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2874,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z402,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3317,Z402⟩,⟨Z671,(R u98 Z2160 98),Z3943,Z671⟩,⟨(R u18 Z1094 18),Z2624,(R Z4079 u103 103),(R u18 Z1094 18)⟩,⟨Z1404,Z2946,Z1404,Z1404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u90 Z1423 90),(R (R Z2961 u123 123) u125 125),(R u65 Z25 65)⟩,⟨(R u1 Z424 1),(R u107 Z1792 107),Z3328,(R u1 Z424 1)⟩,⟨Z713,(R u111 (R u107 Z2201 107) 111),Z3948,Z713⟩,⟨(R (R Z1153 u31 31) u151 151),(R (R Z2646 u119 119) u123 123),Z4091,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z139,(R (R Z1497 u95 95) u125 125),(R u63 Z3025 63),Z139⟩,⟨(R u15 Z513 15),Z1888,Z3639,(R u15 Z513 15)⟩,⟨(R u15 Z782 15),(R u107 Z2259 107),Z4018,(R u15 Z782 15)⟩,⟨Z1217,(R Z2724 u181 181),(R Z4112 u103 103),Z1217⟩⟩,⟨⟨(R u65 Z238 65),Z1606,(R Z3123 u128 128),(R u65 Z238 65)⟩,⟨(R Z590 u140 140),(R (R Z1982 u47 47) u167 167),Z3895,(R Z590 u140 140)⟩,⟨(R (R Z827 u79 79) u112 112),Z2342,(R Z4038 u103 103),(R (R Z827 u79 79) u112 112)⟩,⟨Z1274,(R u63 Z2808 63),Z4163,Z1274⟩⟩,⟨⟨(R u15 Z320 15),(R u98 (R u65 Z1689 65) 98),(R u63 Z3234 63),(R u15 Z320 15)⟩,⟨(R u15 Z630 15),(R Z2088 u43 43),Z3923,(R u15 Z630 15)⟩,⟨Z1038,(R (R Z2537 u81 81) u114 114),Z4062,Z1038⟩,⟨(R (R Z1363 u31 31) u155 155),Z2898,(R (R Z1363 u31 31) u155 155),(R (R Z1363 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1430,(R u126 Z2992 126),(R u65 Z32 65)⟩,⟨(R u65 Z446 65),(R u98 Z1826 98),Z3418,(R u65 Z446 65)⟩,⟨Z721,(R u111 (R u107 Z2214 107) 111),Z3956,Z721⟩,⟨(R (R Z1177 u95 95) u119 119),Z2671,Z4095,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1503,Z3071,(R (R Z190 u66 66) u84 84)⟩,⟨(R u15 Z529 15),(R u34 Z1910 34),Z3651,(R u15 Z529 15)⟩,⟨(R u15 Z786 15),(R u45 Z2284 45),(R Z4022 u103 103),(R u15 Z786 15)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z2747 u119 119) u125 125),(R Z4138 u112 112),(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨Z282,Z1643,(R u63 (R u45 Z3138 45) 63),Z282⟩,⟨Z597,Z2013,Z3902,Z597⟩,⟨(R u18 Z890 18),(R (R Z2377 u109 109) u112 112),Z4045,(R u18 Z890 18)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u63 Z2817 63),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u34 (R Z1729 u2 2) 34),(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),(R (R Z350 u79 79) u103 103)⟩,⟨(R u45 (R u15 Z634 15) 45),Z2117,(R Z3928 u103 103),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1069,(R u34 (R u18 Z2557 18) 34),(R Z4067 u103 103),Z1069⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2907 u119 119) u128 128),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1439,(R u126 (R u90 Z2998 90) 126),(R u1 Z99 1)⟩,⟨(R u65 Z452 65),(R u98 Z1837 98),Z3496,(R u65 Z452 65)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),Z2236,Z3981,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1182,Z2690,Z4099,Z1182⟩⟩,⟨⟨(R u65 Z221 65),(R u126 Z1530 126),(R Z3093 u188 188),(R u65 Z221 65)⟩,⟨(R u107 Z547 107),(R u98 Z1937 98),Z3773,(R u107 Z547 107)⟩,⟨Z795,(R (R (R u45 Z2297 45) u47 47) u173 173),Z4029,Z795⟩,⟨(R Z1260 u26 26),Z2753,Z4153,(R Z1260 u26 26)⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),(R (R Z1655 u95 95) u128 128),(R u126 Z3221 126),(R (R Z299 u66 66) u86 86)⟩,⟨Z614,Z2021,(R Z3909 u112 112),Z614⟩,⟨Z960,(R (R Z2458 u47 47) u176 176),Z4050,Z960⟩,⟨(R u90 (R u82 Z1328 82) 90),(R u63 Z2824 63),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨Z388,(R u98 Z1735 98),(R u63 Z3272 63),Z388⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z2151 98),Z3936,(R (R Z667 u79 79) u109 109)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2615 u179 179),Z4075,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1394,Z2919,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1473 u31 31) u157 157),(R u90 Z3007 90),(R u65 Z125 65)⟩,⟨(R u90 Z488 90),(R u98 Z1841 98),Z3632,(R u90 Z488 90)⟩,⟨(R u15 Z778 15),(R u107 Z2252 107),Z4009,(R u15 Z778 15)⟩,⟨Z1191,Z2700,(R Z4108 u103 103),Z1191⟩⟩,⟨⟨(R u65 Z231 65),(R u90 Z1538 90),(R (R Z3118 u123 123) u128 128),(R u65 Z231 65)⟩,⟨(R Z559 u79 79),(R u98 Z1950 98),Z3848,(R Z559 u79 79)⟩,⟨Z815,Z2329,Z4034,Z815⟩,⟨(R u90 Z1267 90),Z2782,Z4158,(R u90 Z1267 90)⟩⟩,⟨⟨(R u15 Z314 15),(R u34 (R u1 Z1663 1) 34),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u15 Z314 15)⟩,⟨Z618,Z2053,Z3915,Z618⟩,⟨(R (R Z964 u81 81) u84 84),Z2499,(R Z4056 u112 112),(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z2880 u184 184),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨Z403,Z1746,Z3318,Z403⟩,⟨Z681,Z2166,Z3944,Z681⟩,⟨Z1129,(R (R Z2641 u119 119) u123 123),(R Z4080 u103 103),Z1129⟩,⟨Z1411,Z2947,Z1411,Z1411⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u90 Z1424 90),(R (R Z2964 u123 123) u125 125),(R u65 Z27 65)⟩,⟨(R u65 Z434 65),(R Z1795 u103 103),Z3385,(R u65 Z434 65)⟩,⟨Z718,(R u111 (R u107 Z2203 107) 111),(R Z3949 u103 103),Z718⟩,⟨(R (R Z1154 u31 31) u151 151),Z2647,Z4092,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z141,(R (R Z1499 u95 95) u125 125),(R u63 Z3029 63),Z141⟩,⟨(R u15 Z517 15),(R (R Z1899 u103 103) u109 109),Z3641,(R u15 Z517 15)⟩,⟨(R u15 Z783 15),Z2265,Z4019,(R u15 Z783 15)⟩,⟨Z1218,(R Z2726 u181 181),(R Z4135 u112 112),Z1218⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1629 u31 31) u160 160),(R u63 Z3135 63),(R u65 Z239 65)⟩,⟨Z592,(R (R Z1983 u47 47) u167 167),Z3896,Z592⟩,⟨(R (R Z828 u79 79) u112 112),Z2344,(R Z4041 u112 112),(R (R Z828 u79 79) u112 112)⟩,⟨Z1277,(R u63 Z2811 63),Z4165,Z1277⟩⟩,⟨⟨Z323,(R u98 (R u65 Z1692 65) 98),(R u63 Z3237 63),Z323⟩,⟨(R u45 (R u15 Z631 15) 45),(R u107 Z2093 107),Z3924,(R u45 (R u15 Z631 15) 45)⟩,⟨Z1063,(R (R Z2538 u81 81) u114 114),Z4063,Z1063⟩,⟨(R (R Z1364 u31 31) u155 155),Z2901,(R (R Z1364 u31 31) u155 155),(R (R Z1364 u31 31) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 Z1432 90),Z2994,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u65 Z447 65),(R u98 Z1827 98),Z3488,(R u65 Z447 65)⟩,⟨Z722,(R (R u107 Z2220 107) u123 123),Z3957,Z722⟩,⟨(R (R Z1179 u95 95) u119 119),Z2678,Z4096,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1525 u26 26) u62 62),Z3079,(R (R Z191 u66 66) u84 84)⟩,⟨Z541,(R u34 Z1922 34),Z3697,Z541⟩,⟨(R u15 Z787 15),(R u45 Z2285 45),(R Z4025 u112 112),(R u15 Z787 15)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z2748 u119 119) u125 125),(R Z4139 u112 112),(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨Z288,Z1646,(R u63 Z3139 63),Z288⟩,⟨Z599,Z2016,Z3903,Z599⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2446,Z4046,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u63 Z2820 63),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u98 Z1730 98),(R u63 Z3269 63),(R (R Z351 u79 79) u103 103)⟩,⟨Z650,(R u34 Z2137 34),(R Z3931 u112 112),Z650⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 (R u18 Z2560 18) 34),(R Z4070 u112 112),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1391 u123 123),(R (R Z2909 u119 119) u128 128),(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1447,(R u90 Z3001 90),(R u1 Z101 1)⟩,⟨Z455,(R u98 Z1838 98),Z3553,Z455⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z2240,Z3983,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨Z1184,(R (R Z2696 u84 84) u114 114),Z4100,Z1184⟩⟩,⟨⟨(R u65 Z225 65),(R u90 Z1532 90),(R Z3094 u188 188),(R u65 Z225 65)⟩,⟨(R u107 Z548 107),(R u98 Z1942 98),Z3794,(R u107 Z548 107)⟩,⟨Z796,(R (R (R u45 Z2298 45) u47 47) u173 173),Z4030,Z796⟩,⟨(R u90 Z1262 90),Z2756,Z4154,(R u90 Z1262 90)⟩⟩,⟨⟨Z300,(R (R Z1656 u95 95) u128 128),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z300⟩,⟨Z615,Z2025,Z3912,Z615⟩,⟨Z961,(R (R Z2459 u47 47) u176 176),Z4051,Z961⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u63 Z2826 63),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z396,(R u98 Z1736 98),(R u63 Z3273 63),Z396⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z2154 98),Z3937,(R (R Z668 u79 79) u109 109)⟩,⟨(R Z1075 u81 81),(R Z2616 u179 179),Z4076,(R Z1075 u81 81)⟩,⟨Z1400,Z2922,Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1478,(R u126 (R u90 Z3010 90) 126),(R u65 Z126 65)⟩,⟨(R u90 Z497 90),Z1852,Z3633,(R u90 Z497 90)⟩,⟨(R u15 Z779 15),(R u107 Z2253 107),Z4011,(R u15 Z779 15)⟩,⟨Z1197,Z2716,(R Z4109 u103 103),Z1197⟩⟩,⟨⟨(R u65 Z232 65),(R u126 (R u90 Z1539 90) 126),(R (R Z3119 u123 123) u128 128),(R u65 Z232 65)⟩,⟨Z565,Z1961,Z3854,Z565⟩,⟨Z817,(R u45 Z2330 45),Z4035,Z817⟩,⟨(R u90 Z1268 90),(R u126 Z2787 126),Z4159,(R u90 Z1268 90)⟩⟩,⟨⟨(R u15 Z315 15),(R u34 (R u1 Z1666 1) 34),(R (R u126 Z3229 126) u128 128),(R u15 Z315 15)⟩,⟨(R u15 Z621 15),Z2056,Z3916,(R u15 Z621 15)⟩,⟨(R (R Z966 u81 81) u84 84),Z2512,Z4059,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 Z1337 90),(R Z2883 u184 184),(R u90 Z1337 90),(R u90 Z1337 90)⟩⟩,⟨⟨Z404,(R Z1770 u43 43),Z3321,Z404⟩,⟨Z701,(R u111 (R u107 Z2197 107) 111),Z3945,Z701⟩,⟨Z1132,(R (R Z2642 u119 119) u123 123),(R Z4085 u112 112),Z1132⟩,⟨Z1412,Z2958,Z1412,Z1412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
