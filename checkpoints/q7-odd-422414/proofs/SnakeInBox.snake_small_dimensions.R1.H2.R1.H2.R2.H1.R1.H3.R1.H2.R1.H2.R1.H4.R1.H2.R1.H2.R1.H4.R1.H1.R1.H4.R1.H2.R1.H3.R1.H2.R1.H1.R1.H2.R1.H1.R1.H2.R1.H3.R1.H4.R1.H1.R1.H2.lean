import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2539051 : Store4 := (node (node (node (node (node (lf 155659) (lf 97318457376912) (lf 14564384969) (lf 3490135)) (node (lf 1237015) (lf 4094124061) (lf 860261) (lf 85771570872336)) (node (lf 87971601793166) (lf 15638012041) (lf 1666395641519816786) (lf 548899)) (node (lf 32438747488267) (lf 14027399313) (lf 3326245) (lf 133055269191766))) (node (node (lf 13490069641) (lf 133603213631667) (lf 121510733373595) (lf 3309923)) (node (lf 32437673631771) (lf 21475229728) (lf 1044962122311188646) (lf 10469212184)) (node (lf 10805829777) (lf 128656686547147) (lf 8389566549) (lf 15369355310)) (node (lf 3288703019) (lf 119861130461395) (lf 3277107) (lf 128658296356966))) (node (node (lf 25840603750411) (lf 16443220149) (lf 14832853149) (lf 3441009)) (node (lf 120409073901723) (lf 125358554317000) (lf 1630362445917470794) (lf 86871887822876)) (node (lf 56628003282983) (lf 15906611405) (lf 1711436585662906428) (lf 12482797626)) (node (lf 26941189349415) (lf 16443449557) (lf 3408193) (lf 26941189349415))) (node (node (lf 114910844690577) (lf 33539064487963) (lf 1777873) (lf 3187075)) (node (lf 8117414157133615890572) (lf 14430101703) (lf 8389501005) (lf 95668115193886)) (node (lf 3288670247) (lf 936862535504150670) (lf 3547567) (lf 15704342595)) (node (lf 96218677297294) (lf 119311441748167) (lf 3162443) (lf 96218677297294)))) (node (node (node (lf 1237129) (lf 63225610018867) (lf 52233044189259) (lf 3359067)) (node (lf 47832447000599) (lf 68723570860061) (lf 1908965) (lf 100065222246416)) (node (lf 18144022470681) (lf 58829979623499) (lf 133605898215603) (lf 1876003)) (node (lf 90067113590792198824411146) (lf 63227757764691) (lf 3424553) (lf 126458467762266))) (node (node (lf 2885902347) (lf 1482805) (lf 120960977551514) (lf 3424615)) (node (lf 50031738724379) (lf 680003) (lf 860263) (lf 12214255640)) (node (lf 417827) (lf 5436448843) (lf 134705476960436) (lf 11677958190)) (node (lf 7315365933) (lf 1744981) (lf 3408183) (lf 15704490090))) (node (node (lf 10671497359) (lf 170427993604118) (lf 6376087639) (lf 3359091)) (node (lf 1286173) (lf 56630687899719) (lf 130307900334283) (lf 102265050841116)) (node (lf 10847144907794660253730) (lf 44535523139655) (lf 3187075) (lf 12483076154)) (node (lf 1360113478899417126) (lf 52232775721043) (lf 3522881) (lf 1360113478899417126))) (node (node (lf 7674638256168252850316) (lf 1414163272302936090) (lf 120960776274080) (lf 3416479)) (node (lf 52229017165851) (lf 5436416071) (lf 130307833233580) (lf 113260301500446)) (node (lf 15637749927) (lf 1712209) (lf 3244315) (lf 119860592590926)) (node (lf 3288719401) (lf 118761685926086) (lf 3457359) (lf 3288719401)))) (node (node (node (lf 1368207) (lf 63225610002451) (lf 52232909905995) (lf 3539291)) (node (lf 47832447049751) (lf 103916399665309) (lf 57731273252903) (lf 117657408552976)) (node (lf 2214846489) (lf 58829979607051) (lf 1099011914909499570) (lf 1015843)) (node (lf 129204361732267) (lf 63228026183699) (lf 3326251) (lf 15435874405))) (node (node (lf 94568470151309) (lf 11363716799950764785684) (lf 68725718605901) (lf 3359083)) (node (lf 50029859659787) (lf 630857) (lf 860233) (lf 14362001432)) (node (lf 1482921) (lf 7315628109) (lf 25233883224) (lf 117659958689846)) (node (lf 15906218155) (lf 7852466261) (lf 3522871) (lf 15906218155))) (node (node (lf 113810124972175) (lf 101167352135830) (lf 6376054815) (lf 3342709)) (node (lf 85837127663781805736280076) (lf 12027736550504451858498) (lf 129758144512170) (lf 119857237147676)) (node (lf 127005338443943) (lf 12322848423588720623686) (lf 3285391) (lf 133053390143546)) (node (lf 97318524510375) (lf 48934106488855) (lf 3227973) (lf 97318524510375))) (node (node (lf 3422740499) (lf 103366643826858) (lf 106994141352965631956762658) (lf 3359103)) (node (lf 10551960966121102983190) (lf 14027399367) (lf 7315529777) (lf 15369224222)) (node (lf 12416524425) (lf 5436448785) (lf 3473695) (lf 128656685744206)) (node (lf 3288719377) (lf 1777753) (lf 3162451) (lf 3288719377)))) (node (node (node (lf 1630375) (lf 92487031319405306755432466) (lf 12765570287955624935450) (lf 3211615)) (node (lf 14429905047) (lf 4094042145) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 2214830097) (lf 129206509478091) (lf 8389566579) (lf 113261375242286)) (node (lf 128654538801323) (lf 120410953392339) (lf 3457327) (lf 16241279077))) (node (node (lf 17043571204107) (lf 16443154611) (lf 12839352759550854397980) (lf 3539307)) (node (lf 85232590957988797898440714) (lf 1876169) (lf 128108407095464) (lf 15435874328)) (node (lf 1876149) (lf 13758980237) (lf 68727329366077) (lf 126456051843126)) (node (lf 12684992653) (lf 14832804051) (lf 3473723) (lf 12684992653))) (node (node (lf 13892968591) (lf 12416630964) (lf 1810649) (lf 3424633)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 1941613) (lf 128653330300956)) (node (lf 127005875364007) (lf 12322848423038629232654) (lf 3416479) (lf 14630469699)) (node (lf 96768768688294) (lf 12617996333166656897094) (lf 3162439) (lf 96768768688294))) (node (node (lf 5570453523) (lf 102816283967642) (lf 133056343867619) (lf 3473791)) (node (lf 88521357615255) (lf 14564335817) (lf 202317387923504) (lf 10604216350)) (node (lf 1400875) (lf 114912858316945) (lf 3195173) (lf 14362124374)) (node (lf 97318524526737) (lf 5973385241) (lf 3359063) (lf 97318524526737))))) (node (node (node (node (lf 548875) (lf 97318323159184) (lf 119311374647496) (lf 3539287)) (node (lf 30238247673875) (lf 8389107771) (lf 893029) (lf 86871082516496)) (node (lf 87971601760398) (lf 8560262142083443769480) (lf 1666395641519816754) (lf 13825064995)) (node (lf 58827831894059) (lf 941365585509941392) (lf 3162407) (lf 14362312790))) (node (node (lf 1812062219) (lf 102266796671155) (lf 120410684874907) (lf 3342691)) (node (lf 50029859676187) (lf 175925887369248) (lf 127558852591782) (lf 10603446296)) (node (lf 10805813393) (lf 128657491853515) (lf 8389566517) (lf 126455514972206)) (node (lf 4094009387) (lf 133055269994707) (lf 3309875) (lf 133056342933606))) (node (node (lf 43432789794827) (lf 1499191) (lf 14832803997) (lf 3457393)) (node (lf 119857371906203) (lf 1630279) (lf 1630362445917470762) (lf 10469269532)) (node (lf 56628540153895) (lf 15906480269) (lf 1711436585126035516) (lf 113262180548666)) (node (lf 26941189349391) (lf 16443482325) (lf 3440961) (lf 26941189349391))) (node (node (lf 6493974569610265067656) (lf 33539064422427) (lf 14564335777) (lf 3219847)) (node (lf 1302559) (lf 15503843527) (lf 8389500973) (lf 100066161770526)) (node (lf 10920940892388331929608) (lf 114363102478478) (lf 3383707) (lf 16241279043)) (node (lf 1450033) (lf 119311441748119) (lf 3244363) (lf 1450033)))) (node (node (node (lf 1368201) (lf 63225878454323) (lf 51133398278219) (lf 3391835)) (node (lf 30238650327059) (lf 8389107765) (lf 1941733) (lf 102264245534736)) (node (lf 18144022470673) (lf 58829979639883) (lf 134156727894226) (lf 15435874339)) (node (lf 90068884478223274941366282) (lf 63228026200147) (lf 3162411) (lf 128657491050586))) (node (node (lf 5033385995) (lf 4094074931) (lf 120410617757850) (lf 3457383)) (node (lf 32437673615379) (lf 811075) (lf 7047274537) (lf 12482723864)) (node (lf 811043) (lf 6241755211) (lf 7852597337) (lf 102266795671606)) (node (lf 11879686315) (lf 5973385299) (lf 3424567) (lf 16241361010))) (node (node (lf 11745239183) (lf 1396146124410372118) (lf 6376087631) (lf 3391859)) (node (lf 51129505521691) (lf 56630687948871) (lf 130307900137643) (lf 10469531676)) (node (lf 10847144912192706764834) (lf 52232238784587) (lf 3195139) (lf 15369453626)) (node (lf 1360113478899417102) (lf 48934106587159) (lf 3547567) (lf 1360113478899417102))) (node (node (lf 7674638256168252850312) (lf 1414162721943142426) (lf 1859683) (lf 3441021)) (node (lf 18144022421519) (lf 5973286983) (lf 130307430383788) (lf 117658348077086)) (node (lf 12416589993) (lf 5436465229) (lf 3375389) (lf 13825253454)) (node (lf 3288719401) (lf 118761685926038) (lf 3490127) (lf 3288719401)))) (node (node (node (lf 1630351) (lf 63225878437907) (lf 50033349713947) (lf 3178845)) (node (lf 12282224791) (lf 103916399599773) (lf 1612345848116297798) (lf 119856431841296)) (node (lf 2214846481) (lf 99739700883462732043010058) (lf 1099011914909499570) (lf 100067235512366)) (node (lf 129205167038635) (lf 102157552558725185994768402) (lf 3359023) (lf 15436914790))) (node (node (lf 112161729937549) (lf 12416622771) (lf 68725718605853) (lf 3391851)) (node (lf 50031738740763) (lf 11953940565911115726914) (lf 860201) (lf 14630469656)) (node (lf 1876137) (lf 14027432139) (lf 25233784920) (lf 119858981978166)) (node (lf 12685025453) (lf 7852499029) (lf 3359035) (lf 12685025453))) (node (node (lf 113811198713999) (lf 828762948696850582) (lf 6375989279) (lf 3252619)) (node (lf 103914654638235) (lf 118211393167559) (lf 129758144315562) (lf 10469810204)) (node (lf 12282306727) (lf 12322785372643846045710) (lf 3293443) (lf 12483264570)) (node (lf 97318524510351) (lf 52232641470535) (lf 3260741) (lf 97318524510351))) (node (node (lf 5570224147) (lf 103366643826842) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 10551960966121102983182) (lf 14564270279) (lf 7047094321) (lf 126454441230366)) (node (lf 15637881001) (lf 5436416017) (lf 3490079) (lf 133054732320846)) (node (lf 401453) (lf 5973401685) (lf 3195219) (lf 401453)))) (node (node (node (lf 891803995751956616) (lf 102816619602099) (lf 12765570287405265141786) (lf 3318163)) (node (lf 117659959279767) (lf 21475328048) (lf 127008828350631) (lf 128652524994576)) (node (lf 2214797329) (lf 129207314784459) (lf 7852679253) (lf 117659421818926)) (node (lf 128655344107691) (lf 133605092925651) (lf 3506479) (lf 16242221170))) (node (node (lf 25840603766799) (lf 12685090997) (lf 12839492372788570325020) (lf 3285391)) (node (lf 102815008792731) (lf 1745101) (lf 1925227) (lf 15704342552)) (node (lf 125356406571176) (lf 14832771277) (lf 68727329235005) (lf 128655075131446)) (node (lf 15906349229) (lf 16443416787) (lf 3522875) (lf 15906349229))) (node (node (lf 113811198828687) (lf 12416630952) (lf 1810641) (lf 3449251)) (node (lf 8117414157133615939732) (lf 14430052551) (lf 8389501035) (lf 133051376877596)) (node (lf 15503581351) (lf 114912858300615) (lf 3449251) (lf 827459)) (node (lf 792729753094504590) (lf 12617996333166656897046) (lf 3211591) (lf 792729753094504590))) (node (node (lf 29139004497941) (lf 1548349) (lf 133056612303075) (lf 3506559)) (node (lf 88521357615247) (lf 15638077641) (lf 202317119488048) (lf 11677319203)) (node (lf 32438747504683) (lf 14027448521) (lf 3227941) (lf 15369683030)) (node (lf 97318524493969) (lf 5973286937) (lf 3408215) (lf 97318524493969))))) (node (node (node (node (lf 1161964990027153418) (lf 1466419) (lf 1794139) (lf 3178841)) (node (lf 30238650343447) (lf 68723570860085) (lf 958565) (lf 9663963152)) (node (lf 87421510402190) (lf 1663051) (lf 1666395641519685682) (lf 14362001443)) (node (lf 58827026554891) (lf 1728595) (lf 3211559) (lf 14630559834))) (node (node (lf 2885804043) (lf 133053122248883) (lf 120960977617098) (lf 3359079)) (node (lf 32437539397651) (lf 581699) (lf 127008761233574) (lf 286744)) (node (lf 319523) (lf 128657491869899) (lf 112434676543674628493180980) (lf 128654538260526)) (node (lf 3020251149) (lf 133055538430163) (lf 3391797) (lf 15436054630))) (node (node (lf 43433863667727) (lf 170427993702438) (lf 14832738461) (lf 3482023)) (node (lf 119859250954395) (lf 47834058006599) (lf 1630362445917274154) (lf 95667980976156)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 3129438) (lf 117660227125306)) (node (lf 26941189316623) (lf 16443416725) (lf 3473729) (lf 26941189316623))) (node (node (lf 7674566190327676371080) (lf 1414163272303001642) (lf 1777825) (lf 3375485)) (node (lf 18144022454295) (lf 15503909063) (lf 130307900154029) (lf 102265185058846)) (node (lf 11879653543) (lf 114363102445710) (lf 3244303) (lf 1015875)) (node (lf 3288719405) (lf 119311441649815) (lf 3293515) (lf 3288719405)))) (node (node (node (lf 1630345) (lf 32439284424723) (lf 51133398278171) (lf 3473755)) (node (lf 47830836371475) (lf 8389107757) (lf 2007269) (lf 9664225296)) (node (lf 2214846493) (lf 50033081278475) (lf 134156727894194) (lf 15704342563)) (node (lf 90068884532266470469812234) (lf 63228026216531) (lf 3244331) (lf 133055537627226))) (node (node (lf 5033517067) (lf 7852171315) (lf 1810525) (lf 3506535)) (node (lf 50029859659795) (lf 598083) (lf 7047274569) (lf 548888)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 206715971502168) (lf 12214362166)) (node (lf 12684992683) (lf 6241820755) (lf 3473719) (lf 12684992683))) (node (node (lf 13892722831) (lf 828762948696850582) (lf 6376087583) (lf 3424627)) (node (lf 51131384602653) (lf 12027664488512367419458) (lf 129207851638955) (lf 113260167282716)) (node (lf 100617059377319) (lf 52232238784583) (lf 3227907) (lf 126456320278586)) (node (lf 1360113478899384334) (lf 52232775721031) (lf 3178821) (lf 1360113478899384334))) (node (node (lf 7674638256168252833928) (lf 103916399648939) (lf 63229100089443) (lf 3473789)) (node (lf 52229017165847) (lf 5973352521) (lf 7315726417) (lf 119857371365406)) (node (lf 11879653513) (lf 5436465225) (lf 3359007) (lf 15369617486)) (node (lf 3288719377) (lf 118761685827734) (lf 3539279) (lf 3288719377)))) (node (node (node (lf 1368215) (lf 92484965266054652776169490) (lf 12765570287955625001034) (lf 3244381)) (node (lf 14429708439) (lf 103916332548268) (lf 1612345848116297766) (lf 9664503824)) (node (lf 18143888220177) (lf 99740291233316286277107722) (lf 133605831098546) (lf 102266258800686)) (node (lf 129205167055019) (lf 102158438002440724053245970) (lf 3408175) (lf 15704342629))) (node (node (lf 112161730035853) (lf 12685058227) (lf 68725718556701) (lf 3441003)) (node (lf 50031738707987) (lf 1679561) (lf 128108541542600) (lf 827416)) (node (lf 1482925) (lf 14832738507) (lf 206715971502168) (lf 12214640694)) (node (lf 11879686285) (lf 6241820693) (lf 3391803) (lf 11879686285))) (node (node (lf 11745353871) (lf 101167352037526) (lf 12913148743045081579550) (lf 3375481)) (node (lf 103914386186381) (lf 127007486189767) (lf 1062978719843958954) (lf 15369207836)) (node (lf 127005875314855) (lf 12322848423588720623630) (lf 3326211) (lf 13825065027)) (node (lf 97318524477583) (lf 52232641470487) (lf 3293509) (lf 97318524477583))) (node (node (lf 3422773267) (lf 103366643761306) (lf 133606435250403) (lf 3408255)) (node (lf 10551960966121102950414) (lf 15638012103) (lf 202317388120144) (lf 128653464518686)) (node (lf 15637749897) (lf 12396576851988690042896) (lf 3522847) (lf 13825441870)) (node (lf 401449) (lf 5973401673) (lf 3277139) (lf 401449)))) (node (node (node (lf 22541666230281) (lf 133602945179827) (lf 121510733439179) (lf 3514795)) (node (lf 48930482233367) (lf 21475328032) (lf 127558852821190) (lf 133050571571216)) (node (lf 88521357631633) (lf 129207314800843) (lf 7852679221) (lf 119858445107246)) (node (lf 128655344124075) (lf 133605361361107) (lf 3522863) (lf 1015909))) (node (node (lf 43432789811215) (lf 16443187381) (lf 14832853205) (lf 3375473)) (node (lf 120407194837147) (lf 1876173) (lf 59930565173291) (lf 16241279000)) (node (lf 1368103) (lf 15906513101) (lf 1711436585663037532) (lf 133053121708086)) (node (lf 15906218125) (lf 14295916693) (lf 3350935) (lf 15906218125))) (node (node (lf 1187857) (lf 12416614568) (lf 14832771233) (lf 3473785)) (node (lf 8117414157133615939724) (lf 15503794375) (lf 7315742797) (lf 10469998620)) (node (lf 15503646887) (lf 114912858300559) (lf 3482023) (lf 1876035)) (node (lf 96768768688270) (lf 12617996333166656798742) (lf 3293511) (lf 96768768688270))) (node (node (lf 10182981059645284720658) (lf 4094124085) (lf 1876069) (lf 3539327)) (node (lf 87421577519247) (lf 15638143177) (lf 1990771) (lf 12214255651)) (node (lf 58827026571307) (lf 14027448465) (lf 3260709) (lf 126458199326806)) (node (lf 97318457409704) (lf 12691760790363645214744) (lf 3424599) (lf 97318457409704))))) (node (node (node (node (lf 1171593) (lf 32439284441139) (lf 52233044189267) (lf 3342681)) (node (lf 47830836387863) (lf 68723570860077) (lf 1876195) (lf 95667175669776)) (node (lf 1318945) (lf 50033081294923) (lf 1666395090623021106) (lf 14630469667)) (node (lf 58827831861259) (lf 50033618231379) (lf 3309863) (lf 15369715802))) (node (node (lf 5033287691) (lf 133053390684339) (lf 120960977617050) (lf 3408231)) (node (lf 50029725442067) (lf 614467) (lf 1908841) (lf 11677319192)) (node (lf 352291) (lf 1679437) (lf 134706483601589) (lf 133052584837166)) (node (lf 7315234859) (lf 133055538446547) (lf 3359031) (lf 133056611369066))) (node (node (lf 9961593105863934074890) (lf 170427993702422) (lf 995415378645057692) (lf 3539313)) (node (lf 119859250970779) (lf 56630151028807) (lf 1630361895557480490) (lf 100066027552796)) (node (lf 10846928735012546469922) (lf 1695823) (lf 3162371) (lf 119859250413626)) (node (lf 25841409253391) (lf 1761367) (lf 3506497) (lf 25841409253391))) (node (node (lf 7674638247921714299016) (lf 1414163272303001626) (lf 1712289) (lf 3391869)) (node (lf 18144022454287) (lf 1646665) (lf 130307833233612) (lf 10603749406)) (node (lf 12416524455) (lf 113813011087502) (lf 3178773) (lf 117661569302606)) (node (lf 3288719405) (lf 118211661586583) (lf 3359055) (lf 3288719405)))) (node (node (node (lf 1237135) (lf 63225878470707) (lf 51133398212635) (lf 3490139)) (node (lf 47832446984211) (lf 8389107741) (lf 1892455) (lf 113259361976336)) (node (lf 18144022437905) (lf 58829174300683) (lf 134156727763122) (lf 16241279011)) (node (lf 102816082665643) (lf 50033618214931) (lf 3309867) (lf 14630748250))) (node (node (lf 112710479126669) (lf 7852236853) (lf 68725718605909) (lf 3539303)) (node (lf 32437673615371) (lf 630851) (lf 7047274537) (lf 13825064984)) (node (lf 1417385) (lf 7315529805) (lf 25233883240) (lf 113261912113206)) (node (lf 11611234445) (lf 6241853525) (lf 3506487) (lf 11611234445))) (node (node (lf 96217938927759) (lf 101167352135846) (lf 6376054863) (lf 3539315)) (node (lf 85835946946058649289785356) (lf 12027736546106405347394) (lf 129758144512202) (lf 117658213859356)) (node (lf 11745435815) (lf 43435743043599) (lf 3260675) (lf 128655343566906)) (node (lf 1360112928808026126) (lf 52232775720983) (lf 3195205) (lf 1360112928808026126))) (node (node (lf 1812127763) (lf 102816351084699) (lf 106993846205060452603936802) (lf 3539325)) (node (lf 17044242358287) (lf 7047094345) (lf 7315726385) (lf 10604027934)) (node (lf 15637815465) (lf 5436465169) (lf 3408159) (lf 126457662455886)) (node (lf 401455) (lf 118211594469526) (lf 3244369) (lf 401455)))) (node (node (node (lf 1630359) (lf 92487031301390908245950482) (lf 12765570287955625000986) (lf 3293533)) (node (lf 118209782210711) (lf 103915929829532) (lf 1612345848116068390) (lf 15369109520)) (node (lf 2214830105) (lf 120410416455883) (lf 2007157) (lf 11677491246)) (node (lf 102266259734699) (lf 102158438020455122562727954) (lf 3440943) (lf 15705350250))) (node (node (lf 1171471) (lf 12148170901) (lf 68725718491165) (lf 3457387)) (node (lf 50031738707979) (lf 1745097) (lf 128108541542568) (lf 1875992)) (node (lf 1876141) (lf 15906480331) (lf 68727329366109) (lf 15369420854)) (node (lf 15906250925) (lf 14564368595) (lf 3440955) (lf 15906250925))) (node (node (lf 13892837519) (lf 100617260679318) (lf 14832836817) (lf 3408249)) (node (lf 121508719730843) (lf 13893181639) (lf 129207784521898) (lf 126454307012636)) (node (lf 12282355879) (lf 12322848423588720590862) (lf 3350935) (lf 14362001475)) (node (lf 792729753094504590) (lf 47834326425623) (lf 3342661) (lf 792729753094504590))) (node (node (lf 5570256915) (lf 846779546229620890) (lf 128658297356515) (lf 3441023)) (node (lf 10551960965571011592206) (lf 13490512009) (lf 202317388120112) (lf 133051511095326)) (node (lf 8560118009301034123400) (lf 14027448525) (lf 3178789) (lf 119861129461846)) (node (lf 401425) (lf 5973401625) (lf 3342675) (lf 401425)))) (node (node (node (lf 11342585993) (lf 133603213615283) (lf 121510733439131) (lf 3162467)) (node (lf 1269787) (lf 175925887369248) (lf 127558852821158) (lf 9664692240)) (node (lf 10805829789) (lf 119860593524939) (lf 68727329415253) (lf 11677769774)) (node (lf 1417261) (lf 133605361377491) (lf 3162419) (lf 1876092))) (node (node (lf 43433863553039) (lf 12685058197) (lf 14832853197) (lf 3408241)) (node (lf 120409073885339) (lf 1876181) (lf 58830516477995) (lf 1015832)) (node (lf 30239724216359) (lf 14027432077) (lf 1711436585663037500) (lf 12214829110)) (node (lf 1433647) (lf 14832836821) (lf 3375425) (lf 1433647))) (node (node (lf 44532435656719) (lf 1531963) (lf 1810593) (lf 3539321)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 7315742765) (lf 10603487262)) (node (lf 1384489) (lf 114363102478534) (lf 3514795) (lf 15435874371)) (node (lf 96768768655502) (lf 12617996332616565440534) (lf 3342663) (lf 96768768655502))) (node (node (lf 14228553877) (lf 4094124077) (lf 827491) (lf 9663873040)) (node (lf 87971601793174) (lf 14564270217) (lf 64329148424243) (lf 12482723875)) (node (lf 58827831877675) (lf 14027432081) (lf 3309861) (lf 128657222615126)) (node (lf 97318457409680) (lf 14564384981) (lf 3473751) (lf 97318457409680))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1a3d6c39f07d1 0x124a3d7c1f703de 0x12523d8c2a50556 0xb023d9c1250256) (w 0xb0c24947b585f2 0x1ee63d784fa8f6f 0x18923ddc03b0395 0x1efe2df87bd8ce6)) (q (w 0x16fc2b6c6730ad9 0x1f0e32d85968f83 0x19cc2df47c58c52 0x1f2605980f08f8f) (w 0x14c3e5c37906c5 0x17262b085c88f9b 0x15cc150855f0b8d 0x1f3e04f82728b8f))) (q (q (w 0x170c3e8c65b0cb1 0x196432d86408fa7 0x1f560fb82a08cb3 0xfb23ebc4750939) (w 0x1f6e1b287d9801e 0x19543eec6730b25 0x14d625485348fbf 0x157c3f0c67b0a89)) (q (w 0x3d43f2c5730fc7 0x1fa633885448fcf 0x1fb632a87eb8ac6 0x19523f7c6730ca9) (w 0x14d424987f18f7a 0x19cc2d947f38952 0x1fde2ae862a8feb 0xd923fcc7ed0a69)))) (q (q (q (w 0x195429747fb8022 0x164e3e385928ffb 0xd9a3f7c7ef0b4d 0xc7421247ff801e) (w 0x200e3f6852e9003 0x200a402c1690971 0x1092403c4a90a2e 0xccc3da4809873e)) (q (w 0x18f2406c3651017 0x2046338880f8ce6 0x204e254854509f6 0x158c40ac5bf0541) (w 0x5c08147e98fd2 0x15d62b08574902f 0x55c40cc19503c1 0x20760a281c89037))) (q (q (w 0x206a40fc15704a9 0x884138481b80b2 0x208e0f782a09043 0xf62412c7ed0a61) (w 0x65437248278586 0x2cc07948298dc2 0x203640683669057 0x128c416c173049d)) (q (w 0x12a43dc482f82aa 0x20c60c181ca8f73 0xd92419c15b0945 0x484081483586fa) (w 0x167e330859e906f 0x85e09682170aee 0x142a41cc0970209 0x20ee1cd83eb0782))))) (q (q (q (q (w 0x14a241ec2830535 0xa1429f483f847a 0x12cc27b48418a46 0xbe41f6484383d6) (w 0x203c312484585e2 0x211e32c84f68c4b 0x136c25488498a66 0x1f3e13d87ce9097)) (q (w 0x202a426c7f50b7d 0x194c2e8484f876e 0x10e4159861510a3 0x214e0ac849e8c2b) (w 0x199242ac05b0201 0x19142f448578ac6 0x17ae30e85ea90b3 0x170242dc55b0b55))) (q (q (w 0xa7c42ec6670cd2 0x218622486ec90bf 0x16d2431c6730c11 0x155c2eb48658cd2) (w 0xb02433c5810566 0xb7c1af486986f6 0x21a621f886890d7 0x1da2436c6770a89)) (q (w 0x1dda437c71d00b6 0x1662438c44b089e 0xddc16048738aba 0x1be4228878290eb) (w 0x1ba4228876690ef 0x114c22786ea90f3 0x1124399487990f2 0x19cc2d3487b8e62)))) (q (q (q (w 0x21f63e985308b4f 0x92443fc5a70b7d 0x220e10282669103 0x17f22d7c55f0b5d) (w 0x19cc2fc45fd8cb6 0x221e3228678910b 0x7342ccc5450b32 0x16762b0859c9113)) (q (w 0x199a445c15904ad 0x157c2b9488d8cd2 0x15ce3e385f88abf 0x1682447c05b03b9) (w 0x15462be82190aa2 0xaca2bec77b0275 0x1e7c09d48918b9a 0x4b42ab85809127))) (q (q (w 0x1606246850c8aaf 0x3040824895890e 0x22660ca84d2912f 0x9ca44dc05b0209) (w 0x11d4268489d840a 0x228633985e6913f 0x17ec451c6690c15 0x229616f83648bf7)) (q (w 0x15c2453c629092d 0x156c453457190b2 0x16ae3e185aa8ab7 0x1f0e37084510e35) (w 0x229e37884510ef5 0x22a638c84530dc1 0x1dda430c8610dd5 0x21864308451089a)))))) (q (q (q (q (q (w 0x1b72455c15903c1 0x19c2456c2830502 0x1f1e2a2829f0f8e 0xa0436b48af851e) (w 0xa3c39448b18e9a 0xa3c3d448b38d8a 0x12a424b48b58db2 0x22e62e380f4916f)) (q (w 0x1bd2312c62509f5 0x22f637b88bb88da 0x22fe243848d0a15 0x190a33dc61d0cf5) (w 0x19cc31848c18aba 0xd92462c6551187 0x60c13448c785c6 0x4c412c48c98512))) (q (q (w 0x7b4150425984b6 0x193632d864c84b7 0x18c2465c3330645 0x233e27b88cd901e) (w 0x1922468c8c50a5d 0x23562df88d38ce6 0xc8246bc2e106c9 0x2366213842b066a)) (q (w 0xa7246dc2e10035 0x237e2a088dd90ba 0x5143c448e1851e 0x230c33248e38e66) (w 0x234c31e48e58982 0x192c33485a891cf 0x23ae102827091d3 0x14ca42bc8570c91)))) (q (q (q (w 0x8ec13948ed8caa 0x223432b48ef8466 0x23ce297853d11e3 0x99a47ac0c10201) (w 0x23e614e88f7909a 0x151a2d5c5ab039d 0x142bb88fb8cc2 0x5f40c288fd825a)) (q (w 0x61628d853082fb 0x192a47fc27b04e5 0x234c32a49018cd2 0x140c47482469207) (w 0x14c41e7824691d3 0x158c2ac86550b52 0x14c21e7c6490c96 0xf541e482470fde))) (q (q (w 0x189a1e7c3cf0a0a 0x1be21eac64b0cd2 0x164c14f45598a32 0x151c002464b8396) (w 0x18c426145478a92 0x223431f45498ac6 0x241600b83648c63 0x14ca483c5190a09)) (q (w 0x66a3f7c2490fde 0x19a42ca49098356 0x2134134490b8b6a 0x243e141829d121b) (w 0x9aa488c0c1084d 0x15842dd4913841e 0x1262489c9130ac3 0x121c23c4915828a))))) (q (q (q (q (w 0x245e3fa866488f3 0x16b248cc0570205 0x1364268491b8aba 0x16cc0bc8268923b) (w 0xd9a2d9c56303c2 0x14641e7491f863a 0x14ca491c20f1243 0x203c2f349258952)) (q (w 0x15762ae85c48bcf 0x77a407c17903c1 0xa0447c49278032 0x24ae0ca81dc9253) (w 0xa842aec55d0c85 0x24a2496c4f90c87 0x83c283492f841e 0xa7443f82469263))) (q (q (w 0x24ce322863690ff 0x6cc0ee49358b72 0x5940ee4937835a 0x246e48d862a9273) (w 0x9a249dc20f04cd 0x18ca49ec4c5126a 0x16a62d486338cd2 0x24d613489350985)) (q (w 0x17c249fc56104c9 0xe4c2e685f18cc2 0x19842f049418566 0x178615983130b9a) (w 0x21a24a1c5190ee9 0x136c2a14869887a 0x251e3d784f6928b 0xb024a4c46706c9)))) (q (q (q (w 0xfbc1f582d307fe 0x100416983ec9297 0x253e2328102929b 0x18a24a8c4db09f1) (w 0x119407f49538cb6 0x255e16f836692ab 0xb024acc43f0851 0x10fc212495b887e)) (q (w 0x5400c83ee92bb 0x25861df82c092bf 0x258e008801906c1 0xfb24b2c4670205) (w 0xcd421349678032 0x25ae09a820292d3 0xb02427c84f07d9 0xfba4b6c3ff0802))) (q (q (w 0x4bc12e496f85c2 0x14c4481850492e3 0x192428049738a32 0xee416046498ac6) (w 0x25de21e895a92eb 0x14c24bcc45f01fd 0x25f628c897b87ee 0x7fe100812f03fd)) (q (w 0xfa2100c45f0201 0x246c124497f86b6 0x145c297491b892e 0x239647285429303) (w 0x21d24c1c9330989 0x16c1b3487586f6 0x1db42258786930b 0x158c3328542930f))))))) (q (q (q (q (q (q (w 0x1447d85cc8ac7 0x83447e48fb8566 0x189424a4989840e 0x1cba312c4a9028a) (w 0x1aca4c5c7330896 0x14324c6c6af0896 0x88412b498f88d6 0x1da422487669323)) (q (w 0x113c3b6499390e2 0x88413c49958ef6 0x219e433812c932f 0x18f24ccc5230a42) (w 0x113c3bf499b8fea 0x113c347499d8ee2 0x113c38d499f8d22 0x11243a349a18e32))) (q (q (w 0x11243c449a38e8a 0x112438e49a58efa 0x112435949a78e36 0x48408049a98d62) (w 0x11de24384769357 0x142a4d6c39f07d5 0xe7421389af8786 0x23de47b829e9363)) (q (w 0x21d44d9c31d06bd 0x11d439182cb0e32 0x4b24dac2c30e42 0x7743d745518aa2) (w 0x25a421549b783c6 0x114404380f092d3 0x26ee11085149373 0x20922b7c6690add)))) (q (q (q (w 0x228c33a49bd8a32 0x27062a28415137f 0x270e183830d11f5 0x271617d82f10945) (w 0xa724e3c3210849 0x21f414e49c9851e 0x272e060827290fb 0x10542b1c5630c11)) (q (w 0x10ac26682788c13 0x136c26049cd8182 0x15be2b7860a939f 0xdd415988510bdd) (w 0x274617683ab10a3 0x274e1c7838711f5 0x275618580a30831 0x18323f1c7e30c1d))) (q (q (w 0x1a8231bc6370c8a 0x1a24ebc67f0216 0xfba4ecc06d000e 0x24e40f049db85be) (w 0x27761f885329273 0x12a43f6c7ed0a65 0x1f2e18b87ca93bf 0x12ac4f0c1f509ed)) (q (w 0x175430d857f025a 0xec4117828d0566 0x18f4332853d0a86 0x2796110850c93c7) (w 0x4124f3c28b0539 0x12cc4f049e98126 0x27ae102850e93c3 0x27aa2d7c5af0c01))))) (q (q (q (q (w 0x9ec13a49ed8a2e 0x151433d860093df 0x1f224f8c3dd0cf7 0x19d42a249f38fca) (w 0x199c334867493eb 0x14f44fbc5450ccf 0x175e2eb82b293f3 0x127a4fdc3f70d4d)) (q (w 0x27fe24e89fd8032 0x13ac500c12f0972 0x281615d84751407 0x18aa503c46b09ad) (w 0x221e2498545110e 0x6c45034a098952 0x281e39084eb0fe6 0x12a424987f10a65))) (q (q (w 0x21742a147f18e46 0x19e633c854490bb 0x3fa504ca090e45 0x18743004a0b820e) (w 0x27c604889f0941b 0x199e2a286670a85 0x281a507c4330d89 0x1c6416582bb0a2e)) (q (w 0x142c23587f0940f 0x1c8c38c82cb140e 0x281e32286788fe3 0x151413585610cf9) (w 0x14d432c84f484d7 0x284e2e489c89423 0x19f450ac5cb0b61 0x22450bc545048e)))) (q (q (q (w 0xfa400b83ea9433 0x1c8450ec96d1437 0x4c1af4a1f8576 0x20442a24a2186c6) (w 0xda41be87b91023 0x1c6c4d387f11442 0x1c6c4fd8723143e 0xb843ff47f1943e)) (q (w 0x19a44fa47ff92de 0x288e2548802943f 0x145c1e08a1b134e 0x1c8c3f884c90a16) (w 0x1fc421e84248fe3 0x286c4d08a22944b 0xc7428585170782 0x1c8c3f88a250992))) (q (q (w 0x1fc600b81048993 0x1c52512c26f032d 0x28541254a2784e2 0x13243908a049453) (w 0x28161f883e88993 0x64515c01704a9 0x28be11c8528945b 0xfac38d4a318e42)) (q (w 0x14cc24983f10596 0x19cc32d86550c52 0x285c33886770102 0x18a625487130a8a) (w 0x1b14370811d01b9 0x1ebc219809f0166 0x16ec27b854304ce 0x19cc2e5863d0cca)))))) (q (q (q (q (q (w 0xa0c2a286710cfa 0x8741108715052a 0x142c23584a90c52 0x1c8c1a182051462) (w 0x288438c844b0e52 0xcdc1a0833d09ca 0x136426487210582 0x93c00a8250852b)) (q (w 0xa54403850e8c53 0xcdc51087190896 0x13241608723067a 0x109438e42958e42) (w 0xd0419b82950cef 0xa5639084c90582 0x201e2858a2f0a29 0x132414a8a2f88ea))) (q (q (w 0xa0c51342958e42 0x24407844c984f6 0x28c60248102944f 0x283a519c3f10fd9) (w 0xbb43d789e30246 0x18f447684f509ee 0x11a42a286710ce6 0x288438c844b1466)) (q (w 0x1bec38b839f0e3a 0xc9c39184a90e3e 0x187c33085cc941f 0x14842398a338566) (w 0x13d429a849306da 0x187431e86550c5a 0xf642fc86010ce6 0x26844fd82cb0952)))) (q (q (q (w 0x283c38d8a210e32 0xcdc1a0833d0e52 0x1c7c37d8717064e 0xe1426c84bb09fa) (w 0x1fb22fcc723052a 0x1c6c25486a707ee 0x1c8c300c39b134e 0x17e414a82c1073a)) (q (w 0x221447645f98e42 0x28d640884f4941f 0x124a51bc9fb07b1 0x5ac12a4a398952) (w 0x28f618284d69477 0x127a51fc01704ad 0xb9424e4a4182aa 0x10a2522c4a71487))) (q (q (w 0xd0427284d7144a 0x11d41ce82c1066e 0x17462e882b2944b 0x1292523c4a713fd) (w 0x20142524a4985c6 0x287c2da4805893a 0xa5250fc2690b6b 0x201417284050742)) (q (w 0x292e2fc872108ea 0x11d452582bb1405 0x27f2501c5f90e42 0x143429481310972) (w 0x280c38e839d144a 0x11d414a8721100a 0xc643ff42958bf2 0x21d418c8a208bf3))))) (q (q (q (q (w 0x25724fec2c10fff 0x280e38e895d8636 0xaca512c0b30831 0x112c3f645d58baa) (w 0xfc450187230952 0xb042fc87191436 0xb2c44345f98e42 0x12a422489fd0e32)) (q (w 0x1c84403846b0e46 0xb0450185f90e36 0x45c14e45f98e42 0x183e30e860e910f) (w 0x1c8a30ec091048d 0xffc50d4a038ff2 0x14ca526c9a11497 0x293e389824707a2))) (q (q (w 0x1b8408f809301fd 0x27c05480b30d8a 0x88438a828304ce 0x19542d885bb149e) (w 0x19c433e86730b96 0x1c8c50484a90a8a 0x143c38d85b1840a 0x16ee394850b08d6)) (q (w 0x14f22e5c31f099d 0xacc527c4e10862 0x19cc33086650b9a 0x11cc1fa86710c3e) (w 0x1c5c2d88a030a8a 0x12ec27e871f0df6 0x145c51187228b63 0x16d413345bb8b76)))) (q (q (q (w 0x142c2358a088b6b 0x288e52585f88b9b 0x16ea528ca390e45 0xb2c2e645bb9446) (w 0x1c8c21e88010e32 0x16ec38e85f90b9b 0x281c2f44a238e36 0x22cc43e45e986a2)) (q (w 0x1a9c083812307ee 0xda41b784690d0e 0x1c6439182cb0bd2 0xf0c2128801060a) (w 0x1c742fc8a230a2e 0x17322f4c71b0b76 0x17e438d85e90782 0x17e452585bb0e3a))) (q (q (w 0x173621e88008b77 0x293452585e9934e 0x105a2ddc5f90b76 0x26fc20b45f9813e) (w 0x281e05489bf8a8a 0x109c1378a01032d 0xf0c40282e3063e 0xf0e28a850b0576)) (q (w 0x280613681ad032d 0x1c8440387210785 0x16ec44f8475099e 0xb7c1f443c3852a) (w 0x288e09e84948b77 0x18ac32285ff146d 0xf407945ff94a2 0x36c09189468c57)))))))) (q (q (q (q (q (q (q (w 0x27c2d886c50a6e 0x182c20a841b0866 0x19d433986690c7a 0x1ca425485450ce2) (w 0x134426783051402 0x1c8c1c282950a12 0xee41de83a90e3a 0x16c61e187210582)) (q (w 0x182e39182cb1411 0x19161b4837d0f71 0x41c33ac4c90539 0x19145108469099a) (w 0x19c433985bf0c7a 0x1c6c30587190a8a 0xee41db89a70e46 0x1ca423587210582))) (q (q (w 0xb041dd85b10a1a 0x269c38d83c30e42 0x1916246883e8b63 0x12da294c48d0a51) (w 0x122425a44b78912 0x12e624484b8896b 0x139a275c48b09d5 0x122c27444e78916)) (q (w 0x62e093818a89d3 0xb42292c4850a49 0xa9c18a42d1854a 0xc4e1538312862b) (w 0x8620c6c1270319 0x4a410a42198252 0x51e0928146842b 0xe4a1cbc2a9072d)))) (q (q (q (w 0xaa41ca43938552 0x6260938188872b 0x5220a5c1250295 0xa941674149824a) (w 0xb3615282cc859f 0x11ba238c12b08e1 0x4ac239446f8256 0x19c622687c888e7)) (q (w 0x274210bc129042d 0x49c0be46738552 0x1f2615389c282fb 0x1241fc2a913a5) (w 0x155400245538aa6 0x152e2a580048aab 0x122a6c54d0009 0x15dc09640058a9e))) (q (q (w 0x15de2bc812c8a9f 0x4b22bcc57b0259 0x16240b1412d8afe 0x8c62d2823082c7) (w 0xaca2bdc5cf0565 0x186422a42b38ba6 0x151633e854488ab 0x58a118c6690461)) (q (w 0x198430f41638cb6 0x162633085d88aff 0x162a2c1c6610b05 0x198c2f9458b8cc2) (w 0x152e331854a8b4b 0x15ea2bbc6630aed 0x194c2a6457b8cc6 0x15e632985788a9b))))) (q (q (q (q (w 0x122e7c6530ba1 0x18ec15940058c76 0x174630d85dc8567 0x185a2e9c61b0bc9) (w 0x186c2a945d98c36 0x175630d85d48aa7 0x15522c8c5bd0b21 0xaac23845558b7a)) (q (w 0x11be155846e88e3 0x11c2239c2ab08e5 0x11fc237447188fe 0x11ce23f847288df) (w 0x289a23dc48708f5 0x11444f845bd88a2 0xe6c1ce85b08bbb 0x16c639083c30582))) (q (q (w 0x17961fa83f30ba9 0x15c1b145f387b2 0x1b841bb83190c2f 0x1866225844d0e32) (w 0x186e1b4837f0f71 0x1b1406f823700fd 0x106c5008433013e 0xc1419c8335082a)) (q (w 0xe1428484cf09a2 0x1f2211bc6190576 0x105420b86c5014e 0x1bec38f842d088a) (w 0x14e429d89e2814f 0x29c2348107053a 0xb1c299852f0762 0x8dc286846b1412)))) (q (q (q (w 0xe1437d87170e3e 0x228c3f584a9064e 0x1f442a285c913ea 0x19e4460861b10da) (w 0xd7a053c7230c32 0xc6450483398586 0x29c286871908d6 0x21b43e889dd046e)) (q (w 0x19e4460861b0952 0x186439189f51146 0x12a443687d11302 0x186414a87230e52) (w 0x29e38e85b10786 0x106c1ef80ef06b1 0x19e445185fd10b2 0x17fa11bc9f510da))) (q (q (w 0x268418d84cf08d6 0x1c6c4fe84cf136a 0x1c84053839f0636 0xaec1e18385052a) (w 0xb8c40240a78b62 0xb041ce831f0b63 0x18660ae82228bff 0x201430fc2e50741)) (q (w 0x1c842ff82bb0636 0xa5423a84cf0786 0x285412340a7814e 0x14bc389865f0bff) (w 0x20ec3708081012e 0x12a440189a7089a 0x145428582050a2e 0x1c84160872308ee)))))) (q (q (q (q (q (w 0x1c8c30080a70e3a 0x14fa300c7210582 0x1c544568267122e 0x200c3e180c1017a) (w 0x1ca426d8a1b0952 0x27c10285170782 0xe744d885150a16 0x11dc39082c10c02)) (q (w 0x180605387250e46 0x270231dc2810539 0x6b40cc46538616 0x16fa32dc27904e6) (w 0x204427c46618fd6 0x19a613184c48cc7 0x14ca2d1c5530b45 0x7d42ab85d705da))) (q (q (w 0x148427a84f703e6 0x200c31e86550a46 0x1bec38b871f0fd6 0x15c46b467d8952) (w 0x113438c86e106ee 0x136c33e844b134e 0x1c94391871d0e52 0x19f63008327014e)) (q (w 0xddc30d89a11021 0x245e0fa812c9077 0x148c27b85e503e6 0x1fac401863d11da) (w 0x23b637d87170e3e 0x23b24a3c3171441 0x1c6c41d89471342 0x201c26d839f0952)))) (q (q (q (w 0xaec193867d0e52 0x1c8c23b87210c02 0x36a300c0a70e4a 0xee44d7467d8176) (w 0x14341dd85149077 0x15c62b880f28777 0x1c624c0c32306bd 0x24cc33c49af8b76)) (q (w 0x1c724e0c725139e 0x2684225839b138e 0xe6c4d349c38e32 0xc2c47249d1873a) (w 0x20ec38e88b308d6 0x136c216843d0886 0x270439449d38e52 0x145c253880293bb))) (q (q (w 0x2774235850b13fe 0x274c4e3871d0616 0x180439082c10e32 0x27024f8c0a70e4a) (w 0x20dc4db4a0188d6 0x18f4370819909ee 0x12e43f58237025e 0xb0c0098017094e)) (q (w 0xc2c500880513fe 0xe741cd871d0e36 0x1ca426d8721070a 0x29c39286010e32) (w 0x27c639082c113e2 0x110c504c8b30ccd 0x13e2513c729085a 0x29361b4837d0f5e))))) (q (q (q (q (w 0x294e07a808d0aa9 0x175c52980570dc1 0xd8c47680370962 0x1c7c18283090622) (w 0x157c1d486fb0e2e 0x1fac31e8a4d0fc2 0x23b6083872909b6 0x12cc529c28d0aad)) (q (w 0x188c28b88030a7e 0x11ac238850b13ce 0x16fc27e86fb0e3e 0x19da52ac7eb0cca) (w 0x29544ee830511da 0x18f45268469020e 0x123c2dd871b0fd6 0x1c9439484db144e))) (q (q (w 0xc2441f83d88cef 0x1c7416184b1005a 0x10941af85330986 0xc1432a85fd1266) (w 0x27743f5886d0cf2 0xf0438d850b08d6 0x19dc1f883ff08c2 0x136c37d871f144e)) (q (w 0xd9a184c7250e52 0x5e433a467785c6 0x136c23585090986 0x19e449987eb0b7e) (w 0x28da33ac1070e4a 0x11a433a88050586 0x21b431e85fd149a 0xe6c1db871b0fd6)))) (q (q (q (w 0x27c418483850772 0x136c39082c10c02 0xc2605387250e52 0x1c9438c89d31385) (w 0x10f42dd89a68ceb 0x23344e748ed877e 0x20141b2846b149a 0x109402b830505c6)) (q (w 0x180439089a70f86 0x29c392872909b6 0x270c1ff85ba9387 0xc244e8867511da) (w 0x1c841608601014e 0xd4416188048613 0x1f844e085eb08d6 0xb1447d46758e42))) (q (q (w 0xa0c2ae829e91db 0x12cc25888669387 0x274e21989d493a3 0x20124eec8c109f1) (w 0xd4426082c308d6 0x13e431e88a11186 0x27c61b4837f0f5e 0x1302452c0571149)) (q (w 0x199440388c308d6 0x22cc3048543070a 0xaec390842d088a 0x10cc2b189d4944f) (w 0x24b22b1c6c51166 0x48c34387af06de 0x1ebc14f492d820e 0x19bc09085c9146f))))))) (q (q (q (q (q (q (w 0x158c21985430dc2 0x41c49686c51166 0x136c4f88a2708d2 0xc2430087210616) (w 0x28222b1c0a70e4a 0x19ba496c42d088a 0x22cc21985431426 0x1ebc3f449f18d8a)) (q (w 0x11a408389f10246 0x1c641bb84db125a 0x29c39283090ac6 0x24b63f189d48ac7) (w 0x36406e823f00fd 0x27c60b984b893ab 0x14fa504c5550c45 0x288438c46318c62))) (q (q (w 0x209a513c3050616 0x11ac4038805070a 0x283451389cf104f 0x1c6c4fa87e10c66) (w 0x21ac38c4a278e42 0x2012526c3050616 0x27042358a5507c2 0x1c9426d848f0e42)) (q (w 0x29563928a4d0222 0x106a52bc09512a9 0x11ac1c289cf0c6e 0xb9404a880507de) (w 0x29343908a57013e 0x29c392860108c2 0x18dc52a86e08c6f 0x18042308a270d4e)))) (q (q (q (w 0x158c1f883090576 0x14ca2b1c0a70e4a 0x17da31bc2a10fa6 0xe142874a278aaa) (w 0x295609e84a2949b 0x29661618a57894e 0xd5252dc7e501e1 0x15c601e836f0ae2)) (q (w 0x1ca24c7c205131d 0x136c33345638ac6 0xc2c33a46678e4a 0x198e26d86628ceb) (w 0xda41bf87af0e52 0x297618480a70e4a 0xc4e261802d0625 0x7d40f989990a7d))) (q (q (w 0xd240bc84f90992 0x142416284c10986 0xd7c402871908d6 0x10941c283d90586) (w 0x1bec38b871f0e42 0x209c4e0499989b6 0x1c6c3908999060a 0x18f44fa888d0c66)) (q (w 0x1ca43f08a0d0fd6 0x180438d89fb0e4a 0x1c7421f83270576 0x29c52e83090ac6) (w 0xa0c05f8714904f 0x26664e4829d0d8a 0x44436280bd0dc1 0x1a9c4ccc999022e))))) (q (q (q (q (w 0x130431c8a5d8b92 0x1094403830508d6 0x136c413839f12d2 0x29c39287210e52) (w 0x158c38e843f0576 0xecc43340a78612 0x209e19984248ac7 0x1c6437083771149)) (q (w 0x1c744d3844b089a 0x10941cf89a0914b 0x297e21f833306ee 0x1f0c4d083170c2d) (w 0x298617283ee8c2f 0x109418b88a9012a 0x10fc52f8617073e 0x180418480a7114a))) (q (q (w 0xc261c887c8814f 0xe4622584170832 0x14ba300c2c306a1 0x150433586178fa2) (w 0x110c394842d1166 0xb0439487270a32 0x1c8c25480a70e42 0x297e2e4829c914b)) (q (w 0x21c20b85fb07b5 0x15022fdc38d07ee 0x146421688b313ee 0x110c39480a70e4e) (w 0x26ba531c7210582 0x298c38e89a70896 0x10f41dc83bf114a 0x1822452c7210582)))) (q (q (q (w 0x18b2304c4db0616 0x198414e49af8c1e 0x13d42f3835094c7 0xf6c2b982a08bcf) (w 0x1a9c37083f7010e 0x41c091811f0f5e 0x6c451e85e68ae7 0xb2c2e584d909d6)) (q (w 0x1c6439184790952 0x188416185f28bcf 0x1404235846f100a 0x27d43f08901141a) (w 0x28c2fd45f3891e 0x17ee09086e10d4e 0x1fac2f98665149d 0x1c5c38f87210bce))) (q (q (w 0x14641c684bb080a 0xda405387270e52 0x11ac26c84ce8bcf 0x1054280853d060a) (w 0x170443188d3111a 0x46c35345f38b7e 0xdf43438a3d8542 0xdf43d7866108d2)) (q (w 0x179e45284690bce 0x10cc2fd85f3146d 0x41c2b986c51166 0xe3439485190bce) (w 0x15022b9c0a70e4e 0x1464219828f10be 0x102c30083e88bcf 0x132429f45f3870a)))))) (q (q (q (q (q (w 0x172c26c84eb0362 0x1414280820508d6 0x14ba264c729080a 0xa2c14684e113a2) (w 0x13242f985410a7a 0x195433289010bd6 0x1c643f589f50fc2 0xea437d87170e3e)) (q (w 0x1ca428c87210582 0x11a41b480a70e4e 0x4642f344c9914a 0x17ce0d884ea8bcf) (w 0x180626785fb89ae 0xfa42dd835b08f2 0x1c5433e86e0946f 0xa6c41e811304f6))) (q (q (w 0x28dc1de86610542 0x1a1c3d785e70d8a 0xb0423484c906fa 0x15cc38d88a50e42) (w 0x132605387270e52 0xa8436281230f5d 0x1ca43f585bf1392 0x10cc4704573820e)) (q (w 0x132233ec1070a32 0x2041f644c98ae6 0x12a44ff8722946f 0x1ca428c8803094e) (w 0x29c23d80a70e4e 0x4408144c98992 0x814370871304ae 0x141404080870112)))) (q (q (q (w 0x195444288d307b6 0xfc439485190a62 0xffc38d838d0d4e 0x1c9c39082c10992) (w 0x13262648465014e 0x10a2504ca0908dd 0x23144e74a4f863a 0x231628c846d0a6a)) (q (w 0x1a9c532c6611331 0x29a600b836694cf 0x2596211805712ca 0x1ca44fdc9fb1379) (w 0x286a535c0a70e4e 0x108c5104a6d8732 0x29b4535871a94df 0x132438e87210582))) (q (q (w 0x109c532872894d7 0x1c7453583b70d4e 0x229439082c10992 0x299604a81028993) (w 0x19f43624a6b80ae 0x1b843948a6b023e 0x269c225844d0e32 0x2974337467d8e3a)) (q (w 0x1c9445984db0a7e 0x1ca421385e9017a 0x4022f4c9a10f86 0x259602b846912ca) (w 0x119c1b28a6f0fe1 0x14642f4805712ca 0x29b439487c31342 0x40a2f4c7270cfa))))) (q (q (q (q (w 0x2414081467d8126 0x15c230846512cb 0x17a41ff87c31342 0x1c8416080a70992) (w 0x138443344c9914a 0x11ec40245e989c6 0x2976141887c914b 0x13d2535c28f10f9)) (q (w 0xe3438d4a6d89b6 0xc1404f842894df 0xe14182842494e3 0x180618e860094e7) (w 0x13ea53ac2830f8d 0x29e61508a778aba 0xa8253bca77053d 0x29ee09181070f5e))) (q (q (w 0x38253ec09f1139 0x4c1f7407f80fe 0x2a0609e849e94ff 0x17b2541c3850829) (w 0x5e444f4a858b92 0x2a26446853c950f 0x14f2545c4b30a5d 0xe941f44a8d89b6)) (q (w 0x2a462358502951f 0x133a168c2d106a1 0x9ec14e4a9388ea 0xcb41958350952b) (w 0x2a461028a90952f 0x140c28080790725 0xc5254dc8d31533 0xc561ab8351004e)))) (q (q (q (w 0xfb254ec09914c1 0xcac2604a9f8586 0xe7c50d43318662 0x2a8e16c83e89543) (w 0x1c8451782b70785 0x2a3628c8a8c8787 0x13aa552c0c101fd 0x135c14a81b1056a)) (q (w 0x27c214ac4751526 0x129424f825505ba 0x129417a849e93e3 0x9061208528954f) (w 0x11d454983350b95 0x2aae17283ec9553 0x9e413a82350449 0x2abe16d82c0955b))) (q (q (w 0x1c6a558c205048d 0x27ee394872713f6 0x109c287809f1105 0x129c24e87229107) (w 0xb0c4da8ab38596 0x18541b58a9709ea 0xadc38b871f0a6e 0x26d620280a705ce)) (q (w 0x14ba55ac1f51079 0x14fc14d8ab789de 0x155c0f9883c9573 0x150c4da84370bae) (w 0x2ae429185210bd2 0x17ac4608283156a 0x19e42e487d1111a 0x151443689f50fc2))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c37d87170e3e 0x2aca4dac0a705ce 0x2a5c27a846b0586 0xa7a559c36b0662) (w 0x5fc0f982690196 0x2acc30a85d70aae 0x2ad4333853f0766 0x230426d88410506)) (q (w 0x1584319888d0bd6 0x27d43f086790b92 0x1c7c4da87250a8a 0xb9c38d86fb0e2e) (w 0x1ca44fd8405014e 0xe1440340cb8e2a 0x26d61828a828c2b 0x155a1e1c2950786))) (q (q (w 0x210427b819f02c2 0x188c2e584d909d6 0x12a42358473092e 0xf0c391860b0596) (w 0xd1c37d871f0976 0x13f438a871b0e52 0x1c744fd80a7056a 0x228c43689530196)) (q (w 0x19e446089f5111a 0x136c33484189507 0x2a0c39286670616 0x32c38e87150e52) (w 0x199e4fa86331146 0x11cc305831f0529 0x13f438d83470976 0x10bc2ea8621056a)))) (q (q (q (w 0x199c21887170e3e 0xb9c065871d0e52 0x4b214ac9fb014e 0x136c42084c502fe) (w 0x2ad414a87250616 0x15142e487150df6 0x17544fa888d0c66 0x10c438b871f085e)) (q (w 0x32c38e87290cce 0x32e4fd80a705ce 0xf6214ac46b0c29 0xfc44de46158596) (w 0x1b1445988868ccf 0x11c2443c6a70cd3 0xc2c2a789c10afe 0xf0c2a18725051a))) (q (q (w 0x148c29087230bd2 0x14cc41284a90966 0x1bec38b871f07e2 0x228c43687d10e52) (w 0xb9c27e89f5111a 0x136c39249c1814e 0x1f5c500849c9507 0x10a425483050e46)) (q (w 0xbf435389990a66 0x266605383f105e6 0x1c8c27c87d71505 0xbec17887b90f5e) (w 0x280605383690702 0x175414d81f30259 0x10bc29d84b30a46 0x270429988250862))))) (q (q (q (q (w 0x11a41f889990e3a 0x1ca437d87170e3e 0x21b43e885450b92 0xa6a29dc0a705ce) (w 0x14842f4899983ea 0x27062a185410a46 0xc2c3298295139d 0x13aa14ac9f50c66)) (q (w 0x135c2e58a838326 0xf0c305831f08d6 0x110438e82950e4a 0x1c8421689c11166) (w 0xd1c37d87170e3e 0x15142e4871b0e52 0x32c4fa888d1146 0x29c17382b7056a))) (q (q (w 0x29ec44340cb93f6 0x2804065853b0c17 0x15142e4872913f6 0x11a2065c6791182) (w 0x221a29dc2fd05f6 0x2a0c26749fb8882 0x138427a4a7b89ae 0x299c2144a8386d6)) (q (w 0x11ac2804a678636 0xfa43918385093a 0xda41c082f10f72 0x13244b6853b08d2) (w 0x1934460860b14ce 0x151443686790b92 0x1c9c28c80cb0e42 0xc141684a678e52)))) (q (q (q (w 0x4b405f85d10852 0x12cc25883690e2a 0x22cc146828b0952 0x14fc40184690506) (w 0x17ac33384db0c16 0x27d43f085c9111a 0x1c7c53387250a8a 0x146406583c70df6)) (q (w 0x221a2e8c7290e4e 0x22cc2a0866f0b92 0x14642e8842d0882 0xe422e8c7290e4e) (w 0x14041c584130816 0x13ec23583510962 0x2a3c3d784cf0586 0xaec1bf833d0666))) (q (q (w 0x1c7439386fb0e3e 0xbc4547439186d2 0x19d43924715856e 0x132430d83910e46) (w 0x182c23483690e2a 0x193445185eb1182 0x1f8433c86670b92 0x32c2a2886d13ea)) (q (w 0x1c7439487270a32 0xb6454743918ba2 0x11e42e5460b856e 0x136422284c90c16) (w 0x150429e87251166 0x27d4333888d151a 0x14642e88391085a 0x32c39483470e4e)))))) (q (q (q (q (q (w 0x1ebc2e48a3c8723 0x28041c086470d0e 0x15cc23445d1814e 0x29c20087290ba2) (w 0x27ea2b9c0cb0722 0x11ac528862f0b92 0x1eb440382c305b2 0x100415b8721073e)) (q (w 0x14e44f145d1814e 0x12a454185330a5e 0x1c944e083c30e46 0x1f44451888d1182) (w 0x19e43f582950b92 0x1c842a2886d13ea 0xb9c37d87170e3e 0x174438e82b7085a))) (q (q (w 0x32c1c88573014e 0xc8421440cb8e52 0xe461d189c6852b 0x9921e1c221049d) (w 0xd042f9457382f2 0x62a2e8c4cf09ae 0x2aaa2f9c5790b1a 0x2541f6461b812a)) (q (w 0xfb233ac2db0ccf 0x8cc113488785b6 0x5744f1c25704aa 0x13940cb49fb8126) (w 0x2aaa500c4cf09ae 0xcec3da4a3d8132 0xe8c21247b5877e 0x299e141829c94a3)))) (q (q (q (w 0x9c2559c283053d 0x162c0c44225844a 0x19342804abb8a9e 0xf445c4abd90da) (w 0x2b060c58268957f 0x2b0e15b82bb0991 0xc224e1c9c309f5 0xe3430a43098716)) (q (w 0x214078438b8cf6 0x19ee51984708c2b 0x9ca19dc33b0581 0x1fdc2494ac58442) (w 0x28ce5198472958f 0x18a2564c3a10a15 0x15fc2a74acb8442 0xc1419c4acd88e6))) (q (q (w 0x218c1ec84150673 0xaec5284acf910a 0x2942568c6010ba2 0x1272528c801076e) (w 0x6c40cb4ad385be 0x1f6e17087da95ab 0x2a3a568c31d15a1 0xd7a547c2b705a6)) (q (w 0x14642a04ad785aa 0x15ee2bd85da95b3 0x176e0f981f50aad 0x2b6e25781430929) (w 0x2b3a56ec09101e9 0xadc2d84acf871a 0xc4e18989ce8b63 0xd7a56fc3e106bd))))) (q (q (q (q (w 0xc8c4354ae18632 0x2b96048867095c7 0x143a573c30506cd 0xcd44ba4ae98a2e) (w 0x2bb62d0821495d7 0x21fa577c2050a19 0x61c2634af1841e 0x2bce0ae8a48830f)) (q (w 0x57457ac2e30945 0x2be61db83a495ef 0x201246bc04d11ad 0xfb257dc49d05fa) (w 0xb5c1b24afd802a 0x2c061c683da95ff 0xc1416f8a6f0835 0x1c6a537c36306ca))) (q (q (w 0xb0c16f840d07b2 0x183c506836514de 0x29be1c683d8881b 0xc643328a8d0e49) (w 0xbcc38d84c9159e 0x21d441a836305be 0x1341f887211586 0x11a41f885191406)) (q (w 0x48c3908ac310ea 0x20d2567c0cb0e32 0x1c9c05382f3009a 0x21d42348729159e) (w 0x1c6409187211586 0x1f82567c71d0196 0x1c9c28c8a03081a 0x21d441a82f3014e)))) (q (q (q (w 0x1c8406587191586 0x146443e440d87e2 0x2b3c026840c9607 0x21d423487290e3a) (w 0x1c6409187211586 0xbcc264440d8196 0x103402688350f96 0x1c84561887508d2)) (q (w 0x103606587190246 0x14437081110d4d 0x1fac0f188148f97 0x21d441a82f700d6) (w 0x1c8406587191586 0x2c1633289c0959f 0x32c38c804d159d 0x103422284c90246))) (q (q (w 0x14e43398a02959f 0x13dc4e0841509c2 0x18f4332860f09f6 0x1fac3f081e30b7e) (w 0xc14391806b0952 0x20d41b182d505ee 0x21d437d87170e3e 0x1c8406587191586)) (q (w 0x2b3c3e582e700ba 0x111422084c90e3a 0x1c64091840d085a 0x1fa2065c7290196) (w 0x1a1c3d786a70236 0x198433440cb8196 0x1eb2065c0cb0d4e 0x14408142f785a6))))))) (q (q (q (q (q (q (w 0x148c29085e8881b 0x19ce23a88048cd3 0x6540ef815b08ed 0x1c6617083ec8df7) (w 0x78c0f781df0e25 0x280e25187388f97 0x136426d84d30e75 0x2b3e0bc81ca9587)) (q (w 0x1f1a583c11b0d51 0xfdc3544b098502 0x2c360ca873a9617 0x13ec3dc84a71405) (w 0x46c15085c51182 0x1aa4397868906de 0x15c02480110026 0xfb23dcc1ef037e))) (q (q (w 0x2556007801312aa 0x1c4a501c19504f1 0x77a3dcc7b900aa 0x198441e4b0f802a) (w 0x20d439f872f089e 0x25400b87310f72 0x22bc39f4b118d12 0x304363887b022e)) (q (w 0x254588872b0176 0x10cc39f4b118d52 0x1ee400a87ca9627 0xedc40647cb9622) (w 0x2c464b782e107da 0x1c4c26d8b0d1585 0x1a243e58836961b 0x12cc2f447cb8f72)))) (q (q (q (w 0x2545884b158962 0x108c56184f8962f 0x11943978a1b06de 0x1cdc04a81031622) (w 0x1f2c0fb873f0f72 0x2c6e49287389633 0x1aa41b283f705c6 0x1cbc3dc810308ce)) (q (w 0x232439d4b1d889e 0x7841b38713063a 0x1cbc58e8015002e 0x1ee458c8731089e) (w 0x171446085c30fa2 0x16fc3fa826902f2 0x27c3e581f71566 0x1b1c060872b0502))) (q (q (w 0x17242a2873f017a 0x1cfc060872b1566 0x143a464c7cb03ee 0xe1428b8ac304de) (w 0x105c2a08543060a 0x1cf4431888d0832 0xa7c2f385bf0b82 0xa3c58981f7013e)) (q (w 0x1f2c39f80c9018a 0x1caa2f3c8c90e66 0x179c36380bb14ea 0x179e3e581f70e7e) (w 0x179c4c58b1710f5 0x2c1c3dc87371192 0x148c58a45e78f96 0x14c429984f90a42))))) (q (q (q (q (w 0x170c2e287d11182 0x7dc39782a306de 0xd94363828f07ee 0x119c08f873f0d12) (w 0x5c39886a90242 0x1cd437e872d012a 0x179c0808107020a 0x15744a842a38f72)) (q (w 0x129426681e08abb 0x2c42a945e782b6 0x110c16047b9815a 0xc643e647cb888a) (w 0x9d411a82788f9b 0xf041db850a90f7 0x2b0e02581de9193 0x9d2583c0870d51))) (q (q (w 0x11d44644b13832a 0x2b9e01b8ae6962f 0x78258cc3b70741 0xefc4ad4b1d8032) (w 0x77c48481e092b7 0x2c7e08f81009213 0x16c1b24b218176 0x134419b831e9647)) (q (w 0x1efc24a4b2589ae 0x2c9e39b813a8f7f 0x77a594c00d00c9 0x12a431b4b2b80a6) (w 0x17ea596c1ef0c6f 0xb022fdca9308ea 0x11d458b89ff05fa 0x40c00983ec962f)))) (q (q (q (w 0x2cc60a881d8965f 0x36406d81b90065 0x6e614486c081b7 0x2cce170804d06c1) (w 0x109a59ac13d0949 0x140a1dfc2c1077e 0x239c27a4b37841e 0xf561ea850091cf)) (q (w 0x2ce632385c90fa9 0x13dc24a81c10985 0x2cee46087f71266 0xefa59ec59d0395) (w 0xfac17983bf92d2 0x216c1224b3f87de 0x8d611a82969683 0xa825a1c28110fd))) (q (q (w 0x2be41f64b459102 0x10a41dc833a95f3 0x2d1e178833b8856 0x88a0cdc12f0335) (w 0x2d2628a850b0472 0x2614465c8cb06c9 0x213e42783649697 0xa04440c8810539)) (q (w 0x142c11c8514969b 0x88c28a4239873e 0x2aca5a7c39f0472 0x952559c1f70aba) (w 0x9cc3a24b5182b2 0x2d325a9c27b0506 0x46414f4b4d822e 0xedc1f64b558502)))))) (q (q (q (q (q (w 0x1f525abc2e112de 0x15c33b4b598236 0x15c33e4b5b863a 0x2d7602b88c68cfb) (w 0x2d324b2c05712c9 0x242c1324b4d8112 0x2b54267490b8396 0xbf42514ad589ae)) (q (w 0x2d8616f84a496bf 0x2d1e1b38b4706c5 0x7225b1c2d90581 0x50447e4b6583de) (w 0x2da6236850096cf 0x15ee152857b0599 0x18925b5c9010a09 0x16740e4462583e2))) (q (q (w 0x2dbe107824496db 0x121c2448ad30f25 0x255c42789da96e3 0xf84406484f85be) (w 0x164c0e44957876e 0xaac23f88fc8b27 0x276e216894491fb 0x278a5b9c1bb09d5)) (q (w 0xfc454f4b758022 0x4400984a4953f 0x2de628c852e96ef 0x12925bdc3f107d9) (w 0x41c1504b7d802e 0x2e06049825496ff 0xe8a478c8f10a7d 0x11ec2524b838772)))) (q (q (q (w 0x81c1428264970b 0x2e1e0448b44850b 0x48434989a903da 0x2e262248861020e) (w 0x1acc5c3c11b170d 0x24144c94b8b8892 0x1441be840d171b 0x264c4308b8b0d26)) (q (w 0x2e260f78b890892 0x1aca5c5c2e31325 0x1f442998b8f87ee 0x128c25384fb0c82) (w 0x1a4c0f883691716 0x26944c9844906fa 0x2e2e5c4813d028a 0x2d725c8c2d516bd))) (q (q (w 0x26944c988611716 0x2d725c4cb89028a 0x25240814b8b88ce 0x2e0402b80150032) (w 0x264c4308b890e66 0x24c4304b898892 0x1e3428c878e9727 0x21845c98918972b)) (q (w 0x9645c44b939326 0x83c5a14b939726 0x57457a8992972f 0x14cc2538b2d134a) (w 0x170c3e8825907ee 0x1a4c4d481ed0542 0x2e245c981070242 0x14fa12cc44910c2))))) (q (q (q (q (w 0x24944d24b8989b6 0x26145a587d10bce 0xfdc15080170b86 0x269c08189a90236) (w 0x21c4430825910de 0x11241be869303ee 0x21bc08189051326 0x96443088710892)) (q (w 0x2ba43c645e79326 0xa3c1fb8b0310fa 0x2e324d2c4490f1e 0x1124430825910de) (w 0x16cc2df4ae990e2 0xa045a6829d027a 0xaec1d089a48b67 0x78413781950646))) (q (q (w 0x41c2d989a30032 0x179c4d4811f0da2 0x27c4c9836306ca 0x11244378ae9020a) (w 0x218412c89a710e2 0x78413782568b67 0x4141b280191347 0x4142d98733018a)) (q (w 0x269c2f3811f15d2 0x218412c886f1326 0x18da12cc8710892 0x119c12c45b387ee) (w 0x11b428142598bce 0x134419b84d68bcf 0xfc0228682866f 0x1ba401d868e8c6f)))) (q (q (q (w 0x22a406546378c6e 0x21c6165835690df 0x1f9a4d2c36f09f5 0x2441ed49a7808a) (w 0x256618d895895d3 0xcdc2688b7304e9 0x24fe49f8544969b 0x154c2c74b738506)) (q (w 0x1e6c09d41898312 0x2e4e02a8102971b 0x2e660ee801103b1 0x2e6e378813b031e) (w 0x25125cec6f10275 0xa3c08c843310be 0x23c6478852e90bf 0x191628683bb0c89))) (q (q (w 0x127a5cfc4750949 0x8ec1384ba188ea 0x5ac0b381d89747 0x2e9e16184a4974b) (w 0x24225d4c3b90741 0x9d25d5c1e10322 0x2e8a5d6c18f126e 0x59c0eb4ba38466)) (q (w 0xe7c0624baf82d6 0x2ece11982569763 0x2ed62ab862308e1 0xd525dbc30b06a1) (w 0x6457c4bb98616 0x55c12b4bbb92be 0x2efe02a8a64977b 0x9725e0c15703c1)))))))) (q (q (q (q (q (q (q (w 0x2be453f4bc39746 0x30413a4af98026 0x14164698504978b 0x1e9a5e3c9430ee5) (w 0x146434e4bc98a32 0xb2c3974bcb8d3e 0x2f3e2368738979b 0x18c035833f0069)) (q (w 0xc34183883e97a3 0x2c960ca8b2497a7 0x29325eac0150205 0x12244ff4a4d8a2e) (w 0xadc2234bd7890e 0x136c37a4bd9856a 0x2f760ad81de97b7 0x53c5614bdf96ee))) (q (q (w 0x2f8e0c78b9d17c3 0x2f8e5f1804b03b9 0x7ec0a7804b03ad 0xdfc1c082c083af) (w 0x2c3e0078b0e97cb 0x6dc09781351735 0x2f9e25484f69737 0x18cc2614be983de)) (q (w 0xc2c3764beb93ea 0x2fbe185841897db 0x124a5f8c0bf084d 0x136c51a43d587aa) (w 0x2fce17e84b8946b 0x60c2614bf582e6 0x2fe609e824497ef 0x201a5fdc17304a9)))) (q (q (q (w 0x2ff618f82bb0c3e 0x2ffe23a82e30de2 0x27c13280df0371 0x6b44fa826b10ca) (w 0x1be45fd8b9d035e 0x142c29383c50446 0xc6c160883b073a 0x5c4ff887917fe)) (q (w 0x1b9417282dd0032 0x5e417184750de2 0x26c416040df840a 0x2ff423a86f10636) (w 0x1bc406f826f05ba 0xe8206fc2e308ea 0xb9416e82c10636 0x1bc406f85150776))) (q (q (w 0x4bc25c40df88ea 0xb7426884eb13fe 0x37e23a80df066e 0x201a0dcc64504a1) (w 0x17ea1e2c4750742 0x1bc417283c50576 0xaec27543c581be 0xfcc1fa85ce8a4f)) (q (w 0x221418a83d90bc6 0xdbc27a863d1142 0x5bc1c280670d06 0xd0c19e84b9100e) (w 0x3429382c1064e 0x21e44ff84a716ee 0x1bbc37386f10dd6 0xb8c37482c30976))))) (q (q (q (q (w 0x135c54981b109b2 0xf14202847501be 0x65a06fc2dd05ca 0x6c6286821f02b6) (w 0x154216ec59f0a9d 0x9140f381eb0106 0x167450a81c90492 0x65c12f852f0cbe)) (q (w 0x5740ad86e30dc2 0x5e409e86ef0dbe 0x1f5c25384fd0d46 0x4d40d885170452) (w 0x6c623a80df094a 0xf1628683bb0a51 0x165a293c6190949 0x1a0c0f881c90c2e))) (q (q (w 0xbec1808b7700ce 0x149c28685170972 0x6bc0c881930dc2 0x5e40d88b9d0356) (w 0x12940b4813d094e 0x6c606f87d708ea 0x4d40ac8b9b0445 0x11d406f85268b3f)) (q (w 0x191c50a82448a4f 0x19c34181f109ee 0x149c11086e316ee 0x1434102859f0dc2) (w 0xadc17d83010a52 0x5a409e84a70972 0x136406f87d7094a 0x13ac0de81b7026a)))) (q (q (q (w 0x11d40d884d1066e 0x37e18e836280cf 0x6c61be805306c5 0x12e2293c3f70d55) (w 0xaec1c1459f85f6 0xc2c3d44619856e 0x215e42b853e910b 0x1bda5cdc227049d)) (q (w 0x2243514bfb80ce 0x5bc0b481de97fb 0x1856084861497ff 0x1cc2600c0450e5d) (w 0x10044ad4b07960e 0x9661e3825892b7 0x289258cc3e31631 0x11445744a25889a))) (q (q (w 0x2c062248b0095d3 0x18aa5dec0991779 0x112c4e9462b88a6 0x1c5617c871493a7) (w 0x2b72415c44d1055 0x4742064add88a2 0x23f609588fc881b 0xe2a403c8bf100d)) (q (w 0x49c0c4438b8896 0x2e5e08b8b968313 0x15c25a1c1171685 0x120c2f4457188a6) (w 0x2c562408b148bd3 0x2d9a334c4830cd1 0x114c11b4b67824a 0x29be2248a6e846f)))))) (q (q (q (q (q (w 0x2d2a329c44b0ca5 0x7dc42f4b4b80b6 0x15342b2804690bf 0x15962108322808f) (w 0x278a53fc00f14fd 0x2143554c0382ae 0x6c2603c72b180b 0x23843a94c09863a)) (q (w 0x303623684949817 0x219a607c31d168d 0x125a608c4df09ba 0x4f40ef4c138596) (w 0x188c2394c15806e 0x306624585ca982f 0x306e3ba82cb0f49 0x12e260ec00f04a9))) (q (q (w 0x1e9260fc49f154e 0x65c2684c218952 0x309616184a29847 0x20da613c1571701) (w 0x1644824c29809e 0x134419b84ea9857 0x30be25487a2985b 0x1e0a618c4a90f41)) (q (w 0x131a619c7810a32 0x145c2884c358616 0x30de0ca8b988a23 0x140261cc2210c89) (w 0xfdc3514c3b871a 0x30fe222896c987b 0x1e7a620c3f90af5 0x31163cd8c438a32)))) (q (q (q (w 0x121c09d4c478276 0x312e10d813a9893 0x313634e836f0ee5 0x1cc2627c1a31575) (w 0x12a42974b0b9616 0x19de02c867698a3 0x10a2629c39f0a15 0xa4c6254c55817e)) (q (w 0x78262bc27904ea 0x312c1284c598096 0x175a62dc01502a6 0x1640f04c5d8bb6) (w 0xfbc179896098bf 0x2fc360496187d6 0x318e13d827098c3 0xd8260ec0111839))) (q (q (w 0x24042814c6585ae 0x30b40db84d098cf 0x31ae0f8868298d3 0x312a636c3050855) (w 0x31be128825502aa 0x1502638c9f715b1 0x183c3328417149a 0x1ba2526c7e10fd6)) (q (w 0xc745104c738596 0x31de291812c98eb 0x31e637b80670de9 0x17a458a83f50a59) (w 0x28e41a684f498f7 0x199433687bd1182 0x31f628c84a90a7e 0x1fbe1fb80890fdd))))) (q (q (q (q (w 0x140a63fc20f048d 0x215e141820f10ae 0x12940b9801718dd 0xd62640c155093e) (w 0x150a641c7e10bd6 0x16ea642c4db051e 0x21a41af896d083a 0x1ac435982df087e)) (q (w 0x321e35b8451089a 0x1ed41dc85bb1351 0x2d7435b887510d2 0x2f123dacc870d46) (w 0x150c355817904f6 0x167444688310396 0x7c427b86470c7e 0x1a9c33f84a909b6))) (q (q (w 0x1ae401b805b00a2 0x1ac422886a30d7e 0x108418e82010d76 0x114435187b5085a) (w 0xd7a210ca210d62 0xb4c4b683e9083a 0x108421f843d0582 0x1f6c4d444218d6e)) (q (w 0x29da210c42108b2 0x1ed608c828f03ee 0x25e2210c45b0841 0x107c22986a307ce) (w 0x1abc22786b1131a 0x10fc4b686670842 0x1a8c35886b7131a 0x1084357844f08a6)))) (q (q (q (w 0x10fc358896d1436 0x1084357898d089e 0x1e5c09d44218d6e 0x26a63b6813a92f3) (w 0x29de3b781450e5d 0x24f23e2c7c50929 0x11b43c4493d8306 0x32260bc81d8990f)) (q (w 0x1ac24bac9751435 0x246a645c091010a 0x1134374491b828a 0x21c3a24c8d8896) (w 0x2c1a647c6ab0dca 0x2ee43974b079916 0x18cc2624bb98e76 0x324e3c9813a9923))) (q (q (w 0x151264ac3050989 0xe7c59f4b6d96da 0xbd417e87ac967f 0xbc417c87ac85eb) (w 0x325e048824885f3 0x190e0f7864317d1 0x263a3dfc7bf0535 0x14bc12284950a2e)) (q (w 0x263e3e8885b12a6 0x3fa64cc1931041 0xa7a64dc101001e 0x44414e4c9d83de) (w 0x328662d8254993f 0x145c2ab84e30a7d 0x11ac239850d0c46 0x99c014818a9947))))))) (q (q (q (q (q (q (w 0xd0c2754ca584ca 0xb2c18587a08687 0x1ea2653c35706aa 0x217441e4ca9907a) (w 0x32ae26d8bf690bb 0x1a4032816d03f9 0x1ae408886f282db 0x25c609a8970995b)) (q (w 0x1a2657c36f0cc5 0x307a034c1bd036e 0x65c0e4812f027a 0x53c0ef4cb182f2) (w 0x32ce01d86ea829f 0x2fa265ac6450c51 0x88465a4cb78c7a 0x14642918acc996b))) (q (q (w 0x294e1458a52959b 0x148417684e11465 0x14bc27d84f70a32 0x170c2e287d11182) (w 0xdfc4a34a338536 0x21e408986010d22 0x28ca65cc6eb10c2 0xa6a65dc7790eae)) (q (w 0x2b323e9c5330fa6 0x230429a84f709c6 0x12a42e185c50fa2 0x12a465d87d2997b) (w 0x6546348b989977 0x33061418745197f 0x1e0c3bf846b1976 0x5045198cbc9977)))) (q (q (q (w 0x1e0c26881790392 0x1f744608be909b2 0x1de43ab85bf0b8a 0x12a43bf846b0e0a) (w 0x32f614d8cbb0e36 0x23045f485390a5d 0x170c2e28cc38fa2 0x330c4364cc58952)) (q (w 0x326a661c4a90cf2 0x330c65c8cc78176 0xa0c3a282a1020e 0x330e662828f0d9e) (w 0x1dfc2358cbd0f06 0x1f4a65dccbb0e36 0x211c29747d39466 0x28ce5878c28908f))) (q (q (w 0x17243f5829d1972 0x2b34297865f0caa 0x1dfc23587050ef2 0x2b4443c4cb98f06) (w 0x32e43484cbd90c2 0x7d40f7871b03ee 0x32ec25481e303e6 0x32e466087829973)) (q (w 0x7bc38d877f08d6 0x27946194cb99976 0x331c3754cbb8a2e 0x1cc4102824701da) (w 0x32ec08386cf0a1a 0xa8414787450a2e 0x1e0c14d883d0a5e 0x172450a87eb0fa2))))) (q (q (q (q (w 0x3316323863d0c82 0xfc42344cc989ee 0x14cc0838ccb885a 0x22343e8829d0a86) (w 0x15144fa886d0b92 0x7742b08572999b 0x2514026866f0ae7 0x333e1b5832d0ece)) (q (w 0x1d9c32f804d0ae5 0x1754176836d124a 0x14340968205199e 0x1d5c28b85230a42) (w 0xa0c47887050ef2 0x15ce26d84a90e8a 0x249e026892706c9 0x264c090804f11e9))) (q (q (w 0x23d6666892710f2 0x14cc19482ed0ba9 0x24cc3e88521098a 0x136c33c886d1006) (w 0x249c64d8878999b 0x249e5cc850d04de 0xc141a581b10ecd 0x14bc32a88c3098a)) (q (w 0x48c66689270a2e 0x2e6409686cf02f2 0x15cc47a828b051e 0x1c143bc875706d2) (w 0x1baa2b9c4db0952 0x5e407481dd009e 0xa0c14e826504ce 0x249e09e8ac291eb)))) (q (q (q (w 0x1d1465d8731048a 0x145c286820511ea 0x28542b087d10a5e 0x13d432386410b92) (w 0x136c2548573146a 0x5e426245738f06 0x14c461830503ba 0x21e431e8ccd8362)) (q (w 0x333e26d8a3509ea 0x7cc0fa85730d21 0x12a466481e303ee 0x2fa22b9c78309b6) (w 0x15cc38d81ef198a 0x12a4236878108d6 0x32e665c878309b6 0x7741b181791929))) (q (q (w 0x940c64c9580a6 0x334628b8aee998b 0x9940cf81791859 0x24c12b419f994a) (w 0x32f4398815919a7 0x1df423584fd041e 0x328a66ac2051972 0xf1428b82291516)) (q (w 0x1fac66a87810a1a 0x22343e8819f040a 0x16fc2e085c30fea 0x1c143bc81bf107a) (w 0x188c2c8877f08d6 0x1d141418cb908de 0x32c665884d09947 0x1484258832d0ba9)))))) (q (q (q (q (q (w 0x14fc2a184f709f2 0x22344608cb109b2 0x16fc2e085c50fba 0xa0c651871b107a) (w 0x11ac3bc87570e8a 0x11bc310877f0efa 0x129c2974ca39972 0x72409e849f1963)) (q (w 0x1df423584d102f2 0x1f442df87dd1972 0x294c29f4cd58b86 0x1de466a84d91086) (w 0x32e423786230e0a 0x1dfc6518cbf0e36 0x23042e0888d08d6 0x129c3e94cd58b8a))) (q (q (w 0x4f4566849f051a 0x1cc41028245027e 0x145c6198cbb0a1a 0x1df438287790eae) (w 0x328c65f871b1972 0x33543e9c46b0efe 0x73266ac5bf0b4e 0x14ba662c1c9198a)) (q (w 0x165c3e8885b0fa6 0x12cc60f813d198a 0xa2c146855702be 0x32fc38d8cd50536) (w 0x1c143bc8ca304be 0x16443bf877d08d6 0x1f4e65c846f0c46 0x88c0bc81351859)))) (q (q (q (w 0x328e286820504ca 0x814662c13f0489 0x210266ac50d0e62 0x7d42ed8acd156e) (w 0x188c382877903e6 0x22343e98cb908de 0x2ade2e187d10b82 0x335e65f81ef0e35)) (q (w 0x1d14235877f0fa6 0x20b43984ab7956e 0x67c142849f040a 0x197c2be856102a2) (w 0x134429781790322 0x1df423584d909de 0x11bc31185910efe 0x546114871b1972))) (q (q (w 0x214c0cf82070e61 0x23c433784a70ac2 0x176c56681511082 0x1c143bc8ab503e6) (w 0x16443bf877d08d6 0x188c3e98ab70506 0x7bc38d8cb908de 0x335c3a241518fa6)) (q (w 0x1f4c3bf846b02a2 0x67e310847082a3 0xcb41d985190cf5 0x251429f84f705de) (w 0x1de43ab84db12a2 0x23042e0888d1972 0x2ed233dc1510b8a 0x14fc3e9c5190a46))))) (q (q (w 0x20b626d81f303ea 0x32e438287790cf6 0x19ee0a885c1111a 0x136c55bca4709ed) (w 0x56c5244acd88d6 0xebc25885d69493 0x1314298852f0656 0x11c40bc8a8d0a32)) (q (w 0x176c38d86231732 0x136c56681e303de 0x1f44460867b0516 0x170c2e288c3111a) (w 0x1de43ab85bf0b82 0x54465c877d0e0a 0x5dac83d0cf7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134346),(35,193138595101796551330933891082),(51,1094503917570736158),(52,8744693534779314937998),(63,66498742345067554189582476),(83,133604085973038),(101,11677712430),(109,66498447071048940483936400),(111,1058466322915647630),(150,14905419600110310195234),(163,1324087980348211239),(164,1324114368627277863),(165,1324114369164148775),(167,96768768680078),(168,963839046848372822),(177,15532626910815719833608),(182,62870562861605474578579596),(190,264949393987766175309473579026),(194,206715904262229),(195,13355924648406880313355),(196,19949416053143706691321866),(197,10994736874783114616842),(198,10994736881380184383498),(205,128655344099497),(207,222109000056931),(216,113813010899089),(220,1094498966547349654),(235,96218677321873),(255,11879694480),(256,121506706440334),(266,11289668611578937106450),(267,282280554095039643588122443794),(268,11289920815357093109778),(274,8929070911221921120426),(280,15385107008019447037972),(282,103915862720668),(283,27506272499040244306853919),(284,1094498968963571893),(288,16443408573),(300,14630510679),(301,175925014822929),(309,423370803921633306),(322,11585118260682304167978),(330,8634067138824441004186),(337,12215115830),(345,14794739153262386675778),(358,1468220762757857351),(359,1468229558850879559),(360,6775131975356348764950071230414920),(366,11326751249810657181730),(378,1094502817254269129),(379,8966104026902922125513),(380,1094495120404390089),(388,284756435538809092576119423010),(393,7343049354730749886066463599083596),(394,6775141880085588885621298107613254),(408,1630361895557636173),(411,129207784546474),(412,114363101438023),(413,8412701700842472407194),(417,15906209933),(453,4243215057748501389391),(456,599233709292125307270466224332),(457,12470404365078758055954),(458,12470512451469814947858),(459,12470512453668838203410),(477,133605831123122),(479,8412701705241055789210),(481,1094477526137757862),(482,133605830852786),(487,4280162591290404823090),(490,35063091988392191936053318),(518,932332544577421457),(528,14831837208),(554,14462675245236683915294),(567,194620672491619),(568,194621209362531),(569,194621209395299),(571,15705358563),(572,16242229475),(573,16242262243),(602,15638249672),(603,15638249640),(604,15638003880),(612,112163609231406),(627,15906717900),(628,15906717868),(629,15906472108),(642,1860050425496617010),(648,1094498968359288949),(658,13724936101522781667380),(659,102260554784826),(660,16443408564),(666,206715971493976),(669,128107870232736),(674,3539038),(675,1751936541212688394),(676,1860046026913366058),(677,1769950939722170378),(678,1787965338231652362),(679,14315123789751604543522),(680,2312442300355490579888528234397714),(681,1823994135250616330),(682,1842008533760098314),(683,15089887040847405711394),(684,86869271273502),(685,1896072624640409638),(686,1445724207043969072),(687,3514655),(688,3547451),(689,19441987909594579362542394847122489378),(690,1053963822531436699),(694,3383583),(695,2842911),(696,2914918847612801204241),(697,73450582433776573786939478),(698,3547423),(699,14499591230488700059682),(700,14647165183078376472610),(701,30226318708691662164000839),(702,963869287847886934),(703,3187043),(704,133606032556210),(705,3186983),(708,3187015),(709,3186987),(712,3350827),(713,1445681871819456550),(716,2482270),(718,3547439),(719,15638077608),(721,1382641371768307722),(722,3219795),(723,3383607),(724,2974007),(725,1400645325454360590),(727,2810167),(728,1040456873416499407),(729,463918593596456985),(730,423371354281492506),(733,1040450275608510671),(734,10551929453568162258970),(739,19260637216),(740,3547457),(741,8707921672962785788108),(742,1058466323251216591),(743,14647165200672710262850),(744,129207784677578),(745,3318091),(746,14942313105852063088706),(747,15052993570294320398402),(748,3318109),(749,1842027226665984034),(750,396364600662482975),(752,2028463814962558657141726528421898),(754,14942313108601580388418),(755,13651113095330943262770),(756,309517956149306867213540851746),(757,3514703),(760,3187027),(761,2150183021712667094620374800023562),(764,12765845008632473411666),(765,1094503917571113162),(766,3449175),(767,238047958810646),(768,1058470171944542412),(772,309517352055422027111600873532),(773,8929264583050610270409),(775,3514715),(778,86441664338046867269173273),(779,28253782120),(780,117112015798416),(781,127008090284191),(782,1396163716932059167),(783,1040451374918820039),(786,3800470675931806425105),(788,12349530290),(789,10551893412126692425745),(792,1661896989761962044),(793,3416427),(795,927828394320977935),(797,175925820129309),(801,59380540497952),(802,133605830893746),(804,1860050425496748114),(805,2213825487468602064910),(806,3449203),(809,481935743771099215),(812,3088753),(813,1053945129088696474),(816,2629726),(817,563008783602286640),(819,118761685827743),(820,37783248892002355976142882),(824,10551947470165694996502),(825,8966176092744169619654),(826,118761685852319),(827,127007486197935),(828,3473502),(829,1445773136519520342),(830,113811735707807),(893,8375664079363223412878),(906,1089990971021205705),(908,118761685901462),(982,1094495120471548102),(983,11678122033),(984,196819561537603),(985,196819561537571),(986,563007133394903057),(987,1612398074985767010),(988,14942272563556993196059),(989,11142049619144025038865),(990,3383655),(991,3837386691973302583334),(992,2629919),(993,963865988372881454),(994,1364647868610920486),(995,51681073430560),(996,247615514018881117783834509330),(997,125359158263965),(998,1058459725644292241),(999,102816283074587),(1000,3449209),(1001,309520374665155002056405483554),(1002,21475098641),(1003,1094503917638443206),(1004,118761685827727),(1005,118761685909711),(1006,3383599),(1007,3088687),(1008,3506270),(1009,2842718),(1010,2351198),(1011,423355959239426062),(1012,6308626464),(1013,3383390),(1014,6980091992),(1015,468422193693638681),(1016,109412078534798),(1017,522474188201197638),(1018,3383611),(1019,3481959),(1020,63778587394136),(1021,114363102445735),(1022,27649802344),(1023,1058471270986408141),(1024,1058466873409683663),(1025,7785480286),(1026,1040456873416392902),(1027,133605831114962),(1028,1094495670428688586),(1029,1026940026280878283),(1030,8412692695292820635790),(1031,96218408665131),(1032,3022942),(1033,56631157719088),(1034,27649245216),(1035,109412145684622),(1036,1058448728514674830),(1037,1058459724436398255),(1038,11142297321521979711530),(1039,101167352111254),(1040,1094478076094898346),(1041,21475221536),(1042,7785398360),(1043,990912328639324365),(1044,8670739917045080899614),(1045,10551947470165694996494),(1046,7707625166739985367065440031219746),(1047,1040440377856114857),(1048,11142315338119512449038),(1049,127558852591791),(1050,113812742217870),(1051,87421241925774),(1052,968374535870169230),(1053,133605831188693),(1054,175930249535536),(1055,247615514129579597174357114890),(1056,1711436585125765173),(1057,202317387653161),(1058,118211527385238),(1059,63778923020336),(1060,59380607942704),(1061,563008784206331952),(1062,2629947),(1063,8523422700980246069390),(1064,247613398288011824690650169360),(1065,1044962122311065775),(1066,932341340871843994),(1067,37783212025555599678201911),(1068,3481935),(1069,3449143),(1070,4612172457768705810480),(1071,563008783400542225),(1072,119861130018911),(1073,3383643),(1074,3416379),(1075,2028448957264014187371642338213922),(1076,1026942225773895887),(1077,1040449725382910154),(1078,3440734),(1079,113261375897646),(1080,100949106390486919353589774),(1081,3481903),(1082,125358554357967),(1083,117658348388447),(1084,117661569892447),(1085,102816485294234),(1086,63777580482592),(1087,270246217567698966),(1088,270246216762392598),(1089,777500098112323837167787278395),(1090,1053910488633172043),(1091,118761685852310),(1092,423364756406321166),(1093,1040432131183337622),(1094,3416445),(1095,932341891634380959),(1096,14315123807345938333762),(1097,98967590600828),(1098,16309330098),(1099,986391133402873998),(1100,1062978718233223343),(1101,932341340804694166),(1102,103366643630131),(1103,1094504467595583658),(1104,3383631),(1105,3416411),(1106,8929278100997123145926),(1107,125908443971679),(1108,927837191353917486),(1109,1040432130981970062),(1110,10469482555),(1111,563001633689305117),(1112,1035930179346415677),(1113,95667981099054),(1114,128653330300989),(1115,196819494158374),(1116,3468204076233776087054),(1117,8633787858466026315806),(1118,8929278060856559296542),(1119,16309330130),(1120,3481969),(1121,3383659),(1122,4612203991215320531018),(1123,127007553347726),(1124,133605831155925),(1125,8634058125027915120782),(1126,3023211),(1127,199568609050672),(1128,24361468008),(1129,3383667),(1130,3039553),(1131,118211460325521),(1132,1053962723422486682),(1133,7933032288087505485960),(1134,25568968736),(1135,563013731270230048),(1136,563013731270000669),(1137,8486484158686758821927),(1138,37782916841616125345742908),(1139,203966655561808),(1140,4280162592937524740118),(1141,103366643761203),(1142,16617114724944771795730637837180223498),(1143,102816753819802),(1144,563013732344332348),(1145,563013732344332380),(1146,435613606198507254152271623444843739963442),(1147,2213875028714173235226),(1148,270248416590954522),(1149,247613398103517356855681761290),(1150,3652689537967054798858),(1151,102816283836477),(1152,3416435),(1153,3088755),(1154,114363102060686),(1155,1666400589322010674),(1156,1053944579131490446),(1157,18136064235226508149735438),(1158,1445688469694529562),(1159,562982391833165850),(1160,990912328639144095),(1161,15975398314228903657498),(1162,13208332681418425950255),(1163,14905419600110645772322),(1164,113810192195734),(1165,3837386676579804241942),(1166,129207784259693),(1167,1058466322848465038),(1168,4612203984617176752178),(1169,4612203984617176784951),(1170,25233776728),(1171,96768768483367),(1172,265739867953274906),(1173,1058448728581857422),(1174,32342234076958386618097693),(1175,4243016879569929216026),(1176,13651108582383788974135),(1177,3481963),(1178,32644945174212514352021530),(1179,103915594293390),(1180,96218677321870),(1181,11585073225236054728730),(1182,32644945066126123295170586),(1183,423371354281492522),(1184,2028463815567242959403672777801746),(1185,113257550340174),(1186,1711436585058926652),(1187,120410483581133),(1188,113812742348942),(1189,8412683686994054316182),(1190,118211393167510),(1191,119307683152014),(1192,1657393389530382384),(1193,3449191),(1194,118208171557007),(1195,8412692696942356586638),(1196,129207314784410),(1197,1026942225773961431),(1198,129207314825421),(1199,14430126247),(1200,8412710711340798935190),(1201,114363102478503),(1202,114363102134431),(1203,118761685573782),(1204,120410617782426),(1205,99517681959056),(1206,125358889951436),(1207,118211594543254),(1208,1515693),(1209,563013181246160946),(1210,8412710711890890293448),(1211,125359158419656),(1212,1053941280395296874),(1213,206715971362841),(1214,1693422187086274585),(1215,7969961829225159319755),(1216,8634058125577939419334),(1217,1914089222441615402),(1218,932356186829086879),(1219,125908712800351),(1220,2028404386284037923462673126932490),(1221,981897980679020598),(1222,119860592631832),(1223,15533252941954410799142),(1224,1094477526070509718),(1225,119861130412127),(1226,125908444364895),(1227,1094477526070542490),(1228,21475328041),(1229,3023163),(1230,1053959974374162527),(1231,963883579619401744),(1232,963883581632667694),(1233,56524034363536096271450254),(1234,1657381842778980369),(1235,3468343696068628963350),(1236,927840490828922958),(1237,87421510361230),(1238,1094495120471548054),(1239,2941275),(1240,1094498968963555482),(1241,1058466322915647686),(1242,12766097270135124099163),(1243,93468153200689),(1244,10551929440923711389721),(1245,1094498968359362743),(1246,68727195025496),(1247,423388948615282714),(1248,7708107968795399030618547114442786),(1249,4612154436773059362848),(1250,127007620407462),(1251,8634067138824709456076),(1252,175930249314333),(1253,986391685037965471),(1254,71032767710572707816292511),(1255,1630371791766306890),(1256,259997634494815537700442308642),(1257,104576695564619044209549341),(1258,8117522243524672831628),(1259,702640708921843736),(1260,936845490254913676),(1261,1711489362825142332),(1262,233653469315120),(1263,6912983128),(1264,24696946729),(1265,1089973376687325334),(1266,1099011914909311159),(1267,175930249486368),(1268,100615985512590),(1269,134156727762995),(1270,133604756594739),(1271,102815746965565),(1272,1040455771018805398),(1273,3468397745861227175958),(1274,3407966),(1275,3121246),(1276,563013732344250460),(1277,1089998115900416159),(1278,1058471270986408136),(1279,15571149026),(1280,8670987640872774353070),(1281,1058448728716075162),(1282,118211594469465),(1283,3468402267056396263453),(1284,32040297801471359153487882),(1285,87421510402081),(1286,3514711),(1287,23019192408),(1288,4280131071041889566800),(1289,238052656283677),(1290,3547447),(1291,51680737902614),(1292,423386197420032025),(1293,14497276114),(1294,125358755692748),(1295,423371354281426970),(1296,13960339658),(1297,1612380482799722594),(1298,12765561280205473407007),(1299,1526756559844163594),(1300,1950088878576943126),(1301,109413756493990),(1302,13356171447),(1303,8966176092744169717970),(1304,87971601760401),(1305,96768768598161),(1306,563008784273490000),(1307,118761685827607),(1308,196819494387782),(1309,824256049930616982),(1310,127008090284215),(1311,109413689344166),(1312,1044962122311065769),(1313,127558852821207),(1314,127008761372777),(1315,15503999081),(1316,127008761307311),(1317,14430150866),(1318,601692660903777071975251804186),(1319,1058466873409659034),(1320,599234011523580212577161568458),(1321,15089999657227509891106),(1322,127558852591655),(1323,127006881423399),(1324,127000640020519),(1325,423355959239458838),(1326,563013731001786400),(1327,29058629664),(1328,127008023134358),(1329,6308724768),(1330,118208238706830),(1331,175930249535520),(1332,113813010702478),(1333,563013731001565213),(1334,1657393389530579024),(1335,12618090910408166268998),(1336,120960976511003),(1337,120960976576587),(1338,563001634427633696),(1339,8486430115490425069607),(1340,57179973746720),(1341,1058470170937868475),(1342,103366642786331),(1343,14430126223),(1344,127558852821031),(1345,1657393389329047629),(1346,2744641),(1347,1094504467595583531),(1348,1878069771875745884),(1349,25233883177),(1350,1711436585595920476),(1351,8929206035155875651785),(1352,1666456668710273139),(1353,1094504467595583690),(1354,21476384800),(1355,12322848430735546228806),(1356,916177787583101432530488442964),(1357,1022640630961644136171813126228),(1358,127008023134391),(1359,118207567044679),(1360,133605361385687),(1361,1040450275608510665),(1362,986391133470056598),(1363,127008761258150),(1364,73450951463264434129682638),(1365,127008090284182),(1366,1089973926376063130),(1367,1026938926769209543),(1368,170436315242518),(1369,4612167947571941343249),(1370,175930249535529),(1371,1657451671632838704),(1372,14021219025409400537148),(1373,2028384577127457100133599765872650),(1374,522480785271013458),(1375,28412671562697808095133713),(1376,6369414459848786694577464793055242),(1377,96768768655505),(1378,1094478076094898330),(1379,1914087023150121030),(1380,9003105606939157643476),(1381,133603213639863),(1382,13577844038490810769456),(1383,1360181098931675150),(1384,8929282601847367581903),(1385,1044962122311327951),(1386,1058470170803519662),(1387,1040445877025063113),(1388,1711436585595797564),(1389,1612345298024587305),(1390,10551929453568162258958),(1391,8006855317922267128010),(1392,1058460275534569670),(1393,70730683825120790760251596),(1394,86441553801713007995387935),(1395,113812741644303),(1396,12617969311018801094687),(1397,1026942225236975816),(1398,14757656497436332810258),(1399,134156727894067),(1400,4243021385370123370518),(1401,127008761307319),(1402,127558852665510),(1403,127558852665527),(1404,1089990971020722319),(1405,1040456873416532166),(1406,118761685827751),(1407,114363102470286),(1408,12618090910408166268950),(1409,563013181245980704),(1410,8357145076112252484184859155595298),(1411,117659958239255),(1412,423370803787333661),(1413,117659958714422),(1414,61057653792546199668441134),(1415,11812593815),(1416,1026938926433222798),(1417,1058449279075868826),(1418,37782953726089375183700002),(1419,8966176092744169758924),(1420,119861331779735),(1421,1693479915943034934),(1422,109413152407694),(1423,87421711761550),(1424,102815008792718),(1425,936862535235526815),(1426,8670987648019868377263),(1427,819754099772031030),(1428,7674741838959682371724),(1429,932341891634348177),(1430,56630754795552),(1431,972895727750733974),(1432,1040428282691272873),(1433,968388282987135121),(1434,127008761233447),(1435,13651113095330338922551),(1436,24763432977),(1437,128452353312716612721983535),(1438,1950085030084952078),(1439,8966144560948835467414),(1440,231450889044006),(1441,2176963526166969524246),(1442,247724370334842902),(1443,8412701699742960402574),(1444,1094498968359354550),(1445,8634058125027579388063),(1446,1058470169796755610),(1447,8966135553749580988598),(1448,1040432681274695830),(1449,7896008188952144691261),(1450,1441184319573041169),(1451,118211795869846),(1452,21475041297),(1453,1058472920723611807),(1454,127007553347743),(1455,1040450824424702118),(1456,1040455773166624934),(1457,8523422700980582056135),(1458,166029410254886),(1459,2089335797133173826439968242941962),(1460,13651113095330943262802),(1461,1878064824006098994),(1462,423364756406353958),(1463,1396179110363324454),(1464,125908511481958),(1465,563001634427650090),(1466,1089973376687194255),(1467,15503999119),(1468,206716575572072),(1469,118210788769881),(1470,127008760971415),(1471,21476155440),(1472,101167352037535),(1473,133055739773139),(1474,1089999768187879590),(1475,3209981193195796766737),(1476,1711436585663029308),(1477,127007485862047),(1478,1089970077414260850),(1479,119852807954519),(1480,1040450824827379878),(1481,96218006151318),(1482,133055537651802),(1483,4243016879569727856662),(1484,11812593834),(1485,8929061902373466046630),(1486,810742502202261534),(1487,1094503917571063974),(1488,1094503917638443174),(1489,102816753819818),(1490,101716571013289),(1491,127008760971335),(1492,121510666354899),(1493,837765749569536142),(1494,842269349196808334),(1495,833262149740863630),(1496,8966086009753686999195),(1497,833266548525547670),(1498,7895769467932706824240),(1499,100949253964441708053258310),(1500,6774904225824438227951665614864398),(1501,1089990971020861590),(1502,118209782366383),(1503,118209245347999),(1504,100617059385486),(1505,102816753729704),(1506,986391685037899935),(1507,133054732345422),(1508,1089999761073676394),(1509,133050571595792),(1510,7600878270131204579382),(1511,8486321992267675230262),(1512,53199082463666751791022216),(1513,247615514129579598823826194466),(1514,91819959640206),(1515,1892581),(1516,121510666248348),(1517,1053929182612791326),(1518,127005405601934),(1519,127008761053359),(1520,96768768680081),(1521,56523923687580201645121566),(1522,125358554357905),(1523,202317388111920),(1524,202317388111919),(1525,486447590205538346),(1526,8043492043707663343646),(1527,104576031423286146071388186),(1528,990912328639144093),(1529,15638143144),(1530,15638143161),(1531,13355929156955920621615),(1532,170435509936178),(1533,1058472916629209118),(1534,711616573571579927),(1535,128104850071694),(1536,7600878243190485016591),(1537,1089973376687399062),(1538,837701420219359255),(1539,837769590141607959),(1540,1058466322848276625),(1541,6862711263558155632669),(1542,13208386729564038815782),(1543,8670996655768945770638),(1544,2211047596192684015254651919466530),(1545,13208337187767973437478),(1546,96768767614991),(1547,224308023345251),(1548,8671001163217602461900),(1549,1035941172315086919),(1550,12349530255),(1551,127008760987814),(1552,15436054633),(1553,8707921672960638042284),(1554,127558852329543),(1555,101167352111263),(1556,96217938968721),(1557,114363102257303),(1558,129207784276138),(1559,133056342933609),(1560,128658296356969),(1561,133055269216342),(1562,13355924648408021327914),(1563,129205167063215),(1564,1094498966815842487),(1565,13651113095330339184727),(1566,86867391995934),(1567,1026942225639727261),(1568,247614909629753783714214109209),(1569,15368888435),(1570,16242221173),(1571,1089970077414260853),(1572,124806650757288),(1573,8412557571359201657000),(1574,1089984369185931345),(1575,2028392006581302911773276692037642),(1576,25233883239),(1577,1099011914909573335),(1578,990912328102273181),(1579,68915671624569631903293594),(1580,96218677297297),(1581,8412557571909225906343),(1582,247613398103517356856889974818),(1583,113811198918822),(1584,8080516164286922604572),(1585,102816283967549),(1586,936862535504175246),(1587,1878064824006230066),(1588,129207784317098),(1589,711647909250457630),(1590,120410617364555),(1591,69823878640316744065187990),(1592,563013181648896060),(1593,7600770183740147687454),(1594,129207314809039),(1595,122106119994072108970082338),(1596,1040418382992457758),(1597,62476251390326538038186455142729318434),(1598,309519770423619633878881919036),(1599,1396179110363324438),(1600,69823878815958778800079017),(1601,423381800648753166),(1602,1711436585058926621),(1603,8486484121854260568154),(1604,96768768655403),(1605,117651435413527),(1606,113260301639771),(1607,963872585442344983),(1608,1878060425422651434),(1609,1035926881885814886),(1610,896331460222980056011221336171),(1611,1396163716931960863),(1612,8966176069101918019757),(1613,10738720922),(1614,175925887361056),(1615,175925887229977),(1616,8412557571909225906326),(1617,6369280803736710307912736110510139),(1618,777516413555760094553181634604),(1619,6774904233074746505169469876854798),(1620,1441280530733031472),(1621,13356005718149585920047),(1622,126454441230369),(1623,4612167955269865046033),(1624,25234841716),(1625,7895918079570966880271),(1626,133605830910135),(1627,226506643922991),(1628,117654657196118),(1629,8338892194453593694294),(1630,8929282601847031578719),(1631,129207784399023),(1632,71032730794547316645347389),(1633,4766925870438043040830991404236847),(1634,1396146124410445865),(1635,102815075917981),(1636,73450582433739739945943088),(1637,114359947468889),(1638,124829228619986729459089515),(1639,4340871462971620356939467505598544),(1640,133605830336563),(1641,100617260679327),(1642,6288151165321771530778219339178025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539051,get4 s2539051 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539051 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x66e60f819b03b1 0x11c410385db0c45 0x5643988b6f048a 0x19bc50a819b027a) (w 0x78c0f7871b105a 0x11ac3828779176a 0x54425d8cb90efa 0xa6a0cdc7450506)) (q (w 0x4bc6404bb58cf6 0x1baa640c159183e 0x92404080ed1852 0x23c4253849f027a) (w 0x1fac6408731053a 0x1f4c3378665142a 0x7cc416871b0d22 0x2ed40f781f703ea))) (q (q (w 0x1c143bd877909b6 0x66c65c877d08d6 0x2d42416c1510cf6 0x12cc6644bb5961e) (w 0x1c143bc8c330fa6 0x32e4416828d08d6 0xff2640c15109b6 0x1cc43038249013a)) (q (w 0x127c4298557027a 0xebc25384b10966 0x1c143bc85310a5e 0x1f4465c877d08d6) (w 0x136c566853d0c82 0xa343be82a11902 0x32e40a8882d0516 0x264a303c5a70cf6)))) (q (q (q (w 0x111422082c105aa 0xfc424e84690886 0x13dc2988369094e 0x19ac46087d112a2) (w 0x136c3f586070cda 0x1df415081071902 0xa3c367877b08d6 0x19ec65c8151105a)) (q (w 0x19b61b48cca8c0f 0x19944a885310a7a 0x41c303863d0caa 0x136c33d8c810542) (w 0x33543e9460782a2 0x1de428b8c331976 0x19ee65c846b0e0a 0x19ec2358a470a5d))) (q (q (w 0x1f44303871b0b4e 0x20b41468acd0c82 0x32e43be81510336 0x19ee4608ab68c0f) (w 0x1df4303863d1599 0x722303ccb902a2 0x13c590414b8296 0xc142208c548ef7)) (q (w 0x230c3f584c510c2 0x2b360ad849e956f 0x2adc32a852f094e 0x1f4c5cc81790ef6) (w 0x7dc0fa871b0d22 0x1c143bc84db03de 0xa3c367877d08d6 0x32e40a8819b051a))))) (q (q (q (q (w 0x546416860703c6 0x307c0b781731769 0x9120cdc85302b2 0x160c0a446078292) (w 0x153c416c2450ef7 0x5460a88782956f 0x2ed624f8bff183d 0x1292640cb070dd5)) (q (w 0x127c60f81731456 0x203e40784c29457 0x32f265cc02d1575 0x95c12780930c8a) (w 0x99424a8205027a 0x5443fa87bd0fd6 0xa6a127c4d102f2 0x12a412786458b7e))) (q (q (w 0x1d14660819b0efa 0x30cc3184cbd997e 0x32f426c8cc909ee 0x66c3be84a91982) (w 0x10b421287768c63 0x2a341c28411060a 0x234c4468b69139e 0x18f431f88031186)) (q (w 0x15cc27b87811866 0x544318877f09b6 0x1e0c0cd877d0952 0x145c6518c328823) (w 0x5e414246318e8a 0x13641d785e909a2 0x150429884b10966 0x1f44318852f0a7e)))) (q (q (q (w 0x17042e187f5111a 0x33043a2829b0b7e 0x1cc43828757197e 0x5fc29089d08c7f) (w 0xcc429f884109ee 0x230c44688c10986 0x21742df85c10b8a 0x217626d8283107a)) (q (w 0x14841a584b10bc1 0x13dc01684090656 0x130c4a2853f12a2 0x1fac44688c1139e) (w 0x16fc2e085c51186 0x21821a5c4db0536 0x5e413a80bb017e 0x178646187eb0986))) (q (q (w 0x136c4e78cb90985 0x12a4566877c93a3 0x178431e84f7094e 0xd2c13d828f0d9e) (w 0x1dfc26d885d0e8a 0x1c143bc87570c7e 0x1046208878302a2 0x14bc29982eb0cd1)) (q (w 0x1df42548a390282 0xa6c2e187d11456 0x4f40a887050eae 0x136426881790392) (w 0x28aa31fc7bd0fba 0x2fa43be8acd82ba 0xa6c38d85c51182 0x18fe322871b0c7e)))))) (q (q (q (q (q (w 0x1c6c5668cc30ef9 0x47c64d463f8c7e 0x18fa651c0bb159b 0xbb4334463f8822) (w 0x129c297853309f6 0x51409f877d13fe 0x136426881790392 0x1cc438d87050eae)) (q (w 0x171446085c30fa2 0x13dc523877c9973 0x17144608cb917d2 0x2fc5274a478e36) (w 0x293e43088790882 0x1d143678ca30fd6 0x291c14d883d051e 0x14e427b4a478fba))) (q (q (w 0x27fc3be4cb98a5e 0xa6c65c84a70952 0x291c2df863d0caa 0x18fe208877f0c7e) (w 0x9ec14785e10d9d 0x208c08886b093ff 0x178465185bf0dd6 0x1d1413d828f0d9e)) (q (w 0x1de43ab885d0696 0x104438d81510e0a 0x10463c1863f09b6 0x52e2a785830295) (w 0x178625481450929 0x16440c463f8efa 0x14bc1d68b14948f 0x1f4456c8cbd8a7e)))) (q (q (q (w 0xa6c2e085c3111a 0x30cc28085030416 0x1c143ab84750f02 0x33063c1828302a2) (w 0x1d9c59189b310c1 0x330e1618369069a 0x191c664c5c90535 0x12a451c8cc309f6)) (q (w 0xa0c3f58cc10efa 0x1e0c46987bd02a2 0xe1410289cc9983 0x140428188791326) (w 0x5643c08c33148e 0x21e24e6c15108ea 0x2644523881901fa 0x88424a8a03027a))) (q (q (w 0x27343be84790952 0x234c3de81510fd6 0x1c6c3bf8cc10e8a 0x1e046198b36939b) (w 0x28e466184fa948f 0x291c23a877d0952 0x1fac41e85c51182 0x234c3de841102a2)) (q (w 0x1b3a660c7830e62 0x32f42a04cd5817e 0x17042e1888d0fa2 0x824138827b0536) (w 0x30cc2808503040a 0x54438287570f02 0x328c5274cbd8f06 0xa6c527c28f0d9e))))) (q (q (q (q (w 0x330c27d86470b92 0x11d43be84a91472 0x1ef40a887eb197a 0x1d143c1819511a6) (w 0x273439884111982 0x27363bf84110e36 0x13ec3b3836d0565 0xe4c58a88010bea)) (q (w 0x10b420383ad0eee 0x230429f854109c2 0x1d5c2e085c5111a 0xa6c1c287050ef2) (w 0x140c03c820b0567 0x5443c08c330a02 0x1e0c14187eb11a6 0x14b41d785408727))) (q (q (w 0xba41a686690af6 0x23045f484fb09c2 0x170c2e2888d0fa2 0x1c143bc87570b82) (w 0x12540a0829b0952 0x11d43be84a91472 0x5441418393069b 0xe4e3f587830f7a)) (q (w 0x17d620383ad1281 0x2b6414582dd0429 0x12c427084e30bea 0x1e427d84f91516) (w 0x170c3e885c1111a 0x17d210ac5c51182 0x12c4276853d065a 0x22343e882150a5e)))) (q (q (q (w 0xa6c03c85c10b86 0x1e0461985010a06 0x54438287790eae 0x1e0c3a28a4f0486) (w 0xe4c3a28a4f069a 0x234c3de81510fd6 0x33545a942158f06 0x293c15942dd851e)) (q (w 0x140c3a280790412 0x1e046198a470a02 0x18fa03cc78302a2 0x5443f5807908ea) (w 0x85439888d30f7a 0x1e63bf89cd0822 0x1d1210ac08104ad 0x1d5c42e834b13fe))) (q (q (w 0x136c0a887050ef2 0x134463407980f2 0x1e603c87828567 0xd360ac80531211) (w 0x1e41c9c5bf1079 0xeac55e463f8f06 0x14c41458a4f162a 0x54438287570536)) (q (w 0x18f42df84f909f6 0x1d143c180790caa 0x11d461987810c7e 0x10b44fc485d8822) (w 0x41c27683f108d2 0xa842978531149e 0x30cc42e83690536 0x19542df841108ea))))))) (q (q (q (q (q (q (w 0x18fc3a2878300f2 0x1e432244ed8efe 0x18f425486551972 0x1e0c276877d00f2) (w 0x5e44308bea89db 0x544110882105ba 0x18fe141874504f6 0xdd405f830b0eed)) (q (w 0x273c0bc832904ea 0x191626d81510986 0x21840768ab105b9 0x18e43198a1513ea) (w 0x1d1413d81130c8a 0x1bac14786cf0506 0x17bc31f87310542 0x1d1436785791946))) (q (q (w 0xa2c141828f051a 0x13dc259834b0962 0x1d5c3c184db12a2 0x16fc0a887050ef2) (w 0x12ec23d80790c7a 0x1ff203cc4ed0822 0x291c42b88d309de 0x1e043c181510e62)) (q (w 0x93c32a42dd9866 0x1e0c478852f09b2 0x66c3be84a9049f 0x7bc38d8c3305ba) (w 0xd2e3c1828300f2 0x15843e886310a5d 0x402208c54510da 0x3a437584ed809e)))) (q (q (q (w 0x20b2074c107013e 0x148c286854f040a 0x1f4442d852f0a2e 0x9a426c8a868c7f) (w 0xa7431880e90a7e 0x18fc2e185b70cd6 0x1c6c38287790822 0x123c3c187450506)) (q (w 0x18c429f46458e62 0x15144fa8561111a 0x8145a047fd8f06 0x145c318850d0b6e) (w 0x1cc43c187450506 0x1bac076829c8b6f 0x285412480811852 0x16dc29f866f0b92))) (q (q (w 0x13bc24f813d0ffa 0x66c3988645094e 0x7bc38d81f503e6 0xa0c03c81f70d22) (w 0x3b63a2834b0f06 0x1fdc0a3c1470929 0x16342c18ca50b72 0x14342bc854f040a)) (q (w 0x16e625485170a46 0x93a0a3c4a9028d 0x1c143bc82430b72 0x7bc0fa81f302a2) (w 0xd2c3c1828300f2 0x16da127c4a90efe 0x3a413445b7924e 0x17242b08179053a))))) (q (q (q (q (w 0x14bc26c865f09a2 0x93c20885b711e2 0xd2c076877d0952 0x1a440f7871b03c6) (w 0xa0c3bf807903ee 0x2b0a076c7830e8a 0x148c2bb424f82b2 0x1f440a3852f0b0a)) (q (w 0x12a433c886d0fee 0x1d40008ac08697 0x17242b088f5042e 0x16342c181470c5e) (w 0x1c6c0f185790a9e 0xd2c14181f70d22 0x1e40f981ef03ea 0x63bc870502a2))) (q (q (w 0x3a409e8c8904d1 0x15843de829d092a 0x14bc32f86550b92 0x1de41a580010a46) (w 0x7cc0f181510e0a 0x1a440f7871b03ea 0x12a4141807903ee 0x93c3be847909fa)) (q (w 0x7bc38d81e30486 0x1d1403c81f70d22 0x13d2000c0ed0f06 0x27042eb8147865a) (w 0x148417585db0cd2 0x28e429785330a46 0x1fdc2e4888d0fa2 0x15144fa886d1182)))) (q (q (q (w 0x12a414181f50cf2 0xbac33484f4849f 0x230451c89251986 0x170c2e287bd0fa2) (w 0x54438287570b7e 0x2cac3b3434b8952 0x28e424a82c7027a 0x1d9a208c4a902a2)) (q (w 0xb4012805306a6 0x5e40c582eb03ba 0x17ac32a8269124a 0x18bc31687bd0ac2) (w 0x78c27886690822 0x7cc29185790b1a 0x1dfc1a5829d01d2 0x544127828303ea))) (q (q (w 0x1a443ab87790e0a 0x1e40f7871b03ee 0xd4e02788788317 0x4f416681df068e) (w 0x54451c84950822 0x19b449242cd8952 0x18f432a854309ea 0xb3431387bd111a)) (q (w 0xd2c14e81070316 0x78c29185db0bbe 0x1a440f7871b03ea 0x93c254828303ee) (w 0x1dfc16e84750efa 0x1e0c3a2800101da 0x1de4382815100f2 0x176c2ef418b8eae)))))) (q (q (q (q (q (w 0x1ef447a82cd040e 0x197c32a85c90ac2 0x12a4127818b0a5e 0x1cc416e84750efa) (w 0x1d5c3a280ed0002 0x78c0a887050ef2 0x7dc34881ef0e36 0x30dc3c1877f00f2)) (q (w 0x1e40f7871b03c6 0x1dec2a740018efe 0x1994666876681db 0x30cc401853f18fa) (w 0x136c14185730f02 0x7bc38d81e302a2 0x12a403c81f70d22 0x1df40c5c7830002))) (q (q (w 0x1e40f7871b0336 0xb3626d88f0849f 0xb3414588d113a1 0x54438287791976) (w 0x1d140fa81ef03e6 0x1df4254824f0f06 0x1e40f7871b0336 0xcac2b1424f8002)) (q (w 0x150c420853f0962 0x24cc446863f139e 0x136c33c89f510da 0x14c1a942cd8506) (w 0x18e40748a5e8697 0x7740bc84c3126a 0xa0c16e82cd0696 0x1c143bc875709b6)))) (q (q (q (w 0x7d40f981e302a2 0x7dc34881ef0e36 0x4127873100f2 0x14fa074c18b0f06) (w 0x22344e8828b0a46 0x136c33c89f51266 0x1c6c0f18bde8317 0x1952127c07903de)) (q (w 0x77429781790a92 0x62c2b9834b1866 0x544382877909b6 0x1c6c0fa81f303c6) (w 0x1e40fb869103de 0x1df425480e90002 0x333a074c783049e 0x1d9c02784b106da))) (q (q (w 0xecc0d881dd0bae 0xc1419581790bb6 0x130c42085430a7e 0x27d4499888d139e) (w 0x1c143bc87570cf2 0x7bc38d81e302a2 0x136c03c81f70d22 0x26aa127c2830002)) (q (w 0x20d449a8879013e 0x77c0ee849b02f2 0x136c141824f0696 0x7bc38d81e302a2) (w 0x11dc03c81f70d22 0x1e0c00084bb01d2 0xd2c37d81dc849f 0x54438287790316))))) (q (q (q (q (w 0x1c6c0fa81f303c6 0x1e40fb869103de 0x93c3a2800101d2 0x24cc26140018f06) (w 0x3a602c890880f3 0x151a0a8c05513d1 0x136c5f540af815e 0x21e418e88608317)) (q (w 0xb360fb89a4849f 0xb7628a83bb0741 0x76a1a5c377128d 0xed403e41db82f2) (w 0xd4e3f2862a80fb 0x20f21dac1ef14e9 0x3bc125441183de 0x2ac057449b839e))) (q (q (w 0x126c143813f0a9e 0x16741358265050a 0x2ae2a28561142a 0x24fa057c08b0a8d) (w 0x1042a942858306 0x6ac0db84d28937 0x15260c1826489e3 0x29022b1c46d0a0d)) (q (w 0xec4292457382e6 0x131a292c52f0a66 0x15e623689f50c66 0x163643a839d1001) (w 0x16de36d85190db9 0x2c9a2d1c5a30431 0x2e22dcc2910526 0x77a05cc54d0ad2)))) (q (q (q (w 0xaa41ef454d80b2 0x77c0654569854a 0x78c01b813d038a 0x4a403a85a28c4f) (w 0x18b602c8bdc8b47 0x1b32272c4e509a5 0xb2c48a4631851e 0x191602180b88c7f)) (q (w 0x1392336c19518b1 0x7e40ee47058326 0x1b8a3c1c18f0e37 0x4f461247e59802) (w 0xf1c5838bfc8ffb 0x21c02280f4905b 0x7ec0a681de90af 0x21760f787c6829b))) (q (q (w 0x1e6a444c1451111 0xfc32548d1917e 0x194c3b0464b83da 0x16d247ac2a90eb2) (w 0x5545cd4927840a 0x157c0e1882a82ab 0xa0c3f08a75143e 0x120429641c38166)) (q (w 0x2443994935890a 0x2b447d493f8eee 0x251e0bc8c629283 0x3620c9c19309a1) (w 0x7bc3f449cd805e 0x16ae2d5824a93a3 0x285a4ffc20f0b69 0x11da520c2050102)))))))) (q (q (q (q (q (q (q (w 0xc2420b4a4782ba 0x51460943098832 0x12661658498949f 0x141a52fc4db0ee1) (w 0x219a53ac20f071a 0x219e3c287070eb2 0x106a543c4750b95 0x4ea188c0b10622)) (q (w 0x5146064ab18356 0xc2c05185709583 0x2c9e628874c8ae3 0x2cae3a9882b0df1) (w 0x2d063a180450dc9 0x4ea5a9c46d17ed 0x1a5c09d4b9b8f0e 0x2fae52f877497bf))) (q (q (w 0x2fde3ba8a5f0a85 0x201a5fec00f1321 0x2cac3c74c019192 0x1d4c059878e9657) (w 0x309657d83ec9827 0xec34980b30d15 0x309262cc0f501e2 0x1ea2612c2df16e2)) (q (w 0xd92631c7530306 0x5460f4c7d8b3e 0x30962478c249913 0x552652c01913c5) (w 0x136c5a941558262 0x1a6c34e869f0d16 0x32ee244849c96a7 0x203265ec2df07d9)))) (q (q (q (w 0x11dc61c4cc185be 0x269264ccc991987 0x2f9a408c1f11022 0x269634f869b09b6) (w 0x2e225e4c4db1791 0x1e943d187a10a32 0x333636a813a9713 0x1a25c0c15d1701)) (q (w 0x1a627484e7067a 0x1282273c0931461 0xe7c53f44e98a12 0x159619a8564999f) (w 0x20b20dec1bd0685 0x113c43843438486 0x21c62258bb6905b 0x2aea188c44d0621))) (q (q (w 0x49c6274abb824e 0x1f4e09587d2976f 0x215a2fac2a90be9 0x42c2b84857889e) (w 0x11262248ca68217 0x269a2b8c1291311 0x112c641498988a6 0xd4e2298352934f)) (q (w 0x1f4a5f7c44b17dd 0x112c18447d3890a 0x1dbc5e385348613 0xee415d8294989f) (w 0x2eea14ac8d90746 0x1bca5ddc0970182 0xfdc33f4c7398e6 0x329e29387449907))))) (q (q (q (q (w 0x308266ac0a90db9 0x1aca66bc7ed137a 0x1bb466cc693021e 0x43e087868099b7) (w 0x43a4ebc9d70d45 0x1e22084c9d70212 0xf74580810f8596 0x337e1b7882c99bb)) (q (w 0x30b22b4c5690ead 0x196429a4ce18376 0x1464617465997ce 0x56460f4ce39842) (w 0x2bb60028aec99cb 0x335e3f68cd7185d 0x339e3be83f70d71 0x2e22674c5190d7d))) (q (q (w 0x17525c4c7a50512 0x185c3204ceb86e6 0x136c28c884699db 0x1c8c39387250952) (w 0x12a46494cef8e52 0x28da678cc470a5e 0x2e2436b4a378586 0x11b43d44b898e9a)) (q (w 0x33ae1b88cea99e7 0x286a0e9c1d306c5 0x257450e4cf58736 0x5a46444a1d873e) (w 0x5a65698b61184a 0x95a5d8cbb114fd 0xb02274cbf509d2 0x10cc3b44aa39546)))) (q (q (q (w 0x1b0408a8682984b 0x8c2084c10913ae 0x5845db411580f6 0x1254261802d0456) (w 0x11b4462853f0a06 0x1c7c677872509b6 0x234c46187bd0952 0x14d432b888d0caa)) (q (w 0x1c7e39385190e46 0x1eda392c18f0275 0x88416e47b78f7a 0x164e2c9829e93af) (w 0x1dca644c39b0a1d 0x198412d4cef8596 0x4a4095850699ef 0x158e1c6856299f3))) (q (q (w 0x2c041ee8cef0f45 0x33ee2368c3499df 0x139a67ec39d10e9 0x47c0814cff8242) (w 0x1522680c0c5018e 0x16fc12b87f5040a 0x60c2c9829f027a 0x1bd4228877e8a93)) (q (w 0x32ac26d88ce8b27 0x1bb42298768919f 0x16cc3574c8d991a 0x1b343b781191a07) (w 0x267c000844f03ee 0x4644944d0599fe 0x422786cd0e86 0x57412b82051a0f)))))) (q (q (q (q (q (w 0x24c04f80bd1a0a 0x1dd2682ccff133e 0x5ec0af855318ee 0x242c12e8029014a) (w 0x8740f6887d1a0e 0x26841fb8281040a 0x1abc366825713c6 0xdc60e801100aa)) (q (w 0x3fc0828107023e 0x1d543a187031a0a 0x24c000844f0ed6 0x2f12052ccff133e) (w 0x1f740e58179052e 0x268412d81ed0b7e 0x307402a88ef12e2 0x414083811f006e))) (q (q (w 0x24c05280c101fe 0x125a052ccff133e 0x4b42578533079a 0x6040bd855316ce) (w 0x1fd43de87d104d2 0x16fc2e1820b0426 0xa040f68b5511ee 0x24345aa425b8232)) (q (w 0x12be23380de852f 0x1fd63d085b30d75 0x22c414085b30d41 0x16cc35545498a92) (w 0x1fd42a4874d121b 0x4140608001136e 0x1a9c3d785b28a93 0x12bc0ce85490e46)))) (q (q (q (w 0x246408f810719fe 0x15c08280c10002 0x80a0cec093014a 0x309c0ef8bab02d6) (w 0x4140608cff02ae 0x672257c09300ae 0x29448c84af1716 0x16cc35f40a58126)) (q (w 0x1a8412d86bc833b 0x1ab435286b50cfe 0xa5a12dc90d0b66 0x1a6436b88b10306) (w 0x1a9a12dc25b0e9a 0x1fd412d87230b66 0x163406f425b8f5e 0x12be2d986a2852f))) (q (q (w 0xa0c5f3899b04d1 0x60c0f7887709b6 0x7bc22884ae8a93 0x12bc08b86a2895f) (w 0x114437987c30d82 0xb02257c0a50002 0x26c41a5887515fe 0x164c23b8549013e)) (q (w 0x1bcc2578441052e 0x114443c86e5114e 0xa5e05287c30002 0x129c2c988cf10ed) (w 0x1294251806708d6 0x7bc14b815d05c6 0x114437287c310f2 0x11e2033c0a50002))))) (q (q (q (q (w 0xc7448f8ad505c6 0x12a446786f8852f 0x1bdc379846d03de 0x2bcc052859308a2) (w 0x1b94033829708f6 0x1f0c43c800108a2 0xedc1d14067814a 0x242c14186f8852f)) (q (w 0x116c2848800895f 0x152618e89b315aa 0x15242c98183095d 0x40f784510dca) (w 0x4c4f18257040a 0x19c01b8011001e 0x19e05288790f86 0x247c10180171475))) (q (q (w 0x77c5d589091812 0x21e4033815700b2 0xf341ea4067814a 0xf3632c83c98792) (w 0x32d437b88bd0ab2 0x1bcc0f784db0952 0x11dc000887708a2 0x2943e180670b26)) (q (w 0x12be110882e87ab 0x128c463847b0b3e 0x15260ae82e3094a 0x156426d84a90799) (w 0x114437b86f308da 0x40f18877196a 0x11dc1ea815703be 0x21e403385930a92)))) (q (q (q (w 0x15641e443cd814a 0x1bdc25488bd1096 0x443b84510de6 0x16402687af0b26) (w 0x3c4c880a510f2 0x2ddc03383cd0022 0x44007899108f6 0x3072033c067079a)) (q (w 0x128c48f859f02e6 0x180423c815d05c6 0x21a443a8801073a 0x19c18e8a2106ee) (w 0x19e05288a710f2 0x8e462983ff0a51 0xd82052c0671542 0x197211cc31716ea))) (q (q (w 0x14d423684db1676 0x1e6c3cf8c450952 0x25b426487930f2e 0xddc11c43cd87e2) (w 0x253423b80a5079a 0x19c04c82e107da 0x3a60ab80e88473 0x114c3b642398472)) (q (w 0xe6455743d58de2 0x13264b68a1b07da 0x152637984530edd 0x136c0f785590cb1) (w 0x163637b86f50df2 0x114c391c1110d5d 0xfc42c6cb2d0b1a 0x22a44f1801907da))))))) (q (q (q (q (q (q (w 0x8e460185490132 0x11dc05280670132 0x1be4635884a8473 0x141a3fac6f50dc2) (w 0x21240e587ab097a 0x197c2ce84a91096 0x12f6492865511a6 0x7c434e8bcb0bcd)) (q (w 0x249432a88d3097a 0x1e9c48387a8897b 0x249432a88d3097a 0x1c7e38f8728897b) (w 0x12f43d189730f49 0xdc12b82050e3e 0xc5c599836112c6 0x11dc05283cd06ee))) (q (q (w 0xe144a6823904be 0xb841f683f112de 0xd921e6c0670132 0xfb41e6805908c2) (w 0xf36033809905c2 0x12f62a4858d1151 0x1bdc37a85590bcd 0x1dcc5e385e68b1b)) (q (w 0x234c2c684530ee2 0x2ef410289250caa 0x12f62a483f1097a 0x16342978453178d) (w 0x16fc2e188d30fa2 0x4222c6c4a91046 0xccc5f2833b017e 0xaec15a810708d2)))) (q (q (q (w 0x1634454433b887e 0x5ac392458d8a92 0x163438fc1df03c2 0x954102821b0676) (w 0xfb400c801304ae 0xf341ea84c9097a 0x29403380990472 0x108c1b0423988ee)) (q (w 0x24641f6883908c6 0x264170896f00ae 0x30441c433b80ce 0x2640ab805513c6) (w 0x2645ba894e86c3 0x255408243cd80ce 0xf344b344bd8182 0x26411c84bd13c6))) (q (q (w 0x29623b80a500ce 0x8e635184530d5d 0x1b721e6c28f1605 0x2c0a2c6c7531252) (w 0x22c639387291166 0x2a74172839f1709 0x29603380a502ba 0xe7c4ae88bf0991)) (q (w 0x65c18e84d49167 0x135609b848b07aa 0x1324467c31b1401 0x294459847909aa) (w 0xf5226ac0670132 0x2882485c4c90c02 0x9bc272490d90ea 0xaf404c825118b6))))) (q (q (q (q (w 0x95c1378c2c89cb 0x1f7c0e449298e0a 0x2e8c1f881790a66 0x64272813b07da) (w 0x7bc494813d02a6 0x152445484a90e0a 0xaec4ac831b121a 0x11e426a890b057a)) (q (w 0x19c04c80a51166 0x278c0ca833689ab 0x11e426a81571216 0x19c04c80a51166) (w 0x2f1413d829a89ab 0x72c09e817913c6 0x191c2e4859d039a 0x1db4254803f059a))) (q (q (w 0xcec39087930d2e 0x29445983610f5e 0x135467f80670132 0x73401f8bca89cb) (w 0x1f744588c4f0a62 0xa842e187d10b7e 0x40c1f881070f5e 0x278c5ba83ed027a)) (q (w 0x256406080bd194a 0xcec1b084e50992 0x29445984d519fe 0x89a19dc0670132) (w 0x4c4097825318de 0x100424484b917ea 0x57451e82e50946 0x26405288b30676)))) (q (q (q (w 0x3104299406780ce 0x170c3de87d10926 0x1f541b883730b7e 0x29625481f714f2) (w 0xcee03382590001 0x286c1f6839b155d 0x1134379436192da 0x113437c43738f12)) (q (w 0x336c59644d58f1e 0x236c02687f5089a 0x95410e825d02e2 0xfb41f8806704ae) (w 0xd8415a80a705c2 0x255a272c33b0132 0x19c1b984e50022 0x26417083ed12de))) (q (q (w 0x1644ab44e58676 0xb844b783ed09ca 0x25bc1d2833b0132 0x2640338c8d16ae) (w 0x11343c344e58676 0x19c27287058de2 0x20e465a8d0089cb 0x26403380570fbf)) (q (w 0x340441c47f58676 0xcec04c80671163 0x1e2c425878e9167 0x1dc4425877491b7) (w 0x1dba46dc8db0896 0x236a485c7890896 0x1f7c00983ed07e2 0xcec04c80a703de)))))) (q (q (q (q (q (w 0x19c48584e508ee 0x1544c888b08fbf 0xad43fa87df02ae 0xcec04c806706c2) (w 0x25ba3efc4e508ee 0x14ba3facb57074a 0x269425482cd178e 0x170c2e287d11182)) (q (w 0x242c08181070542 0x19c19d80990fea 0x22c62728cff0f5e 0x86c1378baf0275) (w 0x22c46138bbd12e2 0x1f7c57c88391166 0x139419d809900ce 0x1fd44f288b28fbf))) (q (q (w 0x1f7c246898700ae 0x264033847709ca 0xaec3ff44e58676 0x2cb400c8b7a8fbf) (w 0x40c45981071322 0x19c646833b0132 0x25c40cb8c2c8fff 0x29fc4c882570a12)) (q (w 0x29c3ff8c1d0022 0x2641b087df056a 0x264445941978676 0x242c0cb815700aa) (w 0x19c1b087df191a 0x65e272833b0132 0x308c37880551165 0x122c3c389e5089a)))) (q (q (q (w 0x65c243848d026e 0x2f9a0cbc4e500ce 0xa842e288c1123a 0x2c9412b87af04de) (w 0x33fc4598bbb020e 0x323448588390206 0x65c23c87f515f2 0xcec04c806709ca)) (q (w 0x13962258692832f 0x1f7e5e3844b1729 0x94a3fac8d5120d 0x2d8428484a317ea) (w 0x32342748b808fff 0xb940ae80990ffe 0x19c51e83ff074a 0x19e19d8197153a))) (q (q (w 0x1dd20cbcc0b0d91 0x237a19dc6f908a6 0x1b820cbc197115a 0x201a274c71d089a) (w 0x1a8a370c3ff1632 0xa6a3ffc6b3089a 0x172431e86551972 0x29e2458c62f0f7a)) (q (w 0xe6c4a548b38952 0x1bda48ec37710ea 0x1bca494c6f3118a 0x190a4a5c77d08a2) (w 0x234c5b4494d89b6 0x14d43f9865507a6 0x1bdc45e85590792 0xf4e2c984510952))))) (q (q (q (q (w 0x14b416183851409 0x234c3e88a3916d2 0x11b4332866b0f7a 0x25fc212494f8952) (w 0x24a4226878c92ab 0x1bd2494c373118a 0x1a4a4b1c78b089a 0x253c5464967889a)) (q (w 0x1e5c3cf8c4512e3 0x14f24b9c7930f36 0x136c3cd8c45129e 0x114c3b9497f8f3e) (w 0x273c45e846d1337 0x136c27a863d1186 0x1bd42298770934b 0x266e4cd86f6936f))) (q (q (w 0x1094469838516d1 0x269427a83050c7a 0x26dc26d84a90a32 0x240c29a49a59336) (w 0x240e1f8851916d2 0x2f2a4b8c51912e1 0x12a4459852f0236 0x14bc0fb8bca9403)) (q (w 0x1bda500c4a91402 0x1fca502c78d089a 0x11b446283398672 0x1fce3cd8797188a) (w 0x1e7c62284db1421 0x13d2508c4a90f2e 0x2da2466c4c1119a 0x31aa473c4db11ce)))) (q (q (q (w 0x1aba4b3c1f112ce 0x340c3b74a7f889e 0x2a7c4924a9d889e 0x16fc3de84a9092e) (w 0x1b3254fc5c30fa2 0x113c3b98775079a 0x21e4083811f0002 0x2abc1fb8000955f)) (q (w 0x1d1a53fc00114fe 0x1dd2557c7430896 0x2bea58cc78f0896 0x11c41894afb9976) (w 0x33ac2e786210bc6 0x23045fb8951086e 0x12c429088c3111a 0x21f42df85c10b8a))) (q (q (w 0x7dc3ea8b031092 0x1b344cf83f7051e 0x41c08f81210d5e 0x1d543b58993080a) (w 0x113c3ba8a5f133a 0x178e1f088a48627 0x21263a184530dc9 0x2296225836f0d25)) (q (w 0x1b42272c4e50d1d 0x1a0a599c6cd0896 0x21d259dc68f08a6 0x11443724b578732) (w 0x15cc0aa47458e8a 0x1b8c229872e82ab 0xb94402445380ce 0x21e41ea84010ae7))))))))) (q (q (q (q (q (q (q (q (w 0x2d9e09e84a096c3 0x1dac2bd4b75894e 0x23141748349075a 0xf1c4d289711206) (w 0x28e41ea896d064e 0xfc449286550f7a 0x266c4db846d10f2 0xc9e46e853e85d3)) (q (w 0x15ca1a4ca1b10f1 0x15ce1ea8879056a 0x231616c8afd154d 0xd241cc85730582) (w 0x237643c83d516c2 0x234c5b483850691 0x12a4174852f0caa 0x26dc23d88dd0a92))) (q (q (w 0xba64cd833b0a32 0x257432a83850a09 0x14161f8896d0a62 0xfac4698385120d) (w 0x2bc414e80810b7e 0xa0c2828469020e 0x1922282c519041e 0x257432a846b070a)) (q (w 0xfc44b685310ae6 0x14022b9c3d510f2 0x22a4235882311aa 0x540078819094a) (w 0xd241c28aab05ca 0x21e42b98469020e 0x13645f488a88ae7 0xc6c19b84cf032a)))) (q (q (q (w 0x208c0ca886e8c93 0xd242118107169a 0x19244b68a7b08d2 0x197c32e85c91182) (w 0x152423c84a90a5e 0xba428288490ae6 0xf5443c833b0a32 0x271a2b9c4531336)) (q (w 0x1fd441e4649904e 0x2cf432747f5841e 0x5e445485010c6e 0x133c269889908d6) (w 0x18de4cd8333067a 0x8e42a4811b1165 0xbec17880150946 0x212431b82c10992))) (q (q (w 0x2f9459d81f70fea 0xd2428c83850732 0x266c1ea887908c2 0xba42b9836908a6) (w 0xc5c4b642398676 0x114449186e285d3 0x28443c9457380ce 0x209e0a28b448c6f)) (q (w 0xba43c987f30f3d 0x21be23d816907e2 0x21bc454cadf0849 0xf84400486f8472) (w 0x21be11c886f1366 0x1f6a46ac1f70fe9 0x1cc2437c23910de 0x237603386e308a2))))) (q (q (q (q (w 0x1bda481c4510ded 0x43a284510ae6 0x1bcc1718afa8ae7 0x11ec000845107a6) (w 0x29424d2c86f0472 0x21bc4d28239049e 0xa3c6308272934b 0x2c5430b4a1184f6)) (q (w 0x21f414e83f30b86 0x8141048a11064e 0x1b7c37b85591242 0x21dc22885730dce) (w 0x26942348001020e 0x18da2b9c86f11ba 0x25b4243860102d2 0x11b4466461787e2))) (q (q (w 0x12a4473486f89b6 0x1e6c62287970f26 0xe141cc88750f3e 0xe642438874919b) (w 0x26961bb88010c02 0x11ec0b488cd12a9 0xddc1b48617134a 0x240a30bc2390ae6)) (q (w 0x233643b8c330a32 0xb8c453837b1009 0x8e430b857308f6 0x21bc53988e69207) (w 0xda41e984a90f02 0x164c46688770ae6 0x240c4a543d38c2e 0x33221e9c61707a6)))) (q (q (q (w 0x8143a2864f1422 0xf3c491850103ee 0x422886f70d06 0x2004568838508d6) (w 0x23741be88cd07a6 0x185c43b82390ae6 0x1a4422886828473 0x1b8c2268732879f)) (q (w 0xce449443d380ce 0xdcc2368519191a 0x10244334339940a 0x2b6c4e7833105d6) (w 0x19543de88c30926 0x14fc145828d0a5e 0xce44b8894f075e 0x136c1b984a908da))) (q (q (w 0xf4c646886102d2 0x8e44b18a050a32 0x33b427a433988f6 0x5a426d83730952) (w 0x258c23d833906d2 0x281428c8c8d10c2 0xc644b643398472 0x15ce43587db0813)) (q (w 0x185e52e87d50d15 0x185a327c1e303b1 0x65432c853f0532 0x1f3426784d709b2) (w 0x25b445b814509d2 0xb0c2e487bd111a 0xd7c32f86550cae 0x21841f884090a6a)))))) (q (q (q (q (q (w 0x135e64683d30e0a 0x185e3a3844d0dc9 0x78c2748283186e 0x17241508823053a) (w 0x11a4083852f0cbe 0xdcc23c84a909ae 0x1c1464688610ae6 0x135419c8a050a32)) (q (w 0x25b443044d78472 0x32c425145738e0a 0x218464682df15fa 0x140446986550ae6) (w 0x5a42dd846b070a 0x15cc6468a0510c2 0x2dbc30b46598472 0x13440ca81df027a))) (q (q (w 0x259c27484cf06ba 0x13d427d84d903c6 0x197c32e8a151182 0x12a423c83d30a5e) (w 0xdf41bb865906e6 0x135428c833906d2 0x8e464684d7140a 0x1a4c22686828473)) (q (w 0x91c0408a608673 0x14c428b850f040a 0x18e431a8a150fa2 0xc144e7845307e2) (w 0x286c11c839f084a 0xaec403846b08ee 0xe7c4db833b138e 0xba450d444d8472)))) (q (q (q (w 0xe7c21288bf089a 0x288443c444d8472 0x9242d484c089af 0x2e4424e813d08d6) (w 0x18e217ec2fd05e6 0x143c26082050bfe 0xe7446483c108d6 0x7dc02683ce89d3)) (q (w 0xbf4406894b1096 0xd0c27482c105e6 0x136c26b8305062e 0x229c43c82390002) (w 0x113443b859311ba 0x1b0217ec46107e2 0x1f544e483cf0246 0x1fec55344e9820e))) (q (q (w 0x229c43c82c105aa 0x16a645388790b62 0x78c0fb8c95079d 0x252c3218be70f86) (w 0x23044e7846b0b52 0x13a42df85c51186 0x135c0838305062e 0x21dc43c84db08d2)) (q (w 0x1b02274c00108a2 0x20f408c874517e2 0x254432385c90faa 0x21d41e7839d03ee) (w 0x1144274836906fa 0x164c43b82fd0002 0x8e42268879114e 0xf3e1a18c8085fb))))) (q (q (q (q (w 0x20044ae896d0691 0xbf411c839f117e 0x200467e84d68693 0xd2443c88a7049e) (w 0x128a127c23905fa 0x14cc25382fd8022 0x273c16f86350fa2 0x330457d830508d6)) (q (w 0xffc1f8886b05be 0x255c02c80a68693 0x11dc425880703de 0x100426a834906e6) (w 0x1c1464683f107fe 0x93c43089630472 0x93c4308c8d0fb6 0x14bc10285108693))) (q (q (w 0x190450a87d1048e 0x136c25484f50c8e 0x16ec26a837308ee 0x24744b6839b0102) (w 0xd241b4837710ea 0xf4c3828c8d12c6 0xd2611c824f10c2 0x1ef451c846b100d)) (q (w 0xb0c1f089250caa 0x1024435835f06e6 0xd2411c83f107fe 0x93c4308c8d0e0a) (w 0x93c64688610fb6 0xd241be83388693 0x29e219cc24f191a 0xce40fb87ff0236)))) (q (q (q (w 0xe6c2dd83730952 0xda41bb88750ae6 0x218464687050692 0x14ba11cc239049e) (w 0x28543e8824916ea 0x2a34040866f0cd6 0x8e421682d907da 0xcec28c89b708a6)) (q (w 0x93c4b88548849f 0x266c216847b136e 0x10fc160896d0676 0x93e1ea8239087a) (w 0x199442488ff15b1 0x23a44698205041e 0x2042e8846b0a02 0xfb41c2841d083e))) (q (q (w 0x25b4229842d07d2 0xcec28c843f07aa 0xb0412782db0472 0x10f421f83d51336) (w 0x11643ed424f8472 0x14ba127c239049e 0x285432a824713da 0x11ac249862f0f7a)) (q (w 0xb642a488070952 0x25b416087ad0586 0x2584040843d08a6 0xe7c45f8239087e) (w 0xbdc1604339849e 0xce41cf88bf12da 0x8e421e843f049e 0x93c22d8238849f))))))) (q (q (q (q (q (q (w 0x1b3c22886c0849f 0xbde12782390882 0x164c32b84db1511 0x11e42548ad10a5e) (w 0x21dc43c842d1296 0xce61278239119a 0x127426d84a711e5 0xb544d9847b0b26)) (q (w 0x21dc21688cd0672 0x229c160887910d2 0x93c11c843d087e 0xcee22c82388673) (w 0x201c235828f11c9 0xb541af8305083a 0xb0443c8869085a 0xbdc21e843f114e))) (q (q (w 0x93c43b84db0672 0xb5c43c42d58472 0x10f421f88a70582 0x10741af824f0472) (w 0x164c16a8477100e 0x8e44538869087a 0xb56127833910f2 0x10f416a831d1219)) (q (w 0x93c43c8239114e 0x323419d87da849f 0x174216ac24f10c2 0xbde41d880715d6) (w 0x5140f788b10929 0x10043ed43398952 0x115c1bd89748677 0x218411c82d506ee)))) (q (q (q (w 0x8e61278705191a 0x1e8c36b83cd0f49 0x2c643ef8a6a849f 0x150c4528c2485ab) (w 0x30464d434989f2 0x22b4147875306bf 0x7dc4ee43738472 0x2f1c5e585c506de)) (q (w 0x19fa1e6c87d053a 0xf5608b83d38232 0x1b2220fc373079a 0x25425e811b1566) (w 0x1a0435086d906de 0x113611c86dd0d9a 0x25425e8a451711 0x22343e88a791402))) (q (q (w 0x170c1b781f70d7e 0x2f1c5e58bc90b82 0x11ec11c887d053a 0xdcc20f83d507e2) (w 0x25a21eac3f1089a 0xf5405e80ff07c6 0x2bec31b40ff8472 0x1db434b83e106de)) (q (w 0xfc407f896d138e 0x291412740ff88f6 0x170c3e889250a66 0x25451843d5853a) (w 0x3fc228c239089b 0x2f45d88a6481ff 0xe7c45f83bf0182 0xb5207fc23901fe))))) (q (q (q (q (w 0x11442724453822e 0x197c2e48b5908af 0xfc43ef853109ab 0xbf408144d7931a) (w 0xbf611c809505ca 0x13a63e88533094e 0x2d6446d85c31216 0x11941f884e503ee)) (q (w 0x119407f8451131a 0xd140d7803081ff 0x2974364403189a6 0x11e2288c6dd0b6e) (w 0xa741ea85c309d2 0xf561f8851106e6 0x107c340811b0d41 0x2f418d803109b2))) (q (q (w 0xf54228823912b2 0x25641cf80c1017a 0xf5611c83f112ba 0x197c04f89130e95) (w 0x14c464d8095097a 0x30b46238b8d02f2 0x4cc246813718a6 0xf544b68139090e)) (q (w 0x119403382a307e2 0x242a07fc0ff0472 0x14cc49284a705fa 0x263423284d507e2) (w 0x112c3c540ff81fe 0xf5652f84db05fb 0x3fa17ec2fd0ee1 0x2f241e640ff88b2)))) (q (q (q (w 0x484083828f10fa 0x1474608441f8472 0x12c4298818509f2 0x29e43e888c10966) (w 0x2d641b785c30b8a 0x1e7434f877503ee 0x1eac3d487110eca 0x8e40908107083e)) (q (w 0x11bc54c87a6830b 0xc9c2bf85f109b6 0x120429584a91122 0x146462684f48903) (w 0x120225ec52f1792 0x136c27084818ec2 0x230425e852b064e 0x170c2e288d30fa2))) (q (q (w 0xf1c4e4828f0b7e 0x82412244d5880a 0x137c09e85d5025a 0x12cc27c849f09ba) (w 0x169c46084a71842 0xdbc2df85c514f2 0x1a7c3ba81f716b2 0x1ea438887650f3a)) (q (w 0xfe41fd84d50f56 0x8e40908107030a 0x1464193418588f6 0x1af426ac4db051e) (w 0x41c0c286bb0d7e 0x2d641b7855c830b 0x1a0435086d903ee 0x109a26fc6dd0d9a)))))) (q (q (q (q (q (w 0xe7c4d680f981f2 0x47c09084df030a 0x8e403384690546 0x45c35b418581fe) (w 0xa3c62288df09d3 0x1e7c36a8c530a23 0x11041608487091a 0x614216843f087a)) (q (w 0x2f1c1668bca830b 0x41c1e683270a56 0xc21e6c2390242 0x3e41f540318636) (w 0x290c67840f98472 0x121c09981370912 0x136401882c10272 0x17143e888c1079a))) (q (q (w 0x41c14789c90b86 0x3e41cc8121023e 0x3fc0c2823908d2 0x256406086c88063) (w 0x1b5436d82c10a0a 0x47c03382a30062 0x11a407c83990472 0x1d4a018c0ff030a)) (q (w 0x256404f80c1125e 0x1e7c3d586dd0582 0x41c03382a30062 0x3e41cc8239023e) (w 0xe7c07f818508d2 0xc607f846901f2 0xb043cf85110da9 0x10fc21e84411542)))) (q (q (q (w 0xc607f8031085a 0x1e342f482090229 0x10cc25987590e0e 0x150429783f907f6) (w 0x223414787df05aa 0x27242e187d10b82 0x3e658c80671316 0x8c408ac47515dd)) (q (w 0x8a403d890b0a52 0x1c1c2978b150952 0x10cc21a85370eb2 0x2e84485407b9632) (w 0x12e40b18adb027a 0x18840af801d08e6 0x1ed41fd8ceb0bd2 0x1d543818b150a66))) (q (q (w 0x1f440fb80671316 0x13f41ea84db0906 0x2c520afc5230a42 0x112c16687590e0e) (w 0x57e290852302be 0x12a415d8a871215 0x57c2a0852f00f6 0xd2426c83d501f2)) (q (w 0x1ef444687d11182 0x16fc2e085c30b8a 0x139414789c903ee 0x47c0908b33131a) (w 0x2c6411c8469020e 0x263203dc03101fe 0x17244e480f9822e 0x57e14789450cde))))) (q (q (q (q (w 0x3e63ef80f911bd 0x2ccc216815f05f9 0x261c58c807b0f96 0x31464d415f8062) (w 0x29c1a08899030b 0xe6c57583390582 0x11ac23a8a1b1216 0x262c11c845f05ee)) (q (w 0x1f2c07f8b1900ce 0x57c018898700f6 0x1f2c599828f01f2 0x261c58c807b085a) (w 0xe744e340318062 0x7dc2d9407b8576 0xc4c357899f01f3 0x113c11c81070242))) (q (q (w 0x3fc201846881ff 0x44c9899512ee 0x26544bb807b0062 0x4520afc0311326) (w 0x21f443f8a9d0a2e 0xa3c04483f703ee 0x48436686af133e 0x113c11c8107023e)) (q (w 0x2245a18742822b 0x143c35780c1040a 0x100c1ce83c1084e 0x264c4ca89770472) (w 0x2f464d4231889e 0x11a411886cd05ab 0x4151844f022a 0x25dc11c806702be)))) (q (q (q (w 0x57e0188993132a 0x8c6000844f0ee9 0x1aba0afc03102be 0x41c43e831387ee) (w 0x304139827b1936 0x248c4908743040a 0x113c3b98bc70eea 0x264c0af80010546)) (q (w 0xc611c80670062 0x1a020afc85f0d31 0x2a7a19cc1170236 0x27221fcc8270102) (w 0x217c3c64403820e 0x16dc28c8bcb0f4e 0x136c25488f28a0b 0x237c14786d90dae))) (q (q (w 0xb8459145118a0a 0x29434b452b8472 0x8e408381210d6e 0x57c36b40a588fa) (w 0x208a0afc7890f4a 0xa8c0a281ef07f2 0x14421fcc0670472 0x1f5434045118866)) (q (w 0x23c432f828f0b92 0x141626d85050a5e 0x2d6459187b70b7d 0x1afc34f872908da) (w 0x12a41fc85050f56 0x1e2a0afc23902be 0x57c36c87a90a22 0xc423287da82bf)))))))) (q (q (q (q (q (w 0x14165ae823887f3 0x141423b86e11231 0xfe411c80310fb6 0x152619c815e8a23) (w 0x8e4080856506c5 0x159402885488acb 0x8e423487cb0842 0x11ec018816907f2)) (q (w 0xf4c35045738a22 0x57e2a4815f07a7 0x15262988ce30a65 0x1aec35f884b0d71) (w 0x1a645a986868b27 0x57c651859316b2 0x20320afc2390f5e 0xffc11c810307ca))) (q (q (w 0x1724461815e8b27 0x5a42a4865f0caa 0x14ac2c9805108f6 0xc4288857307e2) (w 0x22fa0afc3f90472 0x1fca288c7db07c2 0x260428889731996 0xaf43cf8b7115c6)) (q (w 0x57e01883f902be 0xf94594840d0069 0x8e4090805106ca 0xffc204890c87cb) (w 0x57e018815f0fb6 0x1a5c32f85c916b1 0x1adc5b883e5124a 0xfc40af8137057a)))) (q (q (q (w 0xc20afc0310fb6 0x11b454d43e58fb6 0x1e6c6228655075e 0x2b4c678897f0fe6) (w 0x1e7c3008c5312f2 0x4dc15e848916e2 0x4e42438133091a 0xd1c20284550b4a)) (q (w 0xfe611c80e3078e 0x25dc1f282e91151 0x57e018815f07f2 0x7600e814302c5) (w 0x8e421480fb06c5 0x58e5ae847681f7 0xe744d880c11691 0x96a1f2c23900ce))) (q (q (w 0x41404f80c11212 0x15c1b280170032 0xb040b183e516ba 0x48407d831d062e) (w 0x9644bb8107023e 0x8e4018815f0002 0x96e018823912ca 0xd921f2c5050061)) (q (w 0x22fc21180570fe2 0x11b41e443f98472 0xfe43cd8c450fe6 0xf943c98a210952) (w 0xaf43cf86010f2e 0x412c825b090e 0x1e32018c03102be 0x199a0afc7730896))))) (q (q (q (q (w 0x264c200823905b2 0x2541b0425b8062 0xd8615c82b50472 0x14bc1a4801d0cd1) (w 0x1f4446087550e06 0x170c2e288a5111a 0xa3c3da81f70b82 0x2ccc4c684e51392)) (q (w 0x8e4083811f0242 0x7625480671316 0x11e447985d107a9 0x10b418f83610fbe) (w 0x242c254801d08d2 0xb9c15a8b1904b6 0x7601889930802 0x964018833b0001))) (q (q (w 0x7dc459401d803a 0xcee04a823884b7 0x7415c82b50992 0x3fc00043498062) (w 0x408a82a281ff 0x1b3208ac23900ce 0x3fa1b0c6cf089e 0x29fc1a48231022a)) (q (w 0x295454e40ff8692 0x22408d81f7168a 0xd208ac44f0d5e 0x2f4032806b036a) (w 0x4544cf8c9b0092 0x14ca01ac2ff05e6 0x22343e88543162a 0x148429185c10b86)))) (q (q (w 0xfdc08b887d1392 0x113c3aa87030842 0x11041b083730002 0xd2411880ff085a) (w 0xd41514115803a 0x454234853b0002 0xc415a823900ce 0xd607f8349003a)) (w 0x3fe3c0844f0ee5 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(2,1805979736741134346),(14,14631436383),(24,13960282207),(26,13960331359),(35,193138595101796551330933891082),(51,1499231),(52,1067481765285863566),(60,1914089222441812010),(61,8966171583096624423118),(62,10183021592041931055122),(63,66498742345067554189582476),(82,69216943488453898792517710),(83,133604085973038),(85,170157800717126471842226497721177003540511),(87,117570471175457090184601610),(92,222849156487367541195838472202),(101,11677712430),(109,66498447071048940483936400),(111,1058466322915647630),(116,1053956124741918895),(118,252569993078376515249381892130),(124,463918592522657809),(125,66499000689571424896295007),(127,1089988771393192031),(132,86871888756769),(133,3948013102772724670481),(135,8486484108109022879815),(150,14905419600110310195234),(163,1657384043480326221),(164,1324114368627277863),(165,411078048925814595148352666896638757109794),(166,824254950418817166),(167,96768768680078),(168,100617059295386),(170,8929264587446643253417),(175,1089990970416447583),(177,1053967121334788255),(180,127008761372879),(182,62870562861605474578579596),(190,264949393987766175309473579026),(194,981886984086872220),(195,13355924648406880313355),(196,19949416053143706691321866),(197,563008783870836778),(198,10994736881380184383498),(201,1062978719843836077),(203,6862891425689085116448),(205,127008761110703),(206,558502984481636384),(207,222109000056931),(216,113813010899089),(220,1094498966547349654),(222,1941645),(225,37782400260703023943385119),(233,7674777890848593273003),(235,96218677321873),(237,792729752825872427),(255,11879694480),(256,121506706440334),(266,100617260679191),(267,282280554095039643588122443794),(268,11289920815357093109778),(274,8929070911221921120426),(280,117661569613919),(282,103915862720668),(283,27506272499040244306853919),(284,1294431),(288,16443408573),(295,8929260045358470987808),(300,14630510679),(301,56630217801745),(309,423370803921633306),(322,3948026603128125538351),(330,8929278094399113904282),(331,133055471337683),(337,12215115830),(345,127007553347729),(358,202317119479825),(359,1468229558850879559),(360,6775131975356348764950071230414920),(362,120407261962397),(366,1094498968896454834),(372,8412701705241391390923),(378,1094502817254269129),(379,8966176091094768132296),(380,1094495120404390089),(382,1053962173397418079),(388,7017998479299053705295269300813850),(392,12765628834200420605963),(393,113255671062606),(394,6775141880085588885621298107613254),(403,563013732343971872),(408,1630361895557636173),(411,129207784546474),(412,85771570913305),(413,14429642847),(417,86867257516055),(420,14430109791),(421,14698537165),(422,70730683775565250262589585),(425,355801964828901393),(431,120409073909919),(432,963883580424708124),(441,8080394565993445695517),(453,4243215057748501389391),(456,599233709292125307270466224332),(457,226507784413232),(458,12470512451469814947858),(459,12470512453668838203410),(474,563001634427625504),(477,133605831123122),(479,8412701705241055789210),(481,1094477526137757862),(482,133605830852786),(486,911197016526910274025892339772),(487,963870386419064855),(489,85771570913304),(513,175932665995293),(520,175930249535535),(527,599233708775355215492091150365),(528,14831837208),(548,827014676888993628745944915982),(550,118208238706833),(552,118208238592095),(553,73148055794894958380687385),(555,8043748803317685018640),(567,194620672491619),(568,194621209362531),(569,194621209395299),(571,15705358563),(572,16242229475),(573,16242262243),(576,276888977997588225757088082248905799671024161321877536),(588,13208332681419566997542),(589,122406174417886809864421391),(599,8966158060200966676649),(602,15638249672),(603,15638249640),(604,15638003880),(606,931042139647288599855804424296),(618,563013182520819741),(619,73148055844500532899348575),(623,1053955572972519452),(626,981897978128883728),(627,100616052662417),(628,15368200221),(629,15906472108),(630,788217906391629969),(632,129206173704365),(642,127007553347679),(658,13873626950668336824372),(659,102260554784826),(660,16443408564),(666,206715971493976),(674,3539038),(675,1751936541212688394),(677,1769950939722170378),(678,113811266068646),(679,14315123789751604543522),(680,2312442300355490579888528234397714),(681,1823994135250616330),(682,1842008533760098314),(683,15089887040847405711394),(684,86869271273502),(685,1896072624640409638),(686,1445724207043969072),(687,3514655),(688,3547451),(689,111829881547431942942285874),(690,70730314845198919027245151),(692,1540348726613663766),(694,3383583),(695,2842911),(696,247607957310063223078939590666),(698,3547423),(699,14499591230488700059682),(700,4243233078744483184682),(701,30226318708691662164000839),(702,963869287847886934),(703,3187043),(704,133606032556210),(705,3186983),(708,3187015),(709,3186987),(710,6862891425134899626010),(712,3350827),(716,2482270),(718,3547439),(719,15638077608),(721,34456821090472030252523530),(723,3383607),(725,16624574905800796888285198),(727,2810167),(730,423371354281492506),(732,6973711533059362496566),(733,1040450275608510671),(734,10551929453568162258970),(739,19260637216),(740,3547457),(741,8707921672962785788108),(742,1058466323251216591),(743,14647165200672710262850),(744,129207784677578),(745,3318091),(746,14942313105852063088706),(747,15052993570294320398402),(748,3318109),(749,1842027226665984034),(750,396364600662482975),(752,1612345298024587311),(753,599233709697994210938191503560),(754,14942313108601580388418),(755,13651113095330943262770),(756,309517956149306867213540851746),(757,3514703),(761,2150183021712667094620374800023562),(762,247616723276773655335487995922),(764,12765845008632473411666),(765,1094503917571113162),(766,3449175),(768,1058470171944542412),(771,93702598165046504173453352),(772,309517352055422027111600873532),(773,8929264583050610270409),(775,3514715),(778,86441664338046867269173273),(780,117112015798416),(781,127008090284191),(782,1396163716932059167),(783,1040451374918820039),(786,3800470675931806425105),(787,51680335159311),(788,12349530290),(789,10551893412126692425745),(790,127007485984943),(792,927827293534535741),(793,3416427),(797,175925820129309),(799,108202661326189092844003375),(802,14955417426364607916704153666395979791),(804,8634067138824709480654),(805,2914855805465093472273),(806,3449203),(807,96218677297201),(809,481935743771099215),(813,1053945129088696474),(816,2629726),(817,563008783602286640),(819,118761685827743),(820,37783248892002355976142882),(822,1058448728514674833),(824,10551947470165694996502),(825,8966176092744169619654),(826,118761685852319),(827,127007486197935),(828,3473502),(829,1914156850392956976),(830,113811735707807),(893,8375664079363223412878),(906,1089990971021205705),(908,118761685901462),(909,788225053955334286),(911,68915671633582329186009230),(913,113254932422687),(914,8412557569709665771688),(957,1751956333227474983),(961,842269349196734606),(982,1094495120471548102),(983,11678122033),(984,196819561537603),(985,196819561537571),(988,14942272563556993196059),(989,11142049619144025038865),(990,3383655),(991,3837386691973302583334),(992,2629919),(994,1364647868610920486),(995,51681073430560),(996,247615514018881117783834509330),(997,125359158263965),(999,102816283074587),(1000,3449209),(1001,4612212995665527406632),(1003,1094503917638443206),(1004,118761685827727),(1005,118761685909711),(1006,3383599),(1007,1089990970416472159),(1008,3506270),(1009,2842718),(1010,7600878300365559554063),(1011,423355959239426062),(1012,6308626464),(1013,3383390),(1014,6980091992),(1015,468422193693638681),(1018,4612203977468472123440),(1019,3481959),(1020,63778587394136),(1022,127558851551271),(1024,1058466873409683663),(1025,7785480286),(1026,1040456873416392902),(1027,133605831114962),(1028,1094495670428688586),(1029,1026940026280878283),(1030,8412692695292820635790),(1031,109414243783225349371682914),(1032,468426043595022353),(1033,56631157719088),(1034,27649245216),(1035,109412145684622),(1036,1058448728514674830),(1037,1058459724436398255),(1038,11142297321521979711530),(1039,101167352111254),(1040,1094478076094898346),(1041,21475221536),(1042,7785398360),(1044,8670739917045080899614),(1045,10551947470165694996494),(1046,12322888959833724805134),(1047,1040440377856114857),(1048,11142315338119512449038),(1049,127558852591791),(1050,113812742217870),(1051,87421241925774),(1052,968374535870169230),(1053,133605831188693),(1054,175930249535536),(1055,247615514129579597174357114890),(1056,1711436585125765173),(1057,202317387653161),(1058,118211527385238),(1059,63778923020336),(1062,2629947),(1063,8523422700980246069390),(1064,247613398288011824690650169360),(1065,1044962122311065775),(1066,932341340871843994),(1067,86441406191725022686732313),(1068,3481935),(1069,3449143),(1070,51681073422368),(1073,3383643),(1074,3416379),(1076,1026942225773895887),(1077,1040449725382910154),(1078,3440734),(1080,12322906976431257542726),(1081,3481903),(1082,125358554357967),(1085,102816485294234),(1086,63777580482592),(1087,270246217567698966),(1088,270246216762392598),(1089,777500098112323837167787278395),(1090,1053910488633172043),(1091,118761685852310),(1092,3800452647788931833870),(1093,1040432131183337622),(1094,3416445),(1095,932341891634380959),(1096,14315123807345938333762),(1097,98967590600828),(1098,16309330098),(1099,986391133402873998),(1100,1062978718233223343),(1101,932341340804694166),(1102,103366643630131),(1103,1094504467595583658),(1104,3383631),(1105,3416411),(1109,1040432130981970062),(1110,10469482555),(1111,563001633689305117),(1112,197370726645808),(1114,128653330300989),(1115,196819494158374),(1116,3468204076233776087054),(1117,8633787858466026315806),(1118,8929278060856559296542),(1119,16309330130),(1120,3481969),(1121,3383659),(1122,1040455773233799369),(1123,127007553347726),(1124,133605831155925),(1125,8634058125027915120782),(1127,8670987648569557074094),(1128,15369650290),(1129,3383667),(1130,4612203977468472123409),(1131,118211460325521),(1132,1053962723422486682),(1135,563013731270230048),(1136,563013731270000669),(1137,8486484158686758821927),(1139,309520072913346972265690579024),(1141,103366643761203),(1142,16617114724944771795730637837180223498),(1143,102816753819802),(1146,1053962165746786371),(1147,2213875028714173235226),(1148,270248416590954522),(1149,247613398103517356855681761290),(1150,3652689537967054798858),(1152,3416435),(1154,114363102060686),(1155,1666400589322010674),(1156,1053944579131490446),(1157,1035947774887903327),(1159,562982391833165850),(1160,990912328639144095),(1162,13208332681418425950255),(1163,14905419600110645772322),(1164,113810192195734),(1165,3837386676579804241942),(1166,8966144558749409992854),(1167,1058466322848465038),(1169,4612203984617176784951),(1170,25233776728),(1171,806196014372839450),(1173,1058448728581857422),(1174,32342234076958386618097693),(1176,13651108582383788974135),(1177,3481963),(1178,25233760344),(1179,103915594293390),(1180,96218677321870),(1181,11585073225236054728730),(1182,32644945066126123295170586),(1183,8043744286519219970071),(1184,16617195854582279560451134474103775242),(1185,113257550340174),(1186,1711436585058926652),(1187,102816283074603),(1188,113812742348942),(1190,563008784205996064),(1192,1657393389530382384),(1193,3449191),(1194,66499000725604620499034319),(1195,8412692696942356586638),(1196,129207314784410),(1197,1026942225773961431),(1199,14430126247),(1205,99517681959056),(1206,125358889951436),(1207,118211594543254),(1208,7932662964877628596316),(1211,125359158419656),(1212,1053941280395296874),(1213,206715971362841),(1214,1693422187086274585),(1217,1914089222441615402),(1218,932356186829086879),(1219,125908712800351),(1220,355810211233259542),(1221,981897980679020598),(1222,119860592631832),(1223,15533252941954410799142),(1224,1094477526070509718),(1225,119861130412127),(1226,125908444364895),(1227,1094477526070542490),(1228,21475328041),(1230,1053959974374162527),(1231,963883579619401744),(1232,963883581632667694),(1233,56524034363536096271450254),(1235,409871001766641678),(1236,927840490828922958),(1237,87421510361230),(1239,2941275),(1240,1094498968963555482),(1242,12766097270135124099163),(1244,10551929440923711389721),(1245,1094498968359362743),(1246,68727195025496),(1247,423388948615282714),(1248,7708107968795399030618547114442786),(1249,4612154436773059362848),(1250,127007620407462),(1251,8634067138824709456076),(1252,175930249314333),(1253,986391685037965471),(1254,66498483964537087903039633),(1255,1630371791766306890),(1256,6308618272),(1257,104576695564619044209549341),(1258,8117522243524672831628),(1259,8966135553199758074039),(1260,936845490254913676),(1261,1711489362825142332),(1263,6912983128),(1264,24696946729),(1265,1089973376687325334),(1266,1099011914909311159),(1267,175930249486368),(1268,100615985512590),(1269,134156727762995),(1271,102815746965565),(1272,1040455771018805398),(1273,3468397745861227175958),(1274,3407966),(1275,3121246),(1276,563013732344250460),(1277,1089998115900416159),(1278,1058471270986408136),(1279,4243174508307478405146),(1281,1058448728716075162),(1283,3468402267056396263453),(1284,32040297801471359153487882),(1285,87421510402081),(1286,3514711),(1287,23019192408),(1289,238052656283677),(1290,3547447),(1291,51680737902614),(1292,423386197420032025),(1293,14497276114),(1294,1094503917369909463),(1295,423371354281426970),(1296,13960339658),(1297,1612380482799722594),(1298,12765561280205473407007),(1299,1526756559844163594),(1300,1950088878576943126),(1301,127008761110694),(1302,13356171447),(1303,8966176092744169717970),(1305,96768768598161),(1306,563008784273490000),(1307,118761684787223),(1308,196819494387782),(1309,824256049930616982),(1310,127008090284215),(1311,109413689344166),(1312,98416424894519),(1315,128658095661223),(1316,127008761307311),(1317,14430150866),(1318,601692660903777071975251804186),(1319,108202698242195238399959087),(1321,15089999657227509891106),(1323,127006881423399),(1324,127000640020519),(1325,423355959239458838),(1326,563013731001786400),(1327,1053955570891857998),(1329,6308724768),(1330,118208238706830),(1331,175930249535520),(1332,113813010702478),(1334,1657393389530579024),(1335,12618090910408166268998),(1336,120960976511003),(1338,111829881506892948957519927),(1339,8486430115490425069607),(1340,57179973746720),(1342,103366642786331),(1344,127558852821031),(1345,1657393389329047629),(1346,2744641),(1349,25233883177),(1350,1711436585595920476),(1351,8929206035155875651785),(1352,1666456668710273139),(1353,1094504467595583690),(1354,21476384800),(1355,12322848430735546228806),(1356,916177787583101432530488442964),(1358,8486430067662273249312),(1360,133605361385687),(1361,69823878770938177635631308),(1362,986391133470056598),(1363,127008761258150),(1364,73450951463264434129682638),(1365,127008090284182),(1366,1089973926376063130),(1367,981897980947456058),(1368,1026919682966642856),(1369,4612167947571941343249),(1370,175930249535529),(1371,51509653890049695051188111275354030114),(1372,14021219025409400537148),(1373,247605539200129040543652315146),(1374,522480785271013458),(1375,28412671562697808095133713),(1376,108203104088588605979025455),(1377,96768768655505),(1378,1094478076094898330),(1379,1914087023150121030),(1380,9003105606939157643476),(1381,133603213639863),(1382,10671595674),(1383,1360181098931675150),(1385,1044962122311327951),(1386,1058470170803519662),(1387,1040445877025063113),(1388,1711436585595797564),(1390,10551929453568162258958),(1392,1058460275534569670),(1394,86441553801713007995387935),(1395,113812741644303),(1396,12617969311018801094687),(1397,1026942225236975816),(1398,163425616602537183590800834570),(1401,127008761307319),(1402,127558852665510),(1403,127558852665527),(1404,1089990971020722319),(1405,127008761389254),(1406,118761685827751),(1407,114363102470286),(1408,12618090910408166268950),(1409,563013181245980704),(1410,8357145076112252484184859155595298),(1411,117659958239255),(1412,423370803787333661),(1413,117659958714422),(1414,61057653792546199668441134),(1415,11812593815),(1416,1026938926433222798),(1417,1058449279075868826),(1418,37782953726089375183700002),(1419,8966176092744169758924),(1420,119860592869471),(1421,1693479915943034934),(1422,109413152407694),(1423,87421711761550),(1424,102815008792718),(1425,936862535235526815),(1426,8670987648019868377263),(1427,1693479916211699770),(1428,7674741838959682371724),(1429,86446239720618523787264014),(1430,56630754795552),(1431,972895727750733974),(1432,1040428282691272873),(1433,981897978934190108),(1434,127008761233447),(1435,13651113095330338922551),(1436,24763432977),(1439,8966144560948835467414),(1440,7600896314764337471503),(1441,2176963526166969524246),(1442,247724370334842902),(1443,8412701699742960402574),(1444,1094498968359354550),(1445,8634058125027579388063),(1446,1058470169796755610),(1447,8966135553749580988598),(1448,1040432681274695830),(1450,1441184319573041169),(1451,8412701704141611344079),(1452,21475041297),(1453,1058472920723611807),(1454,127007553347743),(1455,1040450824424702118),(1457,8523422700980582056135),(1458,166029410254886),(1459,1044962122311188519),(1461,1878064824006098994),(1462,423364756406353958),(1463,1396179110363324454),(1465,563001634427650090),(1467,15503999119),(1468,206716575572072),(1470,127008760971415),(1471,21476155440),(1473,133055739773139),(1475,3209981193195796766737),(1478,1089970077414260850),(1479,119852807954519),(1480,1040450824827379878),(1481,96218006151318),(1483,4243016879569727856662),(1484,11812593834),(1485,981883686357368922),(1486,810742502202261534),(1487,1094503917571063974),(1488,1094503917638443174),(1489,102816753819818),(1490,101716571013289),(1491,127008760971335),(1492,121510666354899),(1493,837765749569536142),(1494,842269349196808334),(1497,833266548525547670),(1498,1040455770481934478),(1499,247606446115881703097323814922),(1500,6774904225824438227951665614864398),(1502,118209782366383),(1503,118209245347999),(1504,100617059385486),(1505,102816753729704),(1506,986391685037899935),(1509,133050571595792),(1510,7600878270131204579382),(1511,8486321992267675230262),(1512,53199082463666751791022216),(1513,247615514129579598823826194466),(1514,91819959640206),(1515,1892581),(1516,121510666248348),(1517,1053929182612791326),(1518,127005405601934),(1519,810742502202146832),(1520,96768768680081),(1521,56523923687580201645121566),(1522,125358554357905),(1523,202317388111920),(1524,202317388111919),(1525,128656685768782),(1526,8043492043707663343646),(1527,12765628834750780792858),(1528,990912328639144093),(1529,15638143144),(1531,14020579451587936239676),(1532,170435509936178),(1533,1058472916629209118),(1534,1094477526070509711),(1535,128104850071694),(1536,133605831155922),(1538,837701420219359255),(1539,837769590141607959),(1540,1058466322848276625),(1542,13208386729564038815782),(1543,8670996655768945770638),(1545,981886981669904411),(1546,96768767614991),(1547,224308023345251),(1548,8671001163217602461900),(1549,1035941172315086919),(1550,12349530255),(1551,127008760987814),(1552,15436054633),(1553,8707921672960638042284),(1556,96217938968721),(1557,114363102257303),(1559,133056342933609),(1560,128658296356969),(1562,13355924648408021327914),(1563,129205167063215),(1564,1094498966815842487),(1565,13651113095330339184727),(1566,86867391995934),(1567,1026942225639727261),(1569,15368888435),(1571,1089970077414260853),(1572,124806650757288),(1573,8412557571359201657000),(1576,25233883239),(1577,1099011914909573335),(1578,990912328102273181),(1579,68915671624569631903293594),(1580,5801308944721869864786460504481814),(1582,247613398103517356856889974818),(1583,113811198918822),(1585,1053944575707963435),(1586,936862535504175246),(1587,1878064824006230066),(1588,129207784317098),(1590,120410617364555),(1592,563013181648896060),(1593,8486430102296889712670),(1594,129207314809039),(1596,1040418382992457758),(1597,62476251390326538038186455142729318434),(1598,1049452525919731854),(1599,1396179110363324438),(1601,79170810601488),(1602,1711436585058926621),(1603,8486484121854260568154),(1604,1099011914171326642),(1605,117651435413527),(1607,963872585442344983),(1608,1878060425422651434),(1609,1035926881885814886),(1610,896331460222980056011221336171),(1611,1396163716931960863),(1612,73450729890642175456633005),(1613,10738720922),(1614,175925887361056),(1615,175925887229977),(1616,8412557571909225906326),(1617,12550660253),(1619,117660227149882),(1620,1441280530733031472),(1621,13356005718149585920047),(1622,126454441230369),(1623,4612167955269865046033),(1625,7895918079570966880271),(1626,133605830910135),(1627,226506643922991),(1628,13873608936818911715376),(1630,1040450275608486038),(1631,129207784399023),(1633,8966171588592034848951),(1634,1396146124410445865),(1635,102815075917981),(1638,810742502202245148),(1639,133605361377423),(1640,133605830336563),(1641,100617260679327),(1642,702629717698109467),(1643,133056342769752),(1644,981863889644036127),(1646,6937153602757642903437406078885910),(1647,12322888959833657188366),(1648,1067482319471222954),(1650,1040455771018879144),(1651,126458199326809),(1652,7852679192),(1655,6937183316948720518830955654995990),(1657,1053910490243981411),(1658,133605160050901),(1659,51680200884241),(1660,203417369329699),(1661,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539051 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df208ac35f0471 0x3e436b42ff953a 0x47c083828f0d9e 0x47c14786810472) (w 0x6721e4c2390242 0x67634f87a503ee 0xf2443f8cd110f9 0x4083808907ee)) (q (w 0xf5603382390546 0x253416b8b230d4d 0xd241ea86bb0d72 0x3ec18e8163020e) (w 0xc400e845f16ba 0x6720b1c239006a 0x67611c8121020e 0xd240008b5d02c6))) (q (q (w 0xd20b1c239006a 0x3e45e542d78a0a 0xfdc1e4887d049e 0x8e4090811f020e) (w 0x93e147832681f3 0x1aec35e84d50d41 0x8e408f810701f2 0xc740b182d7033a)) (q (w 0x74000845f01f6 0x159207cc349006a 0x3e401a823900ae 0x7601a801d18ea) (w 0x11a417980571019 0xc415c82b70472 0x7600e80f9006a 0x1cba018cb630f59)))) (q (q (q (w 0xd60338731089e 0x3e6357844f0d61 0x3ee11c82e10ccd 0x58e00e836904b5) (w 0x2d620cec45b0039 0x139412dc1f70aba 0xda411c8121131a 0xda412d42d7803a)) (q (w 0x45c127425b803a 0x264c12d8456849f 0xbf458c82d7131a 0xbf630d823885af) (w 0x1e82193c33b1325 0x29e4610825b02c6 0xcee00e836903ee 0x3ea1a4c4670039))) (q (q (w 0xb5c00e837712da 0x1e7c12d86968793 0xb5c1be83c90f2e 0x25448e43c9803a) (w 0xf2435b801d0472 0x46c19d43d585ae 0x25c420388e68677 0x1aec35e84a90a32)) (q (w 0xda435f86b90d66 0xf2400e847b02d2 0x96400082d707aa 0x741b4862485af) (w 0xda459c89508793 0x19221eac1f7003a 0x7417c839f12ee 0x25459742f985ae))))) (q (q (q (q (w 0x1e9c559875087cb 0x10d424043f98d3a 0x2b6425884e109b6 0x101425e841f079a) (w 0x137c147810705ae 0xfe411c8121023e 0x234c083801d06d2 0x1f442e0888d0b7e)) (q (w 0x100c2e288c10b86 0x8e4090811f09be 0x10a41998320879b 0x11741e680c107f3) (w 0xf1c16b801d0472 0x1e9c12d86bc879b 0x7dc34544078d3a 0x230429f89510506))) (q (q (w 0x14c432b865d111a 0x136c00e83690a32 0x101c28c88e08813 0x2f94210833909be) (w 0x74216843d0882 0x1aaa206c2f905ae 0x107e0fb825b0fea 0x93c64d80bd0d01)) (q (w 0x136c28c841f0cfe 0x107e03382390546 0x1cec34d88d50e9d 0x107e16b841f00ce) (w 0xfe616b83f90039 0x107a21ac1191565 0x2f9420383f90182 0x103432483850732)))) (q (q (q (w 0xf3416b801d0472 0x2d9c19d43cd85f2 0xdcc04084211102 0xbc4422869f0232) (w 0x25dc5f286dd05f6 0x7422e843d0882 0xdce033873f05ae 0x163408c8be50d3d)) (q (w 0xe6404f80bd0dba 0x1d4c107864907f2 0x1eac16b801d0472 0x11ec1b980670e7e) (w 0xfe2206c2f9079a 0x8e41b9840d0182 0xf3417c847b05ae 0x8e4090845085f3))) (q (q (w 0xbe415c82bd0706 0x21a400e42b9803a 0x25b41cc895485f3 0x741bd83770582) (w 0xbe615c82d705f2 0xf24390805b14c9 0x2b4c3c9846d014a 0x1e5c34b8c53171a)) (q (w 0x123409b84890e6e 0xbe409c84870266 0x19c15c834706fa 0xf1c16b801d0472) (w 0xae64918742814b 0x1ec5f28435133d 0x741b4892301fe 0x26544ce803505ae)))))) (q (q (q (q (q (w 0xd842278743014a 0xfe406080bd0002 0x2940ce82d70472 0x246217cc0a50462) (w 0x60c0538c5f002a 0x741bd823902f2 0x1024491874e86e7 0x7417c837d080e)) (q (w 0xf521e4c0a50002 0xf3633f86a10232 0xce43458373121d 0x27c05e83cd04b6) (w 0x741be839d084e 0x96c35b43738472 0xddc1b982c10d2e 0xdce00e837b06fa))) (q (q (w 0x2e1c253813d15e9 0x7dc19d811b1386 0xdcc34d874f0d76 0x741be83690692) (w 0x40ce82d705f2 0x96c3544349814a 0x19c1a4873b0d12 0x96e00e82f906fa)) (q (w 0xf242938923080d 0x400e82f906fa 0x102439d4349814a 0x19c1a484071616) (w 0x7417c837d014a 0x295c53c425b84b6 0xcec08d8b8705c6 0xdf434f836903ee)))) (q (q (q (w 0x29400082f9003a 0x1afc033825b0e7e 0x252408040a584b6 0x304214835d06b6) (w 0x67416b8239014a 0x242a052c01d05f2 0xae212dc11b02c6 0x8c400080ff089e)) (q (w 0xbf448542b9806a 0x45c27282d782c6 0xbe600e84611326 0x118417c8cf517c9) (w 0x264c4c3801d1666 0x1394549825a85f3 0x25b44058be5067a 0x261c052801d07fe))) (q (q (w 0x46c16b425b9326 0x96e22b825b1326 0x264c11c82f9023e 0x234c2fa890685af) (w 0x20c1fd8483086e 0x114c12781970b7e 0x2ccc08b89c9172e 0x83c3ef8b1904b2)) (q (w 0x2abc033898b02be 0x23dc04f89d48107 0xe0c08d81f7067e 0x263400e84e50c32) (w 0x1c542288239023e 0x8e41418083023e 0x83c4c98b19003a 0x6744c682d702be))))) (q (q (q (q (w 0x19e55780671316 0xc6c45f896d1541 0x20e0528809073e 0x143423a89250edd) (w 0x170c10285170fa2 0x45c4e48b4314ba 0xd4044844f014a 0x2f4566403587ee)) (q (w 0xd820cbc23902bf 0x1d0c1188197006a 0x19c0418001089e 0x67404180f9033a) (w 0x119c1f2403580ce 0x19e00e823908c2 0x96a01ac0350572 0x744c6899308ce))) (q (q (w 0x1f5c0b182fe832f 0xbec178811b03ee 0xe745f282c1133e 0x20c213899501f2) (w 0x65c0608959033a 0x29401a801d0472 0x7423184d68107 0xc9c1f541639326)) (q (w 0x18620cbc993074a 0x58c233819708a2 0x58e041801d1326 0x65e00e845d0229) (w 0x5e40ca864b1341 0x1d9c483820504f2 0x21f42df83f711a6 0xd844cf828f0806)))) (q (q (q (w 0x8e4083811f0242 0x3fc08a8519014a 0xe1403380f90462 0x58c0608197084e) (w 0xd601a82390106 0x20e00e846101f5 0x121c4fe839d0b99 0x19c00082590c02)) (q (w 0xd41bd8377014a 0x20c0004067803a 0x11e2041c03504b2 0x19c041860116b6) (w 0xd41bb80a50472 0xcf4267401d803a 0x19e1558a08806b 0x1b22041c33907a5))) (q (q (w 0x1faa052c6ab022e 0x2fbc3c740f9803a 0x1e3a07dc7a90eea 0x25143c540ff99aa) (w 0x58e00987d8822b 0x65e39b80850d6d 0x1bb437486530de9 0x740598416833b)) (q (w 0x7dc0428abe8463 0x41c09186ab0d16 0xe143294239803a 0x96604f8bee849f) (w 0x1f8a12dc66114cd 0x45c36842b9803a 0x44435042d78d66 0xbe608886b685e3))))))) (q (q (q (q (q (q (w 0x13145f782631289 0x1fac499860f0cca 0x7426d86790fc2 0xa0c08a42fd8616) (w 0x286c1c28a0685ff 0x744938a4c864f 0xd0441d84468673 0x306219dcaa908ea)) (q (w 0x7412d433d890e 0xcfe0838c9a84b7 0x2cc1a4c2830671 0x5142cc81ce86b7) (w 0x1f8c07d41cf803a 0xd861418bf686bb 0x96a1b9c1f70d35 0x10b41a4809f067e))) (q (q (w 0xd2417e86f48693 0x10b44fa888d06c2 0x22fc55142fd803a 0xd8600e86088693) (w 0x44c1c1c1110cfd 0x10b41ad82fc8793 0x1f2c17389c085fb 0xbf44fb82fe86b7)) (q (w 0xce217ec01d085a 0x1b32144c2890152 0xa242e4888d06b6 0x1dac216854513ea) (w 0xa0c3b687030eaa 0x23f424942ff803a 0x2d42718523058e 0x15044e084a9016e)))) (q (q (q (w 0x2ad436b83390a86 0x1b4c36186cb0506 0xa2417e82ff0676 0x22342a285c9085a) (w 0x74436895313ea 0x1f2c17385e8816b 0x2de3c9875f0e16 0xb1c31184731471)) (q (w 0x1ecc3d889c10aae 0x10b455a80b70952 0x148455484e30906 0x150c2a084d90a46) (w 0x172425d84fd085a 0x254c4fa888d0a8a 0x17ea05bc01d10da 0xa2600e8a2f136a))) (q (q (w 0xbf417f8283016d 0x11ac51c40b5816a 0x50c12440b78586 0x174c163831485ff) (w 0x148c554812d0f12 0xac41b684d909c6 0x2ad44e085430a82 0x1f842e4888d0bd6)) (q (w 0x12ec216854513ea 0x1da438387850eb2 0x2d417e801d0506 0xcec07f835c816b) (w 0x3fe00e80b5085a 0x194c45182890f51 0xac600e879f13ea 0x110c2228349070a))))) (q (q (q (q (w 0x1e3c3ba842d01fe 0xc9c36e40ff816a 0x7405a878f085a 0x174405b83e8858f) (w 0x289407d8385060a 0x19d437c80b30462 0x27d443688a312a6 0x743d2878f085a)) (q (w 0x3fc3cf82c70f96 0x43417840b5816a 0x2d622c80b4816f 0x201a07dc30b139d) (w 0x3fe3d48477049e 0x1a3a118c4a90599 0x221a163c6e90226 0x7bc14d42f18132))) (q (q (w 0xc5623a88c485fb 0x1e5a193ca390de5 0x93e3b688bf049e 0x3ea19cc01d0fd1) (w 0x230c403833b88d6 0xd7600e8a6286b7 0x1b021e6c01d13a1 0x20a1e9c6a3022e)) (q (w 0x12604a81030092 0x1dd21e9c0b707a5 0x24b437c43d58c62 0xf9600e828f0f52) (w 0xc2c26d8c9113e9 0xf541f286dd0db2 0x78c0658b9902f2 0x10b41ae8339079a)))) (q (q (q (w 0x27c64d43e5803a 0x744fa88a3082e 0x10b450d838507ca 0xf4a1f2c45908be) (w 0x117c1f283eb8092 0x744fb8bf687cb 0xfee1dc8a4a87f3 0x100e00e8a130a89)) (q (w 0x2d43a980a50d92 0x22641e680a6814b 0x2f642238341066a 0xfac1f283fb014a) (w 0x45c35940a588be 0x10b44fb811487cb 0x2943c786d1051e 0xf9442e43eb803a))) (q (q (w 0xd0419a8899014e 0xa3c1f583fb088e 0x2943c787470da2 0x29600e8bd9016a) (w 0x2aaa053c21f0e49 0x29c1394335961e 0x56c56140a784ea 0x57404c89908683)) (q (w 0x14f44f087d287cb 0x2304499866501f6 0x1054146860d10c6 0x7426d830b06c2) (w 0x111461f834887d7 0xfac1c283498886 0x1d2c3a1874f0ea6 0x17e21fdc48f085a)))))) (q (q (q (q (q (w 0x9ec4fa82731146 0x27021fcc01d07f2 0x22342df84170f9e 0x1e544fa87eb1146) (w 0xac432987610e1a 0x14243e582e707f2 0x1114221842d090e 0x2fe2203c01d070a)) (q (w 0x21b41028aa710b6 0x1db439783f90f96 0x1f2a204c01d085a 0x1e5a206c459118a) (w 0x1024158840d07d6 0x121c20383488563 0x123c21682b087d7 0xfac4038385088a))) (q (q (w 0x2941fd83e50886 0xb9441942b1816a 0x1dc452f84c287cb 0xa4c62443eb8eea) (w 0xb940ad84a487f7 0x130c4a38114880f 0x14244fa8633111a 0x136c216840d08d6)) (q (w 0x1e1c1a4878f0f16 0x2d41588747003a 0x194c3a742b1814a 0xfb21a4c42d0e86) (w 0x1f2c16d83f91482 0x10b43b6872f187e 0xa2c48b43f9803a 0x270465c87b9051a)))) (q (q (q (w 0x195425482e7082e 0x228c44685bf0c7a 0x1c343ca87a10f96 0x27d43f580ff11ea) (w 0x328c0ce8653049e 0xd242168cb507f2 0x11dc41d8807070a 0x7405a80a50562)) (q (w 0x175c17f8a5281ff 0x14841b58081022a 0x1ccc1f6888d10b6 0x27d443689f9146a) (w 0x1e143ac8cb505b6 0x1e2c3c784db0e0e 0x1f2c00e82e70952 0x1e1c23b842d187e))) (q (q (w 0x3fc3b487470f12 0x3fe15880a5016a 0x2f9c2ed8a830bad 0x8bc29085390952) (w 0xa244e08b270e9a 0x22342df863d0caa 0x1d2c4fa87eb1146 0x1d4c3a087490dfe)) (q (w 0x11143e582e7003a 0x1d2c052842d0886 0x45605a874301fe 0x2c920cec1e31731) (w 0x6541388a1b0a12 0x9e42848a1a849f 0x25b412780d7169a 0x6540528445067a))))) (q (q (q (q (w 0x93e08a80d781fe 0x2f5c17b8c3f0629 0x12a465c428988ea 0x11ac2f08cac8563) (w 0x3fc4e8831f0ba2 0xbde00e886d12a6 0x1cd439c82b11381 0xbdc39f872d0dfa)) (q (w 0xb9c222842d03de 0x27d444680cb0f96 0x1fac32a863d0b7e 0x29407f824f0512) (w 0x45422f8cc7003a 0x111407f833d014a 0xbc43e5424f814a 0x88444a8289987e))) (q (q (w 0x45608a80a5049e 0x21b2127c46b0f89 0x1e240a284a9131e 0x1f2c06b83150e3a) (w 0x1e1c07f80a5187e 0x45439980b50e8e 0x1e1c14440b5803a 0x29608a80b5014a)) (q (w 0x7401e81f71171 0x35e27486d4816b 0xa82024c1070091 0x744df40ff833a) (w 0x6765f686f4822b 0xa263e58c3f0c15 0x56412b820511f1 0x3c600e80f085e3)))) (q (q (q (w 0xf6207ac01d01e9 0x7407942f7803a 0x3de00e80f681e7 0x105218ac01d0831) (w 0x741ee433d803a 0xf6600e83de8693 0x106a1edc01d07b5 0x741aa43dd803a)) (q (w 0xd5e00e835686ab 0xd621a8c01d06a1 0x743f34359803a 0xfe600e88b887bf) (w 0x26f2204c01d115d 0x7450b440d803a 0x105e00e8a18882b 0x200a20cc01d1049))) (q (q (w 0x742a2441b803a 0x108600e886c883f 0x1f8221ac01d13e9 0x7433c4437803a) (w 0xb4600e82d0888f 0x296a135c01d04d5 0x7454b444b803a 0x32e00e80ca889f)) (q (w 0x28d2228c01d16e5 0x7455e4453803a 0x115e00e8b0888ab 0x185222dc01d0ff1) (w 0x745dc445d803a 0x118e00e89f888bf 0x16d2240c01d18e1 0x746574483803a)))))))) (q (q (q (q (q (q (q (w 0x62e00e818a897b 0x198a142c01d0509 0x741da44c9803a 0x135600e87c6876b) (w 0x15e2055c01d0155 0x745b644d7803a 0x138e00e888889bf 0x287a272c01d0c4d)) (q (w 0x740e144e9803a 0x141600e885c8387 0x277a288c01d13fd 0x7466b452b803a) (w 0x150600e88108a77 0x31622a2c01d19b9 0x743f64549803a 0x159600e85688abb))) (q (q (w 0x33ba2b4c01d19ed 0x744094573803a 0x7600e89f28af3 0xf722c6c00f1781) (w 0x7740654593813e 0x1666506834883bb 0xf3e58383cf0dc5 0x1dfa2d2c1df0195)) (q (w 0xcf2224c30b0892 0x32cc34845a9860a 0x3d601e80f48b63 0x3d22d9c00f15f1) (w 0x28dc1ab45b58aea 0xa2622082888b6f 0xd5a2e0c0990e31 0x28407945c5808a)))) (q (q (q (w 0x174e05f8c568b9b 0x154c096827d0535 0x72c09f817b0302 0x5ee2e4859d039a) (w 0x3dc0c0c575083d 0x3e42e48b048bc3 0x10d22f8c283083e 0x6ec07045f5911a)) (q (w 0x107a070c4eb037a 0x328c3a841bb8b92 0x6f60dd87ab107a 0x7bc2fcca330195) (w 0x45c36d81bd03c6 0x44437b811b0d3a 0x65449c41bd8d7a 0x18260c1826a8bff))) (q (q (w 0xf720f8c1f10f75 0x232c1b3460b9146 0x185e13d89da8c2b 0xd4230cc38d0229) (w 0xe341ee462586d2 0x15be2b783dc8c4f 0x6ac19181d30331 0x6a40d382688333)) (q (w 0x6ae08888568353 0xf620e9c5b50bd9 0x15bc415426981de 0xe341ec456f8166) (w 0x17b608d85688b6b 0x18c626783330b95 0x2d1231ac64d0841 0x187231bc0850222))))) (q (q (q (q (w 0x3e431e4639840a 0x3fa323c4fb0c87 0xb2424940ff832a 0x192e1458b148c93) (w 0x195e1fb808707b5 0xce232cc1f709f1 0x64438d466183ee 0x199e08889b88cc7)) (q (w 0x14fa335ca0d086d 0xf5c1ac466f8bea 0xd5233ac5eb01ee 0x2dac21a44498892) (w 0xf7418889408cf3 0xb144518431085e 0xc2c11b84350ca6 0x121423f8454858b))) (q (q (w 0x49c09584c68d0f 0x1a1c15282c48d7b 0x18cc35e838d046e 0x3da11bc30b086a) (w 0xd3c1ec42c5808a 0x25121a7c3dd01ee 0x260c22346878bea 0x111622289cc8d7b)) (q (w 0x3ca368c7c101e1 0x4d40fe45c78b8e 0x24cc22346e18262 0x19be26d866e8e07) (w 0x1542382c3cf07f1 0x924145870780e2 0x172450a829d048a 0xce420f81f503e6)))) (q (q (q (w 0x92411587068e2b 0x172450a829d048a 0xce420f81f503e6 0x154611585508e33) (w 0x10da38dc15b18bd 0xc2c35e471d8bd6 0x1c8618583dc8d7b 0x175a2fac5f50a85)) (q (w 0x115a392c36d06d6 0x166421b47298232 0x17d2398c2cb0b33 0x146423145f58506) (w 0x1dae41f82f68e8b 0xa7231dc10d0c75 0x1c0c26346d18da2 0x1dfe514841e8efb))) (q (q (w 0x9aa3c0c17908a1 0x16bc63f478d841e 0x16be1fb80890692 0x2cb23cac0850039) (w 0x41c081479b87ee 0x1ec6254891a8f47 0x16923dac04506b1 0x1d9a3dbc1e303de)) (q (w 0x1dcc3b8876f0ac6 0x7bc4a847bb8ed2 0x1be45ed84f68f87 0x16d616585b48f8b) (w 0x1f1e13a827b0a09 0x10d23e6c0450de5 0x1bdc37988bd18ce 0x1f560ca84d08f9f)))))) (q (q (q (q (q (w 0x20aa3ebc3bd0745 0x1db416047d98302 0xd5a3efc38106fa 0x23bc09d47e186de) (w 0x193c06547e382ce 0xd22327c7c312a2 0x15c4f447e78112 0xd9c19983648fd3)) (q (w 0xec64185b08fd7 0x16c61c282f68077 0x5c4c847ed8586 0x271425c47f18032) (w 0x2b2a3f9c82f0946 0xfec06147f59986 0x88412b891902a6 0x1fe60dd829a87f7))) (q (q (w 0x163406587fb83de 0x9e45d1827b07f6 0x88448f84cd1042 0x1fca1fdcacb0fe2) (w 0x119c1fd87f502ba 0x1fc4110836506ce 0x2ff21fdcacb1872 0xfdc2ae47f38022)) (q (w 0x30e423b84a3094e 0x1dba3fac6af0ece 0x6b44d4882f0f36 0x27c4cb8ac511de) (w 0x208c2df856d0cce 0x4443fa88190196 0x24c35787670dd2 0x1fc411089910132)))) (q (q (q (w 0x2d923cdc7f31596 0x8f40bc89e5049e 0x11ac3df424f9746 0x26a464c8c3904f6) (w 0x7bc3b784a9049e 0x32c0a9813d1596 0xfec3cd815d02ae 0x1fdc223424f8fe6)) (q (w 0x1c8e39186e887f7 0x6b43f18c490b01 0x8ec0b38221132e 0x8841288257158a) (w 0x6b616585b082cf 0x271a0a8c0c102a1 0x8ee5f2837d0732 0x1f7a128c1110d75))) (q (q (w 0x48c222458186fe 0x16c609385f2888b 0x2d201dc0e30075 0x240bb40b58226) (w 0x5bc02c8c7c82ef 0x17ce17188330c5a 0x1892316c4e5192d 0x145c20c4625860a)) (q (w 0xd5c08787768f37 0xe34483410f8892 0x1efe38e8cde86af 0x1cfa087c71d021d) (w 0x1d0a3efc6bf010a 0x1f8e37487690166 0x28ea390c0b30e41 0x1e5435747f582ca))))) (q (q (q (q (w 0x1ffe0c080f28f2b 0x1bca401c8850f1d 0xf04294480b98a2 0x1cbc3ca87428783) (w 0x1a0a3cac6e90ed2 0xa3c3a9481183ee 0xbda409c8ad0d92 0x2e0c21548258596)) (q (w 0x814445442b8852 0x13f423584790a0e 0x20ae00c8818904f 0x20be39c80910de5) (w 0xd62419c38507b5 0x2f34417483b806e 0x31cc1ed82f715d2 0x6842d842f785ee))) (q (q (w 0x68613382650052 0x16c60fc81fb1739 0x12c495484597c6 0x143c3f684a29093) (w 0x157437b8517094e 0x1bac1fb897d12f6 0x3e432a8437141a 0xf4c14888448def)) (q (w 0x211609888448fdb 0x1b8c124809d0a55 0x216c0ef813d02ae 0x1bcc351804b0842) (w 0x14ac37943418682 0x10541e7809d080e 0x86c10f86e308f6 0xd042d886a3040a)))) (q (q (q (w 0x212e5ed86f8880f 0x22f4253849f0de5 0x18cc46084c309ee 0x1bd423d8435088e) (w 0xb7437b847690af 0x1ba41b488d68def 0x1be437b86bd0992 0x215c05380bf0dda)) (q (w 0x9c40bc81d11096 0x1bd41a081e3080e 0x1fb442286a30de2 0xd0650a841e83a3) (w 0x1b8c09e8407848a 0x9c4102821b0cda 0x7444148c370b62 0xf4c3f6825f037e))) (q (q (w 0x11ac563844683a3 0x1bde5858b1a8b63 0x1b1c344810b0e75 0x1fb618583548217) (w 0x20a6165846d1471 0x19d2422c1830ee1 0x25ec35946758abe 0x24cc260484b8eee)) (q (w 0x31cc1934857888e 0x10dc33a860a864f 0x182e022830b086a 0x13e232cc36f0cb1) (w 0x20a43c4467583de 0x19e23bbc78b0eee 0x21761c6861914fa 0x13022bdc57b0925))))))) (q (q (q (q (q (q (w 0xe4a194c329065e 0x11b43a6439381f2 0x2f3c39d485f8e9e 0x218e00c861490c3) (w 0x18fa433c1831039 0x73c21084bf12a6 0x18fe165871d06b2 0xf4a436c66b07b1)) (q (w 0x190c5f3486f8882 0x15741e882488c87 0x95a1e8c41f142a 0x8fc06e48779896) (w 0x8fe05983dc81bb 0xce243cc347049d 0x23bc05f887d8212 0x21fe0ef81e30e3e))) (q (q (w 0xd9c13780170499 0x1641a3824f0856 0x1e92126c15718be 0x32b419c488189b6) (w 0xda427d8c3109ae 0x3e431e8ca11856 0x78c62f818f02f2 0x11ec579805903be)) (q (w 0x55c1a3824f1036 0x221e0de8338910b 0x21fc1268305110a 0x55c0ef81e302a2) (w 0x9361a3824f00b2 0x1a5c37881130671 0x55c0ef81e302a2 0x21f20a8c24d00b2)))) (q (q (q (w 0x36a126c0bf0182 0x42422084270fae 0x1fa418b8339020e 0xd1c127824d0856) (w 0x5460a880cb03de 0x109a126c0c10fd1 0x2fc2208469052e 0xf4c1a3824f020e)) (q (w 0x9360a8837d049a 0x107c2e488230195 0xc5e0f18338852f 0xa5c0ab87d783be) (w 0x5461268151009a 0x129c1b481ef0c8d 0x13340b98bc2849b 0x9344638a21183a))) (q (q (w 0x2bcc23d881b0196 0x9361a3824f15ee 0x12de1268173096d 0x1e143cc8c3b0ef1) (w 0x1a7a323c48508fe 0x12d21abc69306ae 0x3074516836505f6 0x1e4a17dc24d096e)) (q (w 0x19d225ac9fd0af2 0xafc625819309b2 0xda423c837b096a 0x18f406581ef06ca) (w 0x18a41a3824f01f2 0x5443f583231036 0x93460e8a2d06ce 0x54c0bb8ca08327))))) (q (q (q (q (w 0x7fc0c9812f0266 0x1fac191881b05f6 0x3074516836702a2 0x185410d8a3e82a7) (w 0x1640ab881b0e3e 0x64e2ac880a82ef 0x44c34c82b10d3d 0x6f414d867d0326)) (q (w 0x172431e8655020e 0x7bc20f80f90672 0x63c099820283ff 0x55c62f817703be) (w 0x7fc065417780b2 0xd1c127815302ee 0x1a6a0a9c24d02a2 0x1bd20bbc6990ac6))) (q (q (w 0x7fe37986ed0ac6 0x95412b81731895 0x48433e424d8912 0xcbc28d88508563) (w 0x15e45f485350592 0x214217dca6f03de 0x7bc2bc8be9065e 0x1ac435683f507e6)) (q (w 0x12de1fb852a896b 0x1acc35684b505f5 0x40de8cad096e 0x240432382b1079a) (w 0x10d4506863d0caa 0x54c02e843701f2 0x54443c83470196 0x231c1be81528563)))) (q (q (q (w 0xac60a9804d0562 0x66461582bd10ed 0x5343368c5f06fa 0x1343c1815703be) (w 0x546158815302a2 0x19c20a9ca0d07b5 0x24120ccca670f82 0x2644b742b1801e)) (q (w 0x1bc408686d485f7 0x12de55a8c7a896b 0x8d650182351625 0x7760f181ef03b9) (w 0x286a28dc13112d5 0x545be45359802 0x18a61fb86a08ac7 0x6bc5e8466d8d9e))) (q (q (w 0x7dc0ee868100c6 0xa7414d810703c6 0x6be008800b0376 0x7bc340804b0d89) (w 0x6ec14d87b703ee 0x32d440941af835e 0x263c21041bb835e 0x2ddc0ad8bb483bb)) (q (w 0x1b6426d86428ce3 0x1b02321c7b71032 0x15410286cf0c3a 0xfc4321850d02c6) (w 0x3144299813d0a2e 0x10843e8885b131e 0x204c33886d70952 0x6bc0dd86c70dba)))))) (q (q (q (q (q (w 0x1b1c0a281dc8377 0x32c0d78813196a 0x27c20d7c4a90376 0x1fbc35041dd82ba) (w 0x127455584a70d9e 0x1b1c09e801915f6 0x6bc36b856303ba 0x41c5e8868083bb)) (q (w 0x17244608823059a 0x14ca166c65f0cba 0x1b3436782cd0c52 0xb94253812f02de) (w 0x127c60f800d05c6 0x1b5c5bb81dd094a 0x360dd80cb035e 0x5d618081750971))) (q (q (w 0x2854150862d15b9 0x1b320d7c5c90aea 0x56c36241bb80a6 0x7760bc864f0f86) (w 0x148420c83af0a79 0x16fc14d8a530bae 0x13dc25880f90cca 0x3172166c0f90c7a)) (q (w 0x1574290852305da 0xca416684f30836 0x1b2c36186d303ba 0x24cc26180f90c7a) (w 0x18f44f084db088e 0x12ec26d847701f2 0x6ea0eec00d08d6 0x176c36286810e4a)))) (q (q (q (w 0x2fa427a81f70f6e 0x1b2c36186d309ee 0x14e44cc41bb8952 0xbac29181bb0bd2) (w 0x1b0c2958c510762 0x195431e85bf0d96 0x28e424a813d01f2 0x1b5c254842112a6)) (q (w 0x11ac0ee86d908ea 0x2ba2006c6dd001a 0x1edc19c41bb8c06 0x58c1f6801903bb) (w 0xc0400a81dc8603 0xc061f8866d02c6 0xfdc000804907a5 0x412180c3010d42))) (q (q (w 0xebe02a81571346 0x103436e44958126 0x36180800d0db6 0x1342180c97d0d41) (w 0x126c0cf44a599c2 0x67e0c18831103a 0x15fc24d81cf08e1 0x79c0f5854f025a)) (q (w 0x67e0c18cab033e 0x188428f846f08a9 0xc3418585530f92 0x79e09084ec839f) (w 0x1c320f5c21d05b9 0x13b6093812b186a 0x1c5228fc17f0fa5 0x127c39e813d14ce))))) (q (q (q (q (w 0x129c617872710a6 0x1c3c264845303de 0x172425d847b0f32 0x1c943b94539883e) (w 0x1a7420d8c950a42 0x7dc27985db0e4e 0x1d8c38781e303de 0xce41b484db0f32)) (q (w 0x6f44f384471266 0x14863d5841f0b92 0x194a29ec1210899 0xd4a1c3c42f070e) (w 0xf3439343538226 0x1cc1ee457f837a 0x10dc30780ad0896 0x112c13082468bd3))) (q (q (w 0x18a620f8a15010a 0x18b600a800f1031 0x190e3a8825b0f55 0x13a2327c3f70fcd) (w 0x2341a7465d8506 0x8cc445434f871e 0x5bc0b284a28cbf 0x19b60f1888682cb)) (q (w 0x2fc5f889590bc5 0x148429c45e38802 0x30dc3d581bd0f4e 0x6f4321866d0afe) (w 0xd741308414837b 0x185c13a42618896 0x130c18281790852 0x137a290c4db139e)))) (q (q (q (w 0x111c3fb8c0d09de 0x116e674845a8a73 0x116c0de85b1100d 0xb0c1f086b90952) (w 0xfc418c8ae110d6 0x1abc1ff86b712da 0x116e07480ca8633 0x1ae42bfc3f10a55)) (q (w 0x185e0ec80ca8b63 0x2bec23589cf0d7d 0xb7c35d84471266 0x21d42d8886b060a) (w 0xc6435b86af07fe 0xffc35b86af10ea 0xfc420681bc8633 0x19cc1f08a2e8c87))) (q (q (w 0xffc20086b70c86 0x220a1f0c6bf0b62 0x21644384643873e 0xdbc40284470586) (w 0x19b4499833a8cdb 0x20ec594433b888e 0x3ec2358afb0586 0x111c18588591266)) (q (w 0x6f2336c6bf005e 0x1d14332838506b6 0x10cc1478c8506c2 0xcec33f435b89b6) (w 0x10041ad86a10cda 0xc641ff86b712da 0x1aec35f846508c2 0xe7c2f1431987c2))))))))) (q (q (q (q (q (q (q (q (w 0x2424065433b97e2 0x257c667893d06b7 0xe7c18283bf013e 0x1aac35d86b71012) (w 0xefe28c866e86c3 0x1aac1418361037a 0x1adc4b684010676 0x1aec35f84db08b2)) (q (w 0xcee18c86b307c2 0xc14403846b10ad 0xefc0de8809073e 0x1acc19d800d051e) (w 0x116435f84db0632 0x16c41f086bb07fe 0xcee38e88708633 0xd863548097075d))) (q (q (w 0x136c26483710599 0x50c2358cbf0d76 0xb0c33f84971472 0x1ab435283ed1852) (w 0xd8445883190d6a 0x1ae20a1c6bf0952 0x19fc0fb81430c36 0x50e18c80951852)) (q (w 0x1240a183cd0d4d 0x58c08240498176 0x12604a83190092 0x1ca4081811f0d41) (w 0x7dc02480950d56 0xc640b1853d0cfe 0x19543328ab88093 0xa0c28c80f90b7e)))) (q (q (q (w 0x50e35581bd0d7e 0xcd42398a390d71 0x19a42ed82eb0c46 0x13bc29785330a46) (w 0x13f435a86ad0d4a 0x32245f2433583c6 0x145c0d08469040a 0x17d429f8841085a)) (q (w 0x20f40f780cb066a 0x1fdc14181430d6a 0x10d44468865088e 0x172455a80f90caa) (w 0x1adc08386ab083e 0x1a8c089867f0d7e 0x120a0d0c0490632 0x2f94059839b13d6))) (q (q (w 0x10b432184690d66 0x68433789450a2e 0x50c21a8865111a 0x1afc14186b7020e) (w 0xc6435181130cfe 0x1afa0a1c6ab0092 0x50e0a186ab04b6 0x286a0d0c3191541)) (q (w 0x6843598115070a 0x12020d0c42d0632 0xcd60de86bf085a 0x16a463241a18342) (w 0xe1421b81630c1e 0x294169837b07d2 0x1adc22087cb0d66 0x1aca169c42d0632))))) (q (q (q (q (w 0x1a8c35080a31542 0xcd416983190092 0xb4c35041a18342 0xb4e35f81a1051e) (w 0x3ea19ac3a51435 0x1ee4184436188da 0x1140e68141025a 0x1aec65f86a703de)) (q (w 0x183c2ce863306c2 0x1abc21b841f086a 0xa2454786b908f2 0x1acc17382d3037a) (w 0xa2c35084410f96 0x1afc0d0828f051a 0x1adc35a86ad0d4a 0x50c02486a30632))) (q (q (w 0x2bf42514141885a 0x129c25482c30d72 0x8ec35984530676 0x1adc1be837f0d5e) (w 0x1afc25d83190282 0x48c20186a08343 0x68411dc469020e 0x68618c81410d7e)) (q (w 0x78c0f788490195 0x1a8414784d505a7 0x1afc0a181070246 0x13ea173c1a10d76) (w 0x18f414d84f90c96 0x1a9420f80f90b92 0xb4c1d486bf0d5a 0x1aec173846917ca)))) (q (q (q (w 0x50c18c86b70342 0x2ef406541438282 0x50c1b4823a8343 0x50618c81410d7e) (w 0x19fc0a1c1130cc1 0x12602486a30282 0x50601e85b701e9 0x137a11dcb9f0379)) (q (w 0x1132169c4e90532 0xbc59442e7820e 0x992184c3790fd6 0x7061078b6f0382) (w 0x67a055c1830155 0x24cc1078207041a 0x107c22380ab0b3a 0x1a2401e872e8157))) (q (q (w 0xf641c68b8e833f 0x21402443198692 0x6f21bcc3cf06e3 0xbd44bb43af8a2a) (w 0xfb400042f5814a 0xdc61b88c8a87c3 0x1304329853708a9 0xfa618584471266)) (q (w 0xce222cc09f0ffd 0x12c42ae44619022 0x175c2ed829a892f 0x13e602287fe8983) (w 0x1b9228ac1130d31 0x2d229ec6f9107a 0x6cc03f45a9810e 0xe0c34141b5836a)))))) (q (q (q (q (q (w 0x46c08986a28707 0x304c1a943838706 0x16aa1a9c7750d3e 0x16ae0938129024a) (w 0xe342d8c51908a9 0x2cc14182668b6f 0x10c427084628bc7 0xd3e056834e88c7)) (q (w 0x1052270ca390e99 0x71c3bf46438102 0x6f2325c78d041e 0xe7c0de4653913e) (w 0x89e27e8226873f 0x6f210ec21d0379 0x14340de421f843e 0x142e28581bc8a1b))) (q (q (w 0x6f2287c50f0379 0x11d40de45138a26 0x11ee27e847a88eb 0xe92284c5090379) (w 0xe6c0de43a589fa 0xe761ce81bc8737 0xe9a1d1c4fd0745 0x8840de43a789fa)) (q (w 0x11e627e84788443 0x6f2336c9bb0379 0x201c0de469d9362 0x1a9e4c881bc8d43) (w 0x6f2358ca2f0379 0x1eb40de43bb8776 0xe4627e83908d87 0x6f2362c4fd13f5)))) (q (q (q (w 0x2b2c0de46cf9592 0x19ce33981bc8da7 0x6f236cc8c90379 0x13f44f146db969e) (w 0x17ee2fd81bc8e1b 0x6f2387cb170379 0x2a840de43c5878a 0x1c7e62981bc8e2b)) (q (w 0x6f2392c4fd188d 0x20840de472793ca 0xf0e1e181bc8e53 0x6f239ecb490379) (w 0xb740de4751967e 0x6e60dc81bc85bb 0x6f229dc4fd0a75 0x13f42b94763943a))) (q (q (w 0x16ce27e85b28ae7 0x5523b9ccb50379 0x2940de415589fa 0x1ee03d81bc814b) (w 0x6f23bcc8090379 0xc40de40a7814e 0x1dfe4cb81bc8063 0x89214ac4fd0529)) (q (w 0x2e840de422589fa 0x1e6656281bc8f0b 0x1eea127c24f0379 0x59c0de47a789fa) (w 0x1eae27e8aac82cf 0x6f23d6c4fd0f9d 0x22540de47bb8fe6 0x1f3e3f881bc8f83))))) (q (q (q (q (w 0x6f2215c4fd0855 0x7ac0de44af895e 0x191e27e864683d7 0x6f229ac5350379) (w 0x333c0de47e793ae 0xa2627e82888fd3 0x6f219ac4fd0669 0x119457e41bd85ea)) (q (w 0x15404a81030032 0x25408181070fae 0x83c20a42f580aa 0x13f635e872e88cb) (w 0x1e6223846d00f1 0x130a3b8c76f0ee2 0x111c49986bd190e 0x13f627e873a8987))) (q (q (w 0x1caa3f7c4a91819 0x1fc63a7874d1582 0x143a304c20f0c11 0xfc4206479b8f36) (w 0x19ac58047f38e7e 0xa8c08886e28fff 0x16e458948078d52 0x96c39f45b98bfe)) (q (w 0x206e39588071013 0x7dc22f8a850541 0x201c39b867306de 0x15a4389445f8e5e) (w 0x195428c8c509043 0x1cfc39c883b81f2 0x141c1168aec9083 0x1ee4310846f0a02)))) (q (q (q (w 0xd5403780b10826 0x3d431587d90fda 0x1cb437e8689033e 0x17ac2af872f100e) (w 0x3d6210864d086e 0x2c42098aed120d 0x1f64079835500de 0x201c39686fd07be)) (q (w 0x10dc2f5855f0e66 0x1caa209c4210c9a 0x134c44c81790cba 0xc2c39d866309d6) (w 0xf82269c73f060a 0x134c1a886270586 0xf8601b808101de 0x4b439d81f30991))) (q (q (w 0x1cac04f87b90b72 0x1c4c1f0801d0896 0x279c20980370fca 0xdfc39f85191516) (w 0x1bf439a836901ea 0x1fcc37188070e5a 0x1ccc3978841091e 0x17ac07c86550b7e)) (q (w 0xf8615184370c1e 0x9ec141885d0e55 0xa2428c84810002 0x48c234873f085a) (w 0x1ccc42087f30e6e 0x1a241b780f48513 0xf8414440f58e5e 0xa8c371873301ea))))))) (q (q (q (q (q (q (w 0x1a2207ac841091e 0x201c23481230cc2 0xa2607a84410fe6 0x67c3158a7106a9) (w 0xa8c37188070d12 0x17ac2af84410e5e 0x2c2c1cc8bf087c3 0x2f9439f840d1036)) (q (w 0x110439b843707c2 0x3d6144836901ea 0xdf434488070cc1 0x25f4354428981ea) (w 0x439f80f90caa 0x1fcc07a82890fb6 0x15b4450814081eb 0x29622080a48283))) (q (q (w 0xe7c1aa83cf03a5 0x74e62a8bf1060a 0x100439982c308bd 0x5040e987390fc2) (w 0x16fc05284a91142 0x201c150870514f2 0xd1c0fb881b01ea 0xdbc15186e3007a)) (q (w 0x50618d8c54814b 0x1cba0e9c475197d 0x13da144c0a50be6 0x1cec26d80f90c7a) (w 0x288c62f43e18e7e 0x32fc235842112a6 0x15a41f08713032a 0x10060fb88070952)))) (q (q (q (w 0x100439c82891041 0x206c40380a50e5e 0x56c235880e814b 0x136c144c04b0ce2) (w 0x1a2439f81d30e76 0x10d43198739014a 0x1c4a200c0f51036 0x3e42df84011046)) (q (w 0x201c4114401900e 0x3122209c0f90b7e 0x32fc2ff8271043e 0xa7c1f0827b032a) (w 0x2c03543e1900e 0x24ac39d845306d2 0x1e0c1f081e30f6e 0x104c389804b0e7e))) (q (q (w 0x100425480f90b7e 0x1a2409180f51036 0x2dbc37240a5814a 0x28c27c43e1992e) (w 0xbcc5af40a3821a 0x100632585e085e7 0x33320e0c2990381 0x1a8208ccbdf0232)) (q (w 0x114e38a86d9073e 0xfbc172876308ed 0x117e229839f0e6e 0x201c04a844b0dc5) (w 0x109c04f845f0102 0x1c5439b895b073e 0x1152269cb0708bf 0x19221c4c3890766))))) (q (q (q (q (w 0x22463f42ef85de 0x1540ad81e089ef 0x19e22dcc1950adb 0x78c3fc462b871a) (w 0x192e13d8bdd0c93 0xc622cccba70b31 0x105410289cb174e 0x10842fe85991616)) (q (w 0x16662dc847b0002 0x16e608181070671 0x78c2dc80810b31 0x154325815b03be) (w 0x10843e88c508b33 0x192e26d80788b73 0x11b41c68c4308a9 0x1e5c2be8c930cbb))) (q (q (w 0x4e43ea82f510a6 0x122c24481370266 0x121c24687270f0e 0x1a2613d83be8cc7) (w 0xbf41478ca30019 0x4cc44980f90b7e 0x198c06581370272 0x1aa6141879e8cc7)) (q (w 0xafc24684870d9d 0x82c25b853e8d9f 0x1f4444685bf085e 0x10d407c84810cf2) (w 0xe343ae87090842 0x15f436788930e4a 0x198c3a586a90f0e 0x12de09b81390266)))) (q (q (q (w 0x30a434b81f70ff1 0x25c35487fb0196 0x12de33184b70e96 0x16da331c7d50195) (w 0x1f543cb889308da 0x122c09b81330272 0x1b66243848d0e4e 0x1c9c1c581510ed9)) (q (w 0x324c2be8487091a 0x1bf609c8133026e 0x121c0208acf09a1 0x69c0c640418916) (w 0x72c0228374834f 0x17bc02081a703e2 0xcbc2eb85cf0b22 0x11f43cb8be70af2))) (q (q (w 0xfd432e825f0eba 0x32c0f786fd07e6 0x111c46088730db2 0x1e1c24684870e4e) (w 0x15f464984b7173a 0x1060998139026e 0x1ada0d3c6570d6d 0x2cc21b855f0cce)) (q (w 0x1e1c2be80410e96 0x4cc09b84b7173a 0x81428640418272 0x2cc24684870906) (w 0xcbe1df879683e3 0x13a40bc84d11126 0x1d2c35480b303e2 0x2e743c3848b090e)))))) (q (q (q (q (q (w 0x4e40998137096e 0x6412e825483e3 0x264099813907de 0x1c9c02082bf074a) (w 0x106243848d03e2 0x7c634b81130ad1 0x1140e687fd0b89 0xafc1b481f10b02)) (q (w 0x122442980cb03de 0x2a040e641f1890e 0xdd62448487008a 0x194c1c682690c4d) (w 0xdc1b183050646 0xb0c26f81cd02f2 0x127c24e857d027a 0x7c41ba876d15a6))) (q (q (w 0x17f4451887310b2 0x7bc2108435088e 0x2e7402088530196 0x122415e8487096e) (w 0x4dc09c81330916 0x65c12440418f0e 0x10439b842110b6 0x1244621852e832f)) (q (w 0xf6416184a11926 0x4cc2438139071a 0x1f4409e8489026e 0xe140d341f18bfa) (w 0x121c2fe81f10a26 0x15f40488787091a 0x8140998139026e 0x24450a82470842)))) (q (q (q (w 0x4cc09b857d083e 0x65c02087370272 0xbb430283fc834f 0x1e5c1888a6d015e) (w 0x88c20a87d5010a 0x1f044688205070a 0x31440658c430762 0x324c29581450952)) (q (w 0x121c09c849f1126 0x122c24481370266 0xf1c09e875d0e12 0x10d445184210fa2) (w 0x1e1c39b84471182 0x1060d381970082 0x1ada042c0811415 0x10843e8879f12fa))) (q (q (w 0x4e409b857d0d9e 0x1bc408f844d0266 0x46c33040418082 0x10602086970d6e) (w 0x107c2e489c90f3d 0x10406b80410daa 0x1d2c354835c8083 0x32c3ea832e81af)) (q (w 0x224c24584d503de 0x104246871f01ae 0x4dc0998139090e 0xe141028678832f) (w 0x110405f8bf104e6 0x65c13d828f0daa 0x4cc06b88930e4a 0x123438f81370272))))) (q (q (q (q (w 0x10520cbc4870082 0x328c5ce8091113a 0x9ec14786d5017e 0x10406b889306ba) (w 0x4e409b81970afa 0xafc1d141a78266 0x9a62208bf083e3 0x1db41c884f90cc5)) (q (w 0x109c5ce809f02a2 0x122c15f82bd1222 0x7c40998139026e 0xafe243848d0e4e) (w 0x4cc44981ef0811 0x9a436a8139026e 0x121c246872703e2 0x1040cb81a70e6e))) (q (q (w 0x1f54343879685db 0xafc21682ed0196 0x7c413486d5051e 0x123424387271126) (w 0x4dc0cb80410916 0x69c39b81330272 0x3a419040d781ae 0x27c15e842d0852)) (q (w 0x81435485f50906 0x121c39387c10e96 0x224c3cb84db091a 0x10409c81370266) (w 0x8143c084d0832f 0x1c9c3e081970e96 0x121c44985b91886 0x4e409b848b091a)))) (q (q (q (w 0x20455241978266 0x88c30e84150de2 0x216c09c87c1040a 0x16e20d3c7370842) (w 0x41c0cb81a70e4a 0x4dc2be804101ae 0x1d2a0cbc1330272 0x325c5b786f10b32)) (q (w 0x1cdc24f81a7027a 0x15f40cb879310a6 0x4e40998489090e 0x35c0838041026e) (w 0x11a20cbc42110b6 0xbe45ce41a786d2 0x4cc0cb82f503e3 0x65e06b81370272))) (q (q (w 0x51427180eb0491 0xd7c5ce8bd71926 0x1fe442d86a90e96 0x35c08387370842) (w 0x65c06581ef0082 0x65e09b81390266 0x4e425a84e70231 0x35c08381370266)) (q (w 0x41c16a81f08233 0x4dc09c813301ae 0x10602081970232 0xf6a06bc27b06b9) (w 0xe140408c3d0cd6 0xf8c2e041198dd6 0x42208cc1190267 0xea09bc10701b2)))))))) (q (q (q (q (q (q (q (w 0x10842fe83db06fa 0x247c07480cb07be 0x54400782b10002 0x4cc08c83850102) (w 0x157c41a85488077 0x135209cc0cb086e 0x252406c81979026 0x13340d840d98066)) (q (w 0x3640a6813b03d6 0x3a42c68bab03c6 0x3c063813903be 0x5408c808102a2) (w 0xe841de82bb1752 0x104099803b074e 0xe0c00788348077 0x36a01dc0170076))) (q (q (w 0x26a06cc2bb0772 0x2ac34f403b8076 0x1a3434a86850d36 0x2d5c1b2409b8d16) (w 0xf9c00786150082 0x78c0cb40ab8076 0x119c2a6813701b2 0xdf40f081910066)) (q (w 0x21d41de837b15d6 0x206406380411032 0xd943f58367123e 0x7bc1c182a08067) (w 0x32c07c85bf06fa 0x2ac00783650066 0xce01d83e7002a 0x108c534403b812a)))) (q (q (q (w 0xec1d3846710aa 0xf1201dc03300b6 0x146c26681950446 0x15340f089850c2a) (w 0xcc02d8015002e 0x21d401d839d06fa 0x238c124403b8082 0x107c3078a1507ba)) (q (w 0xc14191823b086e 0x36404f80fd06ce 0xe1404082a3030a 0xcc1de837706fa) (w 0x21d41ce803b0196 0x5623380150082 0x20400a82c310d9 0x21d41cd8001070a))) (q (q (w 0xb5c15040158082 0x10dc2df860f07ba 0xd9c04f830501f2 0x15c64d80171642) (w 0xe141ce801508ce 0x32c019887503de 0xe9a00ac0410076 0xcc64d80950182)) (q (w 0x1aaa055c467002a 0x285463f868b0bda 0xa8c0658081083e 0x541be803b0156) (w 0xcc04982b10066 0xce20e8ba8802b 0xb0201dc20505b9 0x10443a40ab8082))))) (q (q (q (q (w 0x36e020896c81b3 0x203207ec0411009 0x10435841198082 0x4de020813a8267) (w 0x2c4209cc0410ce5 0x104427413b8082 0x6160208b46829b 0x255a0c8c0410e1d)) (q (w 0x1045f241978082 0x7c6020886883d7 0x1d42111c0411895 0x1043b142bd8082) (w 0xb0602082e8857f 0xc2053c041014d 0x1044bb40318082 0xba60208c3e85ab))) (q (q (w 0x174a176c0410f95 0x10455842f98082 0xcbe0208c0e8623 0x256a0dec0410379) (w 0x22412440418082 0x1dc513839686eb 0xb2c398886d0756 0x1de1ef844b0046)) (q (w 0xdde13d863904e5 0x60c3a089ef1939 0x3cc04f84c702f2 0x1f74319855f0b7e) (w 0xaac15385950b36 0x1d0422c87c68723 0xe440e581791062 0xe5e38e87b48723)))) (q (q (q (w 0xa9c06581830ef9 0xe963a081838556 0xe9e2dd80151979 0x15941dcc0890d59) (w 0xaac49843e38eae 0xa9c11f43e78552 0xa941cb423f8552 0xfdc3564397854e)) (q (w 0xaac152891487fb 0x107647582448813 0x2f1464d85930eb1 0x1ab222cc2a9054e) (w 0x1164373847d8222 0xf3408387f904f6 0x10dc3be860f02f2 0x11660f782ab054e))) (q (q (w 0x1d9415482ab0b61 0x9ec0bc841c890f 0x167450a82fd103a 0x51451c862f0b92) (w 0x12260f782ab054a 0x153c253822f108d 0x1d6c09e813f0f0a 0x19ec2d6422f8e02)) (q (w 0x136423a81ef083a 0x1c5c244875f0ca6 0x63426c858b045e 0xc0bc81a30ca6) (w 0x12243af81ef04be 0x8be13d87170ec2 0x14c404ec09d0d59 0x914102850d0a2e)))))) (q (q (q (q (q (w 0x216c3e884750492 0x129c65c8764883b 0x18f420e813d0f0a 0x122e2cb87dd0fa2) (w 0x1434102809d048d 0x216c29785330a2e 0x1a3204ec4750fa2 0x13ec1b4805f00d6)) (q (w 0x5d40b7809d0c82 0xdc3c28c1f094e 0x122c0e481cb027a 0x1d7c23a81ef045e) (w 0x41c3b087170912 0x1e14253809c80bf 0xa6c2e1841d027a 0x12243af81ef00be))) (q (q (w 0x1c5c1e687610e2e 0x1d7c1fd840880bf 0x1164243805e80d7 0x26ac346405f8e2e) (w 0xf7401b803f013e 0x216430786e706b2 0x1d642238437072e 0xfe15482a7054a)) (q (w 0xfc36d847500d5 0xe943b087170486 0x18d41f3403f80be 0x17c3a0803f013b) (w 0xa941dc886c807f 0xfe01f87570552 0x1c5c035847502d1 0x1d84243803f0eaa)))) (q (q (q (w 0x19ac1f1805f074a 0x1d6415c823e807f 0x1ae02c813a80bf 0xa9421089531471) (w 0x1c6a0b7c75f0556 0x5e438d41c9832a 0xa9c0e487610efa 0x72601f816f0556)) (q (w 0x7260e4809d0e81 0x1d84117c9cf0ec9 0xa9c22389330556 0x78c13d87f88573) (w 0xae40ca892b04e2 0x19343a08507040a 0xd64210809d006e 0xa9c15281c90eaa))) (q (q (w 0x17ac01f82a90556 0x2c7c365409d886e 0xf74373809f0152 0x2a615482a7047e) (w 0x2a43ac86db07c5 0x11d421b860f141a 0x5bc04e81d30e82 0xfa054c243007e)) (q (w 0x5bc04e84751492 0xd6401b80a8807f 0xa9c152803f0eaa 0x8ba01fc4370bd6) (w 0xfc3b084471266 0x120a01fc2ab054e 0x81404f87650506 0x19b41d784270e82))))) (q (q (q (q (w 0x27601f872d08ea 0x2a9c3e788cf0155 0x1cb423a815d0476 0x2741ce80a9807e) (w 0x27421e80a8813b 0xf4c0228390813b 0x196c06080bf0dce 0x60c3a0824f0442)) (q (w 0x1c5c01f872d03de 0x273a04ec09d0ec2 0x66c23a87610e06 0xaac153809d0eca) (w 0x2760b7803f0e5a 0x204451859302cd 0xa9c152886d086a 0x1d6401f872d0552))) (q (q (w 0x11d43b040a9813a 0x24cc51c89cf0ebe 0x27c1ee860d0fee 0xa9c15281670372) (w 0x1cb411082a90556 0x2743ac8765007e 0x1cb405487570132 0x19ac3b540a9807e)) (q (w 0x1c043ad82af054a 0x2743ac82ad0006 0x15ba001c75707fa 0x1d6415482a708fa) (w 0x59e0548741013a 0xdc0b380570dcd 0x26bc51c41678eaa 0x53404f875f07ba)))) (q (q (q (w 0xa9c15280971072 0xfc39682a90556 0xc3aa809d0eb2 0x2640a6416f82ce) (w 0x18343fb8a390ebe 0x59c0b786e7047e 0xaac15287550006 0x2743ac803f0e5a)) (q (w 0x17a001c0a90e82 0x17e0548741013a 0x18440fb85c916a9 0x4841ee86cb0d1a) (w 0x20e4081809f023e 0x1d0415482a7012e 0x1cb404e87590152 0xfe02f86e7007e))) (q (q (w 0x20445185930209 0xfc3ab886d086a 0x1d6415482a7054a 0xfe02f86e7013a) (w 0xdc02fc71d06b1 0xa9c1528003007e 0xe9c1ff81188007 0x121c001403f85be)) (q (w 0xadc1d081328007 0x11d457d813915fa 0x6460f40978476 0x27623a84eb025e) (w 0x11d404b83370ca6 0x25c30f81328153 0xaec17185ca8233 0x25e04b84750232))))))) (q (q (w 0x25c26582bb0bf5 0x14a204bc1190152 0x2c407940a98262 0x6cc0fe41198086) (w 0x1924036412193b2 0x484097816d000e 0x48c01781bf04f6 0x1fc37089d880db)) (w 0xaec0df812300da 0x6d805e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1753174),(1,67),(2,1805979736741134346),(6,1277980),(10,14161666199),(14,409860003831472150),(24,69823546729544850863652978),(25,121510397894859),(26,1058470171273437386),(29,1017933376915390515),(31,127008023109774),(32,121510733488343),(35,193138595101796551330933891082),(36,1761304),(47,43435675926542),(51,3911169165216524156938),(52,1067481765285863566),(53,118211392954518),(54,8117504253865174900783),(59,18943588250979731433760804757630607382),(60,517973337956999210),(61,8634067138824910782578),(62,10183021592041931055122),(65,10470162465),(66,87421509443607),(75,129208120197234),(77,70729023284799812738998288),(78,8744815163858044379250),(81,409870999954382877),(82,12215099446),(83,6936818041063652671602),(84,16443408553),(85,14228750536),(87,117570471175457090184601610),(90,43432789852177),(91,10469253151),(92,222849156487367541195838472202),(101,1425454),(107,1548320),(108,14228791503),(109,14564384972),(110,66497598520821549844570252),(111,1058466322915647630),(112,8744747595017273712788),(116,1053956124741918895),(118,252569993078376515249381892130),(120,1288047087694594070),(121,1288047087694594062),(122,100066095161398),(123,1288046537603203086),(124,413),(125,13356005718149586182223),(126,127008761249990),(127,1441281085925613600),(132,86871888756769),(133,579410950266383153657041829919),(135,70730646931632084994351118),(138,50583642456090),(140,10551947481160811274251),(150,14905419600110310195234),(153,1058472920253874290),(155,12081004712),(157,118211392749710),(160,8670960626971792859293),(161,253969),(163,1657384043480326221),(164,1324114368627277863),(165,411078048925814595148352666896638757109794),(166,1040449725315334286),(167,96768768680078),(168,117661637238967),(169,1932092624492707862),(170,8523413677836462268531),(175,14698143901),(177,14497276047),(178,127006882013353),(180,127008761372879),(186,1908873),(187,7505070978808051422927532427984912),(189,71946493676244855658828510660783128590),(190,264949393987766175309473579026),(192,287),(194,986402131404865678),(195,13355924648406880313355),(196,19949416053143706691321866),(197,68726658187306),(198,10994736881380184383498),(200,1058472920589369458),(201,1693479914332643358),(203,977399330801049742),(204,4612095878431219376150),(205,127008761110703),(206,8634058098081557733406),(207,7600878292668978028559),(208,118209782366254),(211,120960775880785),(212,1414190210337841178),(213,10551929466763308425241),(214,12618523262569463603279),(215,1950106471098482719),(216,113813010899089),(218,66498742309037108775616669),(221,15938383244286520385567),(222,1049460223642288242),(224,777520040665255825968759955489),(225,4612095878432226017311),(231,1393953121746632990587091135090559085936132114),(232,6899870500373311791134),(235,96218677321873),(237,792729752825872427),(238,11141234720),(243,96217939001489),(245,14228791441),(248,121510733422799),(255,7505070978810781734718419558088734),(256,121506706440334),(266,100617260679191),(267,282280554095039643588122443794),(268,11289920815357093109778),(270,100617462112370),(271,102816485367922),(272,102816619585650),(273,842273747646120104),(274,6936818044912748806259),(275,102266662445171),(280,202317052370961),(282,8670811983992618975386),(283,37783175096029308653264927),(284,56220991170780567198687263),(285,1058472919313989746),(288,16443408573),(294,8597025012095827361942),(295,102816619053134),(296,128649974259743),(300,12765845015779298992207),(301,8389091360),(304,265742616732360726),(308,120410617634973),(309,32438948806682),(322,481918149437308975),(324,13356483137096637055083),(330,8634062632476034154611),(331,1425440),(337,12215115830),(344,13960339607),(345,127007553347729),(350,986406526230118514),(351,129207314866290),(352,986407629835854027),(354,10551893420373029634070),(355,927828394321231905),(358,309517654508165788313193873442),(359,1468229558850879559),(360,827042477460455760500823244872),(361,2176927492972508094490),(362,14832853192),(363,119857237147681),(366,1017933376915914866),(371,118208171483169),(372,121510599254173),(374,14832697501),(375,13208332681419567013961),(376,571983612963129055019895357466),(377,127008157278374),(378,14429839519),(379,846820507706706249576388157522),(380,8080516178031825715357),(381,118211594543287),(382,21475328047),(383,1396172513025007638),(384,13872654173698647580700),(388,7637875372410832822414),(392,98967926169768),(393,113255671062606),(394,1558296054712582170),(395,1450016),(396,12618554794363857715222),(403,108207347285611608764243998),(404,1630361895557537869),(407,1058466322848104590),(408,1630361895557636173),(410,981903480452710515),(412,393248),(413,481935193277063238),(414,1558296054712647754),(415,10671570977),(416,311),(417,86867257516055),(420,1540279456911376406),(421,14698537165),(422,70730683775565250262589585),(423,856757880895007686586643243027),(424,1504246261309063238),(425,8043708259924848902175),(426,1504246261309063182),(427,111833681743350910123655184),(428,1504245711217672206),(429,1053944578527313966),(430,491552),(431,120409073909919),(432,109412398879115155631464527),(440,3691241495),(441,128652524994609),(442,1396163716931960857),(443,93698650796019503876988959),(444,819741997291266071),(449,10604380193),(451,4612167953621134778447),(452,517967839459205205),(453,4243215057748501389391),(457,8389091376),(458,12470512451469814947858),(461,118211795902578),(462,120410819158130),(463,120410953375858),(465,117661972979827),(467,127008090284239),(474,68723436544032),(477,124259109585010),(479,68727195131964),(480,16443449524),(481,842274297670320242),(482,124256894992498),(484,9663946783),(486,385056),(487,117659959279639),(488,468422194767519782),(489,10604478497),(490,113260167282749),(492,1540278906820018198),(493,1540279456911474710),(494,1558295504352788506),(495,17594266599438),(496,93698613920561149874987046),(498,127558852731055),(500,37783175096033157212422223),(501,13356496664934795034666),(508,216190376380383246),(512,34758794277445106609111062),(513,8388870173),(515,3691397158),(518,8389550168),(520,175930249535535),(521,12214255663),(522,3691397142),(523,47832447205401),(524,950360),(525,950376),(527,432),(528,420),(533,986405979695562867),(538,416),(539,428),(546,923324245609709713),(547,424),(548,827014676889547573699134742542),(549,17594266632214),(550,118208238706833),(551,1504253408134668358),(552,68723436568618),(553,124259512541298),(554,63779392733266),(555,32438814507037),(557,1053956124741918766),(558,10551785325185745502233),(559,986406528108871734),(560,86871082532894),(561,68727262109773),(562,63225878470678),(567,194620672491619),(568,194621209362531),(569,194621209395299),(570,129208120270962),(571,15705358563),(572,15436898419),(573,15705333875),(576,68727195009084),(577,32989308665882),(586,102816619552927),(587,720969),(588,13208332681419566997542),(589,122406174417886809864421391),(594,129207784415402),(599,8523287577596651708530),(604,15638003880),(606,563008782595391505),(608,6490618686566638053019977838395426),(609,69521277926230652866912298),(612,68726658039856),(617,8080493622092751953943),(618,4026925088),(619,517972787932512298),(624,13208904686951492796474),(625,463901001410535438),(626,3288653839),(627,100616052662417),(628,32989308600346),(630,1630431714076123171),(632,129206173704365),(635,11437499287489785290777),(636,355810211233259546),(638,70729761325728686972256298),(642,4026916896),(644,124808731189362),(645,134155586912370),(646,134155586650226),(647,134154512908402),(648,517946946456313882),(650,1035907085977788447),(653,12148154512),(655,309520374849631449993762398248),(656,940943845724080294949532033122),(658,13873626950668336824372),(659,102260554784826),(661,843864),(666,124259244064882),(668,34760639186070445586989094),(669,15435980888),(670,1441254145943535646),(672,57179906629649),(674,846820508149126327687409426454),(675,1751936541212688394),(677,1769950939722170378),(678,113811266068646),(679,14315123789751604543522),(680,2312442301262406305528384630046738),(681,1823994135250616330),(682,1842008533760098314),(683,15089887040847405711394),(684,86869271273502),(685,1896072624640409638),(686,852056),(687,3514655),(688,3547451),(689,15503999127),(692,3154378769),(694,127005338452127),(696,247607957310063223078939590666),(697,846820507706404471567714803734),(698,3547423),(699,14499591230488700059682),(701,59485062437019639940397353020015870024),(703,1777767),(705,3186983),(708,3187015),(716,69823362131481580149137523),(718,3547439),(719,15638077608),(721,34456821090472030252523530),(722,96768164479022),(723,3383607),(724,391856600371109905),(725,247723820377620494),(727,4243142988607644950553),(729,119861197004915),(730,103367400792108542871592982),(731,563013181917323351),(734,10551929453568162258970),(739,216190376380416014),(740,3547457),(741,8707921672962785788108),(742,10551803340134145040398),(744,129207784677578),(746,14942313105852063088706),(747,15052993570294320398402),(748,3318109),(749,1842027226665984034),(750,396364600662482975),(752,17044175241230),(753,11585118278274758623263),(754,14942313108601580388418),(755,13651113095330943262770),(756,409868250168680467),(757,3514703),(760,37782621626142656186245154),(761,15503843503),(764,96767694741550),(767,1058448728514699406),(768,1058470171944542412),(771,93702598165046504173453352),(772,4243233054552609906714),(773,32342123373969347006685210),(775,3514715),(778,1053962173465280654),(779,96768433111086),(780,517964540790104090),(781,127008090284191),(782,1396163716932059167),(786,1504317188130594886),(787,12765664862997775466522),(788,2250768519609297657881),(789,522480784801194034),(790,129205167054999),(792,8707921672962785812686),(793,3416427),(795,247724370334834713),(796,1396214296614461471),(797,175925820121117),(799,32342566095827116572925966),(801,10133889074),(802,14955417426364607916704153666395979791),(803,1666451723256750181),(805,563013182521401386),(806,3449203),(807,1540278906014588953),(811,1540278906819698713),(812,202317387915281),(813,1053945129088696474),(815,8523229028602338467990),(816,262161),(817,1062978719843835950),(819,1288077324264357913),(820,37783248892002355976142882),(821,343),(823,68727262240828),(824,15503999151),(826,202317387923503),(827,127007486197935),(828,63779392602162),(830,113811735707807),(835,68726658138172),(836,103912238375019),(846,1017933926604423282),(848,124259042738290),(851,842273746773524594),(862,486447589735653418),(865,986407080079966322),(866,1040433780786192499),(872,270233571908861974),(873,102816686727282),(877,8338914727845095194738),(891,1693479918091288630),(893,8375664079363223412878),(899,2312442300355490579888528234397719),(902,837770147146154099),(906,120411020517490),(908,34458075469070690897117216),(912,104576031409769848825667615),(913,113260301500449),(915,1099002566443196530),(916,846779546565165170),(920,463919145969901590),(926,1017928976990388338),(930,68727195140188),(952,70730646877534465519370282),(953,124257364795506),(955,886435798775263908915116195919),(956,990912328974811250),(957,1751956333227474983),(958,58830449360938),(959,842273747041992818),(966,517946396431958042),(970,65894058065325255209631776),(972,846779546565034098),(973,115460667228248),(977,87421241901089),(979,7505070978810781986970028349177906),(981,842273197286178931),(982,70730646661362233630933022),(983,11678122033),(984,463909248217505814),(985,196819561537571),(987,11141234737),(988,14942272563556993196059),(989,102816619290738),(990,3383655),(991,463918595676708878),(993,1657393389530382383),(994,13577857567431432994846),(996,247615514018881117783834509330),(998,8486213898727913283599),(999,109413957820530),(1001,4612212995665527406632),(1003,96218408665120),(1004,409860003831472142),(1005,118761685909711),(1007,100063879880727),(1009,8043708259925788049435),(1010,7600878300365559554063),(1011,8338910223695779127410),(1012,120410952818802),(1014,12322906976431257542670),(1015,1612351895698726950),(1016,7261682063565781206096727329161263),(1018,100617193595030),(1019,3481959),(1020,491568),(1023,517963990832963606),(1024,1058466873409683663),(1025,1053962167894270027),(1027,12214255649),(1028,100059517992992),(1029,1693479914332651550),(1032,86871082672158),(1033,12483526717),(1034,27649245216),(1035,109412145684622),(1036,1058448728514674830),(1037,12483739702),(1038,11142297321521979711530),(1039,101167352111254),(1041,21475221536),(1042,12618036865563303231567),(1043,111834013960417611940257874),(1044,13208386729563971575887),(1045,1058455326389821582),(1046,12322888959833724805134),(1047,8486322015906839584791),(1048,11142315338119512449038),(1049,1540347076943732758),(1050,113812742217870),(1051,87421241925774),(1053,8389550183),(1054,175930249535536),(1055,247615514129579597174357114890),(1057,202317387653161),(1058,8634004010904221769771),(1061,1693473321020981338),(1062,2629947),(1064,247613398288011824690650169360),(1069,3449143),(1071,8634112156672665083962),(1072,8634112154473641828406),(1073,1053962173465026702),(1074,3416379),(1075,91277847448039477437923375),(1078,47834259308566),(1079,121510733004833),(1081,3481903),(1085,102816485294234),(1088,126451152937062),(1093,1040432131183337622),(1094,3416445),(1095,932341891634380959),(1096,14315123807345938333762),(1097,98967590600828),(1099,986391133402873998),(1101,932341340804694166),(1109,1040432130981970062),(1112,197370726645808),(1114,128653330300989),(1115,196819494158374),(1117,8633787858466026315806),(1120,3481969),(1131,118211460325521),(1132,1053962723422486682),(1135,563013731270230048),(1137,8486484158686758821927),(1142,16617114724944771795730637837180223498),(1143,102816753819802),(1149,247613398103517356855681761290),(1152,3416435),(1155,1666400589322010674),(1156,1053944579131490446),(1162,13208332681418425950255),(1170,25233776728),(1177,3481963),(1178,25233760344),(1179,103915594293390),(1180,96218677321870),(1181,11585073225236054728730),(1183,8043744286519219970071),(1185,113257550340174),(1186,1711436585058926652),(1193,3449191),(1199,14430126247),(1212,1053941280395296874),(1213,206715971362841),(1214,1693422187086274585),(1220,355810211233259542),(1235,409871001766641678),(1236,927840490828922958),(1244,10551929440923711389721),(1248,7708107968795399030618547114442786),(1252,175930249314333),(1255,1630371791766306890),(1257,104576695564619044209549341),(1260,936845490254913676),(1267,175930249486368),(1281,1058448728716075162),(1285,87421510402081),(1286,3514711),(1287,23019192408),(1290,3547447),(1293,14497276114),(1296,13960339658),(1301,127008761110694),(1308,196819494387782),(1310,127008090284215),(1315,128658095661223),(1319,108202698242195238399959087),(1321,15089999657227509891106),(1324,127000640020519),(1331,175930249535520),(1338,111829881506892948957519927),(1339,8486430115490425069607),(1345,1657393389329047629),(1350,1711436585595920476),(1352,1666456668710273139),(1354,21476384800),(1356,916177787583101432530488442964),(1365,127008090284182),(1370,175930249535529),(1371,51509653890049695051188111275354030114),(1372,14021219025409400537148),(1373,247605539200129040543652315146),(1376,108203104088588605979025455),(1386,1058470170803519662),(1387,1040445877025063113),(1390,10551929453568162258958),(1394,86441553801713007995387935),(1395,113812741644303),(1396,12617969311018801094687),(1398,163425616602537183590800834570),(1401,127008761307319),(1403,127558852665527),(1405,127008761389254),(1407,114363102470286),(1409,563013181245980704),(1411,117659958239255),(1414,61057653792546199668441134),(1415,11812593815),(1417,1058449279075868826),(1422,109413152407694),(1425,936862535235526815),(1426,8670987648019868377263),(1429,86446239720618523787264014),(1432,1040428282691272873),(1434,127008761233447),(1435,13651113095330338922551),(1440,7600896314764337471503),(1445,8634058125027579388063),(1446,1058470169796755610),(1448,1040432681274695830),(1454,127007553347743),(1458,166029410254886),(1463,1396179110363324454),(1467,15503999119),(1468,206716575572072),(1471,21476155440),(1480,1040450824827379878),(1481,96218006151318),(1484,11812593834),(1485,981883686357368922),(1490,101716571013289),(1493,837765749569536142),(1494,842269349196808334),(1497,833266548525547670),(1499,247606446115881703097323814922),(1502,118209782366383),(1503,118209245347999),(1513,247615514129579598823826194466),(1514,91819959640206),(1517,1053929182612791326),(1520,96768768680081),(1523,202317388111920),(1524,202317388111919),(1525,128656685768782),(1527,12765628834750780792858),(1528,990912328639144093),(1529,15638143144),(1533,1058472916629209118),(1535,128104850071694),(1538,837701420219359255),(1539,837769590141607959),(1540,1058466322848276625),(1545,981886981669904411),(1546,96768767614991),(1547,224308023345251),(1549,1035941172315086919),(1550,12349530255),(1551,127008760987814),(1552,15436054633),(1553,8707921672960638042284),(1556,96217938968721),(1560,128658296356969),(1562,13355924648408021327914),(1566,86867391995934),(1576,25233883239),(1578,990912328102273181),(1583,113811198918822),(1585,1053944575707963435),(1588,129207784317098),(1590,120410617364555),(1594,129207314809039),(1596,1040418382992457758),(1597,62476251390326538038186455142729318434),(1599,1396179110363324438),(1607,963872585442344983),(1609,1035926881885814886),(1610,896331460222980056011221336171),(1611,1396163716931960863),(1613,10738720922),(1615,175925887229977),(1617,12550660253),(1619,117660227149882),(1620,1441280530733031472),(1622,126454441230369),(1627,226506643922991),(1631,129207784399023),(1634,1396146124410445865),(1635,102815075917981),(1641,100617260679327),(1644,981863889644036127),(1650,1040455771018879144),(1651,126458199326809),(1657,1053910490243981411),(1660,203417369329699),(1661,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2539051 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c4031838306b9 0x1eec369813702d6 0x34c06a82910526 0x18e05d872904f6) (w 0x1fe35786670ecd 0x76401b81e30b8d 0x34e0ac81951032 0x31d206ac44108d1)) (q (w 0xd6300831d006a 0x29da090c1eb08d1 0x21ec09b41238f9a 0x4e60ca85ff175a) (w 0x20b3ca15192d 0x5b616182df0bba 0xfba0b7c1110df1 0x2aac1728afb0a12))) (q (q (w 0xce40e2816682e3 0x60e04883df083e 0x12b424982eb0a59 0x8c22788fa8373) (w 0x1f244d3833d07ba 0xc1c683f507e6 0x4ac24c870a838b 0xc476412b824a)) (q (w 0x74e0a283748393 0x17920bec00302f9 0xc002422f8006 0x8fe0018552800b) (w 0x1752152c0030aa9 0xc44842a78006 0xaae00185d68553 0x152a156c0030a8d)))) (q (q (q (w 0xc4e042af8006 0xaee00187b88573 0x62216fc0030cd1 0xc63d41898006) (w 0xcf6001849a866f 0x15c2057c003015d 0xc05c43918006 0xe5e00185a28173)) (q (w 0x17c21d2c0030c89 0xc0bd43af8006 0xee6001885082f7 0xb32023c003008d) (w 0xc0e742cd8006 0xf8e0018aec839f 0x1da1f3c0030981 0x18c3bf40038006))) (q (q (w 0x1de071837880c7 0x166209ac1350369 0x89c12941b585ea 0x5ce2cf813102e6) (w 0x1a02113c1810b99 0x15a434542538ad2 0x115a113c253044e 0x1a0c37286c103da)) (q (w 0x7b606583d3044e 0xa7c113c2630395 0x157c2e4859d01e6 0x1352129c437083e) (w 0xf3c225426383c6 0xfee1cf842686f3 0x54a0b7c16f0d7d 0x106420a843709fe))))) (q (q (q (q (w 0xc2c3ba41538112 0x10260a1868a87fb 0xa7459584610506 0x10dc2af80f90b7e) (w 0x115e08886aa883b 0x1be435f81810355 0xad418f41818eea 0x1fd412684f10972)) (q (w 0x1eec0ec84790946 0x4c0ab8b25032a 0x10720d5c059001e 0x12c01b81ab0706) (w 0x323c05a41ab80aa 0x1afa126c7430d16 0x11443ba869f0b52 0x9745d28179049a))) (q (q (w 0xe0c10284610002 0x1fa460e8257043a 0x154025800f02ae 0x55c38681ab00b2) (w 0x34c230400f801e 0x32fc13a8479013e 0x4dc17c81b30212 0x146c3dd8055174a)) (q (w 0x6540ec804b0356 0x3e60e8157001e 0x77c12a816b026d 0x9540ab8bab1766) (w 0x34e0ab800f1032 0x4260ab800f0fad 0x444355883d0d7d 0x16fc29e80f90b7e)))) (q (q (q (w 0x77c0f1810901f2 0x3c40c80d30126 0x26409d400f82ae 0x32c1e9850481a7) (w 0x37c0624109801e 0x24c081810508ce 0x1340f640c58212 0x3c062803700ae)) (q (w 0x15e1878186809b 0xa6132802904cd 0x31614381a90a85 0x1cf206fc2ad0a9d) (w 0x136c35e410988ea 0x1e629c80788277 0x2d4202fc2cb00bd 0x213414e41878cbe))) (q (q (w 0x176c15541a99276 0x46400e83e28357 0x32a0ecc4370abe 0x8cc28741ed89f2) (w 0x17cc0654233847a 0x9362068752847b 0x157212ec33d0259 0x44132c4a3094e)) (q (w 0xb9430d83f10f46 0x14ac34c4267812a 0x40c0b183f10236 0xb9c04a804904ce) (w 0x1b41ad4095820e 0x1c5406d82bf0706 0xf4c5f8895f0fd2 0x1c54174839f012a)))))) (q (q (q (q (q (w 0x21ba0b1c09507a6 0x1b40654267812a 0xbc032c0650096 0x11a41e9838301b6) (w 0x1b604a810704ce 0x37601780dd0889 0x1c34403878d0499 0x37404f80bf0012)) (q (w 0x7f409b81e102f2 0x2c00389d9026a 0xe0c017806d003e 0xfc41ff80db07a6) (w 0x58c04a810708d2 0xcd40de400984ce 0xb6c01083030fb6 0xe0c234844305da))) (q (q (w 0xf4c0048095020e 0xba40324021812a 0x8406d8383005e 0x19604a83d3020e) (w 0x206419280690689 0x7f409b80dd018e 0x2c00389d9026a 0xbc46b8065003e)) (q (w 0xe0c1ff80db05d2 0x41c004802107a6 0x4440ce4007812a 0x172c21b85eb06a2) (w 0x2aac1f684790586 0x260038369012a 0x3e432a81110325 0x1562005c47b0ac6)))) (q (q (q (w 0x18c423584550222 0xef407080090016 0x286c1c283990736 0xdf417683ff0e46) (w 0x1241c081eb06fe 0x25408383d30706 0x5ac1884007800e 0x1442004c1df03c2)) (q (w 0x44c34d400b9026 0x14c065401f98f2 0xbe08e844c8043 0x1261f6819707dd) (w 0x1961e8855b0841 0x1a61548589059d 0x32a036c18f0195 0x17fc0654095975a))) (q (q (w 0x3761418b02818f 0x32a070c6710195 0x305c177411d8272 0x32a09acbd3054a) (w 0x4f412440ff81fe 0x58e11f85868273 0xfa20b5c15519c9 0x1bb437c86f5071a)) (q (w 0x2d420c7c6eb1176 0x24426941978012 0x7360f781cc837b 0x61e0ac8187032d) (w 0x61a0cbc81306b9 0x112c0798081006e 0xbc20c3c4370abe 0x18ec36341df8102))))) (q (q (q (q (w 0xa0c0ef819883fb 0x195c35541998166 0x70c0cc80ca83bf 0xe411583968333) (w 0xd741ef844b082a 0x70e05981868073 0xa5a0f6c0b303da 0x61c06541c38386)) (q (w 0x11ac0b5422b89f2 0x26240ec80cb0a06 0x2b611580ad0486 0x32c0b58a911115) (w 0x279c0568081079a 0x172448087530a32 0x1bfc3a1841f086a 0x6660cc8774815b))) (q (q (w 0x112a056c0ad03da 0x2bc1688745081e 0x12c427984ef045e 0x14bc096854f0bbe) (w 0x14641458a5308c6 0x195408c8753049a 0x157c2f581f303ea 0x10dc19c80f906ba)) (q (w 0x1d2437f87430e56 0xdc407a81fc815f 0x2bc20f801d0b92 0x1e3a056c48f015a) (w 0x17243a3829d0506 0x2b605680af883e 0x22aa0ecc1f71029 0x14c23d81ed899a)))) (q (q (q (w 0x102414b81b102d6 0x7720e1c1c3015a 0x1a4c14b815900a6 0x70c05680f903b2) (w 0xf640d786028387 0xb0c000838d0122 0xdf40298365007e 0xf3406581430d16)) (q (w 0x76605681c30e56 0x457280f50d8d 0x15d401b8281007e 0x76420f87d906ba) (w 0x1aca0ecc1c3015a 0x20d400082c30b5e 0x50c3498053007e 0x1d1c39983cd0196))) (q (q (w 0x2b605681c303b2 0x11bc2db83890875 0xab415286130c46 0x184c01382ac8387) (w 0x20421d821301ee 0x209c2db83890a0e 0x107c2ba816b08d6 0x183c1ee832b19f2)) (q (w 0x2cc30c838d086e 0xbac1f9806881ef 0x15d4162886d0ffe 0x183c1ee832b083e) (w 0x1a630c838d086e 0x72c418802d0385 0x7bc03480eb011a 0x33e419580f70196))))))) (q (q (q (q (q (q (w 0x183c48083dd0c8e 0x10dc21a86190b3a 0x2cc1c6810d083e 0x1c00081110d56) (w 0x444359848f015a 0x119435540f7815a 0x1c00080910222 0x2b407b81c3900e)) (q (w 0x24401f8000815b 0x3de3ec801d006e 0xce20ecc4750335 0x279c23886230bb6) (w 0x1d3c1858753139e 0x8ac27680b30e92 0x25c20f85c9091e 0x7740cc874283bb))) (q (q (w 0x2bc05684350c66 0x15440b186068333 0xc2c0f981f50bd2 0x1d3c19c829d079a) (w 0x28542e487490e56 0x13b420f85750232 0x1cea0b1c4350c66 0x24440d41dd86e2)) (q (w 0xeb415285f7072a 0xc2c3908bef0bd2 0x58c059801d03ba 0x107c2ba811909da) (w 0x10d431984370c1e 0x25c0cc80af0f2a 0x76056848f01c6 0x7404b80e9052d)))) (q (q (q (w 0x154430e40af815a 0xc1401f85e90002 0x7d434581b100a6 0x50c0658a1503e6) (w 0xf3420f833906ba 0x2b43a486ff0e56 0x202201fc0af003a 0x2bc00e803f01ee)) (q (w 0x1a4c029814c807f 0x50c0658081127e 0x1d1c39983cd04c2 0x7600e80af007e) (w 0x147c337403f88ae 0xa0c07d8ab509d2 0x172405982c706a6 0x38c21a8633083e))) (q (q (w 0x3a60ac8908815f 0x94405780f78096 0x2b401f8097091e 0x182c39140af803a) (w 0x25c05780cb04a2 0x1c000803f0166 0x1acc00e80ad01c6 0x76a057c01d0222)) (q (w 0xa0c41e84e903c6 0x2cc20f85c90d7e 0xe4c3ba40fb806e 0x3ec06581ef008a) (w 0x2cc2f08c97027a 0x201c0488111007e 0x1c20f8a150002 0x444359801d015e))))) (q (q (q (q (w 0x2b404b403f803a 0xc241918362815b 0x167435d8831006e 0xdf406581ef083e) (w 0x2b435583c9069a 0x44407183d3020e 0xc8a057c03f003a 0xf240d880530612)) (q (w 0x2b407183d3020e 0x20c201fc01d007e 0x4fc13f879d04ba 0x32a4094820d040e) (w 0x105464b82fd107a 0xfc06581ef0d56 0x107c2e4859d142a 0x440380910222))) (q (q (w 0x7405780ad000e 0xfe11f858e803b 0x11406581ed02d5 0x5ac0654053806e) (w 0x7d455b40ad879a 0xa7419c827f04fa 0x8aa057c20f079a 0x56438640fb813e)) (q (w 0x204c24087528233 0x10a20a6c42d0882 0x3ee3a1814d01f6 0xfb405080810da1) (w 0x10416c800d1026 0x58e00e82d50882 0xfc406e822b0ee9 0x58c214809f147a)))) (q (q (q (w 0x28f206ec01d01f6 0x7406e831b01b6 0x34050822a81b7 0x250c46f877481bb) (w 0x10b4220881301ba 0x157c03f40dd803a 0x3c06584f9086e 0x3ec06e8429013e)) (q (w 0x46206dc01d01b6 0xf341ef80cb0102 0x37606d874300a6 0x3c06581ef04a5) (w 0x36e06e80db00a6 0x3c06583b50ee9 0x7aa06dc0dd01b6 0x11a42378a990752))) (q (q (w 0x1a2c11c86230bee 0x193414588130bb6 0xce40a1851907e2 0x1d4c126842106ba) (w 0x1bfc3a1872b029a 0x36c00e84050e92 0x3761e3848f0976 0x204c05081a91035)) (q (w 0xdc423240fb801a 0x36c06e80fb01ea 0x46610883a481bb 0x112c1ef84150192) (w 0x1d0c3958091032e 0x11920a6c4050dfe 0x53407d80f50122 0x7406d80dd0002)))))) (q (q (q (q (q (w 0x1744019813281b7 0x308a019c475087a 0x8ec60f809d025e 0x11d456a831b02ba) (w 0x36c00e809d83b2 0x3ee1ce810881bb 0x11a40d783f10375 0x7ac1ae88130472)) (q (w 0x1d0c39580b50d16 0x65c13080a4816b 0x4cc1c28033016a 0x1b6c00081bd01f6) (w 0x7406d80dd08ea 0xb540f88ad68067 0x540b98c74816b 0x2d40ae8af71002))) (q (q (w 0xdc2e340db863a 0x27c33b87af06ce 0x31d4214837d05c6 0x74019831d016a) (w 0xe2410583368067 0x3e432a85190a06 0x72a05ac4210c9a 0x32c029817903de)) (q (w 0x11ac0b584cf09a2 0x2ad429f84d9016a 0x107c2df86650b3a 0xa0c28c848101f2) (w 0x44400086bf0d4a 0x1aac3918033000e 0x14e01980e30222 0x24423284570065)))) (q (q (q (w 0x1c0008053100e 0x100406540538066 0x19dc04f80910d16 0x31d4214880706fa) (w 0x4029831d01b6 0xf4c2208113000e 0x14e00e803301c6 0x216c1618b35192d)) (q (w 0x201c23a842110da 0xe140038001037a 0x74019809d0212 0x11ec056403380a6) (w 0x3a406540538066 0x27c15e8000813b 0x262427c81830102 0x522056c7430e56))) (q (q (w 0x7d42a7858305fa 0x3e42df87f903e6 0x36e0928b64816b 0x10f421f80410061) (w 0x376409829c8063 0x3a607c85bf0882 0xdc445808107bd 0x27c21389090a12)) (q (w 0xa5c0ac81870336 0x74029803301d2 0x3a65a081cc80a7 0x39c022884505a5) (w 0x167407180e9039a 0x55460f40e9883e 0x5ac06580e9027a 0x426029803308f6))))) (q (q (q (q (w 0x10e40bf85d90259 0x62c19883b30a46 0xa0c55a866f0d0e 0x1a2c342869508d6) (w 0x3dc0cd869f003e 0x16fc1e980c9080a 0x7e21a863301f2 0x1f0c421836b0599)) (q (w 0x1d3c3a984db03de 0x3e431e87490e86 0x1674418825081ef 0xfaa097c1ef083e) (w 0x18cc0978045038e 0x3a409280f7086a 0x38c089801f0196 0xcc029801d0212))) (q (q (w 0x4bc2358a2a825f 0x7c06580e9027a 0x7402981090226 0x2bca074c03301c6) (w 0x42601980e908f6 0x19d434d84db0d3d 0x52a097c36906fa 0x15743888c630966)) (q (w 0x1674141827d04fe 0x24d417e81ef083e 0x32c09780d507e2 0x7c2df863d0caa) (w 0x41c121848f01f2 0x2dc08981110d56 0x38c074810900a6 0x1d0a00fc033003a)))) (q (q (q (w 0xf7c22586ff0232 0xdc40648465082a 0x2de1df873e80a7 0x16fc06e805301e9) (w 0x7c00e840501f2 0x3261b8826080a7 0x279c14681f501d9 0x1d4c19c829d0e32)) (q (w 0x1d2437f872b015a 0x16fc029801d091e 0x292029c01f01f2 0x7c02981970192) (w 0x2b6160877880a7 0x32600f80a5032d 0x3763a783bf0ea5 0x5a400085270499))) (q (q (w 0x984019847b00a6 0x5a400080c90122 0x3a6019805308f6 0xc61d380310159) (w 0x10540118075008d 0x60c1ef844b0072 0x98404883470dfe 0x32401880010122)) (q (w 0xc6029801d01d2 0xe6018801f0385 0x1a7c34a82830169 0x143c05484b8808f) (w 0x2ba416183850946 0x3541f882f30bba 0x1aac103804703d6 0x4a41028c97027a)))))))) (q (q (q (q (q (q (q (w 0x108420a8a0d10b6 0x244247807b086e 0xf4c22081110226 0x4403803901c6) (w 0x740188107000e 0x8f2023c033003e 0x1104234837d0136 0x41c40380e307a6)) (q (w 0xc40898033003e 0xf0200ec01d008e 0xe1425c850f0262 0x2e440b68ae90946) (w 0x216c1028c97027a 0x10dc2108415141a 0x11c00e83f10122 0x1c00088070072))) (q (q (w 0x1dc200ec01f0062 0xb2c0e2401f8986 0xc6046838d104a 0xb0c45b84e50671) (w 0xdc21089530092 0x1c2c05787388073 0x216c07c85bf0f22 0x20ec3a640478842)) (q (w 0x31fa029c7530093 0x3c39f407b86e2 0x1d4c210885b00f6 0x3e42df88230196) (w 0xca426e84f480f7 0xec417582aa811b 0xce429d8c510bb6 0x1d4c07c865504fa)))) (q (q (q (w 0x11b451c87110f3a 0x10844a987a50f52 0x1ea4236808d06ba 0x18cc3d28c2100f6) (w 0x7407c84350c7a 0x3e00780ca80f7 0x1ec00e825b0091 0xe1432b80008093)) (q (w 0x110435f842707f6 0x17c077800280f7 0x283403d86dc811b 0x304c3a980a1086e) (w 0xaf203dc09f0092 0x1944292409b8132 0x87400440a18aae 0x2640ab8bbd04aa))) (q (q (w 0x55c00440a98196 0x87412b40ad903e 0xf340658157015a 0x3cc01b844b0102) (w 0x124056c4370abe 0x1ac06540af80f6 0xe5415285f680d7 0x3a61cf82fa8193)) (q (w 0x1ec05787df0895 0x2be1e6800e80f7 0x4b2025c04b0195 0x1d1c14681f50576) (w 0x299c14e87490dfe 0x3e42df89e70672 0x112c5338c0681db 0x2bc07c85bf01da))))) (q (q (q (q (w 0x7d455d40af80f6 0x136c5f386bd03e6 0x1d3c3a68749079a 0x3e42df89e70c7a) (w 0x1a2a076c7470162 0x7dc0658369192a 0x2f9c5f484f503c6 0x3b43f184db0952)) (q (w 0x18f43a7874d01c6 0x10bc06440ed81f2 0xc2c5f785e907ba 0x157c079860f0086) (w 0xe43a140c9886e 0x112c07980810192 0x10d42af863301da 0x1d343a3874f086e))) (q (q (w 0x2bc03d801d0dfe 0x1ec12d83c70092 0x3bc29387308073 0x6c2064c30b00be) (w 0x2aec34584c5060a 0x32c0f981f503ee 0x1f8c26d8be917ce 0x18f407180b10192)) (q (w 0x16fc4f387470e92 0x26e435540c981f2 0x43a6874f0192 0x18cc12d84370abe) (w 0x1ec00e8039086a 0x272405c4039815e 0x234001802b00de 0xe07c85bf080a)))) (q (q (q (w 0x10a422088130099 0xe140ef402b863a 0xac23b869d0d42 0x26c00080030e86) (w 0x12401c807b013e 0x10dc506874d0dfe 0x2d040544003803a 0x3cc647803701d2)) (q (w 0x10dc2af80030896 0xe07180390092 0xa015c81f0195 0x1382001c07b04b6) (w 0xa7416185bf0f7a 0x110402088130d86 0x7436d83fb08d6 0x27c00180490072))) (q (q (w 0x1d417f85508073 0xd7420a885b051a 0xe400080910842 0x1bfc3a4804900f6) (w 0xc395801d0e9a 0xc3958c050896 0x34a001c07b04b6 0xd3c0e2403980b2)) (q (w 0x17ac2af838b0596 0x12621b860f141a 0xc026c0e31959 0x124359407b803a) (w 0x444000812b00f6 0x1084326864712a6 0x1c8c00e8003000e 0x1aca046c00301c6)))))) (q (q (q (q (q (w 0xc08884570166 0xe0c1be8a208137 0x4313830501c6 0x1acc21b860f000e) (w 0xc088808d0136 0x26e05986aa811b 0x1cc4054c3f5107d 0xf7402f80eb0086)) (q (w 0x1f22057c0070002 0x2bc205882507ea 0x28341a78431085e 0x421b860f0abe) (w 0x8bc29940b3800e 0x3e432a8315060e 0x2e631084370c1e 0x2bc117840b1049))) (q (q (w 0x17ac31080b9089e 0xb2c21b860f141a 0x2ba05cc0070002 0xb2c5f7830b089e) (w 0x125a057c0070002 0x326003800107ea 0x26a069c5231571 0x20b204dc0030222)) (q (w 0x1cc418680eb026a 0x183c2f5812b015e 0xe3c2108953086e 0x11ca074c0070002) (w 0x183c2f580af0172 0x10844a987b3086e 0x1dd460d8a390f3a 0x254c00380010952)))) (q (q (q (w 0x2a407440af8842 0x1c0008a83061a 0x12a43d980f90c7a 0xc5408a842112a6) (w 0x157c03f84370c1e 0x1ec04d80af086e 0x740018007011a 0xa0c06983e68153)) (q (w 0x2cc295874307ea 0x40548431085e 0x3e433286550b7e 0x1ecc046809b015e) (w 0x10844a9807b0952 0x2a600e8003000e 0x2a4057c48518a1 0x2a603d80f90caa))) (q (q (w 0x2ce00181110d7d 0xb241fa85dd042d 0x178c1d780c501a6 0xe3c3558283156a) (w 0x199432a85bf022a 0x1ecc20f856101f2 0x2e621089530952 0xee427a85370a5d)) (q (w 0x10c4217852b07ea 0x44408980010172 0x1c07c86550c7a 0x2cc05784a9068e) (w 0x1ec046809b0152 0x1acc00180f90caa 0x352046c0030222 0x1cc441683f106d2))))) (q (q (q (q (w 0x26e0038001020e 0x195428c8c5100f5 0x352054c0b301f2 0xe741ed81eb07e2) (w 0x27c0728427070a 0x11040038001020e 0x2bc04d82c6815f 0x26e07180e501ce)) (q (w 0xe1406a86250849 0x11041a483d907e2 0x10941f881ac8167 0x17c1b4830501aa) (w 0xb2c05980eb105a 0x17ac0038001020e 0x1fc2208437141a 0x157c054807b0136))) (q (q (w 0x1c21b8a0d0bd6 0x23400180e307a6 0xdf42bf80d480bf 0xf4c02f804d0706) (w 0xc00e810701c6 0x7d41504003811a 0x1ee12d87a880bf 0x1aaa03fc13d04c9)) (q (w 0x39c113408d82a6 0x2a604f83788137 0x1e2059cb1d06cd 0x12ac108820902fa) (w 0x1d240a287f10496 0x216c3a7872b0e9a 0x32a03cc42112a6 0xc4c49240b9982a)))) (q (q (q (w 0x14ac3a640c58ede 0x3a61b8844a81c7 0x29d2076c10b0e5d 0x2f54484406780ce) (w 0x250c2f340ef80b6 0x13dc35940f58ede 0xe14636877c8213 0x42e210864d0a0e)) (q (w 0x192071cca701c5 0x2cda032c1450952 0x1b9437988bb0ab2 0x1e3c1b7833a8227) (w 0x45634f87751836 0x23208cc0890d55 0x32a046c001194e 0x55c0654129832a))) (q (q (w 0x16602c80ca825f 0x32a09ac15b0195 0x784065405580aa 0x5360ac80ca8297) (w 0x32a027c04f0195 0x16c065415383aa 0x5560fd80ca80b7 0x32a0abc1f90195)) (q (w 0x24e40654159926e 0x57637d80ca82b7 0x32a0b1c1bf15a9 0x2cc406541699696) (w 0x5b65cc80ca82d7 0x32a0b9c1d70195 0x2064065417f964a 0x61e44d80ca8307))))))) (q (q (q (q (q (q (w 0x32a0c5cb0f0195 0x2ffc06541959646 0x6a661480ca8333 0x32a0a7c14f0195) (w 0x3024065419b8336 0x6be62f80ca835b 0x196a053c0a70195 0xf9406541b1837e)) (q (w 0x6f658980ca8377 0x32a0dfca030195 0x74406541c3911e 0x7365f080ca838b) (w 0x32a0e8c82b0195 0x8d406541d5997e 0x76624a80ca83af 0x32a0edc54d0195))) (q (q (w 0x79c06541dd8c5a 0x78614480ca83bf 0x32a0f3c56d0195 0x6d406541eb85ea) (w 0x2600480ca836b 0x32a0f6cb930195 0x3bc06541f1977e 0x2ce05980ca81df)) (q (w 0x201cc0390195 0x1c04640cb800e 0x193c52c8374811b 0x7e635585270a66) (w 0x169203fc2c300fd 0x2dbc19c813d03c6 0x2820fdc41f142a 0x19540fa81f304fa)))) (q (q (q (w 0x28607c833906ba 0xcba0fec52307cd 0x1be2103c05b017a 0x82e372820984b6) (w 0x51c1f3420d8006 0xebc40580d305be 0x22342df865503ea 0x1fe41f983f51182)) (q (w 0x14ac223843501f2 0x1bcc37786df0952 0x32c37c81478506 0x7d600186e5041a) (w 0x7ea108c5f90d15 0x308434f80a1009e 0x84453387110f3a 0x16fc19c81e303ee))) (q (q (w 0x2861e681f501f2 0xb2c32783f7141d 0x81c0d6808283f7 0xa0c54181fc835b) (w 0x7ec1f984850d7e 0x16fc254852b18a2 0x4ac07c86550c7a 0x2d20fdc42112a6)) (q (w 0x1ae4141837501a6 0x4ac0fd87910f4a 0x28544a980c50192 0x10842df86550cca) (w 0x38c0d680f9083e 0x7d405080cb000e 0x20f461084fa816b 0xda40f185bf0c7a))))) (q (q (q (q (w 0xac40c580e301f2 0x1c083805b0206 0x7ea095c1f50142 0x1c07180c50192) (w 0x3e432a80a10196 0x10c415340c58256 0x7cc15c812d085e 0x2ad441e80d30192)) (q (w 0x1e443d287890506 0x1994062874d0e16 0x2d407c85bf0caa 0x14441b40b58142) (w 0x32c03280b480a3 0x10443d240658142 0x3e42df80650e9a 0xd0c63f4065816a))) (q (q (w 0x4f408c8248816b 0x285419c81e30b4a 0x11fc28140c5883e 0x1c401f40e3890a) (w 0x9409381a3031a 0x20745b782450492 0x7bc17e814509c6 0x7dc027868a807f)) (q (w 0x2d2062c339018a 0x1a2a05ac41f142a 0x1b2400081f7005e 0x16fc4e480c50672) (w 0x18a464f402f81f2 0x3e42df86f90d7e 0x4ae08f81968233 0x63603280330415)))) (q (q (q (w 0xce40f181f70421 0x7c608f81f0835b 0x1b920c6c18d032e 0x40328033016a) (w 0x31400040b5831a 0x2ada05ac0b5031a 0x9fc13e8161024a 0x28541ae833916de)) (q (w 0x108432680e3083e 0x123c05a80c5841e 0x9fc01440b580ca 0x5242c282af0aee) (w 0x23c259851d07c2 0x157420c8865142a 0x83c21a841f082a 0xf2c48386f88053))) (q (q (w 0x10d420a80291202 0x83c37786df0196 0xcc24780298dca 0x2d20a4c0b500ca) (w 0x2040f64161811a 0x41c1078415031b 0x2d60b08149016a 0x71c11f80230f19)) (q (w 0x2dbc662817b025a 0x2854047827f04fa 0x107c20a80cb0ff2 0x1bbc1e681ef041e) (w 0x2d2011c6e50dbe 0x71c0bd4149879a 0x27c241878d0532 0x2dbc07181251416)))))) (q (q (q (q (q (w 0x28543268081011e 0x32c20f8421082a 0x2340a44161841e 0xcc05a802302c2) (w 0x382011c14900ca 0x194011808d88ea 0x108c64d40b5879a 0x25c07d813302c6)) (q (w 0x11d405a8107011a 0x90c019802317f6 0xc372402380ca 0x7cc13e80de8067) (w 0xce41ae812500e6 0x107c50a8b6f18fe 0x1084326820f01c6 0x15c07c85bf00be))) (q (q (w 0x27c05e800a80af 0x40c04084648017 0xa2c5db4065820e 0x192c4e7802d06ba) (w 0x217c3a7805f0ea6 0x3e42df87490e9a 0x2d601184350c66 0x156205ec25b0231)) (q (w 0x2f405a40df8006 0x18cc02b80f4817b 0x19342368507086a 0x3ba02bc20f0842) (w 0x2f601180bd0256 0x1ec1218057008d 0x11e05a8023017a 0x13c224836f02ed)))) (q (q (q (w 0x1ddc0ff8065006e 0x254c21b85eb0006 0x108432680070196 0x44a02bc20f0046) (w 0x8c07780230006 0x2c0424065820e 0xc089800b98fe 0x1084326841f142a)) (q (w 0x1ee011804700a6 0x19410780570f4d 0x1c02984210c9a 0x11e011804700f6) (w 0x5145b74053879a 0x141c116845480af 0x23c5b283d702fa 0x1e40a289150956))) (q (q (w 0x1d3442f87f10e9e 0x107c2ce82430e92 0x8c210864d12a6 0xfc3d04065808e) (w 0x28542ce80f90b7e 0xfe0238023083e 0x119404f8085105d 0x19401f860900ae)) (q (w 0x285412180530196 0x31201fc047083e 0x740144047891e 0xa608480ca803b) (w 0xb404784bf00cd 0x183c3c684650c4e 0xe3467c8a75086e 0xb6210864d0196))))) (q (q (q (q (w 0xb404f80850829 0x83c20f8a150052 0xfc02380328053 0xfc0238753005e) (w 0xfc247801c805b 0x69c264401d805a 0x2a3414c83f1085a 0x199408380dd049a)) (q (w 0x8c3a7802d01f2 0x2c014402f8ea6 0x107c50a803f091e 0x2e017802d003a) (w 0x2a00ec12701b5 0xcb41664029879a 0x1f0c26d8a8d1086 0x1d243a7875303de))) (q (q (w 0x7407c86650c7a 0x2c011841f0b3a 0x3e42df8ca8805b 0x1be2017c02d0046) (w 0x119404f809b010a 0xbc30482850726 0x83c20f859d0052 0xb40e0800b005a)) (q (w 0x107c50a85610052 0x6b4372400b8016 0x6aa014c3cd0006 0x3245f38a830a46) (w 0x1d2437f84a918a2 0xeac07c86550c7a 0x6a4040873110da 0x1d0c16586590d16)))) (q (q (q (w 0xcc083874d01de 0x18f43a7875309b6 0xa4065802301f2 0x20409c835a805b) (w 0x28340fc802c805f 0x107c21b8655142a 0xa601480cb01f2 0x1d4c07c84db196d)) (q (w 0xa4011874f0e9a 0xda45ae80f6805b 0xcc01687530992 0x1bfc3a7802903de) (w 0x1fc32740298046 0x153c3bd8374805b 0x7c402f86bf0002 0x9fc40987110f3a))) (q (q (w 0x16fc50a828304fa 0x123c07c841f06ba 0xa400182090142 0x125c1554033879a) (w 0xecc3e98331045e 0x7cc33785db025a 0xa0c0698945091e 0x1be40a3853d156a)) (q (w 0xc37a86df0dde 0x10d444686330052 0x32c07c86550b7e 0xba01fc0230066) (w 0x285401f81a9009e 0x1afa017c023083e 0x1eda023c69f0236 0x4f4023883d00aa))))))))) (q (q (q (q (q (q (q (q (w 0x41c017818d0492 0x3e42df8029007e 0xbe019841f142a 0xab420a806f04d5) (w 0x11c43be80270722 0x4fc2ab854f0c46 0x318c433883116ca 0x32a413e827f0f3a)) (q (w 0x2c0f782fd107a 0x7407c85bf0052 0xbc011841f0b3a 0xa2c0f487068017) (w 0xa7419c82450492 0x107c50a80f90b7e 0x285401683748047 0x9e21b8a0d083e))) (q (q (w 0x206a014c00b0545 0xbe007802d8016 0xb6017845b0059 0xbe25488110f89) (w 0xce016800b0825 0x14f201fc3cd0059 0x3e42df800303de 0x41c33e802d009f)) (q (w 0xd92016c033007e 0x106a019c0fd06f6 0x1fdc25488291286 0x8c4345403f888e) (w 0x14e01687430e9a 0x15e3b483130ae5 0x15c1658ce70a89 0x30f429540578632)))) (q (q (q (w 0x47c04981ec80bf 0x834014819700cb 0x1d3c0fb84bc8053 0xb43a1868b0ea6) (w 0xa61e6802880cf 0x32c35180df12f5 0x2fec07c86550006 0x1be014800303ea)) (q (w 0x2c403804b0139 0x7d4037804f0052 0x1bd425e86f8809f 0x13c408868300de) (w 0xe001802d0dd2 0x201c001810709cd 0x20a027c00b0052 0xc027806580ca))) (q (q (w 0x1be0058029100e 0x30843ba85410d3d 0x23042df8053107a 0x7bc016844701f2) (w 0x1b14016c06f009e 0xa400588070006 0x1be0af809680a7 0x11c037839300cd)) (q (w 0x1940f780530106 0x201c001802d009e 0x97c001c00b0052 0x3e42df80fe8017) (w 0x16405940298006 0xb60018129063a 0x19543d48c3116f1 0x1eac001404781f2))))) (q (q (q (q (w 0x14e32586f8809f 0xa032c46d0f49 0x87c00140678436 0x1e6148800280df) (w 0xa03dc1290005 0x304001407f817e 0x23e1378002810b 0xa04dc0bb0005)) (q (w 0x9d4001409d84e2 0x2ce13b80028143 0xa05ac2730005 0x2c10c40bb84f2) (w 0x2fe1108002817b 0xa036c06d0005 0xa4c00140c184da 0x3263538002818b))) (q (q (w 0xa069c15d0005 0x2c0c440db969a 0x37e0bf800281bb 0xa071c1830005) (w 0x23bc0014095812a 0x3d6111800281df 0xa07bcb0d0005 0xf0c00140fb8e4e)) (q (w 0x4263b9800281ff 0xa089cca30005 0x331c00140a7814e 0x46e0d880028233) (w 0xa092cc550005 0x89400141298efe 0x4b60de80028257 0xa099c1bf0005)))) (q (q (q (w 0x198c001413986be 0x51e3cc8002827f 0xa063c0c70005 0x1eec0014149849e) (w 0x57e3e7800282bb 0xa0b0c1c50005 0x7440014163895e 0x5ee0ea800282ef)) (q (w 0xa0bec1d70005 0x1f9c001417f83b2 0x5460a880028307 0xa0c4c1dd0005) (w 0x21ec001418d8a42 0x69e1348002832f 0xa0d5c1b50005 0xddc00141418282))) (q (q (w 0x18e0318002835b 0xa0d8c8970005 0x2c0114003823a 0x8e0ad81368017) (w 0x1c403988610a0d 0x25401140718116 0x5540e64023832e 0x22e02c802280e7)) (q (w 0x3e42df8a950141 0x3c61e780f0812b 0x118201cc03902a1 0x15d401b804b01e6) (w 0x1e9208ec14b083e 0x98a0adc51919e6 0x76a0cbc16d04f6 0x1ce20dac05910c6)))))) (q (q (q (q (q (w 0x1cfa0dec7ef048a 0x6d20dfc7390c96 0x71619c81c183c6 0x5b40d7815310c5) (w 0x7363bb876882a7 0x74623c838d01be 0x37a0eacbeb0ee1 0x18408141d788f2)) (q (w 0x31c0ca81890406 0x70c02d81b702ee 0x11e403d813f03ae 0x5a209fc1c500c3) (w 0x4020b4c05b102e 0x5de083810180aa 0x16c081818902d1 0x24c02a810482d3))) (q (q (w 0x4060428100832b 0x22020dbc1b302d9 0x24cc02384c509ae 0x6140bc8305088e) (w 0xb60168059009e 0x814085890700c9 0x11c14e827b016a 0x108432680f90b7e)) (q (w 0x1ec46c8065870a 0xb6016804f02f2 0x2ae06c8aff0155 0x36621e839d084d) (w 0x3641a580590155 0xfec0208a1a8217 0x14240d34041873e 0x185c0d9817d02f6)))) (q (q (q (w 0xc099812d0022 0x904286401180f6 0x11dc06c80b5025b 0x53a0bec02d0022) (w 0x5f40378137062e 0x30f20a7c02d00da 0xbdc00083cf07be 0xe140a780370cd6)) (q (w 0x104000801111b2 0xb604a802d0216 0x1bd20a7c47902f5 0x1e2a029c6f300a6) (w 0x5ee3c4878f0c96 0xb8400083cf0631 0x283402c86150586 0x5f6016814f086e))) (q (q (w 0xa820c2ccfb1101 0x61400f41b383c6 0x5e40ea817b008e 0x5f40a784471266) (w 0x218c0d7401f805a 0x4f40d9861682fb 0x9ec0598205037a 0x3e42df8047053a)) (q (w 0x111c3fb841f142a 0x105200fc14f003e 0x3dc27e40b386e2 0x24fc05280ec81ef) (w 0x10dc2af83df15ba 0xa3c14f40ed8002 0x61605286c70e7e 0x6f603d802d0389))))) (q (q (q (q (w 0x2e656e80b902cd 0x3de39980f70e7d 0x3da0b3c0c10259 0x59c05a82050166) (w 0xc940bc85350736 0x7c03d8477037a 0x157c05c401f805a 0x3dc000841f086e)) (q (w 0x6f41928179003e 0x1af200fc07b005a 0x1be437486ed17b6 0x6cc00f40b38dea) (w 0x3e42df81bd0166 0x25403d8179005a 0x1cfc4e9872e803f 0x1ccc052873b0d8e))) (q (q (w 0x2e60df873a805b 0x2e605c80e900a5 0x1ec0bc801f013e 0x11e4634816c81ef) (w 0x2de05b873a8367 0x1f20dec27b06e2 0x2dc06880cf08ba 0x3742b381a3034a)) (q (w 0x2e40938025055a 0x1c40de812b0452 0x15ac04f80f30896 0x193421b855f01f2) (w 0x3407b81b30842 0x19540c9801f00fe 0x10bc2bd402581f2 0x2a3423181b90b6e)))) (q (q (q (w 0x156437688bb0952 0x1bbc37986f50df2 0x19942af87f701e6 0x3e421b84470caa) (w 0x53c0be8037068e 0x9407b801f013e 0x27c074802c80e3 0xb621b860f003e)) (q (w 0x64c012807103ae 0x30a012c0f90caa 0x404f85bd014a 0x1641dd80aa80e3) (w 0xa404784770696 0x1aa03ec01f004a 0x27c22580710102 0x1f12035c4370abe))) (q (q (w 0x1ac37984a90382 0x7c07c863d00fa 0x17240c2406b8052 0x20d4230841f01d2) (w 0x78c0d780590032 0x1ac00f809f02da 0x1be425488b080d7 0x1b02038c6f3064e)) (q (w 0x1f607886f91392 0xa423b84530151 0x1b02054c01f004a 0x1fc05486f90806) (w 0x4b404e40a9803e 0x1ac054802c8157 0x145c405402d8052 0x6741ee83850a16))))))) (q (q (q (q (q (q (w 0x9401686e90dda 0x195421b860f08ee 0x7c04f80a901f2 0xf4a00fc06b0052) (w 0x53c008802580fe 0x10544034029803e 0x1efc341402d840a 0x24441786e902c2)) (q (w 0x4cc0458037005a 0x7c40380cb0006 0x20d41c1400380f6 0x7c02c81af0032) (w 0x5541c1401980f6 0x38c09e8c96805b 0x107c2f08a15006e 0x201c0658091013e))) (q (q (w 0x37c23580cb00e2 0xc00c816d03c6 0xe00f807b0052 0x32c02981ad077d) (w 0x5e434480a08033 0x107c50a816f0032 0x1a7a00cc807008e 0x8428a864b0286)) (q (w 0x28341ec82c30c2a 0x5ec21b8091071a 0x201c065804700a6 0xc00c402182f2) (w 0x840a94019803e 0x7c0018019004a 0x6d401681368043 0x42c03682dd00de)))) (q (q (q (w 0xc23b80070116 0x54a014c021003e 0xf4c03f82dd011e 0x7c00380210052) (w 0x1e92010c00308ee 0x1e243b78029846e 0x32c023803f0326 0x6401280f90caa)) (q (w 0x660018021003e 0x11a41f8866b05ed 0x4941c283210666 0x32c0838441034e) (w 0x7c001802107a6 0x1bcc0b0802e8043 0x1b40398136805b 0xb431c82dc805f))) (q (q (w 0x107c07c8a150c7a 0x201c06580070042 0x640018477003e 0x1bcc0c786e88007) (w 0x16d401487a08033 0x109a00fc17b03aa 0x16c0c38201002a 0x5e40324015810a)) (q (w 0x53c00a804f11b2 0xa00ac003010a 0x10cc1fe40219936 0x26c30c8627001a) (w 0x27241804029813e 0x77c0108115023e 0x1fdc09f81cd0052 0x111c2df86550c1e))))) (q (q (q (q (w 0x18402380f9086e 0xc0f58001002a 0x224330867e802b 0x20402a81b08053) (w 0x17244e48c1a807f 0xfc006841f10da 0x404350811f070a 0x42c00880d908ee)) (q (w 0xc0f58001010a 0x8142034011802a 0x1ec1018159013a 0x6a4071813d018e) (w 0xa8c0b680550312 0x91a01fc00300f6 0x285400080290076 0x3e432a86f7083e))) (q (q (w 0xee01d86428053 0x195437b80290352 0x4400a81eb01f2 0x46001803f08ee) (w 0x5600881070041 0xea010c18903d9 0x7b4040805708ee 0x8421b8a0d100e)) (q (w 0x214008810702d2 0xc0f58001002a 0x26a41b088928007 0x465cd8c9312f2) (w 0xa00ac00f0005 0x56c33c40218072 0x6841c282050a0e 0x104210864d11b2)))) (q (q (q (w 0xa5408440298006 0x8401484770006 0x240154029802a 0x16cc0d0809900ce) (w 0xae0148003025e 0x2fc0a383bb02cd 0x5423b80030056 0x200c02481ce8057)) (q (w 0x39408783dd06da 0x32c00f838d01d6 0x13b421b860f141a 0x5ec0ea84471266) (w 0x7e210864d0c8e 0x11dc0c1817901ae 0xd3c065835c8073 0x5ec05a827b0072))) (q (q (w 0x183c506855f03aa 0xc0c18179086e 0xd5c348403988ee 0xf41b7810e8077) (w 0x32c1a7801e807f 0x28342af81d502f6 0x6200fc4370c1e 0xac23b81830072)) (q (w 0x5400180210052 0x3d4039803a8073 0x193401f8039040a 0x60c00c81d50842) (w 0x11dc0bc806d0056 0xa400180150042 0xe600380948057 0x1060aa815701e9)))))) (q (q (q (q (q (w 0xec020812f0c2d 0x2ec10287a7007e 0x108432680390032 0x84014802b0252) (w 0x112a00cc003002a 0x27c0978025042a 0x5e40298019011e 0xa014c0150006)) (q (w 0xae00c808f0342 0x112c040812f04ad 0xa40158021003e 0x23c0bc809f00a6) (w 0x42400a80030032 0x7e00a84770006 0xa600f81970139 0xe0a015c019004a))) (q (q (w 0x1e4062801102e6 0x434006809d002a 0xac0108029005a 0x24cc07c863d003e) (w 0x52a008c015088e 0x10dc2af80f3006e 0xae2ac87ac8053 0x7c04f812f0051)) (q (w 0x44102802b0032 0x200a014c003002a 0x1e9c0e88627120e 0x1c0658025039a) (w 0x4410280210052 0x108430787f70c9a 0x6404f8437088e 0xeec0554011802a)))) (q (q (q (w 0x11dc0018011017e 0xa008c01f002a 0x334a00ac011032a 0x4400a812f011e) (w 0x1540a540158006 0x44001812f002a 0xa008c23d0007 0x4cc00ac47b01c2)) (q (w 0x1a3c09d86928033 0x2d200fc69f06e6 0x63400f402181ae 0x7dc017869f0d36) (w 0x199413d81790ff2 0x4cc223893301f2 0xf4c03c83c508d6 0x4400c8021016a))) (q (q (w 0x1ec00a40198176 0xb940b2818a802b 0x18740cf401f82e2 0x2cc20f80ed142a) (w 0x24420a40218002 0x401088070166 0xbc28488d9003e 0x1bc053823d01c2)) (q (w 0x5e403d80c1002a 0x600c82050006 0x6dc050401f809e 0x4c0b240218002) (w 0x8409b802302d6 0xc00f801900de 0x6645f940018002 0x4e38a87e90376))))) (q (q (q (q (w 0x20407980370035 0x6621b844b0abe 0x2ca009c0130005 0x6ec17281750032) (w 0x4c03d8179026a 0x440018001013e 0x1fc03e4013802a 0x172421b855f013e)) (q (w 0x660008013083e 0x4c00c83790165 0x1ec0008179013e 0x136c0f040138022) (w 0x663c5878f0d26 0x91c14d828b0179 0x30d400287a90b42 0xf400c834f09da))) (q (q (w 0x11ac0f183eb0086 0xc0bc82dd01a6 0x183c506855f000e 0x107c50a85c9086e) (w 0x178401b84471266 0x1ec04780cb0122 0x5e400880b3013e 0x4c0008025100e)) (q (w 0x472002c07b002a 0x14000809f026a 0x12c1c140018006 0xc00081350296) (w 0x3c23d4001800a 0x1600180010336 0x3fc077815d0011 0x9419c400f829a)))) (q (q (q (w 0x8cc25c82b70742 0x243db81630946 0x684007815d02be 0x53400280bf01fe) (w 0x592000c0030002 0x38408280d3002e 0xc036813700aa 0x400181e70002)) (q (w 0x16fc0bb829c800b 0x6ac053827b01f2 0x400180050262 0xc03681e6800b) (w 0x2dfc0f640098002 0x78c09b8165002e 0x16fc070805501a6 0xc00481e701f2))) (q (q (w 0x30d435d40098002 0xfac00c8339022e 0x24cc004851b00ba 0x34c23581e3088e) (w 0x15411e80e102f2 0x6ac046800d03ce 0xc00280850136 0x6000817f0002)) (q (w 0x2b02001c47901b5 0x1cfc3d287a91842 0x261e68000800b 0x2d940e5881d0245) (w 0x24439880703de 0x423c8035088e 0x20bc0738068801f 0x72c40e88e30de6)))))))) (q (q (q (q (q (q (w 0x111c43981ef16ca 0x1c32388070196 0x4600084351202 0x5e4000800f079a) (w 0x143258cac801f 0xf3422387f7008e 0x3e0bc800f0002 0x2f9c0264013812a)) (q (w 0x18f400084db03de 0xc023800501f2 0x19543fb80130326 0x400780f9088e) (w 0x8140bc80ba8007 0x111c43981ca800b 0x4e0348768801f 0x3f200ac3d30011))) (q (q (w 0x250c1c0850108d6 0x1141aa4017858e 0x3541b480170033 0x21b41ed82c307e2) (w 0xc140d38385020e 0x28342f58441024a 0x32c210864d086e 0x11a41db83a2802f)) (q (w 0x1c083835506d2 0x1433c401b860a 0x6c0f78943001e 0x10dc2f5801701d6) (w 0x69c2208385024a 0x4004802507a6 0x212c11b86ba800b 0x27200bc0cb000e)))) (q (q (q (w 0x11ac1028179094a 0x16dc00b862b001e 0x604359851903de 0x44406580f90caa) (w 0x1c8c0048001000a 0x39c00940178012 0x191c00b804501d6 0x400284210c9a)) (q (w 0x123c00480cb000e 0xda400c8722800b 0xe8c18283b701aa 0x5403f81a70856) (w 0x1c08384370bd6 0x1aca009c0010012 0x15c04386b90062 0x10dc3078a0d0bd6))) (q (q (w 0x32c210864d0c8e 0x107c2ce801d000e 0x2400280010026 0x3f2002c0090e46) (w 0x11ec1d182b705c6 0x69c2208125063a 0x140048007002a 0x1fc0a880028027)) (q (w 0x240038013002a 0x2b9c1ee4013800a 0x5621b860f0bc2 0x336400bc37d0565) (w 0x3e0f7800e8033 0x141c10280bb02f2 0x6e210864d08d6 0x39c00d8b770065))))) (q (q (q (q (w 0x21b41618015013e 0x2440008019071a 0x1400980cb100e 0x1c00281510012) (w 0x71c64b40158012 0x44048809f0bc2 0x107c50a88070006 0x4c0658001002a)) (q (w 0x1c0a840038012 0xe00480050006 0x195437c897d0d45 0x24065800301f2) (w 0x1653b82488007 0xc008c33f0011 0x1724066829a8027 0x3420f861903de))) (q (q (w 0x400482d70196 0x4c042809b013e 0xac402840038006 0x114002401386fa) (w 0x16fc1fc85a70fca 0x482002c82303de 0x11040a0869d0322 0x41c1e9838300fe)) (q (w 0x24001809708ea 0x1b1c0518732802b 0x1dc58380a508be 0x160018001000a) (w 0x1cbc53b81ef0c6d 0x5400080050d5e 0xce40f2800a800b 0x1b8c37986f9028a)))) (q (q (q (w 0xc00286df0dde 0x1ec2002c0150002 0xf3c656800b8596 0x1c06588070e46) (w 0x160008015000a 0x5600184750211 0x40a48045001d 0x17c001806302f2)) (q (w 0x2406583d3195a 0xca2002c005002a 0xd6431081c908e2 0xc2c15d87ed0162) (w 0x1d405786b3070e 0x10542f58a0d0c66 0x10dc21a863f0bc2 0x44435a86bf0d76))) (q (q (w 0x1c8c1e780450b56 0x32c1e988070706 0x140018009000e 0x20cc3cd400f8002) (w 0x105c21b8205141a 0x1c06583cf187a 0x3c35186e30012 0x1c1e6400f8006)) (q (w 0x46c00040078002 0x2b200ac003017e 0x182c35940198006 0x32c08880250d76) (w 0xc0a480010032 0x140078015013e 0x20452380c8802b 0x143c07d838507b6)))))) (q (q (q (w 0x106421b8517141a 0x1c00a86eb187a 0xc002800f017e 0x1e0838138800b) (w 0x22436b800b0d99 0x408980cb022e 0x12a44a98a4e8017 0x2c35786b90842)) (q (w 0x25c00080cb000a 0x140018009000e 0x42003c0050546 0x326a005c005010a) (w 0x3341ea88b504b2 0xbf408982d7001a 0x3e421b85bf0c1e 0x1c0028009020e))) (q (q (w 0x40a003c00b0002 0x41c001809302ba 0x1600280070012 0x2400280170705) (w 0x5141a08c96800f 0x32c0008007195a 0xd1c0a48009100e 0x74a003c003000a)) (q (w 0x30f40138cad0682 0x32c40380070d46 0xd1c0a480010012 0x20a000c003000a) (w 0x2408381190026 0x50002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h55 h56 h59 h60 h61 h67 h69 h76 h95 h96 h97 h112 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2539051 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1233 u96 96) u120 120),(R u112 Z2254 112),Z3722⟩,⟨Z512,(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),Z3896⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),Z3989⟩,⟨Z1037,(R u112 Z2055 112),Z3496,Z4121⟩⟩,⟨⟨(R u67 Z174 67),Z1274,Z2311,Z3773⟩,⟨Z621,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R Z2644 u123 123),(R Z3918 u76 76)⟩,⟨(R u112 Z812 112),(R (R Z1901 u69 69) u97 97),(R u60 Z2977 60),Z4027⟩,⟨(R u18 Z1077 18),(R (R Z2112 u73 73) u97 97),Z3559,Z4153⟩⟩,⟨⟨Z314,(R u82 Z1332 82),(R u112 Z2359 112),Z3828⟩,⟨Z660,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2721 u55 55) u61 61),Z3940⟩,⟨Z924,(R u98 Z1948 98),(R (R Z3200 u61 61) u64 64),Z4051⟩,⟨Z1130,(R u98 Z2157 98),Z3615,Z1130⟩⟩,⟨⟨Z399,Z1453,(R u128 (R u112 Z2478 112) 128),Z3866⟩,⟨Z723,(R u67 Z1790 67),(R u56 Z2767 56),Z3963⟩,⟨(R u18 Z971 18),(R Z2006 u111 111),Z3339,Z4093⟩,⟨(R (R Z1181 u95 95) u119 119),Z2198,Z3661,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z1239,Z2278,Z3733⟩,⟨Z522,Z1510,(R u98 (R u82 Z2583 82) 98),Z3901⟩,⟨Z778,Z1860,Z2958,Z4002⟩,⟨Z1044,Z2067,Z3510,Z4127⟩⟩,⟨⟨(R u1 Z211 1),Z1288,(R (R Z2326 u111 111) u125 125),Z3787⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),(R u60 (R u56 Z2652 56) 60),(R Z3923 u76 76)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1906 34),(R (R Z3017 u124 124) u126 126),(R Z4033 u126 126)⟩,⟨(R u18 Z1094 18),Z2117,Z3574,(R Z4161 u126 126)⟩⟩,⟨⟨(R u67 Z331 67),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u63 Z2394 63),Z3833⟩,⟨Z671,Z1754,Z2732,Z3945⟩,⟨(R Z940 u3 3),Z1959,Z3318,Z4057⟩,⟨(R (R Z1151 u31 31) u55 55),Z2171,Z3619,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z403,(R (R Z1471 u31 31) u61 61),(R u112 (R Z2483 u111 111) 112),Z3875⟩,⟨Z728,(R u34 Z1800 34),(R (R Z2801 u120 120) u126 126),Z3969⟩,⟨(R u82 Z1000 82),Z2011,Z3445,Z4104⟩,⟨(R u32 Z1187 32),(R (R Z2217 u111 111) u123 123),Z3684,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z1251,Z2287,Z3741⟩,⟨Z531,Z1532,Z2604,Z3907⟩,⟨(R u32 Z783 32),Z1872,(R Z2962 u123 123),(R Z4015 u126 126)⟩,⟨Z1053,Z2083,Z3525,Z4141⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R Z1311 u28 28),Z2337,Z3801⟩,⟨Z633,(R u34 Z1719 34),(R u60 (R u56 Z2664 56) 60),(R Z3929 u76 76)⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R (R u60 (R (R Z3094 u28 28) u59 59) 60) u64 64),Z4039⟩,⟨(R u82 Z1109 82),(R u34 Z2131 34),Z3579,(R u82 Z1109 82)⟩⟩,⟨⟨Z335,(R (R Z1390 u95 95) u123 123),(R u63 Z2401 63),Z3849⟩,⟨Z695,(R Z1770 u3 3),(R (R Z2748 u119 119) u125 125),Z3951⟩,⟨Z950,(R Z1979 u55 55),Z3324,Z4062⟩,⟨Z1156,Z2179,Z3635,Z1156⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1495 u95 95) u125 125),Z2512,Z3880⟩,⟨(R Z747 u31 31),(R u98 Z1826 98),(R u56 Z2875 56),Z3974⟩,⟨(R u82 Z1010 82),(R u56 Z2027 56),Z3464,Z4109⟩,⟨(R u56 Z1192 56),Z2223,Z3697,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z1260,(R Z2300 u61 61),Z3752⟩,⟨(R u67 Z558 67),(R u32 Z1620 32),(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨(R u32 Z791 32),Z1881,(R u60 Z2966 60),Z4022⟩,⟨(R (R Z1072 u69 69) u81 81),Z2091,Z3540,Z4147⟩⟩,⟨⟨Z302,(R u82 Z1323 82),(R Z2351 u48 48),Z3809⟩,⟨Z643,(R u98 Z1737 98),(R (R Z2699 u120 120) u124 124),(R Z3934 u76 76)⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),Z3195,Z4044⟩,⟨(R u82 Z1119 82),(R u98 Z2148 98),Z3594,(R u82 Z1119 82)⟩⟩,⟨⟨(R u67 Z345 67),(R (R (R Z1443 u76 76) u96 96) u124 124),(R u128 (R u112 Z2473 112) 128),Z3860⟩,⟨Z719,Z1780,Z2753,Z3956⟩,⟨Z961,(R Z1984 u55 55),Z3331,Z4083⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2191 u59 59),Z3642,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1499 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3884⟩,⟨Z751,(R u98 Z1836 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3980 u126 126)⟩,⟨Z1023,Z2041,Z3489,Z4116⟩,⟨Z1211,(R u60 Z2239 60),Z3716,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1234 u96 96) u120 120),(R (R Z2273 u76 76) u124 124),Z3724⟩,⟨Z515,(R u32 Z1504 32),(R u34 (R u18 Z2560 18) 34),Z3897⟩,⟨(R (R Z775 u95 95) u111 111),Z1850,(R (R Z2934 u59 59) u61 61),Z3993⟩,⟨Z1038,(R Z2060 u120 120),Z3498,(R Z4123 u126 126)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1282 u73 73) u81 81),Z2320,Z3774⟩,⟨Z622,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2645 u119 119) u123 123),(R Z3919 u76 76)⟩,⟨(R u112 Z818 112),(R (R Z1903 u69 69) u97 97),(R u60 Z2978 60),Z4028⟩,⟨(R u18 Z1081 18),(R (R Z2114 u73 73) u97 97),Z3560,Z4155⟩⟩,⟨⟨Z315,Z1341,(R u112 Z2368 112),Z3829⟩,⟨(R (R Z666 u69 69) u73 73),Z1746,(R (R Z2722 u55 55) u61 61),Z3941⟩,⟨Z926,(R u98 Z1950 98),(R (R Z3201 u61 61) u64 64),Z4053⟩,⟨Z1132,(R u98 Z2160 98),Z3616,Z1132⟩⟩,⟨⟨Z400,Z1455,(R u112 Z2479 112),Z3868⟩,⟨Z724,(R u67 Z1791 67),(R u56 Z2768 56),Z3964⟩,⟨(R Z995 u28 28),(R (R Z2008 u111 111) u119 119),Z3341,Z4097⟩,⟨Z1182,Z2200,Z3665,Z1182⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z1242,Z2281,Z3735⟩,⟨Z524,(R u32 Z1513 32),(R u98 (R u82 Z2586 82) 98),Z3902⟩,⟨Z779,Z1866,(R (R Z2959 u123 123) u125 125),Z4005⟩,⟨Z1046,Z2070,Z3517,Z4128⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3789⟩,⟨Z630,(R u34 (R u1 Z1669 1) 34),(R u56 Z2654 56),(R Z3924 u76 76)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),(R u60 Z3085 60),Z4034⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),Z3575,(R Z4166 u126 126)⟩⟩,⟨⟨(R u67 Z332 67),(R (R Z1367 u31 31) u59 59),(R u63 Z2396 63),Z3835⟩,⟨Z675,Z1763,Z2736,Z3947⟩,⟨(R Z941 u3 3),Z1960,Z3319,Z4058⟩,⟨(R (R Z1153 u31 31) u55 55),Z2174,Z3620,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z404,(R (R Z1473 u31 31) u61 61),Z2488,Z3876⟩,⟨Z729,(R u34 Z1801 34),(R (R Z2805 u120 120) u126 126),Z3970⟩,⟨(R u82 Z1007 82),(R u56 Z2014 56),Z3451,Z4106⟩,⟨(R u56 Z1189 56),(R (R Z2219 u111 111) u123 123),Z3686,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1254,Z2294,Z3742⟩,⟨(R u67 Z555 67),Z1534,(R (R Z2615 u55 55) u59 59),Z3908⟩,⟨(R u32 Z785 32),Z1874,(R Z2963 u125 125),Z4017⟩,⟨Z1058,Z2086,Z3536,Z4142⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u82 Z1316 82),Z2339,Z3803⟩,⟨Z634,(R u34 (R Z1729 u2 2) 34),(R u60 (R u56 Z2665 56) 60),(R Z3930 u76 76)⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),(R (R u60 (R (R Z3096 u28 28) u59 59) 60) u64 64),Z4040⟩,⟨(R u82 Z1113 82),(R u34 Z2134 34),Z3589,(R u82 Z1113 82)⟩⟩,⟨⟨Z336,(R Z1391 u123 123),(R u63 Z2402 63),Z3854⟩,⟨Z700,Z1777,(R (R Z2750 u119 119) u125 125),Z3953⟩,⟨(R u67 Z951 67),(R Z1981 u55 55),Z3325,(R Z4064 u126 126)⟩,⟨Z1158,Z2181,Z3637,Z1158⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1496 u95 95) u125 125),Z2513,Z3881⟩,⟨(R Z748 u31 31),(R u98 Z1827 98),(R u56 Z2878 56),Z3975⟩,⟨(R u82 Z1011 82),(R u56 Z2030 56),Z3465,Z4111⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u60 Z2226 60),Z3699,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z1262,(R Z2302 u61 61),Z3756⟩,⟨(R (R Z561 u73 73) u76 76),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2636,Z3913⟩,⟨(R u32 Z794 32),Z1886,(R u60 Z2968 60),Z4023⟩,⟨(R (R Z1074 u69 69) u81 81),Z2093,Z3542,Z4148⟩⟩,⟨⟨Z308,(R u82 Z1325 82),(R Z2355 u48 48),Z3823⟩,⟨Z647,(R u98 Z1739 98),Z2700,(R Z3935 u76 76)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1942 98),Z3196,Z4045⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3596,(R u82 Z1120 82)⟩⟩,⟨⟨Z346,(R (R (R Z1445 u76 76) u96 96) u124 124),(R u128 (R u112 Z2475 112) 128),Z3861⟩,⟨Z720,(R u67 Z1781 67),(R u56 Z2755 56),Z3958⟩,⟨(R u67 Z962 67),Z1985,Z3333,Z4087⟩,⟨(R Z1178 u119 119),(R Z2193 u59 59),Z3644,(R Z1178 u119 119)⟩⟩,⟨⟨Z471,Z1500,(R (R Z2539 u81 81) u97 97),Z3885⟩,⟨Z752,(R u98 Z1837 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3981⟩,⟨Z1025,(R u112 Z2042 112),Z3491,Z4117⟩,⟨Z1214,(R u60 Z2243 60),Z3718,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z1235,Z2276,Z3725⟩,⟨Z518,Z1507,(R u34 (R u18 Z2561 18) 34),Z3898⟩,⟨(R (R Z776 u95 95) u111 111),Z1852,(R (R Z2935 u59 59) u61 61),Z3995⟩,⟨Z1039,Z2064,Z3500,Z4125⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1285 u73 73) u81 81),(R (R Z2323 u111 111) u125 125),Z3784⟩,⟨Z624,(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),(R Z3920 u76 76)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1904 u69 69) u97 97),Z2990,Z4029⟩,⟨(R u18 Z1082 18),(R (R Z2115 u73 73) u97 97),Z3564,(R Z4157 u126 126)⟩⟩,⟨⟨Z320,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u112 Z2370 112),Z3830⟩,⟨(R (R Z669 u69 69) u73 73),Z1751,(R (R Z2724 u55 55) u61 61),Z3943⟩,⟨Z935,Z1955,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4054⟩,⟨Z1135,(R u98 Z2163 98),Z3617,Z1135⟩⟩,⟨⟨Z401,(R (R Z1469 u31 31) u61 61),(R u128 (R u112 Z2480 112) 128),Z3873⟩,⟨Z725,(R u67 Z1792 67),Z2789,Z3965⟩,⟨(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),Z3385,(R Z4101 u126 126)⟩,⟨(R u32 Z1184 32),Z2205,Z3668,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z1247,Z2283,Z3738⟩,⟨Z525,(R u32 Z1515 32),(R u98 (R u82 Z2587 82) 98),Z3904⟩,⟨(R u32 Z780 32),Z1867,(R (R Z2960 u123 123) u125 125),Z4007⟩,⟨Z1048,Z2076,Z3521,Z4130⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1297 18),Z2329,Z3791⟩,⟨Z631,(R u34 Z1714 34),(R u60 Z2655 60),(R Z3926 u76 76)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z4036⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3577,(R u82 Z1107 82)⟩⟩,⟨⟨(R u67 Z333 67),(R Z1388 u95 95),(R u63 Z2398 63),Z3837⟩,⟨Z687,(R Z1768 u3 3),Z2745,Z3949⟩,⟨Z948,Z1963,Z3321,Z4059⟩,⟨(R (R Z1154 u31 31) u55 55),Z2175,Z3632,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z405,Z1478,Z2499,Z3877⟩,⟨Z731,(R u34 Z1810 34),(R u56 Z2871 56),Z3971⟩,⟨(R u82 Z1008 82),(R u56 Z2017 56),Z3460,Z4107⟩,⟨(R u32 Z1190 32),(R (R Z2221 u111 111) u123 123),Z3688,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z1256,(R Z2297 u61 61),Z3745⟩,⟨(R u67 Z556 67),(R (R Z1548 u96 96) u126 126),(R (R Z2616 u55 55) u59 59),Z3910⟩,⟨Z788,Z1877,(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨Z1064,Z2088,Z3538,Z4143⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u82 Z1319 82),Z2348,Z3805⟩,⟨Z637,(R u98 Z1735 98),(R (R Z2694 u120 120) u124 124),(R Z3932 u76 76)⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R (R u60 (R Z3097 u28 28) 60) u64 64),Z4042⟩,⟨(R u82 Z1114 82),(R u34 Z2135 34),Z3591,(R u82 Z1114 82)⟩⟩,⟨⟨(R u67 Z343 67),(R (R Z1392 u95 95) u123 123),(R Z2404 u48 48),Z3858⟩,⟨Z705,Z1778,(R Z2751 u125 125),Z3954⟩,⟨Z952,(R Z1982 u55 55),Z3327,Z4079⟩,⟨Z1161,Z2183,Z3639,Z1161⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1497 u95 95) u125 125),Z2525,Z3882⟩,⟨(R Z749 u31 31),(R u98 Z1828 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3976⟩,⟨(R u82 Z1012 82),(R Z2033 u48 48),Z3467,(R Z4113 u126 126)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u60 Z2231 60),Z3703,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩,⟨⟨⟨Z158,Z1265,Z2307,Z3763⟩,⟨Z572,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3915⟩,⟨Z805,Z1892,(R u60 Z2969 60),Z4024⟩,⟨(R (R Z1075 u69 69) u81 81),Z2096,Z3543,(R Z4151 u126 126)⟩⟩,⟨⟨Z309,(R u82 Z1329 82),(R u112 Z2356 112),Z3826⟩,⟨Z648,(R u98 Z1740 98),Z2707,(R Z3937 u76 76)⟩,⟨Z917,(R u98 Z1943 98),(R (R Z3198 u61 61) u64 64),Z4047⟩,⟨(R u82 Z1121 82),(R u98 Z2152 98),Z3613,(R u82 Z1121 82)⟩⟩,⟨⟨Z353,(R (R (R Z1446 u76 76) u96 96) u124 124),(R u112 Z2476 112),Z3862⟩,⟨Z721,(R u67 Z1782 67),(R u56 Z2756 56),(R Z3960 u126 126)⟩,⟨(R u67 Z963 67),Z1988,Z3335,Z4088⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2195 u59 59),Z3649,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R Z483 u2 2),(R u32 Z1501 32),Z2541,Z3886⟩,⟨Z761,(R u98 Z1839 98),Z2912,Z3983⟩,⟨Z1027,(R u112 Z2046 112),Z3493,Z4118⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2245 u48 48),Z3719,(R (R Z1230 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z1236,Z2277,Z3732⟩,⟨Z519,Z1509,(R u98 (R u82 Z2577 82) 98),Z3900⟩,⟨Z777,Z1854,(R (R Z2938 u59 59) u61 61),Z3997⟩,⟨Z1043,Z2065,Z3505,Z4126⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1286 u73 73) u81 81),(R (R Z2325 u111 111) u125 125),Z3786⟩,⟨Z625,(R u34 (R u1 Z1666 1) 34),Z2647,(R Z3922 u76 76)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1905,Z3001,Z4031⟩,⟨(R u18 Z1083 18),(R (R Z2116 u73 73) u97 97),Z3572,Z4159⟩⟩,⟨⟨(R Z323 u3 3),(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2380 u126 126),Z3832⟩,⟨(R (R Z670 u69 69) u73 73),Z1752,(R (R Z2726 u55 55) u61 61),Z3944⟩,⟨(R Z938 u3 3),Z1958,Z3317,Z4055⟩,⟨Z1141,Z2170,Z3618,Z1141⟩⟩,⟨⟨Z402,(R (R Z1470 u31 31) u61 61),(R u128 (R u112 Z2481 112) 128),Z3874⟩,⟨Z726,Z1799,(R (R Z2800 u120 120) u126 126),Z3967⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),Z3412,Z4103⟩,⟨(R u56 Z1186 56),Z2211,Z3680,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z1248,Z2285,Z3739⟩,⟨Z528,(R u32 Z1516 32),Z2594,Z3906⟩,⟨Z782,Z1868,(R (R Z2961 u123 123) u125 125),Z4011⟩,⟨Z1051,Z2077,Z3524,(R Z4132 u126 126)⟩⟩,⟨⟨Z288,(R u18 Z1306 18),Z2335,Z3792⟩,⟨Z632,(R u34 Z1715 34),(R u60 Z2656 60),(R Z3928 u76 76)⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),(R (R u60 (R (R Z3093 u28 28) u59 59) 60) u64 64),Z4038⟩,⟨(R u82 Z1108 82),(R u34 Z2128 34),Z3578,(R u82 Z1108 82)⟩⟩,⟨⟨Z334,(R (R Z1389 u95 95) u123 123),(R u63 Z2399 63),Z3841⟩,⟨Z692,(R Z1769 u3 3),(R (R Z2747 u119 119) u125 125),Z3950⟩,⟨(R u67 Z949 67),Z1971,Z3323,Z4060⟩,⟨(R (R Z1155 u31 31) u55 55),Z2177,Z3633,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z417 1),Z1490,Z2511,Z3879⟩,⟨Z735,(R u34 Z1811 34),(R u56 Z2872 56),Z3973⟩,⟨(R u82 Z1009 82),(R u56 Z2021 56),Z3462,Z4108⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2222 u111 111) u123 123),Z3691,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z1259,(R Z2299 u61 61),Z3747⟩,⟨Z557,(R (R Z1552 u96 96) u126 126),(R (R Z2619 u55 55) u59 59),Z3911⟩,⟨(R u32 Z789 32),Z1880,Z2965,Z4020⟩,⟨(R (R Z1070 u69 69) u81 81),Z2089,Z3539,Z4144⟩⟩,⟨⟨Z300,(R u82 Z1322 82),Z2349,Z3806⟩,⟨Z638,(R u98 Z1736 98),(R (R Z2695 u120 120) u124 124),(R Z3933 u76 76)⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),Z3194,Z4043⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3593,(R u82 Z1115 82)⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z1393 u95 95) u123 123),(R u112 Z2472 112),Z3859⟩,⟨Z707,(R u67 Z1779 67),(R (R Z2752 u119 119) u125 125),Z3955⟩,⟨(R u67 Z960 67),(R Z1983 u55 55),Z3328,Z4081⟩,⟨(R Z1176 u95 95),Z2185,Z3641,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1498 u125 125),(R (R Z2537 u81 81) u97 97),Z3883⟩,⟨(R Z750 u31 31),(R u98 Z1829 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3978⟩,⟨Z1021,(R u112 Z2039 112),Z3488,Z4114⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u60 Z2233 60),Z3706,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z1268,Z2309,Z3765⟩,⟨Z618,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2642 u119 119) u123 123),(R Z3917 u126 126)⟩,⟨(R u112 Z807 112),(R (R Z1900 u69 69) u97 97),Z2971,Z4026⟩,⟨Z1076,Z2102,Z3553,(R Z4152 u126 126)⟩⟩,⟨⟨Z310,(R u82 Z1331 82),(R u112 Z2357 112),Z3827⟩,⟨Z654,(R u98 Z1742 98),Z2719,(R (R Z3939 u76 76) u126 126)⟩,⟨Z922,(R u98 Z1944 98),(R (R Z3199 u61 61) u64 64),(R Z4049 u126 126)⟩,⟨Z1129,(R u98 Z2154 98),Z3614,Z1129⟩⟩,⟨⟨Z362,Z1447,(R u128 (R u112 Z2477 112) 128),Z3864⟩,⟨Z722,Z1789,(R u56 Z2757 56),Z3961⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),Z3337,Z4091⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2196 u59 59),Z3651,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),(R Z3895 u76 76)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1840 98),Z2922,Z3985⟩,⟨Z1032,(R u112 Z2052 112),Z3495,Z4119⟩,⟨(R (R Z1232 u96 96) u120 120),(R u112 Z2250 112),Z3721,(R (R Z1232 u96 96) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
