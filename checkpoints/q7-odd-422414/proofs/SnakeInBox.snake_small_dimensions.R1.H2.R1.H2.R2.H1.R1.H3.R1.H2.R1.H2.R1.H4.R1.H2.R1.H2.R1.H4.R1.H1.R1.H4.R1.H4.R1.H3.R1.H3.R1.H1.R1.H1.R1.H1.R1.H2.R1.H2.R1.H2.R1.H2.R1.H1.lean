import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2004060 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96218744414351) (lf 396364601467912214) (lf 3244337)) (node (lf 43433863536647) (lf 66524816023607) (lf 1843415) (lf 102265050841116)) (node (lf 396347555212083208) (lf 581699) (lf 129207851638955) (lf 12885450816)) (node (lf 123708011454609) (lf 15906480269) (lf 7986896951) (lf 123708011454609))) (node (node (lf 10134610055) (lf 16174686383) (lf 53332287348761) (lf 3162467)) (node (lf 7674638256168252850316) (lf 1116998273120780440) (lf 1859683) (lf 12885426211)) (node (lf 1946378251) (lf 47834058006599) (lf 7584211023) (lf 15033983072)) (node (lf 12282355879) (lf 62127843434513) (lf 136905573990584) (lf 12282355879))) (node (node (lf 900803498022609030) (lf 133602945163411) (lf 123709622493337) (lf 100065222246416)) (node (lf 7748434236364146507923) (lf 103366643826858) (lf 4353927054535982366758) (lf 123156980039726)) (node (lf 102264984453258) (lf 15638012103) (lf 132506990543024) (lf 16107044942)) (node (lf 1908913) (lf 1728595) (lf 15839494332) (lf 1908913))) (node (node (lf 86321394720907) (lf 65424633258007) (lf 50583038410778) (lf 95667712540696)) (node (lf 5838659591) (lf 105565801365660) (lf 16175145191) (lf 128655075131446)) (node (lf 8117414155484147122316) (lf 112163810721930) (lf 1099011914909499570) (lf 15435874405)) (node (lf 128654538793098) (lf 6241820693) (lf 3195139) (lf 128654538793098)))) (node (node (node (lf 1204363) (lf 96768768655502) (lf 14564384979) (lf 3326269)) (node (lf 96216999387271) (lf 66524816023577) (lf 576514084792107088) (lf 10469621788)) (node (lf 101715631349911) (lf 1630403) (lf 1062978719843958954) (lf 123158187999296)) (node (lf 1008911880453030032) (lf 44535523139599) (lf 2039929) (lf 1008911880453030032))) (node (node (lf 13355901063) (lf 12953460881) (lf 53332287332377) (lf 3285391)) (node (lf 1812111379) (lf 33539064422427) (lf 106994141370980030466244642) (lf 15435874339)) (node (lf 3959644179) (lf 98531217821732469624815622) (lf 7449960495) (lf 15705071722)) (node (lf 15503646887) (lf 132506252353741) (lf 1007731) (lf 15503646887))) (node (node (lf 2885902347) (lf 133053122240658) (lf 136904298930329) (lf 13087408144)) (node (lf 116558434312338) (lf 1548349) (lf 128108608413863) (lf 131953073193006)) (node (lf 414364153013288980) (lf 15638143177) (lf 64329148555347) (lf 14362124374)) (node (lf 1044936280432230536) (lf 5839151123) (lf 1007735) (lf 1044936280432230536))) (node (node (lf 112159850864778) (lf 531454995955236886) (lf 1810525) (lf 10201186328)) (node (lf 118207768879251) (lf 70373106745400) (lf 136905372803273) (lf 105565599039546)) (node (lf 213006) (lf 6241787981) (lf 13724918087123332661300) (lf 16643981413)) (node (lf 4094042157) (lf 14295916693) (lf 3326211) (lf 4094042157)))) (node (node (node (lf 1105927) (lf 35737416622097) (lf 14564384919) (lf 3260741)) (node (lf 95667109314694) (lf 136902151184567) (lf 15101305049) (lf 126454307012636)) (node (lf 119309428007061) (lf 11953940565911115726914) (lf 13429734148748914294828) (lf 131954281152576)) (node (lf 811043) (lf 495439944778072078) (lf 4722911483303528562744) (lf 811043))) (node (node (lf 84122371432583) (lf 1466419) (lf 136903762043093) (lf 3342709)) (node (lf 10403094675) (lf 549472143847866410) (lf 133056612294850) (lf 16643981347)) (node (lf 483355) (lf 963880284776317062) (lf 1974385) (lf 16241942642)) (node (lf 127005338427527) (lf 123709085524113) (lf 1007675) (lf 127005338427527))) (node (node (lf 10403045515) (lf 7852204085) (lf 6241804363) (lf 9664503824)) (node (lf 1677910035) (lf 33539064438813) (lf 1044962122311188646) (lf 105565330604086)) (node (lf 86322065875085) (lf 1663051) (lf 4501537041969656250418) (lf 133055269191766)) (node (lf 32438747488267) (lf 133605092909203) (lf 8658034801) (lf 32438747488267))) (node (node (lf 1140973579) (lf 101167352135846) (lf 15101305045) (lf 126454038577176)) (node (lf 118209782145171) (lf 106115557105825) (lf 1117024664621465800) (lf 117660227125306)) (node (lf 106113677893785) (lf 14832738507) (lf 16712114389) (lf 136354877866086)) (node (lf 61026184060943) (lf 16443482325) (lf 3211543) (lf 61026184060943)))) (node (node (node (lf 2617434119) (lf 62126769446929) (lf 972895731106496662) (lf 3211591)) (node (lf 114910844559501) (lf 12953526425) (lf 15101272225) (lf 136349911810076)) (node (lf 7969822186296669536392) (lf 1745097) (lf 16175177933) (lf 1597518)) (node (lf 1368103) (lf 53331750412365) (lf 136905641107641) (lf 1368103))) (node (node (lf 10268844169) (lf 92487031301390908245950482) (lf 136903762043081) (lf 83572547584016)) (node (lf 14161207443) (lf 103916399648939) (lf 958565) (lf 11677491246)) (node (lf 102814874558603) (lf 5973352521) (lf 132507057660081) (lf 15033172046)) (node (lf 1368201) (lf 1008921229187940496) (lf 15906611389) (lf 1368201))) (node (node (lf 13624369291) (lf 31339772796951) (lf 8255152155) (lf 133050571571216)) (node (lf 47832447000599) (lf 106115557187741) (lf 1908841) (lf 117659958689846)) (node (lf 121508719730837) (lf 7181262859) (lf 133605898215603) (lf 128657893703776)) (node (lf 129204361715851) (lf 5973385299) (lf 8657969217) (lf 129204361715851))) (node (node (lf 3154239499) (lf 1515577) (lf 15101304989) (lf 136349643374616)) (node (lf 963870385950048390) (lf 106115490054304) (lf 4501501009324950503466) (lf 128655343566906)) (node (lf 123708011454621) (lf 15906513101) (lf 8121147479) (lf 133057014022256)) (node (lf 495422350444249102) (lf 1761367) (lf 3260709) (lf 495422350444249102))))) (node (node (node (node (lf 1138823) (lf 792729753094504590) (lf 531473140380483606) (lf 3277107)) (node (lf 5301985295) (lf 66524279136281) (lf 1835222) (lf 105563585773596)) (node (lf 101715094462613) (lf 614467) (lf 129758144512202) (lf 13087801408)) (node (lf 1008894837687255184) (lf 8707854109071898132620) (lf 7986798679) (lf 1008894837687255184))) (node (node (lf 11208351879) (lf 106114751783057) (lf 66526426882121) (lf 3309923)) (node (lf 7674638256168252850312) (lf 1531963) (lf 63229100089443) (lf 639011)) (node (lf 3959660571) (lf 56630687948871) (lf 7584210991) (lf 15435874371)) (node (lf 11745419399) (lf 53331750395921) (lf 136904768684216) (lf 11745419399))) (node (node (lf 1812062219) (lf 133603213598867) (lf 136903762026649) (lf 102264245534736)) (node (lf 10182981059645284720658) (lf 103366643826842) (lf 4353927053985891008550) (lf 11677769774)) (node (lf 1286173) (lf 13490512009) (lf 132506722107568) (lf 16241279054)) (node (lf 1515657) (lf 5839167571) (lf 1056891) (lf 1515657))) (node (node (lf 112710479093899) (lf 531455546046693414) (lf 67076383981594) (lf 100065759117336)) (node (lf 5838921751) (lf 1581121) (lf 136904835915977) (lf 131953610063926)) (node (lf 8117414157133615890572) (lf 128656485138570) (lf 133605831098546) (lf 15704342629)) (node (lf 128655344099466) (lf 14564368595) (lf 3227907) (lf 128655344099466)))) (node (node (node (lf 1597579) (lf 96218677297294) (lf 119311441748167) (lf 3350935)) (node (lf 79174434898054) (lf 11511308765289750364184) (lf 70375254491224) (lf 117658213859356)) (node (lf 119307280507017) (lf 1663171) (lf 129207784521898) (lf 12885729344)) (node (lf 319523) (lf 43435743043599) (lf 66528440164409) (lf 319523))) (node (node (lf 13356032135) (lf 16174817457) (lf 66526963769417) (lf 3178869)) (node (lf 1812127763) (lf 67624059232283) (lf 133606435250403) (lf 15704342563)) (node (lf 221203) (lf 127008023060679) (lf 7449927759) (lf 16107044931)) (node (lf 15503515783) (lf 123709085556881) (lf 8255332411) (lf 15503515783))) (node (node (lf 10403029131) (lf 133053390676114) (lf 136903761928345) (lf 9664315408)) (node (lf 116558702747794) (lf 35738222026805) (lf 127008828350631) (lf 133052584837166)) (node (lf 414364153013288972) (lf 14564270217) (lf 4501537042520553046098) (lf 126458199326806)) (node (lf 1400875) (lf 7718199315) (lf 1007727) (lf 1400875))) (node (node (lf 112160656171146) (lf 101717107957911) (lf 6510321749) (lf 117657945423896)) (node (lf 100615582834823) (lf 70373106745392) (lf 16712081641) (lf 12482797626)) (node (lf 180238) (lf 7315529805) (lf 16712114419) (lf 128658296356966)) (node (lf 1433647) (lf 14832836821) (lf 3350935) (lf 1433647)))) (node (node (node (lf 1006706695) (lf 62126769446959) (lf 14430134471) (lf 3293509)) (node (lf 88520417992841) (lf 12416639129) (lf 15101305041) (lf 128653330300956)) (node (lf 6789122479188201341064) (lf 1646787) (lf 16175177963) (lf 133053792796736)) (node (lf 368675) (lf 495439944778039310) (lf 4722911483303528431672) (lf 368675))) (node (node (lf 10268778631) (lf 32439284441139) (lf 119311441764505) (lf 3252619)) (node (lf 12013707411) (lf 549472143847866394) (lf 827491) (lf 100067235512366)) (node (lf 3959644179) (lf 1035937878814244998) (lf 70926084186161) (lf 16643981379)) (node (lf 127005875298439) (lf 132505178546321) (lf 16443613405) (lf 127005875298439))) (node (node (lf 11476787339) (lf 4094074901) (lf 6241804315) (lf 126453501706256)) (node (lf 1677910023) (lf 35738221977629) (lf 1044962122311188646) (lf 12214362166)) (node (lf 103914654638229) (lf 5302231115) (lf 134706483716307) (lf 136353804124246)) (node (lf 58827831894059) (lf 963886882651390098) (lf 8658034785) (lf 58827831894059))) (node (node (lf 3154255887) (lf 101167352135830) (lf 123709890928797) (lf 128653061865496)) (node (lf 118209782145159) (lf 106115288670369) (lf 1925227) (lf 123157785346106)) (node (lf 123705863938201) (lf 15906480331) (lf 136355885498580) (lf 131957099724906)) (node (lf 216198623455920142) (lf 14832803989) (lf 3178789) (lf 216198623455920142)))) (node (node (node (lf 4764917767) (lf 11216124826914795126800) (lf 1777753) (lf 3293515)) (node (lf 6493974569610265067656) (lf 16711688377) (lf 15101206689) (lf 11677319203)) (node (lf 7969822190145161576584) (lf 1745101) (lf 131957302051020) (lf 14362001475)) (node (lf 30239724199943) (lf 53331750412361) (lf 136904835801273) (lf 30239724199943))) (node (node (lf 110511187435657) (lf 92487031319405306755432466) (lf 119311441666201) (lf 85771570872336)) (node (lf 12013756563) (lf 103916399583387) (lf 1892455) (lf 13087653934)) (node (lf 85772310036618) (lf 5436416009) (lf 132506789224625) (lf 827470)) (node (lf 1908903) (lf 1080978823225868432) (lf 16376496348) (lf 1908903))) (node (node (lf 13624500363) (lf 31339772698647) (lf 8255070235) (lf 136349106503696)) (node (lf 3691175955) (lf 12953559227) (lf 66528037642343) (lf 123157516910646)) (node (lf 8117288054694580748428) (lf 99740291179273090748661770) (lf 134156727894226) (lf 131956428636256)) (node (lf 129205167022219) (lf 7852433491) (lf 8657838145) (lf 129205167022219))) (node (node (lf 5301723147) (lf 35737953558581) (lf 14832803997) (lf 10469269532)) (node (lf 1253401) (lf 106115489988768) (lf 4501501008774590709802) (lf 131953878499386)) (node (lf 106113677861009) (lf 14027432077) (lf 8121147447) (lf 136355548954736)) (node (lf 495421800352890894) (lf 47834326425623) (lf 3309861) (lf 495421800352890894))))) (node (node (node (node (lf 1204359) (lf 96768768688294) (lf 531473140380385302) (lf 3211577)) (node (lf 81605370723237347941498886) (lf 35737953542169) (lf 1843297) (lf 10469531676)) (node (lf 119307280507029) (lf 680003) (lf 129758144512170) (lf 12885540928)) (node (lf 1008911880453062808) (lf 44535523139655) (lf 7986798647) (lf 1008911880453062808))) (node (node (lf 13355835527) (lf 132504104607919) (lf 66526426882073) (lf 3342691)) (node (lf 7674638256168252833928) (lf 33539064487979) (lf 106993846205060452603936802) (lf 14362001443)) (node (lf 237595) (lf 47834057990151) (lf 7449960551) (lf 15436636262)) (node (lf 15503581351) (lf 53331750363153) (lf 1121530463204868280) (lf 15503581351))) (node (node (lf 2885804043) (lf 102266796662930) (lf 136904298930377) (lf 105562780467216)) (node (lf 86321931657363) (lf 103366643761306) (lf 128108608643271) (lf 126455514972206)) (node (lf 51131384569883) (lf 14564335817) (lf 1085497268139327664) (lf 16643981390)) (node (lf 1908921) (lf 7718215763) (lf 1056887) (lf 1908921))) (node (node (lf 112710479126669) (lf 531455546046693398) (lf 67076383916058) (lf 102264782405656)) (node (lf 84023517546404981246148614) (lf 35738222010417) (lf 16712016103) (lf 133053121708086)) (node (lf 1812127759) (lf 1679437) (lf 2007157) (lf 16107044965)) (node (lf 3288703019) (lf 14832804051) (lf 3285391) (lf 3288703019)))) (node (node (node (lf 1597587) (lf 1450033) (lf 119311441748119) (lf 3178821)) (node (lf 95667176464522) (lf 12953526455) (lf 70375254491216) (lf 123155772080156)) (node (lf 101715631349909) (lf 1728707) (lf 1941613) (lf 126456722931776)) (node (lf 352291) (lf 61028197556239) (lf 70926621122617) (lf 352291))) (node (node (lf 7305658333200028598407) (lf 16174686353) (lf 53332287234073) (lf 3277173)) (node (lf 5570224147) (lf 32439015923739) (lf 128658297348290) (lf 16107044899)) (node (lf 3959644171) (lf 118210990497927) (lf 7449927727) (lf 16107724912)) (node (lf 100617059360903) (lf 132505178579089) (lf 1007723) (lf 100617059360903))) (node (node (lf 11476770955) (lf 4094074931) (lf 8265118743802991411352) (lf 117657408552976)) (node (lf 116558702772373) (lf 35738222026797) (lf 127558852821190) (lf 136351119769646)) (node (lf 88521223397525) (lf 15638012041) (lf 4501537042520553046066) (lf 128657222615126)) (node (lf 32438747504683) (lf 102158438002440724053245970) (lf 974959) (lf 32438747504683))) (node (node (lf 112160656195725) (lf 101717107859607) (lf 6510321741) (lf 123155503644696)) (node (lf 118207768879239) (lf 70373106712624) (lf 16175145161) (lf 13087752250)) (node (lf 1745010702) (lf 5436448781) (lf 136905641320661) (lf 131956831289446)) (node (lf 26941189349415) (lf 16443449557) (lf 3244303) (lf 26941189349415)))) (node (node (node (lf 1543626759) (lf 62125695688721) (lf 14430134423) (lf 3342661)) (node (lf 114908697059465) (lf 16711622839) (lf 15101304993) (lf 131951865233436)) (node (lf 7969714099905612644488) (lf 1679555) (lf 132507057873101) (lf 136352327729216)) (node (lf 434211) (lf 495439394686681102) (lf 4722911483302723125304) (lf 434211))) (node (node (lf 110511187370119) (lf 32439284424723) (lf 123709622509769) (lf 3187075)) (node (lf 10403111059) (lf 549472143847800858) (lf 860261) (lf 102266258800686)) (node (lf 3959644171) (lf 1035945575395639430) (lf 132507057856721) (lf 16644595832)) (node (lf 1450151) (lf 132506252353681) (lf 16443613373) (lf 1450151))) (node (node (lf 13624270987) (lf 1499191) (lf 8255152203) (lf 128652524994576)) (node (lf 3691192343) (lf 35738221912093) (lf 127558852591782) (lf 13087719478)) (node (lf 121506840682645) (lf 7181295691) (lf 134706483716275) (lf 15033213024)) (node (lf 102816082649227) (lf 1089987672217763986) (lf 8658034753) (lf 102816082649227))) (node (node (lf 5301739535) (lf 101167352037526) (lf 15101305037) (lf 131951596797976)) (node (lf 819738705199775878) (lf 869298094524989600) (lf 4501501009324950700106) (lf 12483076154)) (node (lf 106113677893777) (lf 13758980237) (lf 8121147507) (lf 133056611369066)) (node (lf 495422350444281894) (lf 16443416725) (lf 3195173) (lf 495422350444281894)))) (node (node (node (lf 10134560903) (lf 12953460911) (lf 66526426882133) (lf 3162451)) (node (lf 7674566190327676371080) (lf 136902151184537) (lf 123709890896033) (lf 12214255651)) (node (lf 7969822190145161560200) (lf 116561924391106) (lf 7584211051) (lf 14362894422)) (node (lf 56628540203047) (lf 62128917192783) (lf 136905574121688) (lf 56628540203047))) (node (node (lf 13490069641) (lf 102816619585683) (lf 136903762043033) (lf 9663963152)) (node (lf 14161240211) (lf 102816351084699) (lf 4353927054535982596166) (lf 11677581358)) (node (lf 102265051635858) (lf 14027399367) (lf 132506990739664) (lf 15435874382)) (node (lf 1515697) (lf 1080987069898653840) (lf 16376496316) (lf 1515697))) (node (node (lf 7453250302387237781643) (lf 65424767508519) (lf 8255004699) (lf 85772107743256)) (node (lf 5838659603) (lf 12685107357) (lf 136905372803303) (lf 12214640694)) (node (lf 8117414157133615939732) (lf 129206375243915) (lf 134156727894194) (lf 133055940280416)) (node (lf 102266259726474) (lf 5973385237) (lf 3162371) (lf 102266259726474))) (node (node (lf 3154239495) (lf 66524279136309) (lf 14832738461) (lf 95667980976156)) (node (lf 48932092846103) (lf 106115221553312) (lf 130307900334283) (lf 133053390143546)) (node (lf 123705863905425) (lf 15906611405) (lf 7986896999) (lf 136355683172466)) (node (lf 97318524510375) (lf 65426780905495) (lf 3326245) (lf 97318524510375))))) (node (node (node (node (lf 1597575) (lf 96768768688270) (lf 531472590289027094) (lf 3277117)) (node (lf 96216999387275) (lf 66524816023605) (lf 53332555800657) (lf 13087506460)) (node (lf 88520954929289) (lf 811075) (lf 129758144315562) (lf 117660629778496)) (node (lf 1008911880453062800) (lf 61028331806795) (lf 7986667575) (lf 1008911880453062800))) (node (node (lf 11208417415) (lf 132503030849681) (lf 66526963769429) (lf 3342701)) (node (lf 1543675923) (lf 33539064487963) (lf 106994141352965631956762658) (lf 15033172003)) (node (lf 3959660571) (lf 56630151012359) (lf 7449960527) (lf 15704342595)) (node (lf 12282290311) (lf 62128917192721) (lf 8255332459) (lf 12282290311))) (node (node (lf 5033287691) (lf 133053390700723) (lf 123709622395033) (lf 9664225296)) (node (lf 117108525703317) (lf 102816283967642) (lf 128108608643239) (lf 128654538260526)) (node (lf 414347110381682700) (lf 15638077641) (lf 1990771) (lf 123159664394326)) (node (lf 1908873) (lf 7718232147) (lf 1056879) (lf 1908873))) (node (node (lf 85771571798154) (lf 531455546046595094) (lf 67075712827418) (lf 105563317338136)) (node (lf 100615582834835) (lf 576496490458316848) (lf 15638257865) (lf 136351656640566)) (node (lf 213014) (lf 5436448843) (lf 13724904574675183108148) (lf 16241279077)) (node (lf 4094009387) (lf 16443416787) (lf 3293443) (lf 4094009387)))) (node (node (node (lf 106662426919046) (lf 35737416622125) (lf 14564384967) (lf 3195205)) (node (lf 95667176464518) (lf 106115288719513) (lf 70375254458448) (lf 10469810204)) (node (lf 119307817394325) (lf 1859779) (lf 62129722712109) (lf 128655746220096)) (node (lf 417827) (lf 495439944778072134) (lf 4722911483303528562776) (lf 417827))) (node (node (lf 1122313) (lf 132504104607889) (lf 66526963769369) (lf 3309941)) (node (lf 10134659219) (lf 67623924883483) (lf 133056343859394) (lf 16241279011)) (node (lf 221195) (lf 127008023044231) (lf 7449731119) (lf 16241279043)) (node (lf 127005875364007) (lf 132506252353737) (lf 8255266875) (lf 127005875364007))) (node (node (lf 13624254603) (lf 4094107701) (lf 9150593986187708924056) (lf 123154966773776)) (node (lf 1237015) (lf 35738222026781) (lf 127558852821158) (lf 102266795671606)) (node (lf 121506840682651) (lf 8560262142083443769480) (lf 4501537042520552914994) (lf 131955757547606)) (node (lf 58827831877675) (lf 133605092925651) (lf 70376932425838) (lf 58827831877675))) (node (node (lf 1171471) (lf 100617327796375) (lf 6510321693) (lf 10201374744)) (node (lf 118209782161559) (lf 106115557171361) (lf 16712016073) (lf 12482887738)) (node (lf 88521223381137) (lf 14027432139) (lf 16443662549) (lf 133056342933606)) (node (lf 26941189316623) (lf 14564368533) (lf 3178773) (lf 26941189316623)))) (node (node (node (lf 4764852231) (lf 62126769446957) (lf 14430036119) (lf 3162439)) (node (lf 114909770817679) (lf 136901614297241) (lf 15101272273) (lf 133051376877596)) (node (lf 7969822190145161576596) (lf 1679561) (lf 15906726093) (lf 639043)) (node (lf 1315106070263595042) (lf 1712209) (lf 136905641238745) (lf 1315106070263595042))) (node (node (lf 13490004103) (lf 63225878470707) (lf 136904298930391) (lf 3219847)) (node (lf 12013723795) (lf 549471593488007194) (lf 893029) (lf 105564793733166)) (node (lf 102814874558611) (lf 1646665) (lf 132507057856689) (lf 14362001486)) (node (lf 1515687) (lf 1080987069898653896) (lf 16443482301) (lf 1515687))) (node (node (lf 11476885643) (lf 31339772796967) (lf 6241738779) (lf 131951059927056)) (node (lf 5838675991) (lf 11658617006051033448476) (lf 127008761233574) (lf 12214452278)) (node (lf 121508719763613) (lf 5302214667) (lf 134706483585203) (lf 126458870415456)) (node (lf 129205167055019) (lf 1744981) (lf 8657969249) (lf 129205167055019))) (node (node (lf 43433863553039) (lf 100617260679318) (lf 123709890863261) (lf 133051108442136)) (node (lf 963853893275631750) (lf 106115490054320) (lf 4501501009324950700074) (lf 126456320278586)) (node (lf 123705863938193) (lf 14832771277) (lf 8121147495) (lf 136355146301546)) (node (lf 495422350444281870) (lf 9003002018649834406036) (lf 3227941) (lf 495422350444281870)))) (node (node (node (lf 13355786375) (lf 11879702673) (lf 66526963769431) (lf 3318163)) (node (lf 7674638247921714299016) (lf 16711622809) (lf 1013430876934635680) (lf 12482723875)) (node (lf 1269787) (lf 1630279) (lf 7584211047) (lf 15033172035)) (node (lf 10847144907794593103878) (lf 53331750412305) (lf 136905574121656) (lf 10847144907794593103878))) (node (node (lf 13490135177) (lf 133603213631667) (lf 136904298930389) (lf 95667175669776)) (node (lf 14161436819) (lf 846779546229620890) (lf 4353927054535982596134) (lf 117659421818926)) (node (lf 102265051635850) (lf 14564270279) (lf 132506990739632) (lf 15704342606)) (node (lf 1450121) (lf 1080987069898621072) (lf 16376365244) (lf 1450121))) (node (node (lf 42333143965709) (lf 65424633258023) (lf 67076383981642) (lf 10200834072)) (node (lf 3691175943) (lf 12953559197) (lf 132506789404873) (lf 126456051843126)) (node (lf 8117414157133615939724) (lf 128656552321218) (lf 134156727763122) (lf 136354475212896)) (node (lf 128655344124075) (lf 7852499029) (lf 3187075) (lf 128655344124075))) (node (node (lf 5301723143) (lf 35737953558553) (lf 1008927826794610844) (lf 100066027552796)) (node (lf 396347555212083220) (lf 869298094524989600) (lf 130307900334251) (lf 136351925076026)) (node (lf 123708011454617) (lf 14832738445) (lf 7986896983) (lf 123708011454617)) (node (lf 97318524510351) (lf 531473140380483654) (lf 3211559) (lf 97318524510351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfe10a82190d6d 0x1dfc31f82130c89 0x1e06290838e8eff 0x148439e4783873a) (w 0xd1418e47858a3e 0x1e262bb84bc8f0f 0x1e2e3b685230d89 0x1e2c28f852d0d91)) (q (w 0x1e3603981f68f17 0x1d7a3c7c21105d9 0x19c23c8c75709b6 0x4c40b34793885e) (w 0x19d23cbc6ff0f2b 0x1e663bd875b085e 0x1e4e3b887930ead 0x113a3cdc11f0585))) (q (q (w 0x12ac266479d868a 0x1e8621d831c8f3f 0x9ca3d1c5b10b9d 0x1e9e13b87a5836e) (w 0x173a3d4c241001d 0x1eb62bb87ab8a3e 0x12fa3d7c28104c5 0xc3c28147b18332)) (q (w 0x9e413947b38616 0x1ede0eb820a8f6b 0xb123dcc19d03e9 0x6b413a47bb8396) (w 0xe5c24747bd81d6 0x1f062a985028f7f 0x1a523e1c21305d9 0x38c3ca47c588de)))) (q (q (q (w 0x1f2606782728f8f 0x123a3e5c4d90b1d 0x15e43a547cd874e 0x14943b647cf8aee) (w 0x160c3a947d18a3a 0x5a23e7c7cf0ee2 0x15e435f47d38262 0x161c37347d58d9a)) (q (w 0x15ec36c47d78af2 0x1b7a3ebc7d70ea6 0x1dc23ecc5770af6 0x1f6e3ec86e70b0a) (w 0x123a3eec1d303ed 0x1bc437986ff083e 0x1f86121800e8fbf 0x141a3f1c4db0b29))) (q (q (w 0x5aa3f2c20700aa 0x5cc38447e781aa 0x144c29e47e982e2 0x1fb60d784ce8fd7) (w 0x157a3f7c43d0b45 0xb7437447f18ad6 0x13a42ce47f385be 0x1fde38e800e8feb)) (q (w 0x1bca3fcc22b05f9 0x176c37947fb85ba 0x1c0c00747fd8dd2 0x2006390800e8fff) (w 0xc72401c6ed001d 0x201e23a880588e2 0x4f23d0c4330f41 0xaca09ec13f0012))))) (q (q (q (q (w 0x15ec36b413f8462 0x161c36848098e8a 0x1b54007480b8e0e 0x1b641408752901b) (w 0x6bc13b480f8e0e 0x1c24140875e9023 0x87435f48138db6 0x8ec2f28602902b)) (q (w 0x1834188423b8bf2 0x1bc42bc86fe8bcb 0x65c2f585fc902f 0x17f6028820a8bd7) (w 0xb0240cc56b0b41 0x81240dc2c300ae 0x146429e481d83ae 0x20860eb8506903f))) (q (q (w 0x208e38a85750e25 0x2096368857b0e29 0x209e36d857b0ebd 0x20a6383857f0e25) (w 0x1572415c22505ed 0x12ac282482d8ad6 0x20c62b5859c905f 0x20ce2e885d90e29)) (q (w 0x20d62e885d70ebd 0x1c5241bc5190a81 0x1d7a41cc7090ba6 0x20e641c85db0baa) (w 0x20ee0d284e109a9 0x20f636d85d30dcd 0x20fe36284dd0d91 0x32a420c1c10b45)))) (q (q (q (w 0x1be20acc3f302b2 0x13521f9c5ad0b62 0x6bc1054843835e 0x211e1e3876e908b) (w 0x212634b82cf0df9 0x212e35b852f0e09 0x2136184830f09ad 0x17f60ea85fd0589)) (q (w 0x1d2a427c6bb001d 0x3a428c7370a56 0x128c3ac48538e32 0x215e092868c90ab) (w 0x21663ab85d30ee1 0x150a42dc1d5040d 0x147c3b9485d8376 0x874104485f8a4a))) (q (q (w 0x1d42431c1a110c3 0x1a42432c5830afa 0x174c3bd48678246 0x150a41ac8350eb6) (w 0x1b32434c3450692 0x164a435c6bf083e 0x8dc159486d884a 0x21c6217859290df)) (q (w 0x9a2439c20d03ed 0x74c0fd4875846e 0x21e631a85dc90ef 0x21ee0cb80010be6) (w 0x32a43ec4d90b21 0x8440fb487f87de 0x177c2ee80009103 0x177e25184f68bbb)))))) (q (q (q (q (q (w 0x99a438c28310e1 0x203c17448838506 0x221e10682ea910b 0xba2444c23104c9) (w 0x834176488b8592 0x9fc1408678911b 0x1bfc0e986cc911f 0x1acc14086b69123)) (q (w 0x225616487ba9127 0x7ea44bc2830b25 0x1642854899833a 0x154285489b80ae) (w 0x6740fc489d80a6 0x228614082ec913f 0x98a451c5130a09 0x15942a648a5833a))) (q (q (w 0x6640e5820a914f 0x22ae16782e89153 0x81a456c3f108fd 0x8dc13148af83ae) (w 0x22ce16485be9163 0x7da45ac5130b75 0x8dc2a848b780de 0x22ee1f685729173)) (q (w 0xa0c45ec0d504c9 0x2306039864e917f 0xbda461c50d09e9 0x14e428d48c5851a) (w 0x232610f8208918f 0x232e164850d0b81 0x14f2466c34b0391 0xb2417548cf89be)))) (q (q (q (w 0x183431a861c91a3 0x234e26c85948c3b 0x72246ac2db0b7d 0x1c4246bc3430682) (w 0x84432b48d98a86 0x7ac10988db8d92 0x236e3bf88da91bb 0x7d246fc5650b21)) (q (w 0xa0c38a48e183a6 0x239626d859091c7 0x239e29e81c10a81 0x23a61f6834b0639) (w 0xc72475c4450639 0x8dc2a748ed87ca 0x23c613c826491df 0x23ce2ce81c50b41))) (q (q (w 0x183247ac4a109e9 0x21e6188800110f2 0x23de119823510f5 0x23e617d81bd05f1) (w 0x157247dc3af0639 0x8fc13b48fd8942 0x240611f82c691ff 0x1d2a481c3ed0b75)) (q (w 0x49c3454905833a 0x242601e831c920f 0x1e9a485c33f0661 0xfc42ad490d847e) (w 0x24462e182e8921f 0x244e27784390b39 0x27a11dc23b032d 0x59a48ac37706fe))))) (q (q (q (q (w 0x15ec4384917823e 0x246606b816690e3 0x173a48dc23f0ac5 0xd5c43c491d8aea) (w 0xcf426a491f86a6 0x12ac2ad4921868e 0x249609189189247 0xba2493c5570ae5)) (q (w 0x17642e749298baa 0x24b62b2858e9257 0xe42497c22b0a7d 0x150a498c521073a) (w 0x5c417c493389ba 0x24de0988464926b 0x24e61e483c310f1 0x24ee22384410639))) (q (q (w 0x165410684d90a85 0x23aa49ec28905da 0xea447d48eb887e 0xd54092846491f7) (w 0xd5427d493f8b5a 0x250e03a81689283 0x16524a2c12302cd 0x173a4a3c4db085e)) (q (w 0x15dc2e749498a5e 0x15724a6c6c51297 0x16d4162494f847e 0x156c2b181a9048a) (w 0xc641a083d3099e 0x254625585050662 0x13344a9c1bb09ad 0xc724abc4ab12ab)))) (q (q (q (w 0x104c195855b0ade 0xd7402c895712a2 0x2425586bb0a16 0x158c0ed824492a3) (w 0x254600484ab12a2 0x35420c84330cc1 0xa0c0804957819e 0x1acc4ab8661085e)) (q (w 0x256e118855e92b3 0x5ac03a80390c7d 0xbc35e895912bb 0x1aec4a8833312ae) (w 0xbe36084830d66 0x10124acc0d90809 0x1094202495f819e 0x2226444855e92c3))) (q (q (w 0x258e06a841907da 0x25824adc56512b5 0x3544b186bf0646 0x2544362800901ea) (w 0x1acc33082830af6 0x258e092816692c3 0x259e06389658cfa 0x259c08e816f12c9)) (q (w 0x56c1f8888892d3 0x40c084896500c2 0x1acc2bd896904f2 0x1d41cf83908207) (w 0x56e03a816a8213 0x18fa017c481005d 0xbc081896582b6 0x1acc219841912ae))))))) (q (q (q (q (q (q (w 0x1aec4a8833312c2 0x150c364402f8d7a 0x1af2081c3970742 0x259c08a495d92ba) (w 0x259c0be896492cf 0x3e4071844112ba 0x258435980090906 0xbc35f86bb0666)) (q (w 0x1ada017c9510d7a 0x1614202495d845e 0x36433049618d66 0x1afc19189610886) (w 0x15b4479841b0862 0x1b224b0c6c50d66 0x25a62e889678a26 0x1af44b0802f0d99))) (q (q (w 0x175c4b3402f92a2 0x259e48c866092c3 0x1afc4b5c0e302cd 0x15b421888f292db) (w 0x25c64ab816692df 0x120a4b9c46f0915 0x25c44b64975890a 0xccc017811f0d66)) (q (w 0x172017c9510d76 0x18fc037867d00c2 0x122c4a1816908de 0x1ad42ad813109fe) (w 0x1b0420c890d07da 0x2402030c6bd0902 0x106c030495183b6 0x4c40b380cf0832)))) (q (q (q (w 0x1aec19989510d6a 0x13842674061805e 0x15bc2ad49518352 0x123a4b8c4ab12db) (w 0x1e8c35a49778736 0xfb42af823f12f3 0x122a4bdc0cf0832 0x15bc2af497d885e)) (q (w 0x59a4c0c23f12ff 0x1af4295857712f6 0x1b341998061023e 0x25c436286bb12de) (w 0x8a417e4061805e 0x260e234848a92f7 0x14ac2c1898112f1 0x25c436286bf0d7a))) (q (q (w 0x1b02017c02f00c2 0x15b447988eb12c2 0xbc030c9690d9a 0x25b2017c31b0d76) (w 0xbe01784fd89fa 0xb1a4b0c3230809 0x25b63f0856309fe 0x1e540b386b5023e)) (q (w 0x1aec017833312ae 0x25ee14c897a92af 0x25b435a87c70d7d 0x2ec4bf496d8d76) (w 0xbc007895712da 0x1f840ee49578d76 0x1824b6c5630a16 0x25fa030c31b0d76))))) (q (q (q (q (w 0x12ac4ab86b30482 0x1aec017800f12da 0x255e29585ce805f 0x13f4017496d8d8a) (w 0x13f63ca86b4805f 0x11bc4bfc2dd0cf9 0x122c4c2c5bf1303 0x1b0433080d709fa)) (q (w 0x106c475844307d6 0x15b44b786bf11e6 0x24a227ec31b0d76 0x69c35b827104f2) (w 0xb1c164813b05b2 0x246c11f84ff0582 0x9d24c3c0050006 0x3ac0d389898526))) (q (q (w 0x261623489849317 0xa644c6c2d91269 0x15bc4c2848a931f 0x261c4bc49918d6a) (w 0x1af42958577005e 0x15dc3d18990930f 0x5bc03549918a56 0x18fc116809f0146)) (q (w 0xe5c1ce839f0d92 0x157c1228985091a 0x106400f80250ade 0x106c217866101da) (w 0x120436089871322 0xbc00280030636 0x69c47f49878d7a 0x185630a83109323)))) (q (q (q (w 0x24d24c9c1170cc1 0x257c4c8499585be 0x25e24afc57712f2 0x109433080eb1322) (w 0x1aa075c57712be 0xc404e849f08e6 0x1bc03a863f02fa 0x247c1c78395072e)) (q (w 0x108c21283c90cc2 0x38c20284070836 0x25d436080eb0d66 0x14ac4c386bf0646) (w 0x13f436685770d7a 0xc6c361869b0d72 0xbc008800307ae 0xac267402f8d8a))) (q (q (w 0x25c4030802e81d7 0x18626d8788805f 0x1982239c6c90f16 0x12843c444fd81de) (w 0x11ce23986c492bf 0x16724b8c3970919 0x136c25e49798a6a 0x76c3f049878a56)) (q (w 0x26662508472932f 0xbf24cdc5830b9d 0x24f435b499d8532 0x26861418264933f) (w 0x268e23983230d79 0x261a4d2c2790b21 0x109444b49a78646 0x26a60bf82f8912f)))))) (q (q (q (q (q (w 0x12224d5c22b05ed 0x35c20249ad8836 0xe7424449af8cc2 0x26ce28b831c9363) (w 0x118a017c6bb005e 0xf9c47949b58262 0x26e619183fe936f 0x26de18e88eb136d)) (q (w 0xc4431086350c19 0x26ee1a8845e8c1b 0x155c4dec29504e5 0x1acc20a840911e6) (w 0x15dc2c286bf0d9a 0x26fe362802f0b06 0xbc35d83cf1365 0x16c448686b49383))) (q (q (w 0x33c07186b30b9e 0xf9c479886b0806 0x1afc28b831d07c6 0xf0435d85d71382) (w 0x26fc3c586c9005e 0x127c0be863e9383 0x40e35e83970206 0x6644e1c1bd04e9)) (q (w 0x1acc1c784c10206 0x3740718661123e 0x108c21280cf01c2 0x13c426d83ff080e) (w 0xf5c1f183e50d9a 0x1ae428b831d136e 0xf0435d86c30d36 0x26fc3c586c9005e)))) (q (q (q (w 0x120435f86bd0646 0x144c36289c10d82 0x26de05c82728207 0x139426781b70b45) (w 0x27060d484ce937f 0xac19849c589ca 0xad24e3c4cd099e 0x104c01749c98262)) (q (w 0x273615c82449397 0xd842ae850b0b7e 0xf4c18d83e707ca 0xc002802904ea) (w 0x271c19881bb038a 0x255401786bb1396 0x1672017c1030956 0x11a4244410389ba))) (q (q (w 0x273e2b585ba9397 0x4c415b49839306 0x274e06a816693a3 0x175c3608807139d) (w 0x26c435e49d58d76 0x11a423a841b0d82 0x27542b589cf11e6 0x1b2435d831d005e)) (q (w 0x2766309831093af 0x1e224edc4a10ab5 0x24b42ad49dd8646 0x136c2bb85d10942) (w 0xc8c23986c90d8a 0x17442c7492d8d7a 0x17024efc4db0aee 0x260424449cb9396))))) (q (q (q (q (w 0x173c2d886b51396 0x1e2c3628577073a 0x141a4e5c6c90ba2 0x3a4007835d03b6) (w 0x1e2418f841901da 0x184c30f86230952 0x10ac21386610622 0x1ad44e5841b085e)) (q (w 0x1a6c35c85cf0b62 0x17442a386bb0d86 0x1b243c584db0aee 0x1af427986c506ca) (w 0x272e36684810d82 0x1b34362886b1259 0x1e22496c9cb0d7e 0x184c30f86230952))) (q (q (w 0x277c211841d0622 0xc8c40385bb0aca 0x1ae449686c10d7a 0x13cc2a386c30d36) (w 0x1b3426d878b06ca 0x272c35f86c50d92 0xbc35d831d13ae 0x1e261d488e68c27)) (q (w 0xe423c5c4eb0a79 0x126417c492d80ea 0x4944bf86b49397 0x17040b4897f8262) (w 0x174c24449d780ea 0x1af44eb863e93c3 0xbc4738377075a 0x184e30986bb063a)))) (q (q (q (w 0xc424ebc41b0915 0x38c132461d8c3a 0x24de2d8893693c7 0x11924f2c3230979) (w 0x23ca4f3c5b1024e 0xbc4e789e987d6 0x261a4f5c6130ada 0x31c1fb49878aee)) (q (w 0x140c02d836093db 0xa2427e49ef8a0a 0x269a27ec6b71126 0x11c42dd49a78aee) (w 0x1b044f9c56f13e3 0x26642ad49f58ba6 0x16ea4ccc6c50646 0xe5c4f089f788d2))) (q (q (w 0x21ac4cc89e191ce 0x1b3435e89f10d82 0xbc30989eb0d7e 0x12324ccc6130ade) (w 0xe744fcc5bb08d2 0x27e24fdc9f50d92 0x27d44fd88e7072e 0x1b0435e856f0d9a)) (q (w 0x184c4f589990902 0x201c2dd4613805e 0x27ae15c81dc9333 0xc6c02d86bb06c1) (w 0xc741b885c093eb 0x16c4f586bb13ea 0x20bc25585630a06 0x14f2309c02f0c26)))))))) (q (q (q (q (q (q (q (w 0x15ac36649eb89ba 0x27e6092846293eb 0xe4a4fdc1251285 0x9fc17649fd863e) (w 0x9cc013827093ff 0x280e15a86b49403 0x27564ea85d10d99 0x1682502c0750c7d)) (q (w 0xc3c2574a078522 0x282605980ca895f 0xcd21e9c30d07a5 0xc2419843358612) (w 0xf5618683d48663 0xcca1b0c30b06c1 0xc2c1af43338612 0xd8e185836286bf))) (q (q (w 0x242a46dc2e311b5 0x12e42b3490b8612 0x282e2ed848e8acf 0xd6a194c3010651) (w 0x12e42b4435b8606 0x8e60c782388ad3 0xf3225bc4b70a21 0x62c0cf43cd860a)) (q (w 0x129e0c884a6833f 0x12a2252c1910949 0x174c43841918322 0x14462eb87cc8953) (w 0x122a3e6c303123d 0xc1449c48718bb6 0x24e628f84bc923f 0x25624a3c5d3128d)))) (q (q (q (w 0x161c2e749598842 0x179e2f38000941b 0x22f4c5e90001 0x178c00045e18bc2) (w 0x178e2f981968003 0x65a2f9c5f5032d 0x17e40cb45f58bee 0x65e2fd81968bef)) (q (w 0xc422fcc60f0621 0x18d431043118c22 0x183e31a86168bf7 0x17ca2f0c6370bc1) (w 0x18dc2fc45f38c6e 0x631980008bf3 0x17da2fac6330be9 0x18a418845f78c52))) (q (q (w 0x184630f861a8623 0x27622f3c61f0bcd 0x182c30446178c3e 0x17a630585e88c13) (w 0x1292253c307094d 0xc1c0c844a5860e 0x129e25984a68323 0x642252c4b30949)) (q (w 0xc3c25641918966 0x182e1f389268967 0x231a30dc30f001d 0x1c94007461f86f2) (w 0x18a6398800e8c43 0x3a319c72d001d 0x1ca400746358e6a 0x1926324800e8c6f))))) (q (q (q (q (w 0x251a3d7c57b0f5d 0xf9c4cc48c78aee 0x1aec0178613063a 0x1b343c48472924f) (w 0x12f420d84d90b3a 0xbc2ae84a107fe 0x160c30989270782 0x107430b47898d8a)) (q (w 0x268c35f441d8846 0x6424a3c6c50902 0x277c20e89470c46 0x1afc35c86c30d92) (w 0x239c36686c50902 0x154c281836f0ad6 0x13cc2a387890aca 0xf4c05f8365005e))) (q (q (w 0x14ac30989270636 0x120435f86bd0646 0x38c203441d8d8a 0xcc44a947898d66) (w 0xd8418d83d3000a 0x140c02d8481138e 0x184c20e84ab105e 0x173a20ec6bb005e)) (q (w 0x22cc17449278a4a 0x251e2d685ce9167 0x239a4a9c37d0a81 0x15c0f049a38a32) (w 0x283e05c87a693b3 0xb0c508c0570275 0x285609d82c29427 0x2f450bc1e1058d)))) (q (q (q (w 0x4c415940bd8012 0x286e1aa84669433 0xde41d489d50d91 0x2876092896a93ab) (w 0x243a50fc9a30d91 0xf9c2b1490f87ca 0x160c4934a218aba 0x16b436284810d7e)) (q (w 0x119a493c41d0d8e 0x156c1e085bf12fe 0x12b418e890f0ade 0x16b435e83550d76) (w 0x287a511c41d0d8e 0x12b42ad89f50ba2 0x288c4ea841d0d76 0x283c3c44927924e))) (q (q (w 0x249c1e083d3017e 0x160c1918a230636 0x1b1424086bf0d7a 0x249e29389468f13) (w 0x173a4fac5270b9d 0x15e42e74a1f8faa 0x289614482e89447 0xe42513c56d0205)) (q (w 0x28161cb83b5140a 0x276a514c4251279 0x143423384f50782 0x15bc2df89f112fe) (w 0x149c35d831d100e 0x1b1c2d686bd06aa 0x5dc24f49db883a 0x27c605c83d282ef)))))) (q (q (q (q (q (w 0x24b2515c0bf07a5 0x71413a4a2d8742 0x28c602981e0945f 0xbe2519c88d0a81) (w 0x143447a4a358532 0x137429e89c7146f 0x28ee0cc84d49473 0x28f616189d90581)) (q (w 0x173a51fc1a911fd 0x1bc0b44a418af6 0x291609289189487 0x5fc0bc86610cfa) (w 0x287e2408a1e948f 0x107436385270b5a 0x8c447e4a498d7a 0x127c224896691fb))) (q (q (w 0x25fc1bc84810d7e 0x29244e7856b0b7e 0x1ada4b3c9db08ea 0x168413c82ef1116) (w 0x15ac2df89670932 0xbbe4ed84751492 0x17023dac2310f69 0x38c0b5496785b6)) (q (w 0x292e2d785ce9493 0x293607880f3109d 0x9c2527c32f109d 0x281424f4a51836a) (w 0x294e35d8806940b 0x146452ac4e10a79 0x27543c485d10d92 0x127a52bc2ef13b6)))) (q (q (q (w 0x2464330844902fe 0x1adc2b585bf12fe 0xbbc4ed89d50bb2 0x1b3424086bf14a6) (w 0x28e43644a5394ae 0xd5452b86cd14a6 0x1b1c35d84810d7a 0x171c2e18789083a)) (q (w 0xbbe17789db13aa 0x152a20ec4a30a95 0x16042e749d58942 0x1afa51cc6b313b7) (w 0x1aec4024a538902 0x295e0938462900b 0x173a4f2c52513c9 0xba435b4a598b52))) (q (q (w 0x57c04c82fa94b7 0x35c201409985b2 0x19f41fa815c94bb 0x47c4bf81250b7e) (w 0x1f3421183fe94bf 0x5a406e80e10716 0x247206ec46702ce 0x108e29080e18b52)) (q (w 0x16fa530c0cf02cd 0xa244c94a6385ba 0x264e35b827909fa 0x1b12532c5210b9d) (w 0x8c0074a6792aa 0x1f2611887c894d3 0x29ae36282890fc5 0x152a536c28f0ff1))))) (q (q (q (q (w 0x297c06e4a6f8aca 0xc741eb869b0d86 0xf1c2d485750d76 0x201424086bd0d7e) (w 0x37617786cb0d9a 0x27ba402c9b90d89 0x27ec33e4a718a26 0x29ce0be81730c7e)) (q (w 0x29de2128a758cc2 0x29cc53cca5d0cc1 0x1af42ba83c714ee 0xbbc3658a7794a6) (w 0x26e61e389b894f7 0x3763668a7b01b9 0x173a53dc4a309e9 0xc8c5334a7d8b4e))) (q (q (w 0x9e41764a67863e 0x1b342ba8a6494ff 0x2a0e2d585ce9503 0x2a162938355071d) (w 0x1b32543c4a114cd 0x2994364491d923a 0x2a2e49386c69513 0x23ca546c3c70a95)) (q (w 0x35c0b54a8f8ae2 0x2a4e21f8a8e9523 0x37635d831d01ba 0x25aa54ac57f0b9d) (w 0x27d43634a97823e 0x11dc4fc867c9533 0xf1c2d480dd08d2 0x16ea23bc2ef0d96)))) (q (q (q (w 0x2a1c1c949f98aca 0x1d429089f90a96 0xde41d4863f0d92 0x11dc24f83970756) (w 0x37424086bf078e 0x1b342ba85a90d7a 0x283a23bc2ef0d96 0x29dc36649f9817e)) (q (w 0x11de23b82ef0d96 0x24d2507c2310585 0x2c40644a77851e 0xffa543c16302be) (w 0x1aec28b84b114ce 0xbbc36586cd0aea 0x15cc2dd4a6781ba 0x1afc1e38a669537))) (q (q (w 0x2a6c17786cb0902 0x37423a82ef0636 0x11de23b841b0d7a 0x15bc4fb802f0a35) (w 0x123a533c6bb063a 0x2a7e3648a9d873a 0xdc42814aa18d7a 0x221e443853e9547)) (q (w 0x1412552ca990d79 0x17042a9898103ba 0x2782553c46913ee 0x184c01786cd0aa6) (w 0xd7455389ba93c3 0xf044f089ef0a06 0x1aec552802f0c26 0x1ada4f0c7d50d96))))))) (q (q (q (q (q (q (w 0x170416482df110e 0x11bc33e84690a32 0x27dc51b855a954b 0x28de18e856f079e) (w 0xb7c35b84e1110d 0x11a428c85c10592 0x28dc443c46f0cfa 0xe5c52a4a378d76)) (q (w 0x2aae28c8aa98912 0x2aa21e6c61d0799 0xf3c2ad84a11186 0x28dc555831d0ade) (w 0xd544fa85770d8a 0x187636586bb0a4e 0x2a9c2a9835d0a05 0xddc45a48c393ee))) (q (q (w 0x140a553c55311ce 0x230c55389bb9376 0x184c1e083cf063a 0x1aec30e86c7005e) (w 0x2a844f086cb0d9a 0x26042e0461d8d7a 0x293c4aa49e188d2 0xbc41784ab03b6)) (q (w 0x1b22527c61307a2 0xdbc47349b19362 0x1aec4f78aa18a06 0x23b445a4aa9805e) (w 0x26c45548553154e 0x1b1c017861313c2 0x18742d885ad0d6a 0x187636586bd0d76)))) (q (q (q (w 0x119c02480ab0bd1 0xee2476c35509f2 0x138429f853d045a 0x117c1c284889557) (w 0x5c194438587fe 0x14841c8878308bf 0x108c3664aad873a 0x11403f8878955f)) (q (w 0xc7c1c783950736 0x15242c784d9099a 0x1b1452f84670796 0x13d427c831d0946) (w 0x1ae4361850d0a32 0xd542d485750d36 0x1aec2a384f30962 0x24762d4891c8a93))) (q (q (w 0x2a6c52fc31b1555 0x149c36286c70a26 0x2abc364891d0a56 0x24762a386bd08d2) (w 0x122a555c5a913e9 0x29ea48ec6c1123a 0x143428986c706aa 0x1b0448e861c94f7)) (q (w 0xb7c4c98a5a8c3b 0x2a6c2e083f50592 0x19f423486cd13ee 0x128c22f491d88de) (w 0xd5427a8391071e 0x108c36485130d8e 0x1b342a3891d0a1a 0x144c48e44238b52))))) (q (q (q (q (w 0x148429386c90d8e 0x121c2fc86190846 0x21ac35c86c308da 0x151c213841f0856) (w 0x11f418e44238d9a 0x2abe2e0899388f6 0xe7c2a0822d0c7d 0x2ace2468ab1872e)) (q (w 0x19f253dc5a914f5 0x1aec092897f155e 0x2aca55ac46512ff 0x2ade36486c70a26) (w 0x108c07085210a4e 0x26ea55cc6cd0d7a 0x26ee30984ab0782 0x26ec36383551569))) (q (q (w 0x2aee1ce848c956b 0xf3c47ac8f50ab5 0x1b1c18e83550ade 0x1aec286802f0a32) (w 0x2aec36486bd1566 0xe2c2304abd8d7a 0x25fc0b484730717 0xbc35e86cd149e)) (q (w 0x118636386130782 0x6442308aa71551 0xc741b286170c46 0x1b1c0178613079e) (w 0x2af42d885ad0d6a 0x21ac35c86c30d76 0x1b2c36684270856 0x12ac55444619572)))) (q (q (q (w 0x149c36286c90d8e 0x11ce35e852b0a42 0xd542e785771559 0xbc36385ad155b) (w 0x184a55ec41f0856 0x230e3658a671186 0x16c44618aad0d8d 0x1b2455e89e10d6a)) (q (w 0x17e430c86cb083e 0x109c35c86c308da 0xf3c4f648c38856 0x71c08d49ed8ade) (w 0x9e455284fd14cf 0xb7c35b82c905d2 0x19f423485190b82 0x230c4f6831d08de))) (q (q (w 0x1184234846f0cfa 0x198455c86cb08e6 0x1aec30e886b085e 0x118635e86cd0d82) (w 0x1b0227ec1a91311 0x187620d86bd153e 0x15d4461c5131531 0x1222552c5a90d9a)) (q (w 0xfac4814aad9562 0x1b045528aac9207 0xf8c47a4aa58836 0xc742d683550ade) (w 0x143401785190d8e 0xe5c4734aad8d76 0x11cc556841b0912 0x1af43608aa50d96)))))) (q (q (q (q (q (w 0x1522552c4610c3a 0x152628986c70a4e 0x1524558c9031535 0x152620d86cd0a8e) (w 0x1b2c2398aad0d79 0x16c4443894c955b 0x278448186b5063a 0x15243658473155a)) (q (w 0x2a94234846d08d6 0x1b0435d84610c3a 0x117a230c6bd0d9a 0x17e41c8838f0c32) (w 0x133222fc42b090e 0x2ada2a4c32b09be 0x1b34540857513ea 0x1b1c1aa845e8c3b))) (q (q (w 0x1b0c2898a7b129b 0x107c235846d0d72 0x2ab603a87d2954b 0x27840b786b50c7e) (w 0x106c237867d123a 0x1b34217866110d6 0x18743668547154a 0x295248eca810d92)) (q (w 0xc6418d816f0772 0x1b1c2898a9b0846 0x247429585270d8a 0x1b3420d842f0cc2) (w 0x19f42348547090a 0x2a04364861d08de 0x5d44cf86608847 0xe5c1cf863f02de)))) (q (q (q (w 0x1b142a48461091e 0x1aec2898a7b0962 0x1b342ba8547090a 0x267e18c8a9a923b) (w 0xe7c31f816f08c2 0x257253dc485091e 0x18fc49ec541127a 0x19842478397073e)) (q (w 0x15d42a3891d14f6 0x23b4363491d8d9a 0x1a6c35c850d0a26 0x5bc49e866091db) (w 0x123c1cb839f0c7e 0x1854476899f08c2 0x100c1ff83250642 0x1b0c48e86bf078e))) (q (q (w 0x15d42a384850d72 0x11ac23684690d9a 0x1b2430e846f0cfa 0x297a211c4231502) (w 0x1b1c2898a9b0632 0x108c29585270d8a 0x2a04364861d08d2 0x1b2a211c4850a8e)) (q (w 0x1b2230ec423156a 0xc5c4f748ed9576 0x24f62558548923b 0x25761a0833d0a79) (w 0x2aca4cfc1c10a79 0x14fa461c8ed1186 0xba52fc541068e 0x132c4c44a7b927a))))) (q (q (q (q (w 0x15bc1e7855b0832 0x3bc35d8519063a 0x2a960d484d49503 0x2a04559c4df0656) (w 0x135a540c6c50d96 0xf44427832f0366 0x140c4f7861306ba 0x2ad635d84ab127a)) (q (w 0x1acc540861d0d89 0x23b446185770af6 0x21ac366842f0cc2 0x9ca30ec4230836) (w 0x152420c8559037a 0x2a0430e895d14be 0x15ec36286b301de 0x21ac20d88c30aee))) (q (q (w 0x10bc33084230d96 0x26ea30ec8ed0d9a 0x230e35d84ab123a 0xc72476c22f0a85) (w 0x10c1ca4a818a32 0x643e685dd08ca 0x188c0c884050986 0x12241cc86170bca)) (q (w 0xc8c1c283c30792 0xe5255bc6c50a56 0x2ae61928405002a 0x122a55aca7b1569) (w 0x1e7c363461d8c3a 0x114c0568166957f 0x2b0409584669583 0xe4419380450bd2)))) (q (q (q (w 0xd5427c845f071e 0x1b2428986c70a4e 0x107c34d850d14ca 0x1b0c2158615090e) (w 0xc9e235846d0d72 0x1b1c243c4ab0a05 0x1b1422f835106aa 0x11ac23686b90d86)) (q (w 0x4cc11c4a65883e 0x65c0f282b50562 0xba417582870502 0xb2416f86b50d6e) (w 0x1a6c19385c113c2 0x108c237867d08d2 0x10ac18886030c2e 0x11b435c86c30d9a))) (q (q (w 0x1e7a099c61d08d6 0xd5436381e589ce 0x107c55e832b08be 0x1b0c21585f90c32) (w 0x1b14235846d0d72 0x8e636586c914ca 0x1acc11c8ab51299 0x17342bb857b0d8a)) (q (w 0x1b0c435841f0266 0x108c36586cd0d72 0x4ce30e846b08da 0x8e62ca82510acd) (w 0x28da193c3cf0ab5 0xd5427a84a10a92 0x117e2868a7b0d8e 0x149c239893d0d8d))))))))) (q (q (q (q (q (q (q (q (w 0x2a2421186cb0b9e 0xc9e2b7832688e7 0x25b211cc2390b1d 0x11443c1447388e6) (w 0x249c55f456787fe 0x136419186cb0d8a 0xc84188862d0472 0x1ae43618567063e)) (q (w 0x29c2188c46b08da 0x173c29386c70956 0x1b2c35d86c5110e 0x11cc35f83110d92) (w 0x187436684230266 0x144c27c86c68b2b 0xb2450145f98a1a 0x1142fc85c113c2))) (q (q (w 0xe3c1ca839b123e 0xffc22884531572 0x1b242ca852b0646 0x1b0c23986bf0622) (w 0x11b423486cd0d36 0xc4609984230c3a 0x1b1430e85cd08bd 0x1b3418887d50aee)) (q (w 0x1352228c4230d96 0x2acc18e445f8656 0x221c22889f70ade 0x108c365861d0d76) (w 0x1acc2bb86c50faa 0xc4636683110af6 0x1b241ce8133091d 0x6a413a41338622)))) (q (q (q (w 0x18ac26c82388623 0x1b1425385fb099a 0xe40e444238942 0x11ce149827288a3) (w 0x277a2caca090231 0xd0426745f98aca 0xb6c162460389ae 0x157c2db82c28c33)) (q (w 0x144c3e088b48c3b 0x18b622a84888c57 0x2aa23e0c5c907fd 0x144c45a8553123a) (w 0xdc44f748878d76 0x16f248ec4ab090e 0x924163493d8aaa 0x25b6196831c929b))) (q (q (w 0x27861a283490fd5 0x11ac30b862f0471 0x8e626d848908da 0x1e040c883530c19) (w 0xba2306c39d130e 0xb2416d86b71126 0xc7c306462f8b82 0x261e19581e48f03)) (q (w 0x280e246845914c1 0x106411680cf12c9 0x184c4f0895d14be 0x612443c513110e) (w 0xb7416d862f08e6 0x10542dd85c10aae 0x1b34309802f08c2 0x1ec40164461890a))))) (q (q (q (q (w 0xe44311806f0322 0x172c23684550c2e 0x12342d685a90b92 0xcdc35c86c3006a) (w 0x26142ab82c08c5f 0x213c0ed848d1302 0x1b2c2d886b50c5e 0xe742d686c70b52)) (q (w 0x261c362841907a2 0x16a436585ad0d8e 0x26063d288fe92cb 0x1984501878112c9) (w 0x8e420d8427085e 0xcdc4c386c509b6 0x221c364839d08c2 0x172436686b90d86))) (q (q (w 0x16b436385b10d6a 0x25d409985a90d96 0xf3c553831c8473 0x144c35d86131552) (w 0x1e062a985bc88c3 0x76c443c1390589 0x10ac213860c92cb 0x1b0c52786c51362)) (q (w 0x16c435a86cd0d72 0x16a436585ad0d8e 0xe2c0b4460d8d92 0x1184306897f0782) (w 0x16a43658613005e 0x11a409985ad0d8e 0xb0a1c5c9750472 0x10642aa80cf122e)))) (q (q (q (w 0x25744f089ef0b7a 0xb7418b86bb0a26 0x3b4074884e88c3 0x4dc06280c08c1b) (w 0x1064196884f0fc2 0x106c21786610c1a 0x1184364839d0912 0x1b2c23486cd0d76)) (q (w 0xb744b289750b52 0xc64242831708fe 0x16b436382390716 0x118609985b10d6a) (w 0x1982306c78113dd 0x1224213842f0c5e 0x144c364839d09b6 0x104c20a884f0c1a))) (q (q (w 0xb744b2846107a2 0xc644c3847f0d8a 0x8e4234838b062e 0x16b435a86cb0d8e) (w 0x4cc4ba85b10b52 0x4ce36686bb090a 0x8e620d844714f1 0xe2e20d8447135d)) (q (w 0x2f2230c3c11009 0x276416140bd817e 0x1b1c3cf86c48913 0xe441c983550646) (w 0xd1c19e863f00ea 0x56a306c3970762 0x198431f862f81ae 0x27bc26f84ae8c7f)))))) (q (q (q (q (q (w 0x2a643c0c5130fd6 0x1b342ba86bb075e 0x1b042d48477062e 0x15d454486cb0266) (w 0x11de36585a90d9a 0x664402c23f04e1 0xbb426082791126 0x224e26d86b70efe)) (q (w 0x1b2248bc2db11f1 0x137c3f5497f94d6 0x14ac29386c50d8e 0x1b14192895e930b) (w 0x230c3e6850309b2 0xf241a885130fd6 0x118c23286c70786 0x11e433e8125127e))) (q (q (w 0xcdc34d86c308d2 0xebc4c284810d7e 0x108c27a432585de 0xf0c191850d06aa) (w 0x8e41c5853d0d8e 0x106c19f834913c2 0x151c3668325093e 0x261424087d50d7e)) (q (w 0x1b0423b82ef075e 0x277436242398266 0x27bc48e84d90942 0x278428987eb093e) (w 0x261411c85ad0d8e 0xc5c36686bb075e 0x120435f847705de 0xbba11cc1330d82)))) (q (q (q (w 0x287c36043258c1a 0x8e436485210266 0xc9629083248847 0x1e7c36283230715) (w 0xe2e177833f0692 0xf4a192c325093d 0x16cc2ad855d0486 0x32a306c91d0956)) (q (w 0x2be08d811d015e 0x230e330842512fd 0x70417e86b7015e 0xc64366834d038a) (w 0x224e2908892869b 0xf4c08a8a090c39 0xc00280290276 0xc6401d834f066a))) (q (q (w 0x1adc44988c30c3b 0x1b14191834d0926 0x11e435d83190c1a 0x1ad4363838b064a) (w 0x108c2d686cd0b62 0x1afc3ea82390d92 0x1b0423b82ef0902 0x16c435a89170266)) (q (w 0x28a453a42398846 0x8e43668a470d6e 0x1afc23b82ef075e 0x4cc36084810faa) (w 0xd541c843259512 0xc9424087d4869b 0x1b02192c1330d82 0x8e611c813314e6))))) (q (q (q (q (w 0x100c1c5c45b1231 0x35c36684250b92 0x294c19282390cc2 0xba2099c1330d82) (w 0x8bc17e423984f2 0xebe2be8956864b 0x106c24744238d8a 0x11de08f816888b7)) (q (w 0xc72306c4e90639 0x271a3eac4390862 0xc72449c4cd067e 0x1e1a461c44b0886) (w 0x168a3c3c3eb06ee 0x257e29f8957837a 0x14f24bfc51309ba 0x106c28984dd0f7e))) (q (q (w 0x26be14e85a2930b 0xb0416280bb0491 0x27662d48a949363 0x9da4eeca590d95) (w 0xf0420c49ef847a 0xebe2d483ae9407 0x26fa4bfc97f0265 0x28e250fc54b0942)) (q (w 0x16a427285a3052a 0x28de14a85a29453 0x14845144a3989ca 0x4cc365897f0d92) (w 0x144c275895e92ff 0x28a601c811a92bf 0x1b2c2d4897f0845 0xc6418d80dc8847)))) (q (q (q (w 0x14ac290883e81bb 0x25fe06c86b2907f 0x2772527c8fb0fd5 0x2aac36549dd8a42) (w 0x1b12211c4230d8e 0x28e43594a5389ca 0x108c2be85810d8a 0x2a7a211c1330d96)) (q (w 0x103c552841b09ba 0x1afc2c086b30d82 0x108c09986cb0afe 0x16a441f85ce94cb) (w 0x1b22535c1330d96 0x108c09989dd130a 0x277620784cc930b 0x29ac4c284b11126))) (q (q (w 0x1b0421186bb14ca 0x26e62be89b8930b 0x1b2c4c283af0d89 0x198420d8a5c875f) (w 0x1afc1e3857f0892 0x108c09983af086e 0xbc4dd43af8d96 0x160c20486be8847)) (q (w 0x184a211c4230d8a 0x12ac19f88930816 0x108a205c6bb0f3e 0xd24309802f13ee) (w 0xa5435944238b92 0x102c2cf86c50b0a 0x15ac479856b0846 0xbc48e89ce8847))))))) (q (q (q (q (q (q (w 0xeba017c6bb09c6 0x156a211c1330846 0x1aec25d84ad0812 0xb2416f8a5a895b) (w 0x11a423785bf0cfa 0x294c2cf848b04f2 0x4cc2b5841b095a 0x160c52944ad875e)) (q (w 0x26ee14a859e930b 0x1afc2c386b3130a 0x4cc1d7856b095a 0x23ca211c4230d82) (w 0xebc21184ad8ad6 0x8fc16144238266 0x102c19b8ab6930b 0x1ae436184f30c26))) (q (q (w 0xf041d785470d36 0x108c20d86c1070a 0x1f5428b8982870b 0x4cc20d86c10d76) (w 0x1184309469b875e 0x1afc20d8349005e 0x1b042b38384805f 0x102c36283230836)) (q (w 0xebc0998423005e 0x25fa230c69b0d7e 0x157c2258661047e 0x1ad420283c10c26) (w 0x159e20d85b10f82 0x118423488b50d91 0x1b141918567070a 0x15ac211802f0816)))) (q (q (q (w 0x1a6c35f83af0266 0xebc25684231516 0x28ac2ae402f8266 0x12f425083858ab6) (w 0x120435f83230b06 0x1b1441f84d901ba 0x11142b5859d09c6 0x4cc1d7802f05de)) (q (w 0x3762b2859e805f 0x12f2099c5191185 0x15c418e43af8946 0xc7428b8a9a8817) (w 0x11860c182fc8847 0x17aa2b3c31908fd 0x5d417c4613842e 0x1b0e2b283848d37))) (q (q (w 0xe123e0c2db1469 0x240c18e483f8b2e 0x150a481c51313c2 0x1384497497f837a) (w 0x27de12182c69307 0x1542515c4e30b39 0xf8c1ea4a538462 0x29760da84d494b7)) (q (w 0x299618d85191535 0x168a535c1b5099d 0x26ea538c4e5053e 0x268c18e49bb89ca) (w 0xbe01786bc94e7 0x100a53ac31b0a35 0x1f3c2e74a79878e 0x2a263f082c294f7))))) (q (q (q (q (w 0x15fc545c0d714f1 0x108e4038422952b 0xe1254cc23104e1 0x8ac2a14a9b8b66) (w 0x167a552c4eb153f 0x2a9435b4aa78536 0x1b242e986cd0bb6 0xfb42cf4aa58bae)) (q (w 0x24bc28c831d0536 0x1adc35d834509d6 0x1b242e986cd0bb6 0xbda554caa50bae) (w 0xa6c2d28aab8b6a 0x2aa4275892f0a72 0x1b342ed86b7154a 0x1b042eb86c90ba6))) (q (q (w 0xa6c555859e8b4b 0x1e1c2ce4aa58456 0x24fc3634aa98b76 0x2ace14d85a29557) (w 0x14642dd85970a79 0x198454586ca956b 0x1714222844905de 0x169424086bf0836)) (q (w 0x71417e4661805e 0xbbc55885371517 0x1adc3648a9f0692 0x198436685d50ba2) (w 0x16942488499092e 0x2a944974537805e 0x5fc0c0863e8b4b 0x1af42ec863f8d6e)))) (q (q (q (w 0x175c36084810d7e 0x70417e4661805e 0x176435b86610536 0x1adc29b8ab3005e) (w 0x1692330c02f0bb2 0xebc36345a589d6 0x1e2419186cb12be 0x136426e84e90d8a)) (q (w 0x1afc35e85c70b8a 0x1adc2ed86c10902 0x14dc33086c90b4a 0x23ec4bf43af805e) (w 0x1b162ce85a30ae2 0x1adc2ed86c1075e 0x1aec33086c90b4a 0x2a2a1d7c537005e))) (q (q (w 0x18fa29dc49f0a76 0x120435f86bd0baa 0xebc36685d30d82 0x13b4403463f805e) (w 0x14dc35d863f0a76 0x175435b85d30d82 0xebc36685d10d92 0x171c502453b805e)) (q (w 0x25a436383550a6e 0x1744364853b125e 0x1b0435e85d50d6e 0xbc1d786cd0ba6) (w 0x1afc2ea86b7148e 0x1b342e986c10902 0x19f229bc02f075e 0x124c23c87eb1556)))))) (q (q (q (q (q (w 0x1af429d853708d2 0x174c2e886c10d92 0xbe01783af0d9a 0x1a21d7c20d05ed) (w 0x204c2c8437586ea 0x9c05c800e8a6f 0x18fe2d686e08a77 0x7da330c46f10e1)) (q (w 0xa24373467d8396 0x1b1e237848c8d77 0x142a366c1d7058d 0x88c10447898956) (w 0x25fe0e5820692d3 0x7da502c21905d5 0x25f43314a478106 0x2a9611386409517))) (q (q (w 0xbaa555c08302d1 0x83c2f14ab78426 0x4ac09785e69573 0xdae1b584b6957b) (w 0x65a25bc3ad106d 0x15f45414837841e 0x14843f586e29507 0xd2429386e1068a)) (q (w 0x29742a14abf8dae 0x149436f851d0dc6 0x147437184e10dc2 0x297637085250dbe) (w 0x49435989431549 0x11f433f86d70a5e 0x2a9636a890314ca 0x165c2578aa31169)))) (q (q (q (w 0x240c2a08aa509ba 0x297436a87eb0a26 0xfb41f1855a8b2f 0x1b7c29586d69547) (w 0x7f429786b2954b 0x14542a0882f0dae 0x12ac26b8aa3063a 0x2afc36a8597154a)) (q (w 0x148436b459794ba 0x8222cbc5970dc6 0x2ab43674a5d8112 0xde41b786411042) (w 0x14843718597075a 0x22d2552c52f0d66 0x148437185970f0e 0x2afc552831d07da))) (q (q (w 0x75c16245978daa 0x165e2cb86d6954b 0x44a560c4ab1545 0x149c36b4ac3830e) (w 0xf4a2cbc5970dc2 0x137440f4ac587c6 0x2b1e0d284ce903f 0x822564c4e10a85)) (q (w 0xe7c2474acb844e 0x22d2566c2270c82 0x1b5418e83eb07da 0x1b8c55f85270dc2) (w 0x15021f6c6d70a42 0x1b8429086e30a2a 0x1acc2e38acd0a4e 0x2afe29086e30a5e))))) (q (q (q (q (w 0x2b3429f84c50a05 0x14542cb8abf06de 0x1b8c29786b307da 0x1b8429586df0a42) (w 0x106c2e386d70a4e 0x1b7c24b8a5487db 0x1b8c1f686db0a56 0x1b8c28986d70a42)) (q (w 0x1b5c29385210dc2 0x14561f189f087db 0x142c282837306c1 0x295612182c28b2f) (w 0x2afe0af80b102c5 0x2b0444983490639 0x6941024acd8956 0xb1405d82c0959f))) (q (q (w 0x2b461be88e68177 0x119253cc57f14f1 0x4940b44ad386aa 0x2b5e0e984f695ab) (w 0x167256cc19903f1 0x136425f4a6f94de 0x2dc010800e95b7 0x2b7e529827695bb)) (q (w 0x3a570c36f0771 0x9142b14ae3816e 0x2b9e0f3887a95cb 0x1d62574c1af04e9) (w 0x2552575c6f303a6 0xcbc26b4aed8656 0x8dc16386ee95df 0x203c1764af18462)))) (q (q (q (w 0x2bd61be847e95e7 0x190a57bc5bf0b7a 0x84c4ff4af9842a 0x2bf610681f495f7) (w 0x135a57fc1d30561 0x7ea580c023004a 0x84c0fb4b038332 0x2c1e0e28542960b)) (q (w 0x1d5a54cc1991531 0x13742674b09833a 0x220e06c88829617 0x1532586c2cf1251) (w 0x13a429e4b0f8946 0xdc44e685089623 0x142628b85bb0b7a 0x142418687d50709))) (q (q (w 0x15ac2ae855b017e 0x14262b588f31546 0xdce28283730a15 0x273604180730c95) (w 0x5aa589c5d71539 0x2c5e06a8b158106 0xbaa584cb090db5 0x161c2014b198bb2)) (q (w 0x48c3444b1b81c6 0x1a5258fc6ef163b 0x167a590c6fb0246 0x20c3824b23837a) (w 0x2c9e1aa8930964b 0x81c102805114d1 0x2ca616280bb14d3 0x17042de83f10ae5)))))))) (q (q (q (q (q (q (q (w 0x2cb61cf848c9657 0x1c1a597c6030661 0x133a598c70d0646 0x6dc1024b338956) (w 0x6dc1014b35837a 0xe9c3a04b37837a 0x231c3884b39873e 0x1a64217865c9677)) (q (w 0x2cfe47d8542967b 0x1bea5a0c3a10725 0x11bc3404b43918e 0x144c29f4b458de6) (w 0x2d264a08738968f 0x9da3e6c7cd0721 0x9241614b4b835a 0x2d3e2b585bc969b))) (q (q (w 0x1b5a5a8c0770725 0xdec0354b538646 0x44a1bdc09b0146 0x146a43fc11b10fe) (w 0x6dc1044b5586fa 0x2d660eb859696af 0x23325adc1d70a15 0xa6c17e48cd8692)) (q (w 0x16f45aa85be96bb 0x2d8616d82fa96bf 0x8225b1c48107a5 0x29725b2cb010362) (w 0xec418e4b678346 0x14d41db4b698756 0x8225b5c379068e 0x2b8c5b6c021004e)))) (q (q (q (w 0x2dc613a827116df 0x264c1bb880708fd 0x6ec2cf4b7387e2 0xef418b83be96eb) (w 0xefe2ed82ec877b 0xee25bbc1b709a9 0x71429f4b798636 0x82402981e296f7)) (q (w 0x6f40db8b3516fb 0x2e0616d82f696ff 0xbfe0db81b505fd 0x2dce2de8b730b81) (w 0x81a5c1c4dd0a7d 0x16c452b4b8580de 0x2e1e2ed85ce94af 0x2e025c4c1bd0a89))) (q (q (w 0x8ac5c04b8b8536 0x23ac1d48ab4971b 0x2e3e28985bc956b 0x27fa5c8c3c70aa1) (w 0xecc18e4b938bb6 0x2e5e2be84bc972b 0x2e661a4833f0f3d 0x173a5cdc4e5099d)) (q (w 0x7041044b9d8a46 0x17443d14b9f899e 0x2e8e48e85c09743 0x2e96198800507a5) (w 0x1b025d3c29104e1 0x109433246c190d6 0x1094336486b8dfe 0x10843af4ba9883e))))) (q (q (q (q (w 0x19aa5d4cba90cf2 0xbf25d5c747085e 0x2ebe10e8bad851a 0x2ec618c831b0775) (w 0x2ea65d48bab0ea5 0x8125d5c46f14ad 0x87417b4bb380a6 0x9c405b824a976b)) (q (w 0x2ee60d08bb784ea 0x46a5ddc1a104e9 0x1f925dec03301da 0x2ecc10447e583b2) (w 0x12c1c080689767 0x2efe0ae81630b82 0x2f060e081bb0411 0x12ca5e1c29d1351))) (q (q (w 0x7545714bc5834a 0xbe25e3c2c3058a 0x5a25e4c29d05b2 0x20c36b4bcb8246) (w 0x185403c85e8979b 0x1f7629487dc979f 0x14ea258c30f0961 0x103428a453b861a)) (q (w 0xdd60278374881b 0x2f2228ac17b12f5 0x3cc5a54bc982e2 0x10ce21989ec9697) (w 0x2b5a4f6c5d71575 0xc141e64ad78b5e 0x225e2c38896879b 0x28923c0c3130f01)))) (q (q (q (w 0x174c2474a258ba6 0x1f7e41a87de97a3 0x23a537c58114dd 0xd82046c08d0006) (w 0x23e281850500b6 0x2b5a219c47b0865 0x176457d4ad78a52 0x2c162918b0495f7)) (q (w 0x28b204cc1750131 0xc5c3c04a2d8a42 0x2f4e2ec87c28f03 0x2d46191839f16a1) (w 0x600085ed0109 0xcc2030c51f00c1 0x2163cf84ab01d6 0x684075cb7d0409))) (q (q (w 0x1e7e01082748bdb 0x2dd25eac4eb0b45 0x2dd413a4bd78ad6 0x2b7656e827097b3) (w 0x7725edc90f0709 0x1414281805b80b6 0x20bc02d848697bb 0x2f7e0da8bb680b7)) (q (w 0x2f8632783a10e71 0x135a5f1c3c708cd 0x2d409d4b2f965e 0x2f9e0d0827097cb) (w 0x1aa5f4c1a11765 0x6841024beb8702 0x2fbe208844c97db 0x259a5f8c0b50585)))))) (q (q (q (q (q (w 0x8ac4624bf38a26 0x2fd60778272918b 0x4ea5fbc4ff0a7d 0xe843a14bf9800a) (w 0x2c3c3494bfb8cb2 0x7f60fe82f697fb 0x2ed22fbc5f70c0d 0x16409d46078536)) (q (w 0x17a202cc0bb058a 0x6a425740bb81a6 0x300611f82c097ff 0x9ca601c17505f5) (w 0x301611f8805004e 0x15ca603c42514f1 0x29d65af8b2b14ea 0x3026259832f09a9))) (q (q (w 0x168a605c21d1701 0x8a40c14c0d89de 0x3046277831c981f 0x168a3cfc0230f3d) (w 0x3da1a2c347068a 0x6b41054c138892 0xafc05a8272982b 0x22743db42bf847a)) (q (w 0x37606e854c982f 0x9c260cc0f104e5 0x6a45974c1b835e 0x307e0da8b80983b) (w 0xbf24b8c9710a85 0x168a610c29902fe 0x1374208841716ee 0xff61fe816a9847)))) (q (q (q (w 0x2eea05ec0bd0abd 0x14641dc4c258526 0x1b5a613c53f0a86 0x2792614c73d033a) (w 0x2b5a4f2c57d0946 0x1cc0fc4c2b8946 0x167c2da892e985b 0x167a4d5c9ab09d6)) (q (w 0x14a427c4c2f8ad6 0x1ce2618c5af03a6 0x16bc15a4c3386aa 0x21be2d5886e986b) (w 0x24da61bc4e91331 0xb6c1604c3986aa 0x30f616d85bc9877 0x30fe2d585a70df1))) (q (q (w 0x19aa620c5850edd 0x1b82621c0e301aa 0x1232622c6cf03a6 0x174c4be4c478ba6) (w 0x1a24bec6f30cca 0x31260b1815d0096 0x81a625c5811161 0x3136001802303c6)) (q (w 0x1bc2627c1250d01 0x1b62628c66501ae 0x314e621866301ae 0x3156370834d0dad) (w 0x227a62bc5d30b9d 0x316632186f700e6 0x1dc262dc2370ef9 0x1ad262ec6e7033a))))) (q (q (q (q (w 0x20c1ca46b59292 0x3186296832318bf 0x274a631c0e304cd 0x6d41054c658246) (w 0x12fc2b288fc98cf 0x24e247ec5910f5e 0x9fc17449398942 0x2ac11a826898d3)) (q (w 0x3a4076800e98d7 0x2ace2728ab298db 0x7e2637c0830e71 0x1a32638c52f0106) (w 0x1cc0b54c7395aa 0x31de3e986f298eb 0x1d42477c3c711dd 0x1daa63cc5810b0e))) (q (q (w 0xe4c1c8832306aa 0x23743bf871098f7 0x14bc294873e98fb 0x17642ea877a98ff) (w 0x2840df809c9903 0x321611182fa9907 0xa345da4c878302 0x322e11f855e9913)) (q (w 0x16b437f81d70eed 0x14ac1c94c8d8b62 0x68c1044c8f8646 0x324e2ed88d09923) (w 0x4c464ac07302d1 0x326603787d2992f 0x2ecc10480890fc1 0x27e64fc83d29937)))) (q (q (q (w 0x7d24bbc42b12ed 0x14a42e74c9d839a 0x328613e85ea993f 0x81a651c6030639) (w 0x21c42d4ca583b2 0x2c065808b2e90b7 0x1772597c8510b9d 0x11242d0412d825a)) (q (w 0x2e6e0d28b9a994f 0x31a43354ca98956 0x1d4411b8a189957 0x158c51083d2995b) (w 0x98613082b29443 0x5a415a806f12fd 0x32be037820892ff 0x2b3a658c1711339))) (q (q (w 0x6641024b7d96fa 0x32d610e8cb09967 0x1eba65bc1cb0569 0x37c2ee4cb98332) (w 0x230c513831c9977 0x289e49983ad0766 0xbda65ec33910f1 0x1f5c2e748f191e2)) (q (w 0x33066298794997f 0x147c3a68b330e95 0x7040da874f0a3a 0xf342314cc38442) (w 0x30bc275874e998b 0xbac13c880f0432 0x2d1a663c70705d2 0x4cc3a74cc989c2))))))) (q (q (q (q (q (q (w 0x8642b585a1169e 0xba41758279101e 0x1d2a099c7070e3a 0x1d340758525034a) (w 0x148439b4ccb8a26 0x8346494ccd8e9e 0x16fc1be88c29927 0x203c2b585a1169e)) (q (w 0x324c667c2ed04f2 0x1c1c2ed871d041a 0x21f62b2887c9927 0x1c1c2ed82c9198d) (w 0x1c1c2ed813299a3 0xa9c4a187368267 0x1d4c07581990f5e 0x16fc2e0856b0a26))) (q (q (w 0x462669c6d90de2 0xfc5bf856113e2 0x16cc28980eb178a 0x264c0aa886914be) (w 0x1c740998cd308f6 0x19346498cd10e0e 0x4ce0b9874702de 0x4cc3a78219199d)) (q (w 0x1d1c32685db19a2 0x1c1c38e817302de 0x14fc27088508267 0x5566618ccd1996) (w 0x30bc3268833198d 0x7040de821f0e9e 0x1d1a2b0c2c90442 0x2bca428c4791926)))) (q (q (q (w 0x176410685bf0ad6 0x8843a788510e0e 0x145c07545618ac2 0x23cc61788c30376) (w 0x4c44bf4851853e 0x158437882c90b62 0x47406280f893e3 0x21a401f8c4d0236)) (q (w 0x144c18e80eb16fe 0x16fc2e0856f0a32 0x6ec4b84c4d8e3a 0x1d1c28985db01d6) (w 0x11a44c9847914be 0x180a4b8c71d189a 0x23943a581a50956 0x313638e8517063a))) (q (q (w 0x15bc6268a4b0e99 0x15942b587530fae 0x16fc378874f0b82 0x17642df856b101e) (w 0x32fa525c7070e9e 0x313638385d9169e 0x31342d98851197d 0x1d3c2ec8a4b0b62)) (q (w 0x5542b089f112e2 0x1c1c378871d0266 0x88458c874e8267 0x4cc3458707059e) (w 0x25fa0aac20d0de2 0x48c16785618b62 0x55437887070d16 0x1e5437841338266))))) (q (q (q (q (w 0x32ca099c13318a6 0x9842e741558396 0x21462ea85ce84c3 0x133a4b8c3db0ad1) (w 0x14943a5497f8382 0x13ac46185a293e3 0x1c74525c29f0a32 0x8dc09987509633)) (q (w 0x4ce36c86f10462 0x2cfa626c5b11431 0x11415b4c9389d2 0x5a406d80df0bba) (w 0x178c09885b102ce 0xb2c35287490e36 0x1c1c36c8c4d059a 0xe52022c6f10266))) (q (q (w 0x15ac2df41338036 0xbe40bf866a989b 0x2dfa659c2790506 0x3302661c1c5168e) (w 0x330602286f1196a 0x158637881230ac1 0x1b6414c89d30cd5 0x1bc4660868b0246)) (q (w 0x2392663c04505ee 0x1582665c5650ba2 0x3304663868b0592 0xbda022c045043a) (w 0x139461745618532 0x161429685ce9983 0x33362978736998f 0xd546184ccf8d7e)))) (q (q (q (w 0x8d463582b299a3 0x334e2868ad698d7 0x99a66ac4a715ad 0x96c0b54cd798a6) (w 0x336611b82b084b7 0x32ea094c1290259 0x66c47b412d81b6 0x5b265dc1cd03a2)) (q (w 0x8c457f4cdb825a 0x3376284882d0e9a 0x167c26c84bf0942 0x1614296819d0ad6) (w 0x2d1c3a74cdf8db2 0x1d1c2ed8cc699c3 0x20c0fd4ce38db2 0x1bc42d88ce299cb))) (q (q (w 0x338e38380450d7e 0x1d3c3a6851300b5 0x11435f85230a52 0x339e2ed82e880b7) (w 0x4d447b4ce98e8e 0x83c0f682b1056a 0x1a943a4871b05ce 0x66c3a385db0de2)) (q (w 0x33ae02286bf0db2 0x33a20f6c1ed05cd 0x1d3a674c707101e 0x143410682131706) (w 0x1d340e984f703ea 0x1d2c66e84a10956 0x1d3428b882e89ef 0x19ac57f81cb1186)))))) (q (q (q (q (q (w 0x9fc12b82b11032 0x1b6438e8ceb04f2 0x1afc3a5805b09ee 0x154266ec6f1008a) (w 0x18c4252854d12e2 0x9ec2f185eb0bf6 0x25c40f6826292e3 0x8dc57f82b1039a)) (q (w 0x1d2466e875118f2 0x1afc36c86f10d4a 0x16243a385db008a 0x25c6255850883db) (w 0x16bc2d5874d0ea2 0x338c3a58ce903da 0x133a0f6c7070de2 0x21f6255855d10fa))) (q (q (w 0x173a1b5c36b09f1 0x11435f8cdd999a 0x1c1c3a385db19c7 0x33a637885b10fae) (w 0x230c5c9cb930cd5 0x13643a7859d0426 0x128425984bf0a26 0x313423d847d070a)) (q (w 0x1d1c38e856b169e 0x67429685850976 0x15a41ef846299d7 0x542f380ad0a9e) (w 0x7e431881d10552 0xb940cb85eb03ea 0x1d4411b88b104d2 0x1614296819d19d6)))) (q (q (q (w 0xb2435287490e36 0xb3c34582cb059a 0x2b5c3a643df8b12 0x11ec1c284a10956) (w 0x15ac5a78c4d0a1a 0x31e466e454f8e96 0x1d1c2ed83df0a9e 0x16c4167868b0592)) (q (w 0x1bc438381ed19d2 0x7b602286bf0db2 0x9e417b82df120d 0x7ec106816504ce) (w 0x14b415a83df83ea 0x136c670454f833a 0x7e4260820d09b2 0x6e29680150036))) (q (q (w 0x1d3c0fc820d168d 0x130c26c84db002e 0x32843128191097e 0x73447b801b04ce) (w 0x1c6c3a6854f03a2 0x67429686a50e92 0x74c1ef8c34802f 0x9f400d887a8323)) (q (w 0x98c13481d1039a 0x1a943a4871b0562 0x8dc00b401b833a 0x31ac0c8874d0036) (w 0x233a00bc52d033a 0x17043a789931242 0x129c56b850d0a1e 0x4d42f388f70c46))))) (q (q (q (q (w 0xad43a6890705be 0x8d412b8cbb10fa 0x1a943a4871b0462 0x6643a585470e3a) (w 0x1f5c671401b8336 0x4d63a387530ba6 0x4d20c8c01511ed 0x337a13ec6f10b62)) (q (w 0xf7e36c8cad0536 0x1d2c287c4e5154d 0x1afc0f683df0ad6 0xf7e13e86f1008a) (w 0x1b641ef8c790b9d 0x175c02286bf0a46 0x7b413e85a50e9e 0x1e42f343df8e8e))) (q (q (w 0x2b6c617454f80fa 0x12843a5819d0536 0x1d343a8850912e2 0xf7c2e485af0b56) (w 0x9f42d2874f0a46 0x11435f86d90de2 0x7a464e427d83da 0xf7e62b875283d3)) (q (w 0x173a311c0bf0489 0x16943a786258bae 0x1b642c2852d07be 0x7b43a380450d7e) (w 0x23dc023846687bf 0x1c6c25585630782 0x5411886a50e92 0x1afc0fd86d904ce)))) (q (q (q (w 0x16fa43dc6f1008a 0x2d5462648b18ade 0xb244b88907969e 0x4d40f685a504fa) (w 0x189213ec3df0e96 0x1d3c02286bf199a 0x1d1c0f681350b4a 0x4d413e8c78826b)) (q (w 0x4d637885b10db2 0x6420f6c5130a81 0x74c61a81fb0086 0x19341da81ed0e9a) (w 0x84c108820f0e9e 0xb9c3d78267041a 0x175435287490e36 0x7b2021c19d0a5a))) (w 0x8443a7864d076a 0xb9c13ec20d0426 0x18962ea874d07bf 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(11,291313776184475224622205417308315181309999),(13,1489745817163833956769879486873974180519728364050509586471),(23,1425454),(33,2509125136647746442369218825374038981115043887),(34,963872587053916246),(44,914334090999971996),(45,73450766901223363229638742),(48,544997684231815238),(66,8966176093294126874824),(70,11678122127),(71,129758144512204),(76,66498631687124958158471313),(87,65289816507427531120648328),(93,123615100178949695544115210),(94,73753441168057331587858579),(110,616564264050608348550455377970),(112,70376865292398),(117,1053944579198673062),(129,1121530463808970968),(132,495449290626908177),(148,14351864159359312551942),(150,14351864157160289263626),(153,4058639521270137470983),(154,1008923976758902870),(158,12483526811),(159,806211407535628314),(170,96768767647783),(172,121508719665298),(173,5301780497),(187,8302025743848535466129),(200,16616688732438838669006214956557918218),(203,1819509228529090594),(207,1324114368627269638),(242,1094503917571088582),(244,4058558448232118460454),(246,132506923434160),(254,7121289990348647784615),(284,101713416036412),(285,282280554242613596177798807570),(301,31339772698638),(304,316949526353109541197032144919),(318,71032693901010236931973167),(351,6936818046012461760659),(375,1094498417932353582),(383,106115489915040),(392,127005942538390),(402,1085473625417711761),(403,133605831139541),(404,12027736550504451858438),(408,117661167575174),(409,126457260597382),(410,126458200121478),(418,136903225057464),(422,495454788252196878),(429,12175328513094859710474),(431,15705145547),(432,13691871370),(433,15705137290),(437,7383099186952775381939403163533354),(441,129207784546474),(442,13624279181),(445,53198639723788536736989320),(450,1099011914909532372),(453,67625804259353),(471,106115490054193),(478,131956429430928),(479,53330676482096),(486,282280555275775397087943393298),(489,117661972979858),(490,133055135768722),(495,4766923394558075073962145258864687),(502,119309226336310),(505,15704998011),(510,65426780905486),(517,1121531011081502914),(518,14564352151),(526,36876591452328371157786706),(529,74962330098708305973674178),(537,1094492921246490777),(552,8560118009300832690321),(557,119305602342992),(559,1044962121573015718),(560,67706967170390784600113296),(569,100617260572822),(571,1269774),(579,1094504467595583690),(580,8633923006042299809963),(594,194620672491619),(595,194621209362531),(596,544999333096251417),(598,16712098008),(599,16242229475),(600,16242262243),(601,15705358563),(603,132504909906065),(635,22747329062815746631210322644602615144262943498278),(638,127005875183766),(644,1121529913650462902),(647,136905574113473),(648,62128917250065),(650,12953264273),(667,41210611604507595967482957545220145248),(669,116009685147786),(676,1085494518957662409),(679,14942159963120948363279),(688,106115489988761),(691,1008927826257715356),(692,1675405039931916340),(714,534854176828931903333271257224),(715,129207784259722),(722,16712081601),(750,14351864145614343323654),(751,36876480744838482845556778),(752,14499438098204019736582),(753,1747451634491162658),(754,14315123807345938333762),(755,14942159955973048975366),(756,15089733908562725388294),(757,1842027226665943074),(758,1053944579668443311),(761,1769969632628015138),(762,1787984031137497122),(763,1427696060947857442),(764,1103448436743397464),(765,3187043),(766,846779546028261515),(769,127008761258150),(771,136902151209135),(772,3350845),(773,136355885244595),(774,9187564044324886380738),(775,3187015),(776,3318091),(777,123616834470152191827386402),(778,15052993570294320398402),(779,14942313105852063088706),(780,106115422830746),(781,124804368777350),(782,22199143316502619494680201824625789747939314442385),(783,130307833077937),(784,1035908187906162790),(785,116010960470195),(786,4564072035732357128577253433081903),(788,1089951383434608754),(789,8966203116540420317386),(790,4722920478956031967307),(791,47834057613329),(793,1080944184179867760),(794,1116972981198831736),(795,1053922586415644778),(799,128655075270710),(804,657604719695413264),(816,53332220059677),(830,770176012641493006),(845,869298094524833937),(858,56221470655545737980010554),(861,9150404751430072582169),(864,9150593984535890436142),(865,1094498968628002933),(866,9187564043776003080386),(867,70375254392861),(870,1058448728716075162),(959,864786795631353905),(960,1090003616747094217),(961,508960089509019718),(962,15435964527),(963,121510599205058),(964,1094503917571096746),(965,136905372827856),(966,495422350444281873),(967,576496490189807633),(968,9150621011627119288416),(969,9150621011629736509529),(970,483350),(971,136351925075990),(972,9150666047626010296409),(973,103366643826715),(974,9150593986187708997784),(975,101167351849095),(976,977399330331181209),(977,70376663924795),(978,100617260687510),(979,12282380438),(980,8965991418767879520390),(981,576527830432489575),(982,576527830633816167),(983,544971292731129894),(984,6161744005855139651682),(985,15839617219),(986,100615380738099),(987,1058448728514674830),(988,4058747597217511890986),(989,103366643630123),(990,828762948495417479),(991,114907555831896),(992,106115422748825),(993,576522879072927791),(994,1080949679992873053),(995,5838954551),(996,101167351095319),(997,8596759265629327753304),(998,18278913391001066450715762082715910150),(999,136354878636151),(1000,131956831281259),(1001,483342),(1002,1121515618656944322),(1003,136353804632183),(1004,126456051998839),(1005,136354878374007),(1006,481917598943272974),(1007,74962256262186366174625850),(1008,8965991420966902775942),(1009,38690090871220856651710520),(1010,1062978716488294539),(1011,3691192334),(1012,725165861937872960),(1013,132506923630800),(1014,1044962122311065775),(1015,1121523864993988761),(1016,136905506832562),(1017,103914385440826),(1018,1121530463808848073),(1019,963850593868234838),(1020,132504104665248),(1021,1008910230916694074),(1022,1008911882130563130),(1023,864771402066083904),(1024,1008886590141939808),(1025,837749804301860922),(1026,1094477526137757862),(1027,123709890822338),(1028,136351656632398),(1029,963875885588340800),(1030,819735405792378934),(1031,9150548936445525671993),(1032,1040432131183337622),(1033,9150593972441799458873),(1034,963876435008340014),(1035,1117010367815278650),(1036,136905506881720),(1037,103366643826827),(1038,1058448728581857446),(1039,1121528813870252237),(1040,1062978718233223343),(1041,1117025761380720704),(1042,1116998272918937664),(1043,1117015865104982112),(1044,1089988770453708864),(1045,1085473625686343855),(1046,136905506963634),(1047,1094504467595583658),(1048,136905507012824),(1049,136352327802993),(1050,136355549806721),(1051,122105197422654854925770786),(1052,136354475802753),(1053,132506654916783),(1054,1117015865105063990),(1055,75264598438093461523185876),(1056,136903694680241),(1057,1044962120432017583),(1058,1040432130981970062),(1059,1089997560506671187),(1060,8929061886975671803965),(1061,105564794118208),(1062,15503745190),(1063,783706608773414958),(1064,549505682912428097),(1065,80273610948686),(1066,8634085096041432768608),(1067,123155772080155),(1068,1117019166458519654),(1069,842269899086766219),(1070,132505111232679),(1071,131957099716711),(1072,106114617491598),(1073,106115154436238),(1074,133055269232743),(1075,1035913683047768091),(1076,132505715417264),(1077,9150422813659485626426),(1078,38690090871222504845148185),(1079,517946946456313882),(1080,53332488683585),(1081,797197610338566158),(1082,4353949547791886106646),(1083,4058765613814977445902),(1084,2028448957264014187361744988487686),(1085,12204126492274392649440531552825339413417095318957713344741402),(1086,4929207435327853913051375099363384),(1087,55616491363022193669849224),(1088,4058576456033222402062),(1089,4464643538426188316697),(1090,614082944101267448821977718844),(1091,846779545692643467),(1092,73753441059932999191552022),(1093,103912439291960),(1094,97315369525304),(1095,1116976274834137143),(1096,9150422825756194070571),(1097,8560329705974532849858),(1098,102814672461867),(1099,4722911482202070376473),(1100,4058747597217444741134),(1101,129207784136843),(1102,129207784038539),(1103,4058747597217511890958),(1104,576527277119430704),(1105,132506923581610),(1106,4353895502947090317359),(1107,9039454100151123853362),(1108,96216797241383),(1109,576496490391207965),(1110,1103505068840812700),(1111,1058448728581857422),(1112,133605428469948),(1113,1098999263947923512),(1114,134156593750236),(1115,644075223075119146),(1116,36876591447815424003498039),(1117,136355885498585),(1118,531455546046693401),(1119,545000429789265945),(1120,1008885487811026959),(1121,1121515617918664857),(1122,132504104698039),(1123,4464621029226963206169),(1124,96218408689806),(1125,14764843069),(1126,977391632407462054),(1127,1085497268072218825),(1128,103912439291952),(1129,8596759265629327523896),(1130,134155184119995),(1131,905332938857906342),(1132,8560226104488653357120),(1133,1080959577744744497),(1134,1080943079768596527),(1135,9039481123398356893752),(1136,4058765613815044628518),(1137,9150449786876590481433),(1138,38690090871222506590363704),(1139,16175169744),(1140,1103501219409182857),(1141,1121520016837673154),(1142,1085495067505336465),(1143,36876591452328369815248951),(1144,58337607564875981765623830),(1145,16712106200),(1146,604188189162989173466075062346),(1147,2028404386284037923462672724082694),(1148,12953551008),(1149,1085491219483205826),(1150,330775730749548494280787476455270182740006),(1151,1094477526070509718),(1152,1094477526070542490),(1153,1085496717376848066),(1154,8486466091509342396455),(1155,1121529913986072764),(1156,954875284208885897),(1157,119311374540934),(1158,133603213631638),(1159,133605831188693),(1160,67624327675960),(1161,136905573982409),(1162,8154384215269987958920),(1163,12953542816),(1164,5838684185),(1165,1094498968359362743),(1166,8966180598543021744322),(1167,247614305056154502556540813318),(1168,127007620407462),(1169,1099011915513651410),(1170,47832715468825),(1171,70376663900239),(1172,66524816048184),(1173,549504033309442113),(1174,495439944778072081),(1175,132506990739649),(1176,508960089509019662),(1177,1121528813870252208),(1178,869298094524833945),(1179,6174621755),(1180,8375353296349553287238),(1181,1013429226861772953),(1182,1094504467058360499),(1183,58830046748701),(1184,4501501008774590750762),(1185,5301813265),(1186,3959660566),(1187,70376663924843),(1188,576527830432210991),(1189,576527830633791591),(1190,8929066404872709161106),(1191,1099011914909311159),(1192,132506655146167),(1193,1085489020191482032),(1194,15503999174),(1195,136904768684209),(1196,4353868498392762998809),(1197,133604756594739),(1198,132506990485703),(1199,136905372819672),(1200,4353895520541424082966),(1201,237590),(1202,1058449279075721355),(1203,129757137608891),(1204,869290946491195534),(1205,5838921754),(1206,7933054826979652026503),(1207,136905506873557),(1208,1121529913650503862),(1209,70375254458397),(1210,1753185),(1211,576527279267110985),(1212,9187577559523492823249),(1213,106113610752145),(1214,8264979098123574673466),(1215,127008761061542),(1216,1094477526070608022),(1217,132506990731457),(1218,1094478076094898330),(1219,1094503917571203273),(1220,100616455266454),(1221,12282175623),(1222,869297544769020057),(1223,106115422724249),(1224,1094477526070378631),(1225,121509458231453),(1226,106115221397657),(1227,73450914385104509913620614),(1228,1099008066551611586),(1229,576527829895536727),(1230,106114684551321),(1231,132506990543025),(1232,4464643520833666621462),(1233,16174940365),(1234,6825871834553210798184),(1235,4464621029227030569039),(1236,1013416031648415897),(1237,136905372475576),(1238,977351494393888848),(1239,1121523865061171353),(1240,1089974476467519658),(1241,1067482318531788994),(1242,67076383981627),(1243,950360688727310483),(1244,517970587902730319),(1245,136905574113463),(1246,136901480038550),(1247,136904701657304),(1248,127558852821175),(1249,100617193570454),(1250,136904701657271),(1251,8560329705974331408578),(1252,67074236309546),(1253,1013429226123526328),(1254,9664061455),(1255,136905507045596),(1256,67074169126954),(1257,3691200537),(1258,8375371313497647243346),(1259,119305602343004),(1260,70376462598231),(1261,576527830231138359),(1262,1044962122311344343),(1263,544999334170386520),(1264,132506923507913),(1265,531472588544073778),(1266,4243233079294843084879),(1267,50582501416989),(1268,136905574031573),(1269,1121528814205984976),(1270,62128917282895),(1271,842273746773524627),(1272,1035945569489346646),(1273,133606502310101),(1274,576527830432440399),(1275,1094477525197996179),(1276,117661972979895),(1277,5301837841),(1278,896276804355612686),(1279,576496490122706969),(1280,101167352135815),(1281,972895730300797011),(1282,576522879072960529),(1283,1121530462130938039),(1284,116560246309013),(1285,53332220182593),(1286,576527829895405623),(1287,103366643630131),(1288,94018714427538),(1289,6936818042713121456274),(1290,6936818042712114741386),(1291,8633918497494601515146),(1292,67074236309554),(1293,549497983914860570),(1294,5838921757),(1295,616563962999745065610640253010),(1296,1094498968627724434),(1297,576527830633791575),(1298,544988885588344857),(1299,616567590700032047328494035089),(1300,7969822190145161576593),(1301,1121530463137759433),(1302,62127709175825),(1303,128105386918038),(1304,128654538793103),(1305,8892393607397863071800),(1306,106115489857689),(1307,136904768684215),(1308,136904701575351),(1309,127558852591655),(1310,1053945679448522926),(1311,1094501715594895510),(1312,576527830633791543),(1313,1171482),(1314,5838708761),(1315,495439392941662250),(1316,5838921742),(1317,1121528814272790681),(1318,7932924206094562181166),(1319,8892389116998885998786),(1320,101167352135857),(1321,6604483882421463040082),(1322,1094478076094660755),(1323,50583038287901),(1324,70376663965806),(1325,133055471313042),(1326,792729752825897095),(1327,132506990485680),(1328,1237018),(1329,134155184070813),(1330,1117025764669882573),(1331,8597155617033971507350),(1332,7158129430352400441490),(1333,127558852821169),(1334,1085473625350602905),(1335,616564265231199967617458257975),(1336,136904701575321),(1337,1085484072389116098),(1338,1117025764602888380),(1339,869298094457725081),(1340,63227824889878),(1341,9150621006130567921774),(1342,576525631207882859),(1343,101713416036400),(1344,1085497816552898754),(1345,576523981604839483),(1346,58829241442374),(1347,66498742345056558871937164),(1348,73449401725068866288173190),(1349,55011733179191314420039734),(1350,4501537042520553046103),(1351,16711876821),(1352,5838675982),(1353,16711950549),(1354,63227824889881),(1355,10402586679),(1356,101167351095335),(1357,8966185097194175643860),(1358,576522881220673615),(1359,132506722107585),(1360,1085497268340801741),(1361,133605831155925),(1362,1058449279075868826),(1363,136905574121665),(1364,9187577556774378152130),(1365,5301985306),(1366,5302083601),(1367,1062959476242874525),(1368,1117025764334338265),(1369,136904701575361),(1370,9187564039927376847042),(1371,576522879072960559),(1372,117269494144196338226946082),(1373,576522881220706383),(1374,1823994135250690054),(1375,8117414157133615882380),(1376,1094503917571219669),(1377,4543735175809403536546901261418632),(1378,119311374639250),(1379,127558852821167),(1380,132506654998704),(1381,1085463728604979342),(1382,73450914551754191149826242),(1383,127005405601962),(1384,132505983910093),(1385,549497984585949210),(1386,237582),(1388,752161614132011022),(1389,8596714223584733315110),(1390,58639691477378641496760458),(1391,453136230334535913870138818642),(1392,1008921229120831632),(1393,873796744135131270),(1394,8966135548799832473746),(1395,2028404386888390116771249403281414),(1396,1040432681274695830),(1397,8634085135073625366571),(1398,127008761372873),(1399,1040455773166289031),(1400,6272586602631016144947),(1401,614082944101267448821977718832),(1402,1067476271821914268),(1403,1099001468609331356),(1404,6862837375892594237487),(1405,508942495712141337),(1406,797197610338566182),(1407,4501487472134567903279),(1408,1040455773099180175),(1409,752161614064861198),(1410,508942495175229454),(1411,132505111306416),(1412,8486511180284925698087),(1413,1121528813870399654),(1414,544971292999614493),(1415,36876591452328371157786674),(1416,1121528814205796553),(1417,62128917250127),(1418,5301985302),(1419,43434400669721),(1420,9187564046524043436118),(1421,48384350765111),(1422,85767141941275),(1423,102265051004955),(1424,1080966175620202523),(1425,136905574121649),(1426,105557411618831),(1427,508965588275159054),(1428,7158183480145401471146),(1429,136355684122812),(1430,576514084792033297),(1431,8486466114603583455318),(1432,8486466149785069477952),(1433,1094503917638443174),(1434,12416573610),(1435,101716571013262),(1436,131947905556497),(1437,594269251760900024081905549337),(1438,9150287705671201398812),(1439,8892375602350840627376),(1440,4169459600052776476686),(1441,594267438372170602137740836889),(1442,1008908581582118970),(1443,132506923630768),(1444,67704347399428008374435882),(1445,968374537145409671),(1446,8929070911221920907410),(1447,136905507045564),(1448,33249260505578484384784401),(1449,819711762869313590),(1451,101716638163086),(1452,1058470169796796554),(1453,1058470170803527855),(1454,136902151110816),(1455,134156526633148),(1456,106115422879904),(1457,123709286932626),(1458,1040455770549117063),(1459,96768768483463),(1460,1013426478418247825),(1461,130307766091985),(1462,96768768532615),(1463,7158142941701373878410),(1464,58639691477384140665700490),(1465,1062964424447901884),(1466,136905573728423),(1467,127558852591801),(1468,1008923428546740368),(1469,132506990354608),(1470,8634116660276386717862),(1471,128655344214191),(1472,106115422945456),(1473,1121528814205984944),(1474,96768768688143),(1475,549504033108009025),(1476,1085497268139327673),(1477,136902151200944),(1478,132504104689848),(1479,134156593750204),(1480,4501537041969656291378),(1481,64683139596477515767930928),(1482,8892285521561663324305),(1483,4243246590093725286470),(1484,1094503917571219657),(1485,136904701657263),(1486,576527830432489519),(1487,1040455770481934478),(1488,545000433682071611),(1489,8966180598543021523132),(1490,963886882651439303),(1491,1121502422369714342),(1492,1117015867252736089),(1493,53331817357341),(1494,106115154444448),(1495,106115154436256),(1496,131955691233424),(1497,96768768655499),(1498,106115490054319),(1499,1089973376754573478),(1500,1089973376754573487),(1501,101167352111254),(1502,7969961814928219381895),(1503,8117414157133615890576),(1504,15637799054),(1505,1121520015226929305),(1506,128658095595687),(1507,58639839069350577686372486),(1508,1121502422637977753),(1509,3959660558),(1510,100059182391311),(1511,16617053857906804222925970537476907014),(1512,66526963761232),(1513,62126769504303),(1514,136905372663992),(1515,136905506619559),(1516,1121530459983372438),(1517,1099011914909589718),(1518,1062978719843827886),(1519,1089973376754573489),(1520,1008885488952279121),(1521,549502382296875034),(1522,85772310077578),(1523,101167352135855),(1524,100617126535307),(1525,130302598029450),(1526,100617126535338),(1527,8265118742702674083991),(1528,846779546229465235),(1529,1085496717578084539),(1530,968375087236792473),(1531,8892389116999019921579),(1532,85772309971079),(1533,1089950282312196177),(1534,4746470121423339370177796216602652),(1535,133056142172327),(1536,1094478076094898346),(1537,869298093987963025),(1538,1094477526137757831),(1539,544998782669103126),(1540,8634121186418619629703),(1541,106115422945455),(1542,136903694819512),(1543,8265010637067546493080),(1544,1121524414548639938),(1545,75263934283242612441890950),(1546,824254950485901447),(1547,8670987630975357599883),(1548,968375087236792467),(1549,1040432681274720431),(1550,1040455773099319430),(1551,106115422945447),(1552,123708011577497),(1553,1121528813870309527),(1554,100617059246230),(1555,8892375601800279359632),(1556,1035927975088218151),(1557,4243237584543737667631),(1558,495422350444249105),(1559,136905507012792),(1560,486447588594638895),(1561,123152483745867),(1563,75264635367615904593223874),(1564,58830046748731),(1565,106115422896298),(1566,134156257861819),(1567,128655343706227),(1568,1089997561647743031),(1569,117657945169943),(1570,8633913996085943459883),(1571,66526963794000),(1572,66498447197151379519078544),(1573,517946396499173414),(1574,136905506914492),(1575,102265050841115),(1576,963872585039691799),(1577,117659959230487),(1578,8633895942106760265742),(1580,569508638435044727787111186479),(1581,9150674997644418801715),(1582,9150620988537844391975),(1583,495439394686681135),(1584,463918595677175855),(1585,531472588544073766),(1586,32439284244505),(1587,97318524502158),(1588,576496490458308633),(1590,968380582781444234),(1591,123151745146895),(1592,43433930907686),(1593,123155772080142),(1594,3154296849),(1595,123157785346062),(1596,133055269232695),(1597,70730646445173506249973774),(1598,8855301942176215605295),(1599,15704383535),(1600,136355549028417),(1601,936836693155233932),(1602,869298093920878737),(1603,1013416031648342161),(1604,106115490046127),(1605,1099011913835569335),(1606,1116988926331936888),(1607,463918595744325646),(1608,96768768458887),(1609,75264524615080672010715312),(1610,3154329617),(1611,3959808017),(1612,1171515),(1613,601697498894834647785387901073),(1615,576527830432440367),(1617,8523413692131522920614),(1618,1058442681200525451),(1619,1121530462734844057),(1620,1121529913650503855),(1621,64683139736089104216457271),(1623,96768768655375),(1624,106114684526745),(1625,557137702331060462073510567991),(1626,106114617417881),(1627,770182610516664346),(1628,752167662586880050),(1629,2028404386284037923464322595741730),(1630,16617155289764583561958757454873444358),(1631,9150548930944343949422),(1632,136905507004600),(1633,1085469777194254511),(1634,20273039378030599676356903939780853778),(1635,576527829425381423),(1636,132506923622576),(1637,9039449596551362306104),(1639,117659422023766),(1640,486447588930183215),(1641,1067411942136045615),(1642,106994141379991078212952111),(1643,64684246648837509428469798),(1644,4501523500931586908202),(1645,117570471175457089848983562),(1650,495439392874512422),(1651,53330676514872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2004060,get4 s2004060 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2004060 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d6296827d03e9 0x7ec13380470321 0x7d43a6819189f2 0x1c6c15285c10a1a) (w 0x67429686a50e92 0x1a2c23c82cd0592 0x6743d78043059e 0x7d62ea83de8087)) (q (w 0xed42a0850d0321 0x844107874f0c9a 0x74c173820d0426 0x1d2438d81f50e9a) (w 0x1d4402d85d50d4a 0x203c021874b046e 0x4d43a987d70e0e 0x1bc436c80450d7e))) (q (q (w 0x7d62ea887c8323 0xed42538cd30a81 0x2ae43a7864d0bf6 0xb9c10682130422) (w 0x6440cc81f50e9a 0x8c411b82330ea2 0x1d2c2ea86a50e92 0x1f5c383880f0086)) (q (w 0x11435f81350ea6 0x18920c8c6f10db2 0x1c1c407819115fe 0x11435f81350ea6) (w 0x66443d41918de2 0x12ac28b831d0c06 0xa9415382cd0e3a 0x203c021874b00b6)))) (q (q (q (w 0x11435f87530fae 0x11e42df856f0b82 0x4d438382cf0d16 0x8dc3a881910592) (w 0x33520fac6f10db2 0x7d43a685e30bf6 0x1d2411b85c10a1a 0x1f5c40780430d4a)) (q (w 0x1b6402286bf0ea6 0x11e416582cd0592 0x1bc40c882cf0d16 0x328a0fac1350e0e) (w 0x1d4213ec4ab0ade 0x17ec252827d0a9a 0x1d243d781990bc6 0x1d343a5871d0d4a))) (q (q (w 0x17042df85170aca 0x327c23c80430e9a 0xb3c165868b03ea 0x17540c882c9059a) (w 0x1b643788707101e 0x1d4c09a80450d7e 0x16c3a540438fae 0x16e02286bf0a5a)) (q (w 0x59615a816504cd 0x144c0f689f311f5 0x5960b281fa8323 0x6640ce887d0e95) (w 0x5fc62941f58ea2 0x20bc2ae85b505fe 0x1d2c13384ab10fa 0x1b640fa8751002e))))) (q (q (q (q (w 0x1c741158190802f 0x5940e580168323 0x8dc118874d03ea 0x74c0b240178db2) (w 0x8dc00d875082cb 0x1b6400b8165033a 0x1d340e989c8802f 0x5c2e8874f0322)) (q (w 0x5e36c82370ea2 0x7a40fd854f032d 0x7d435287490e36 0x1b640c8874f0ba2) (w 0x335c36c401b8ea2 0x6460bf8a3482cb 0xb240c887d702c9 0x23dc1ac893682cb))) (q (q (w 0x11a423c868b05a2 0x7a635287490e36 0x23ec18e84df153d 0x17042df85190ade) (w 0x66c3a581e90e3a 0x17443a78165033a 0xa9400d874d0b9e 0x1f5c3a980170592)) (q (w 0x1d4411a82330462 0xbf200bc6d9046e 0x19ac0bf827915fa 0x2040b6401b8506) (w 0x7440e682ad11ee 0x1a943a4871b0036 0x5c39b825904ae 0x1bc411b875100b6)))) (q (q (q (w 0x4d402286bf0db2 0x99200bc0430ea6 0xb240c886d918a6 0x28641648cb31432) (w 0x1d4c09a86d90de2 0x5e00b80430fae 0x229a00dc13110dd 0x144c45185bd0942)) (q (w 0xadc0e581d30e9a 0x12fc27b40438592 0x15ac224859d09b2 0x1a2a02dc6d91956) (w 0xb241678c4d08f2 0x16c65d82b48103 0x1b6435287490e36 0x20b425080810262))) (q (q (w 0x97c27b405b8462 0x20436c805b0b0a 0x167458c8c3680b7 0x5962b5871d0892) (w 0x5940c8cc5302cd 0x4c402d85d90e9e 0x1c1c09880810566 0x4c4021801a80b7)) (q (w 0x8dc2e785d90e9e 0x16c3a88c790db2 0x1afc36c86f1199e 0x1c1c00b8135008a) (w 0x139425983848087 0x111421f89990a2e 0xa6c40c8c2f11d6 0x5c09a871d0ad6)))))) (q (q (q (q (q (w 0x21bc36c40458086 0x2f0c0c8405b8262 0x16e098805b0592 0x1d420b2c2c910dd) (w 0x5c021804500b6 0x1bc42d881350de2 0x10e1d68b94802f 0x1e52022c5db05d5)) (q (w 0x2ecc5b7405b819e 0x4d60d78ae904e2 0x2dc20c8c2211985 0x7360d0819b9766) (w 0x2dca0f4c5db1119 0x8ce2a081f594be 0x1d4211ac2e116e5 0x223410242578aea))) (q (q (w 0x97e0e08c2e84b3 0x2dca152c1a10411 0x7144e042a79116 0xb461d988ce855b) (w 0x9f217fc397188d 0xecc2a1427d8a2e 0x12c44e2435989be 0x116109804487bf)) (q (w 0x168a168c2d1155d 0x129614b84e30896 0xc72253c0830fa5 0x1f3c59744e389da) (w 0x13dc0d788c889ef 0x1bc041864d0d7e 0x1cdc00b87d31286 0x1d4c2ea86f10b62)))) (q (q (q (w 0x13de37881310e0e 0x18322fdcaab0d7d 0xa542d085a30ae2 0x1c7428c860391d6) (w 0xbac10681cc8c1b 0x1c1c00b871d052a 0xa545dc462589ee 0x1bc43128081002e)) (q (w 0x20627b84830e0e 0x16ec40384910fe9 0x23ec11085408c4b 0x1d3c30686250ae2) (w 0x5c38e80810bb2 0x17ec27b84830e0e 0x20637881310e6e 0x24ea27bc07703ed))) (q (q (w 0x1daa2fdc49f1346 0xba2306c7d110be 0x149c3a146258502 0x15fc3be47d18eea) (w 0x844450485f8af2 0xbac44a81f690f7 0x72c0cc81f290fb 0x47c06782c504ea)) (q (w 0xbac0b4816b0592 0x1c0d6819a83e7 0x221e0ea8886912b 0x101a453c11f14c1) (w 0xba467c301060a 0x1bc0cc81ef0412 0x13ac2a148f7841a 0x17de2fb82d69347))))) (q (q (q (q (w 0x1b8a4e0c8db05d5 0x15fc37249c593da 0x27b43b94a618b0e 0x278e2c389e2953f) (w 0x292256bcb2d0c81 0x87c5b34afd8106 0x66402481fa9633 0x2d56092863a965f)) (q (w 0x1a525b7ca490dad 0x14743a04b71943a 0xe7432b4b958a4e 0x9d259ccb390c96) (w 0x14b439e4bc38376 0x139426a4c358a5e 0x38c1408264986f 0x55c0a782c298af))) (q (q (w 0x161c2c186de82af 0x327613f891098d7 0x167c1f583490899 0x8b42a14c9f8b42) (w 0x2c4c3714ca189d6 0xfe42414ca38dae 0x223c35d86629957 0x223c47186668d77)) (q (w 0x238e1fc8c52911f 0x822656c21f0549 0x922659c1a11386 0xb7409b814f189a) (w 0x58428b80689977 0x92400480c503c2 0x462661cc4d0b82 0x15c41248a09016e)))) (q (q (q (w 0xe414f88f31032 0x333e2b58384999b 0x2bd66268af5169d 0x462669ca1d0d05) (w 0x33560588039053e 0x33762d485ad0ee9 0x170266fc0cb0231 0x33864c9831d0a32)) (q (w 0x1e3a671c52d113d 0x4b42f24ce984f2 0xf641b3807919d7 0xce4231846515aa) (w 0x11bc0b3848d0916 0x1f45e74ced824a 0x2b541e583d906ce 0x122c19c846308ca))) (q (q (w 0x16a4092846f091a 0x3942f085f08797 0x17864cf8a5e81cb 0x17c61088ce903e5) (w 0x267e3bd85130eed 0x2f3e32b85130ca9 0x1c0434183cb0e25 0x5aa674c70b0d42)) (q (w 0x1f0a47bc8a111ee 0x114c2014cef8502 0x1d62229c48b02ce 0x330c1614cf18b5a) (w 0x1cfc2d387429987 0x2bf657e86e299e7 0x33d6275822d0a7d 0x12cc18785171185))))))) (q (q (q (q (q (q (w 0x30bc22184e5070a 0x33de2b5829f11e6 0x31fc29185130e81 0x2ce42464cf98a5e) (w 0x33f62d6873e99f7 0x275a596cb2d0c89 0x84427b49d788d2 0x33d65258cf489ef)) (q (w 0x33fe3a2887b0c95 0x340629785230e81 0x340e32d82810c81 0x99a682c4e1138d) (w 0x25ac371426791ee 0x341e276854291ef 0x309c18c886919bd 0x1cf41168cc899bf))) (q (q (w 0x14bc63f852d1a02 0x1de453e87729a13 0x343663e81f69a17 0x2b524fec9fd0831) (w 0xfd45044d0f8106 0x344656a86829413 0x49434a4d13964a 0x1e3c12d81f89a2b)) (q (w 0x345e297825b8422 0x2aaa68cc3330831 0x346e39c885790ae 0x33fe36b8cff0e09) (w 0x96c63f895f1a01 0x273436b87050c96 0x24cc329425b805e 0x7dc0fd820d033a)))) (q (q (q (w 0x5a408f82c50396 0x14bc68b848d072e 0x17da68ec02f19f6 0x347456b41e783ce) (w 0x3476596802f139a 0x330e16e8cc30589 0x28f40e585131a19 0x17046618cbb0582)) (q (w 0x96c2978d1d08d2 0x10f40c389cd05ba 0x309a12dc02f0906 0x67432984e108be) (w 0x17dc12687af0332 0xbb4174820d041e 0x18f4328865b0502 0x50c1518ad71a2e))) (q (q (w 0x27340178cfb165a 0x117e017848319fe 0x15ec3e18947179d 0x14bc68b865b0502) (w 0x79a31ec4690b82 0x1e3c17581f7050e 0x190437381e78422 0x14bc31e86dd0d3a)) (q (w 0x194622b83908c7b 0x18f4322839f02d2 0xb7467f845f0a5e 0xa8c0c389cd0286) (w 0x1c3a12dc25b005e 0x1dc1c8835512be 0x1914388843d073e 0x176c2eb87070e0a))))) (q (q (q (q (w 0x32ac12d85c71072 0x1dc68b425b805e 0x292a31ec64f0e72 0x255c52f478f8e42) (w 0x1e3c2e0899309d2 0x10f431e85d90eb6 0x1b6c3848721005e 0x96c3a3818705ba)) (q (w 0x21ec3af463d9956 0x1b6c327863d1072 0x96e017825b0e12 0xbac55d814502d1) (w 0x20620a2c2130106 0x3a466a463d853e 0x333440d82c30276 0x34545554a4b887a))) (q (q (w 0x1d941e587789577 0x2b5e34a872b0d5a 0x13ac56b8ab719d1 0xb24256829f0fde) (w 0x5bc241843d1496 0x1c0c67a87109497 0x346c52585db0bae 0xeb40f64a4b82de)) (q (w 0x16f41f8847f045a 0x33b467e85130b82 0x1cec35187170e72 0x222c36b816f0d12) (w 0x1d1414087c30e82 0x2b5e41c86d70e0a 0x1f0c14081450d31 0x2cb656a867e828b)))) (q (q (q (w 0x1a4a0a2c083028a 0x330e2bd8cbb924e 0x17042de83ad1159 0x834661851303da) (w 0x22b634c828105da 0x22b2661c9270e4d 0x2aec596802f1a1e 0x344c0178083028a)) (q (w 0x1a620a2c02f1072 0x33560418ccd95aa 0x20c66a86251659 0x20e40a282c91a26) (w 0x2b5c42b8145805e 0xbc12d816f1496 0x215e5e187ee84b7 0x96c14b848301de))) (q (q (w 0x2b5e56c82749497 0x7ce176827903e5 0x2f0e4e685f10c95 0x2c0a2f8c5f10cb5) (w 0x2c0e60088ff0396 0x1cf42e0891d1655 0x1c6463f852d19f2 0x2f0e5e1802e99d3)) (q (w 0x1962581c0ef1605 0x2c0c0f9821101c2 0xbc4e68bc30a5e 0x20e412d85f105ba) (w 0x120c4e681871496 0x182c4fe40e1805e 0x11a420d85bf08e6 0xe7c3f9848d091e)))))) (q (q (q (q (q (w 0x1c24382884b0c8a 0xa8c0c389cd01c2 0x3bc5258839005e 0x11ca070c25b0906) (w 0x182e3a181f3847e 0x1a8c39d86890796 0x3bc01787390e2e 0x335401743cb82de)) (q (w 0x2c0e07781f293fb 0x2f0e0e5801903f5 0x2ac09782c50bd2 0xe640b48615023e) (w 0x311c0b584270856 0x1a14347867b0916 0x20c56a80830a5e 0x1a5417f854299ab))) (q (q (w 0x9d40dd81b515aa 0x33541648ab70526 0x4cc2f442ff8106 0x2ac09784570c2a) (w 0x19ec0b5816912ee 0x11b423586850d1e 0x20c07782ff08de 0x27f463981338a5e)) (q (w 0x9d217fc02f0106 0x115e149822d10ba 0x292c41c82ff0795 0x3840b7825b0906) (w 0xbc070816f1a26 0x7c60f8816881c3 0x96e0b580cf15ad 0x289c3a142ff939a)))) (q (q (q (w 0x116c40c43cb8e7a 0x1a160d48bb68cf7 0x7da347c3f30b9d 0x1cfa42ec1690552) (w 0x163a4fec74103da 0x33d225ac4b9096a 0x6d429f458f8e42 0x2ffe5ff8bb69497)) (q (w 0x141c0f68a5f15c1 0x176c68b4ae18a26 0x3bc14b8ad698e7 0x8442978c730d9e) (w 0x79c37f4cd58dde 0x1bbc321852f19aa 0x50c4e6869f0dea 0x1f4a0f3c5db030e))) (q (q (w 0xa5c42b469f939a 0x1a7c01746f581de 0xbc34f81e690af 0x1ce20f3c48301c2) (w 0x33b63798cd5894e 0x79e070802f03ce 0x33d63778d0f0d01 0xf74053836d1979)) (q (w 0x52c3ca848d0916 0x1a24167846f0292 0x1c5c351873b163a 0x176c03e808300f2) (w 0x15ec34c407d8fa6 0x1f467a40a78cfe 0x79c0b780e1005e 0x526070802f19da))))) (q (q (q (q (w 0x4fe13c813f17e9 0x5243748b250fa5 0x168a070c0e1005e 0x2594310414989ba) (w 0xc2426641e78ed6 0x11640b3436d861e 0x110c57a43dd8916 0x176c13344439032)) (q (w 0x12341b3846484cf 0x2af40b44af588da 0x2fe60018bf8963b 0x32f616189650fc1) (w 0x33fe00180050281 0x230c18e84e90b45 0x20640dd8bb69a1b 0xa041334d138b46))) (q (q (w 0x1dda133cb150e8a 0x2cbc2f34d179122 0xa7c3f74b2f84ea 0x14b439e8d0109ba) (w 0x33a268dc02f0a5e 0x176c468802f0a5e 0x844684864a99d3 0xbc2978d1b19d2)) (q (w 0x29fc40c4ce98906 0x2e1c2c087431a37 0x1b5c21e8ce90bb6 0x18f43a14d1d8906) (w 0x16041e5463d8b52 0x192c5c387190b0a 0x83410982110e82 0x33a401786d71a3a)))) (q (q (q (w 0x1bd4241843d0c7a 0x47c43e43cb8906 0x21f62ed863d82d2 0xbb412ec25d18e1) (w 0x20c43e4c718bb6 0x289a68ec02f10fb 0xb1268fc9bf061e 0x5a408f8abd1786)) (q (w 0x1db255ec83702d6 0x19442464bc394e2 0x8344d18bc28ca3 0x67436980e49347) (w 0x7ec0c580191346 0xfe407d82c50396 0x1fba072c11f087a 0xb24174827914ce))) (q (q (w 0x4ac328839701ca 0x5ac0678169025e 0x84c041843d0bb6 0x33a41e58d1d005e) (w 0x120c37a80e10906 0x99c06f8b1c81cb 0xe5c5648c5c84cf 0x176c0b4865104c6)) (q (w 0xc721e5c6e70106 0xb443be85190866 0x1cd43ed858106b2 0x9341e549a38dce) (w 0x99c41b827b05d2 0x196c0a282dd1346 0x834109877b0422 0x1ccc67485db10fa)))))))) (q (q (q (q (q (q (q (w 0x1d1404186b10ed2 0x394373802f0906 0x9ee43e8744849b 0x5a4328839708ad) (w 0x84c3bd80ef0bb6 0x1d1404185f104f6 0x120c674824d0bb6 0x2e1a072c0e5005e)) (q (w 0xa041df424d8af6 0xecc28982a684f7 0x8444fe87410c96 0x16b413d820d0426) (w 0x176c140824d19fa 0x15d43a142a78e32 0x3bc2d4860a8797 0x19461498a288be3))) (q (q (w 0x2e1c07785750c15 0xa9e15386d70be2 0x17c61ac8a8105a1 0x6743b684ab15dd) (w 0x72c31981fb0332 0x5a408f82c514aa 0x2aec3b9877912ca 0x7d2305c2c90106)) (q (w 0x79c28981ed000e 0x21342f841e78ed6 0x117c52a843303ce 0x176c456863a83cf) (w 0x144c42682d083eb 0x117c0f38cdd0ede 0x7ec0cc819d03ea 0x47c22c82c50396)))) (q (q (q (w 0x16242ed8ad502d2 0x182c10882c90106 0x84c12685ad0b52 0x120c1538d1d041a) (w 0x79e67480e5005e 0x17c4187830912a9 0x1f642ba86e50866 0xb242c48145170e)) (q (w 0x190410986e3041a 0xa9c68e821103ce 0xbc67480e50906 0x117e187808e83eb) (w 0x7b452f83ad16e6 0x7d42d686e10a26 0x8440f386e30c82 0xb2468e820d0426))) (q (q (w 0x120c67480e5054e 0x176c31241e7805e 0x20c1438abc83eb 0x16240a282dd05d2) (w 0xbac10886410dba 0x7d42ed869d0da6 0x33a407282a703ce 0x26220a2c02f0906)) (q (w 0x72c0fd81e78332 0x20c0b4811f058a 0x4ca0fac02f01de 0x5142ed81f505ba) (w 0x33a4072802f054e 0x342442b40e58906 0x4ce017852f0dde 0x5160b3812d0bc5))))) (q (q (q (q (w 0x1cec351871700f2 0xbc16682cb0fa6 0x1e520fac1310dae 0x4c42d885db04c2) (w 0x7d637786d703ea 0x1bea130c8570c85 0x129c37b86fd1a3e 0x834109821104c2)) (q (w 0xbc63885850b02 0x129c3674261887a 0x4cc0fa8b8704c2 0x986017848301ca) (w 0x7d413084a70dfd 0x4ce01780e50266 0x1bf40fac43d0959 0x9862d885a90dfe))) (q (q (w 0x1bd437f84a70e89 0x120c01782610266 0x33e4168413381ca 0x1e413342619a02) (w 0x15ec4508145106e 0x1b5c09882cd0596 0x1bbc38b86a30e76 0x1b3a0a2c5890bb6)) (q (w 0x936253852f049a 0x189436b4145828a 0x5160a2824d0bb6 0x297a126c4330be1) (w 0x23c1878993045a 0x1bec28985c108fa 0x222c133c5db0f86 0x20c63982810c86)))) (q (q (q (w 0x16c43778cf50d9e 0x176c017814507e6 0x14bc53f825a828b 0x96e37785db0106) (w 0x17c2143c5db0d69 0x1bdc37e84330dda 0x190c14385770aea 0x83410982110df6)) (q (w 0x5143778cf504b6 0x1cf212dc2c9005e 0x1c64296869f04c2 0x74c1ad846684c3) (w 0x18442a782b7015a 0x9e45fa81970462 0x59c57a807905da 0xb3409885db10ba))) (q (q (w 0x1cec35187170596 0x1cf41268742854f 0x1d042e785770aea 0x1a7c153820d0426) (w 0x176c38c807d04c2 0x96c253802f0592 0x120c0728133028a 0x1bb418e407d805e)) (q (w 0x1bf41ac8433096e 0xa1c2bb85750dee 0x1bec10682110c86 0x1bbc67a8ab705d6) (w 0xba2126c02f0bb6 0x93409885db027e 0x394099814500fa 0x2d1c37d407d8906)))))) (q (q (q (q (q (w 0x9d44f681bb036a 0x5a422c82ed04f2 0x1bbc04183f30bb6 0xb941338642827f) (w 0xfcc164813f0422 0xeb422f831c827f 0x144c0f6864314be 0xbac37d820d0422)) (q (w 0x1bf4219813f156e 0x3bc2ed8cf50b52 0xabc0b4413f87e6 0x16c409f424d83ee) (w 0x394099814500fa 0x29e203ec02f0906 0x175467740e58836 0x4fe2bc8c568267))) (q (q (w 0x4ea0a2ca970585 0x11cc161881b01ce 0x96e2ec8ab681cf 0xa4c0b387c90565) (w 0x99e41c85ce84c3 0x8443ad8a270c9d 0xa1e390820d0426 0x74c57f8a9903f5)) (q (w 0xabe2558c1c854f 0x1d7c3ab82870eb9 0xa1e2bd85850b02 0x3432172c3ad0f41) (w 0x170423d847d053e 0x1c8456a868d0ff6 0x20e42ec875b0f1e 0x1ce4041852f0c7a)))) (q (q (q (w 0x163c133435b8de6 0x844143875b0c9e 0x14bc36d835b0426 0x99e03e802f0e72) (w 0x20c29781e703f1 0x99c077802f0e72 0x115a0f3c07d0906 0x193c077865105ca)) (q (w 0x79c10982110eb6 0x1c8401780e104ce 0x346a0f3c07d0906 0x204c1764267887a) (w 0x13fc160426784ce 0x7140db84ce850f 0xd6e0d58aee85cb 0x170c13344338956))) (q (q (w 0x120c0f385a90eba 0x56408e426780fa 0x22d401c81c50486 0x2dcc1e7856f0abe) (w 0x7b452f87a1063a 0x193c2898b47096e 0x83410982110eb6 0x2c0c13341598e42)) (q (w 0x16b43ae875902b2 0x38437981e70b52 0x38603e8483005e 0x3820acc94b0ead) (w 0x1f6017807d19aa 0x251a070ccf7169d 0x2e8c39e41e78a52 0x14bc2968cf90e32))))) (q (q (q (q (w 0x217c12b875284cf 0x117e11f8a3c84af 0x173a239c29f17a9 0x16b43b9452998fe) (w 0x2c00686208b13 0x1b5c14087448b1f 0x17c6063811c8bc7 0x31ac3a585850db1)) (q (w 0x1846272859e8c17 0x1dba31ec89d0b2d 0x1946432874b0afe 0x188e2ad86230ab9) (w 0x2382157c98b055d 0x30ba37ac7390a5e 0x24f4160478f89d6 0x13ec27a81cb0a1a))) (q (q (w 0x23a3e4c4a10962 0x173a3ecc5131542 0x1fcc34147fb9096 0x215e4b887129027) (w 0x331c35b485d8b52 0x217e386870f0b5a 0x1c32432c9310e21 0xf7243ec6d1198e)) (q (w 0x334a1eec715083e 0xfe436880e10fe6 0x16c42d4871307ba 0x21f4368870901c6) (w 0xe74316893081c3 0x117466d85e487bb 0xd4e498835306ae 0x1c441ee84270856)))) (q (q (q (w 0x1c2c28487150fb2 0x1c1436887010d42 0xe4222ec5a90e26 0x2b6c3f5462d8c5a) (w 0xe5c31648ad8a5a 0x14b41ee8711115a 0x1f321eec19d0b0a 0x5ac1cb80db01be)) (q (w 0x1c2c1a98711115a 0x161429687010d42 0x109c21584a1033a 0x12840fa871507ba) (w 0x2c942d4871308ba 0x1c2407087070e0a 0x217c43e86d10e1a 0x38603e86d10d6e))) (q (q (w 0x20e4241843d08e5 0x38438485d70e22 0x40c43240e180fa 0x10f44df84b10ad6) (w 0x38438483550906 0x1adc59287050e1e 0x79c387435380fa 0x1f41a988250d6e)) (q (w 0xd4e41285ce83cf 0x1b443fd858110ad 0x1f40f380e110ba 0x117641287fa87bb) (w 0x158c316c99706e5 0x25541958413063a 0x120c37483270866 0x1c4c25587030b62))))))) (q (q (q (q (q (q (w 0x1f41ee845d0b52 0x1c1a0f3c1e701c2 0x2c94538843d1492 0x1b4407081e71072) (w 0x2062070c07d0d6e 0x14b44a541e7887a 0x14b42be8a5887bb 0x1c4c386807d0d6e)) (q (w 0x15542cf443380fa 0x32ac0f3870688bb 0x79e070807d052e 0x1a862d881f30dd1) (w 0x1a8435b83dd0e19 0x1c54655870701de 0x1f4070843303ce 0xa5c27587ee83cf))) (q (q (w 0x1c242eb87110906 0x3840f3883900fa 0x79e0e989d080fb 0x1f21eec46f0d05) (w 0x1f607080ef0622 0x1f2188c46f127d 0x1f607084830526 0x3862c0857d0dbd)) (q (w 0x10ce0708c410dc9 0x10cc350c529005d 0x1bf42d787748e17 0x337438547cd987e) (w 0x1d442d3874c8e17 0x215e2e189408ff7 0x175c0e984a30e82 0x2aea42ec5d70df6)))) (q (q (q (w 0x1db43b9885d1792 0x31fc2d287410ef2 0x215c3a2485d8bae 0x174c44884a30ba6) (w 0x217e4e681f890af 0x21965c0820d045e 0x31743bb877d10ae 0x174c42e883510b2)) (q (w 0x1c2c0178c7f00fa 0x1bd42998c2a90af 0x16943ad86db033a 0x8340bd885e8a67) (w 0x1bcc16d8b8105f2 0x14ce36d819d0a66 0x1bd60e984a31691 0x20d437a88650de5))) (q (q (w 0x1d743ab819d0a66 0x170c42b87590db6 0xbc63f807d0e16 0xbea299c07d0532) (w 0xa6449a46f58452 0x11bc4f3470b85be 0x1a863e686a090af 0x5c373843d1565)) (q (w 0x1a8453085750b02 0xeba299c07d0a66 0x18640e581f70532 0x5ec4e6847705b6) (w 0xbc63f807d0f82 0xbda299c533075f 0x4c415a82c910e6 0x15ec3be829d0106))))) (q (q (q (q (w 0x1f3437e81d30d42 0x1b940178c7f00fa 0x1a8629987750e86 0x1a844c783110d2d) (w 0x1f429987430eea 0x31fc53e87588a67 0x1d7436d8581005e 0x16943bb45338a66)) (q (w 0x279c37d46a18ee6 0x1a6242ec6950f8a 0x21742d286ff10ae 0x1d042d2874490af) (w 0xd54385885690bb 0x1f42eb85d30d42 0x1f42eb85d310ba 0x170c0f348578a66))) (q (q (w 0x1b6c379875d046e 0x14cc01788570eb2 0x169455d874083cf 0x217614c8b8090af) (w 0x5ec4e688571999 0xbc2eb85d30f82 0x1f40f3898f0a66 0x21961aa8a2c90bf)) (q (w 0x1ce42d288738eb6 0x22b614c8b8c90fb 0x5ec327887d106a 0x79c42f87590f82) (w 0x188a0f3c07d0a66 0x31fc34745338ad6 0x12cc29987db005e 0x325c32a485f83ce)))) (q (q (q (w 0x20c5e5487d8df2 0x238637c873f0d26 0x195249ac7db0b9d 0x190a49ec76b16a2) (w 0x24f42d786f716a2 0x1bec47286fe927b 0x224467249418dee 0x20f40ce87770e8a)) (q (w 0x14cc42f88590ba6 0x79c0178c7f0966 0x217e14c87f88a67 0x1384613489180fa) (w 0x8ac2b042f185e2 0x1f5c2a482f10ac3 0xbc448817b0a52 0x224603e85a50a66))) (q (q (w 0x186c07483d10831 0xd7c26a805d0356 0xc5c21d832b00da 0x5ec17881df09c2) (w 0x16943eb885f02e2 0x14a409e856100fa 0x217c0b8817b011a 0x79c017807d1122)) (q (w 0x2b54053405d8a66 0x19ea036c9cd0a52 0x5ec59c806d053a 0xa7466041df82e2) (w 0xbf4114806c85e3 0x5b2036c2df0532 0x1b451a435f823e 0x1f402e81df05e2)))))) (q (q (q (q (q (w 0x17629981e7005e 0x1dda036c1c114d5 0x20620efc6ff0b5e 0x106c20f81df053a) (w 0x1761f9805c83bf 0xbc642f82f11069 0x107e37f8bcb0d31 0x158601789cd0ba6)) (q (w 0x215c01789cd083d 0x174c178817102f6 0x1f4299805d0bae 0x1dda02ec1e7005e) (w 0x250c32a42f18b5a 0x24c422a89ec883f 0x31fc2e7858919fa 0x97c3ed802f139a))) (q (q (w 0x1f040bd88ad1702 0x115603e81e700ba 0x28f45af855500d9 0x22b416d8b8108aa) (w 0x115603e81e700ba 0x1152299cad50d11 0x110a22ac07d0532 0x22b441a829d1792)) (q (w 0x1f402e82db08aa 0x48c4a1405d83ce 0x110e35a86ee853b 0x115637d81d30ee5) (w 0x2f2a33dc41b0831 0x5c40bd868d139a 0x20d42bd85288d6b 0xa640e08c2f0ebe)))) (q (q (q (w 0x1bcc35a899d0b5e 0x1bcc35a885f0eb2 0x1b6c0f3802f00fa 0x1f0403e41e780ba) (w 0x22b443946b583ce 0x193c0f387590e72 0x1f435a817b00ba 0x195414e869280bb)) (q (w 0x205a0f3c6f90e7e 0x1442294c5290fba 0x1bec32186f103be 0x20d40f385290b5e) (w 0x2edc0778c2f139a 0x25ec0e081b504ea 0x265417e820d14da 0xa9c2214511851e))) (q (q (w 0x14a601782570887 0x1656077859517e9 0x21a42ca85610a51 0x6ec0dc8c270632) (w 0x16940f38c7f176e 0xbc288817b139a 0xa3c17b82c9132a 0x722294c05d00fa)) (q (w 0x6a427e84e1020e 0xbc3e78442820f 0x6ec0dc8cde8887 0x3bc5fa82750482) (w 0x1a6414e865a8ac3 0x110c2e986ff0e8a 0x79c63f85290ac2 0x26540bd89cd0b4a))))) (q (q (q (q (w 0x144417b81070592 0x17403e828f005e 0x1bbc49e86f08887 0x110c3e685af0ac2) (w 0x5ec0f38c7f020e 0xa3c4ca802f0a22 0x1f4115807d00ba 0x79e22d8d12820f)) (q (w 0xa3c01782a70fbd 0x77c24742a780fa 0xa9c3e685af0de2 0x79c16488e118fe) (w 0x5ec4e681071672 0xa3c4ca802f0a22 0x92a0efc05d00fa 0x4642ca80b3064e))) (q (q (w 0x6e4259848f0836 0x3bc5fa82750352 0x5ec0838b3903be 0x17414789950a22) (w 0x5a20efc07d005e 0x27340ef85d71642 0x2654288817b020e 0xbc03e805d051e)) (q (w 0x2d7c2b58bde83bf 0xbc3ee87de83cf 0x79c106899511c2 0x41c59c81df05ee) (w 0xa3c288817b139a 0x41e017805d00fa 0x31fc08380ef15ad 0xbc288817b139a)))) (q (q (q (w 0xa3c0ef82f7041a 0xc92083c07d00ba 0x2be437d41df82f6 0x41e1d7810683cf) (w 0x192a125c57d0ed5 0x1a32153c741042a 0x1f7214ec171053a 0x1dc14e82fd041a)) (q (w 0x77e14781df0c9e 0xbc0ef8b8d0de5 0x77e3ac807d051e 0x193a14ec29d0c9d) (w 0x1d6c28a83af90ca 0x41c39c875903be 0x1f202ec07d00ba 0x2b54340410792f6))) (q (q (w 0x27344ca869f03bf 0x41e03e802f020e 0x77c221c5b11391 0xbdc0e582c9139a) (w 0x174017822b15c2 0x1f4083817b02e2 0x12343e98b4480bb 0x77e3e981de88b7)) (q (w 0xbc4e6817108b5 0x116e03e817b1672 0x1d0432b8b211285 0x1740b8845b0bae) (w 0x17603e810702f6 0x17439c829d0de5 0xa6403e810702f6 0x22b403e405d80fa))))))))) (q (q (q (q (q (q (q (q (w 0xb6c03e410780ba 0x19f430c429d80ba 0x27346808169023e 0x145414e82f7041a) (w 0xbc02e81070532 0x15e43a2405d80fa 0x41e556864e80fb 0x9d214ec7390de6)) (q (w 0x206c09d445b983e 0x16c437e45118586 0x16c433245298b52 0x1b8c2bd877a8ac3) (w 0x1a7e2d486768b2b 0x26fa35ac5b10d9d 0x35c22947c193ba 0x15ac4dd44538842))) (q (q (w 0x20a438685790e2a 0x31d432647df8b06 0x13946178bb69053 0x303c17c48578352) (w 0x21ce4b1868a90bf 0x260a42fc85f05ed 0x8bc0c148918a26 0xbe2456c2f905ee)) (q (w 0x2c7c0b348e1851a 0x24f60418a909263 0x1d124b8c9730d11 0x343c4b9c669085e) (w 0x2c4c55d497b967a 0x267604181de9313 0x17442f497192e2 0x268e146848503d6)))) (q (q (q (w 0x25ec4d182db12e1 0x25c624281eb00ba 0xaca42fc29110bd 0x14a44c486ef163e) (w 0x9d411881bb185e 0x344c20d841104e6 0x26ac42f82c905b6 0x1744ba89710522)) (q (w 0x1cf242fc48503d6 0x33e4296852f1306 0x16b456949719a02 0x25ee09886fe92eb) (w 0x18e24c4c42f0dfd 0x25cc1cf865b085e 0xbfa4d1c48b091a 0xbe417b8175041a))) (q (q (w 0x25c442f82df051a 0xe5c1ce88d885ff 0x71438a842f091e 0x1743338295037a) (w 0xbfc382848503d6 0x1ba43f987ba90bf 0x9d40cc87d303f6 0x5ac0b480cf023e)) (q (w 0xbfc592884b10be 0xbfc5928d1103d6 0x212e4c486648f77 0x217e3348b1f1231) (w 0x1e6246cc0d70f29 0x122c2468973073a 0xa343fc4971890a 0x1f603e87368ff3))))) (q (q (q (q (w 0x262634c85790d15 0x26ae3a785790ef5 0x1d143a088c70e79 0x27b438849bb8cd2) (w 0x27463ca86ee9393 0x113234dc2df0d35 0x30bc40c8aa309de 0x27f658a89d093bb)) (q (w 0x2f72498cb151261 0x8447f4a278a26 0x1bdc2bb86fe9453 0x298618d844e946b) (w 0x299e07880f30c35 0x29ae2ba85770edd 0x196a536c57d0ef9 0x2a6632c8a978aea))) (q (q (w 0x2a863a1839f0cb1 0x29b65358a6d0ee1 0x1dea55dc9ed0ef1 0x1d1255ec7790aea) (w 0x15f43b643cb8796 0x1cf42be874295a7 0xb640ba82f495af 0x92e125877485eb)) (q (w 0x156a43bc08310ed 0x2bbe2b58819081a 0x1bea57cc5b10ddd 0x2d0c37b4b038b62) (w 0x6a44bf4b1d8dfe 0x2c8602c850a963f 0x2d0e34885830d15 0x1dda58ecb1d0cc9)))) (q (q (q (w 0x7ac63e4b4f8aee 0x238e12a88e296a3 0x2fc23e0c4e50f81 0x161c6314b87816e) (w 0x21b62bc886c971b 0x220a3efc3f90fbd 0x16a447748838af6 0x2f612180bc91df)) (q (w 0x324a2d7c5af15fd 0xa546894aff8632 0x13de29784f69747 0x31fa42bc29510ad) (w 0x174c2c9426784ce 0x1f2627987c89787 0x23ba4bbc5d312ed 0xc4c57f48ef8b0e))) (q (q (w 0x21ee2ea887a95ff 0x2de2450c5d51141 0x15e432d4b798632 0x8a45d64bc98c9a) (w 0x2f2e146845a975b 0x156a5eac5b10c85 0x2f7c17e4bf1861a 0x233e467871a97bf)) (q (w 0x1d0240ec1a11039 0x303e3c2876d0a56 0x30760d7884d0269 0x1ce24f8c9f10e99) (w 0x19d260fc7570a56 0x30ae3a78c27952a 0x1a3261fcb130ddd 0x1eb43ab4b3d967a)))))) (q (q (q (q (q (w 0xa3410e81349883 0x194c64b86f698af 0x149c39e4c5d8a5a 0x31ae2d886f698c7) (w 0x17a2638c9430ca5 0x9e44634c7380e2 0x34c0688c7298fb 0x324e093897498e7)) (q (w 0x3062470c2db11c1 0x12843d84c19847a 0x3405a8bc6992f 0x21c6524cab81ee) (w 0x3306620875a994b 0x2f4a663ca790e25 0xa244634ccd8512 0x18cc28f862099a7))) (q (q (w 0x2a161ce8a848a3f 0x1e9611e87a513dd 0x1440d08b371009 0x2cde11f81d5058e) (w 0x2c7633282891639 0xb1a66dc5ad0e1d 0x16a43a1467d8cfa 0x200e2d8880299bf)) (q (w 0x3396062816f0225 0x27ba1e7c3cf0abd 0x16c43744ce981e2 0x1c3c50d870499df) (w 0x33de05683cc99eb 0x2fa2684c5b10dfd 0x8845f64d0d8442 0x1bdc29586ee97db)))) (q (q (q (w 0x26de05f89b69a27 0xd0e19f83430231 0x1daa598cb310e09 0x24241a74c6398c6) (w 0x14ac39f490989da 0x3122631cc630a4a 0x17e42df4c498312 0x346e0de82088bf3)) (q (w 0x266618b85171331 0xf3a68ec4ef146d 0x3240b043cf8ade 0x34861e885629a3f) (w 0xd041994d238482 0x349615686848683 0x2e5a53fca7f04e9 0x1aec1764d278946))) (q (q (w 0x34ae0cc8c4a9a53 0x2b92696c72d0639 0x34be187830d001a 0x23a698c0cb0229) (w 0x15ec3704d338a26 0x223e44786d09a6b 0x34de5ca85210ee5 0x2c94386889f0da1)) (q (w 0x20c4b4802e913f 0x15ec493496980de 0x1d142bb873c9a73 0x34f61e089b49a77) (w 0x1d7a69fc585124d 0x24da6a0c6db1482 0x268c6a1c7591866 0x351e06a815a9a8b))))) (q (q (q (q (w 0x1dda6a4c0d50f29 0x149c3874d359a6a 0x8c450c4d4b8e0a 0x291e0e98a469433) (w 0x254a3d4c0890f51 0x14ac386495386ee 0xddc5684d4d8e0a 0x1405b8d1895a3)) (q (w 0x35462758a369a9f 0x354e38a85770e19 0x2e565ca8d370e7d 0xbc5d7817518e1) (w 0x196a638c75705fe 0x324c34a4d559286 0x161436b4c938ee6 0x15dc3b64d578e7a))) (q (q (w 0xd5423489369ab3 0x357639c8d5b8eb2 0x1a3a6afcc390ee5 0x2d3c3b5468f8546) (w 0x20cc6408710969f 0x1a3461989e69067 0x24fc34649e78eb2 0x2dc2b14c818eb2)) (q (w 0xfcc4da4d6195ca 0x2b44a24d638546 0xf3639d8689079a 0xf641e683890fa5) (w 0x122c57a83390713 0x350c6b18465091a 0xf3609882a307e6 0x251639c85270eb1)))) (q (q (q (w 0x20e42a384690799 0x359e0778c249acb 0xfe46b24d6980ba 0x12046b44d658902) (w 0x109c67b8d629ad3 0xcdc4e8848b15ea 0x1cec3a289930262 0x151c23483f90e72)) (q (w 0x120441c82a307e6 0x6fc2a14cf79aca 0x264c19584df069e 0x12341cb839d1abe) (w 0x20e46a18cf71aca 0x17826b5c4690902 0xf042ad89930b66 0xe5c1ce8d631abe))) (q (q (w 0x350c6b584b3091a 0x120441c846919ee 0x35a44b945e19aca 0x11a439c88090916) (w 0x35643bd4cf78902 0x31407481149ab3 0x297e2898a5e9abf 0x11fa6b5cc1f02b1)) (q (w 0x2474255837d064e 0x16cc69e89229adb 0x35be2d88469123a 0x120441c875f1ad6) (w 0x159a6b5c5e10b62 0xe242324567862e 0x123457a833908c6 0xfe42d881310916))))))) (q (q (q (q (q (q (w 0x239a1c4c54708d2 0xe2211ac513046a 0x1db26b8c4851072 0x1dea6b9c57713da) (w 0x26d26b9cd7313da 0x261c18e49b58b62 0x35ac6b8847d08f6 0x280c4da4d758bc2)) (q (w 0x2574501c795019e 0x303c2e74d778a26 0x16c424288391aee 0x33dc6bb8d729af3) (w 0x121441c84691af2 0x35c423e847b063a 0x11ee6ba85e11ad6 0x188a2f0ca570d19))) (q (q (w 0x176c3884d6b8b66 0x12b423d4d738bae 0x35d661c880888f7 0x174c3a28c390d41) (w 0x17443a04d779a86 0x17443b94d798e8a 0x174c3a24d7b8eee 0x174c3ac4d7d8e72)) (q (w 0xa8c01781d31a2e 0x17441d0865a9aff 0xfe46bb83cc9b03 0x14c4240854708d2) (w 0x353c1224d8388f6 0x11fc1f283cf1a9f 0xa8c6c18d6d15a2 0xf326c1c4810ace)))) (q (q (q (w 0xe7462343cd906a 0x361e41a87a29b0b 0x1f6c2408d6d181e 0x11a42a383cd1ada) (w 0x360c1e6c48107f2 0x5d40b88d449b07 0x1204234822505f6 0x351623d8d8305be)) (q (w 0x2dc4c185b30abd 0x106426a802701ea 0x120402e84df0656 0x2dc4ae841889bf) (w 0x156c57285630b66 0x34f44c984df0966 0x360c23d84691a8a 0x11a46bb82a307e6))) (q (q (w 0x260e298848108f6 0x1a3a69ec83512e1 0x34d2347cb95106a 0x11a44c1868f1aea) (w 0x8ac52f49838902 0x1b6c6a4866c9a8b 0x120465a84691a7a 0x361a6bac9931a8a)) (q (w 0x12ac6b54d879a02 0xbc6c387db123a 0x351424082a31aea 0x360c4c18d6b9326) (w 0x315c259498388f6 0x8944a9847f121e 0x35dc17f490f8902 0x11a4487802f1a86))))) (q (q (q (q (w 0xbfa487c5310902 0x16c13a49538ba6 0x8bc5a3828d0376 0x144c473847f16f2) (w 0x16e240890f15a2 0x120441a89711a85 0x350a487cd6708d2 0x11a4487802f0f76)) (q (w 0x243e240883505c6 0x193c56a802b12d1 0x1a3450189430666 0x11a41c481310e72) (w 0x243c6b688350ace 0x120423d898300b6 0x260c16f88c480b7 0x264a1c4c47b00b6))) (q (q (w 0x34f46ad490f9a8a 0x29dc234868f19ee 0xb7c24088351306 0x1a3e1c4847b00b6) (w 0x1ce24b4c1751909 0x33ec16f8969020e 0x20d416f846912d2 0x35bc3d68c70820f)) (q (w 0x1d7c39c875b0262 0x1a3c083802f0f76 0x260c02d82e30b62 0x12041c4883508f6) (w 0x10d4403405b895a 0x10d643887048713 0xf044ef895b0565 0x17843ab8127059e)))) (q (q (q (w 0x1d7c384868d0eb6 0x2e64620447b8b62 0x2b446b8847a8bc3 0x106c2348d651ada) (w 0x16c24883eb08fe 0x27845cc8cc088f7 0x16c441c875f1a86 0x20e420d84690916)) (q (w 0x16c23d89930922 0x11a41c489e688f7 0x11e46ae468f80b6 0x2b44481468f8d1e) (w 0x16c46b681588f5b 0x1d6c29088350ebe 0x1a3c24087390f5a 0x17844c9415980b6))) (q (q (w 0x1eb441a875b02b2 0x16c34784810ebe 0x35dc4eb41598b62 0x564242805b08d2) (w 0x122a2f0c47b0a62 0x11a42f08485106a 0x17860ac805b0836 0x2b4402e8d670799)) (q (w 0xfac2b3847f089e 0xf360ac848500b6 0x35ac3dd8107005d 0xf3423e8903106a) (w 0x16c0ac84850bc2 0x279a083c47b05c6 0xf046b14159886e 0x11a44f584b30ab6)))))) (q (q (q (q (q (w 0x11fc1be83770ad6 0x16c083843707d6 0xf346b9848a879b 0x16c08381590836) (w 0x324c3a043cd88d2 0x12ca23dc48b0bae 0x169423d450f8a1e 0x106c2348159079a)) (q (w 0x10e44c9805b020e 0x32da0acc05b020e 0xb242d885070262 0x11fc57b837d06e2) (w 0x41c2b5843707d6 0x10e44c9815900b6 0x1ca202dc05b020e 0x4c42d9850312ea))) (q (q (w 0xc3418587190ab6 0x16e234805b061e 0x1a0a083c9270e1d 0x566382870f127e) (w 0xf364e68b5103ed 0x1be43778469127d 0x1cf223dc05b0d02 0x1b422f0c7db0f56)) (q (w 0x1a3e592870d1132 0x34a23d5c8871511 0x25cc21a4871841a 0x2d9c3d544358e72) (w 0x256e0d88a5c9133 0x4e44b4c137001d 0x1be469c86ce92eb 0x278637f86ef1307)))) (q (q (q (w 0x23fa4f3c7e1142d 0x25a20d9c1b301e6 0x280e600898500ae 0x1d643ab8d3f0db5) (w 0x1c3467186d094bb 0x351c3274a77964a 0xb9a544c6db0cda 0x4dc30d42e78d76)) (q (w 0x1656589859496cf 0x322c0d4841511fd 0x30de0d28c369883 0x31c619781b109ad) (w 0x25a644389690f55 0x324e36b8afb0cd1 0x2d9a660c7050e82 0x19d25b3c2c30272))) (q (q (w 0x1992671c6e3162e 0xb245944cf78fce 0x20826a1c2e9041a 0x23f26a2c37d06e2) (w 0xfc464548fd8502 0x122c39c4d5b87ca 0xfc61f888f29abb 0x23f26b1c9ed0df5)) (q (w 0x278247ec19d09b6 0x34fc37b49e18ffa 0x275c3794d3f8df2 0x275c0818d6293af) (w 0x15ac3fe86f308d2 0x1bbc3fe89e11a7e 0x278602d84810d9e 0x1bbc37c83110d01))))) (q (q (q (q (w 0x1bfc2e989829acb 0x16c37784810de6 0x359602d8d649307 0x264c3ea8a2b1a7d) (w 0x1bec2eb8d6508fa 0x27844c1856b0b4a 0x120437986cf0dde 0x2b446b1498380b6)) (q (w 0x16c37986ef08d2 0xf3c1f58d4e93c3 0x35b44f0847f07ca 0x27864c184810ace) (w 0x1bfc2e9888d14bd 0x264c6b1888d8de6 0x11a4374828113c2 0x1bfc36789830dde))) (q (q (w 0x28ae02d84810de6 0x28ac4f0890f1ac5 0x120437986ef08d2 0x23ca4c1c98300b6) (w 0x1ff63fe856b13ae 0x23ca4ebc9131325 0x175c2b58469135a 0x1bcc2d286fb073a)) (q (w 0x1bbc24089830ffa 0x251c38747fd80b6 0x1a6449f87769307 0x109c06d8cc4935b) (w 0x122c0b38af50672 0x3544b14427988e 0x109a515c66913c3 0x1cec3a28689024a)))) (q (q (q (w 0xfe4662c73919fa 0x120423488390a8e 0x1804687821a9a7f 0xba416a82d30bea) (w 0x1d8c092894305da 0xa0429889270d56 0x86e23489ad1976 0x29e69a8311014d)) (q (w 0x20e40ac821b104e 0x56669f848108d2 0x249a10dcbb30fc1 0x24fc34a45f59072) (w 0x320454f848d073a 0xfe40ac8cc51072 0x120441c854708d2 0x1b6c188867e82b3))) (q (q (w 0x12040ac86d70dc2 0x180666286d682b3 0x2a7a4d6c83914b9 0x35b24d6c9ad124e) (w 0x2f4c3a04a9f8902 0x27b43af4cbb8bc6 0x1b6a687c133198b 0x89c65249c5938a)) (q (w 0x239c4108b7906c2 0x1bc2994d3f8a26 0xf3c1188cb90f6e 0x28ac02e8d4508fe) (w 0x14ce3a286890dae 0xd8402780550135 0x2d1c2838185038e 0x34fc11682b900ba)))))))) (q (q (q (q (q (q (q (w 0x2dcc23f8b79079e 0x159c2898ad111ce 0x26e6a182ec809f 0x81a515c1d70502) (w 0x250c037865b043e 0x28ac34c812515aa 0x278433a4a2b83ae 0xbc02e8d0f0d2a)) (q (w 0x271441c84691456 0x1ff42348533009e 0x2722299c48102b2 0x1c243828469009e) (w 0x12040ac87fd0a66 0x1d7c099875a809f 0x14ce493877282b3 0x1d6a4e4ccc50ef5))) (q (q (w 0x23f62bd875711fa 0x6c463884e71811 0x19b20d8c2dd12d2 0x251c32a44e7962e) (w 0x31fc106821106b2 0x1f22515c6bb05da 0x28ac2e48d3506aa 0x5623e4cc7f0a92)) (q (w 0x1b6a0acc7c912e2 0x10d40ac86e71516 0xb740d8802f00ba 0x13b459c41599072) (w 0xe5c08f834f1132 0x109c21d8035041a 0x1b5c21a88a1188e 0x1ce467e873b0e8a)))) (q (q (q (w 0xcb441c854707f2 0x123452e403592d2 0x8842a18397084f 0x20e44d6846909da) (w 0x264c0ac87db006a 0x1ff4027847905ba 0x2c5c339403588d2 0x17d63ed85f48f93)) (q (w 0x17d437047c98f92 0xbc02e84350f92 0x11e42348159006a 0xd602787fd1326) (w 0xef41a7843b1a51 0x83410f81c1037e 0x2084594832d0a26 0x20e416e81d712d2))) (q (q (w 0x297c10689fe82b3 0x10d636b8cbb0cd2 0x23f22fac87114bd 0x17d44e289c912e2) (w 0x1744c38267086a 0x25941b08159005e 0x20e423e8469006a 0x1ff416e899308f2)) (q (w 0x352c4c14035809e 0x99e412883902b3 0x20842898d850e21 0x17458b8666886b) (w 0x25941b08435005e 0x1c54368870904ce 0x11f423480350e0a 0x1ff402782dd08f2))))) (q (q (q (q (w 0x13e4dd8738806b 0x1ce2133c5ad0ce5 0x284c61d44359902 0x250c32045f585b6) (w 0x35f44b98d5c8f93 0x174c33c48218e72 0x20f445e84e710e3 0x18066be86009133)) (q (w 0x31fc30080830725 0x25c18f8209005e 0x6dc47684d5072e 0xfe40c182f309c2) (w 0xb6c456854708d2 0xbce24082db11f2 0x10d641a89710869 0x1ff401a846905e6))) (q (q (w 0x29cc21a42f38902 0x12cc193847f06ee 0x12042b3846905e6 0xb6c14c882a85e7) (w 0x17410e885c886b 0x12043fe803505e6 0x1204234842685e7 0x22f4438866c8c03)) (q (w 0x150c1cb8601107a 0xbec0ab84ed0462 0x8943ed882104f2 0x120423481b11056) (w 0xd416d82f31326 0x8ac43441b18ffa 0x15240ab855909be 0x2264213882089bf)))) (q (q (q (w 0x9e42768543072e 0x1f6c410822b1702 0x23e40ab84df0462 0x120423481b1005e) (w 0xd416d82f31326 0x268c54441b18ffa 0x20d447c81751042 0xbcc24084690362)) (q (w 0x263c3fe803505b6 0x6c601a87fd05e6 0xbce2898b7311cd 0xb6c0eb821d1651) (w 0xf445c38d18884f 0xb0c2fa844f17f2 0x27a26fc2db079e 0x141c028837d076e))) (q (q (w 0x186402c813b0096 0x30f202cc56705b6 0x140a1dbc55509fe 0xc9c23f837106fa) (w 0x2e040e180588c03 0x23e41db81830452 0x159c16d84df0486 0x109c02e84810c02)) (q (w 0xb6c2b38a9f05e6 0x6c424087fd006a 0xb6c0ab88f880b3 0xd3c0dd802c82af) (w 0x16cc2ad8409082a 0xef404683b7011e 0xdc0a781750c32 0x55c3f088f9065a)))))) (q (q (q (q (q (w 0x243c4c9847d0902 0x16421382db12ca 0xd63fe80350362 0x1d6a01bc1bd04bd) (w 0xfc202cc759075e 0x35cc67d414f87d6 0x13ac5c48c2e82af 0x2940ab80588363)) (q (w 0x30bc0de81c31982 0x30dc0c2802f09ca 0x1024207855b0966 0xddc1bf81b111e6) (w 0x53c57b847f0b72 0x53e240856b08d2 0x15ac0a7843d11e5 0x10243f8414f806a))) (q (q (w 0xdc428382b911e6 0x15ac57b847f0b72 0x1ff40a789e90902 0x23ca0a7c0350ad6) (w 0x53c61e837d0faa 0x275c01a856b0ffa 0x250201ac0350ad6 0x3bc22b414f946a)) (q (w 0x42432183b312fa 0x1bcc37c85270dfe 0x1bcc37c83551ac6 0x1bbc23d84791326) (w 0x42601a805b08d2 0x16dc4c28a111801 0x30020abcd23129e 0x25520d8c98500ae)))) (q (q (q (w 0x2cdc47f841714ce 0x16dc6204377835e 0x4ea1bfc23f1036 0xdfc4f38a3f01e2) (w 0x55a0d9c1b306ee 0xd408481b30966 0x6c45a581e082af 0x55c16e8a031802)) (q (w 0x42601a8109047e 0x11a42b382351ac5 0x120437986ef0212 0x156420c415780b6) (w 0xa2433280ef17ea 0x1eb44ae808f04f2 0x1bfc01a8513111a 0x264c6b1805b0902))) (q (q (w 0x1204379815708fa 0x16c23486ef0dd2 0x299c48641578212 0xdf41b8850703b6) (w 0xd46ad860108fe 0x3cc4c841b38902 0x55c0d982dd1406 0x122a0abc0350212)) (q (w 0x1eec0178d671096 0x11a424086f30ba6 0xd40ab86ff05c6 0x113c20c423580b6) (w 0x280c0798bca86ef 0x8d416d81090366 0x275a084c03502ae 0xb8457b41578ad6))))) (q (q (q (q (w 0x55c24088f307d6 0x9ca0abc1090ad6 0x322c14a8819081a 0x12ca0d9c56b047e) (w 0x8745778a670fca 0xbfc0178bd918ae 0x1f54379837d0bae 0x169450386fb0712)) (q (w 0x15ac0d981570522 0xd602d80350212 0x1ca2084c5d31a71 0x120439081090a06) (w 0x20342d9856b0e6a 0x1c64376891b0ab6 0xc34005800d0616 0x16c01a830f000e))) (q (q (w 0x15ec2c0877c806b 0x1b942ba86e680b7 0x149c3bb415780b6 0xe1c24641b38e8a) (w 0x3c4007423588ca 0x9d21bfc2771696 0x82a1c3c1a1166a 0x8f4137800f0042)) (q (w 0xede0108c14875f 0xfae2eb85a50ef1 0xfc657f84e912ad 0x2a3c18e440d888a) (w 0x115e3c587310a32 0x115c47585190f15 0x23ea206c731081a 0xba22bc7311526)))) (q (q (q (w 0x81c017447b9a36 0x103622b840c88ff 0xc7422bc30f17e1 0x137e4e7856b0a32) (w 0x23ea2b3cc590d9d 0x6741344601861e 0x1eb622284de8c33 0x1fc62b587f509bd)) (q (w 0x15b447947ad8f5a 0x1eb620687ad087e 0x5aa3fac323080d 0x23ac1f847fd819e) (w 0x15ac22b8475100e 0x1cdc4f186d687e3 0x10341f887ac9043 0x103624c85a087e3))) (q (q (w 0x1d32438c1bb0409 0x1b82446c35518f6 0x1e54627489986aa 0x1cc32648ad82ce) (w 0x23f62e381f691db 0x2e2a487c2db1361 0x75c5904941843a 0x84c12e8bd292bb)) (q (w 0x954538843284bb 0x25c602d8c79087a 0x31e24bec15b0cb1 0x2c543a149838902) (w 0x261e4b8867701aa 0x26fc25884ff1669 0x150c1bc87d50292 0x1cc426e82271706))))))) (q (q (q (q (w 0x261c0178c7900b6 0x18524c8c2550866 0x123a214c429085a 0x12c44df49a38b8a) (w 0xb2c37e89b103ae 0x268c20d84290c26 0x1cbc3b38c690592 0x19dc02d85c50d5e)) (q (w 0x10cc4c3802f12e2 0x260c3ae839d04aa 0x171417683650e86 0x184e4b8867704fe) (w 0x30dc479832b0815 0x16c3ea82550866 0x261c0178c790e62 0x25f44c887790c26))) (q (q (w 0x25c433b80d50e86 0x184e2d2805a8817 0x1c4c2198ab300b5 0x1d7212ac2550816) (w 0x95420d8437153a 0x1d0c63c805b0b8a 0x102c38986130ef2 0x9561d4881e80b7)) (q (w 0x16c37287310c06 0x10ce24086508817 0x4d4017440b8816 0x5aa301c279041a) (w 0x180c174461380de 0xe4a301c2eb156e 0x1de42e68bfb07fa 0xff63a180830816)))) (q (w 0xff40be893d0ced 0x127a205c7510e86 0xfd45b4831d08ea 0x329c58a80cf022e) (w 0x19dc25282970892 0x16c3728731127a 0xff420587510e86 0x1fec4810ea2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(11,117660227911766),(13,63225945612343),(23,1425454),(26,16309264599),(27,16712097969),(33,1085484072456175761),(34,508960088569380911),(39,74962256289213459215269944),(44,8855491120848356245583),(45,133048893849655),(46,15033811097),(48,544997684231815238),(54,15503999153),(62,136353804116046),(64,117660630597718),(66,8966176093294126874824),(70,11678122127),(71,129758144512204),(76,66498631687124958158471313),(77,58639802121816484214218808),(83,74962034712074406977085519),(87,65289816507427531120648328),(93,123615100178949695544115210),(94,9003105611335123452051),(110,616564264050608348550455377970),(112,126456051982451),(114,119304729845782),(115,6936818045462370287769),(117,1053944579198673062),(129,1121530463808970968),(131,8633940988001188962368),(132,544994385294123063),(148,14351864159359312551942),(150,14351864157160289263626),(153,544997681681326127),(154,8523269561548874842287),(158,12483526811),(159,544983388030165042),(162,846779546228940855),(164,1121528813870317752),(167,614090803521065507914061922360),(170,96768767647783),(171,136355683680375),(172,1053947874511863872),(173,5301780497),(178,851243555451494426),(187,8302025743848535466129),(200,132503634911407),(203,1819509228529090594),(205,7158165463547868733606),(207,1324114368627269638),(216,1094478076094898315),(217,136355146301551),(230,873799495061995695),(239,12483526670),(242,1094503917571088582),(243,8855274904080005603375),(244,97313289150520),(246,132506923434160),(248,61026184060954),(249,1094477526070403222),(250,136905506873497),(254,7121289990348647784615),(269,601697498894834647785387901062),(281,1085497265589026992),(282,38690127733175009847926810),(284,101713416036412),(285,282280554242613596177798807570),(293,1089999768120123498),(294,4538394470530375081998),(298,1121528813870391501),(299,136355683942519),(300,6457126129003051622456),(301,62126769537071),(302,4390834039735837974575),(303,136905506619569),(304,6752197448794919886874),(307,128653062004760),(317,544988885588303920),(318,74055672636498179599646886),(323,8744815161657947283634),(334,123157785739360),(338,100617126535310),(339,1080943080641011759),(342,127008761127095),(343,8966176092743229956249),(351,6936818046012461760659),(360,72846488535422377852641425),(370,15503999161),(371,74960116115567355575631920),(375,1094498417932353582),(376,136355146326136),(377,1085496716235915452),(378,7121285486749087408273),(383,869295341987176495),(392,58830382293021),(402,1085473625417711761),(403,133605831139541),(404,12027736550504451858438),(408,117661167575174),(409,126457260597382),(410,126458200121478),(416,128108541304966),(417,7416487435122425118868),(418,136903225057464),(422,495454788252196878),(425,74960485185556822413393984),(428,1085494517279621265),(429,127008761372807),(431,10402054158),(432,13691871370),(433,15705137290),(437,7383099186952775381939403163533354),(438,15571148995),(441,129207784546474),(442,13624279181),(443,5030592243830799285141530316308630),(445,53198639723788536736989320),(447,64986920965243517535568010),(450,1099011914909532372),(451,100617059385494),(452,1013431426757615810),(453,67625804259353),(471,480377259277109102104450097290),(475,824254950485975175),(478,131956429430928),(479,53330676482096),(485,136355683164238),(486,8855301925681259470890),(487,133605092925618),(489,117661972979858),(490,133055135768722),(494,864776896872423488),(495,1121529363827581111),(501,9187568525928710422625),(502,119309226336310),(504,136905372737650),(505,15704998011),(510,75264561535597558516039727),(518,1121530462734844065),(526,36876591452328371157786706),(527,1053921484756082714),(529,74962330098708305973674178),(531,1058452578013503663),(532,123314123386405014953541657),(537,133056343842935),(538,1085473625619161241),(545,4027015210),(552,8560118009300832690321),(553,576525629999734809),(554,8855491099955487432747),(555,16376553667),(557,869297544769233046),(558,9187573050975391776947),(559,8966171565502290649262),(560,67706967170390784600113296),(569,136905372663961),(571,1269774),(573,101715966804014),(575,96768432914478),(579,1094504467595583690),(580,8633923006042299809963),(594,1121523314298642585),(595,5302083631),(596,544999333096251417),(598,16712098008),(599,16242229475),(600,16242262243),(601,15705358563),(602,576527280676577368),(603,132504909906065),(623,9187573055922724569288),(625,1085495617529675970),(627,8264825944947099623471),(635,355820107844632593),(638,127005875183766),(644,1121529913650462902),(647,1121530463339176129),(648,846779546229506194),(650,12953264273),(655,8855473063568490938479),(660,16241868923),(665,8855491068070053412943),(667,41210611604507595967482957545220145248),(669,116009685147786),(676,1085494518957662409),(679,14942159963120948363279),(688,102264782938136),(691,569508639837150428363871354927),(692,1675405039931916340),(708,131957099815024),(711,126456924520550),(714,74962256072982949050122319),(715,129207784259722),(722,16712081601),(727,481918149437308975),(750,14351864145614343323654),(751,36876480744838482845556778),(752,74961887138106424339341390),(753,1116992768381034553),(754,14315123807345938333762),(755,14942159955973048975366),(756,15089733908562725388294),(757,1842027226665943074),(758,1053944579668443311),(760,65289853400915678606860424),(761,1769969632628015138),(762,869297544366358674),(763,30225396254380090575831068),(764,8117414135690185990232),(765,72846082657520857325502617),(766,846779546028261515),(768,1085492319867273425),(769,69822624243674542282121276),(771,136902151209135),(772,3350845),(773,126458199982199),(774,131957100691567),(775,3187015),(776,136905574113464),(777,1171478),(778,15052993570294320398402),(779,14942313105852063088706),(780,4353895502396998934550),(781,124804368777350),(782,22199143316502619494680201824625789747939314442385),(783,130307833077937),(784,1035908187906162790),(785,1099011914909302966),(786,576527277119471671),(788,1089951383434608754),(789,8966203116540420317386),(790,601709891823448838970495361158),(791,47834057613329),(793,1080944184179867760),(794,1116972981198831736),(795,1053922586415644778),(798,129207784259727),(799,128655075270710),(804,657604719695413264),(808,133056343752823),(816,53332220059677),(829,968389381894357081),(830,56523849801488973494083598),(834,1089998115900424375),(839,69520318997281091629735978),(845,106115221397649),(847,133051108515864),(848,1053948423730757738),(858,102266796204086),(861,1116992773347090489),(864,9150593984535890436142),(865,1094498968628002933),(866,9187564043776003080386),(867,70375254392861),(870,1058448728716075162),(890,106115489857681),(901,12953297049),(959,864786795631353905),(960,1090003616747094217),(961,508960089509019718),(962,15435964527),(963,121510599205058),(964,1094503917571096746),(965,136905372827856),(966,495422350444281873),(967,136905507086520),(968,9150621011627119288416),(969,9150621011629736509529),(970,483350),(971,136351925075990),(972,9150666047626010296409),(973,103366643826715),(974,9150593986187708997784),(975,101167351849095),(976,977399330331181209),(977,70376663924795),(978,102816619348115),(979,12282380438),(980,601697498747260694643942219914),(981,601697498931764164178862096518),(982,1121528813467697266),(983,544971292731129894),(984,6161744005855139651682),(985,15839617219),(986,100615380738099),(987,1058448728514674830),(988,4058747597217511890986),(989,824229107063062575),(990,828762948495417479),(991,114907555831896),(992,136904701657303),(993,576522879072927791),(994,1080949679992873053),(995,5838954551),(996,819734302320672794),(997,8596759265629327753304),(998,133056611958907),(999,136354878636151),(1000,133056611369071),(1001,483342),(1002,1121515618656944322),(1003,136353804632183),(1004,16175161570),(1005,136354878374007),(1006,481917598943272974),(1007,864791741755744320),(1008,8965991420966902775942),(1009,38690090871220856651710520),(1010,1062978716488294539),(1011,3691192334),(1012,725165861937872960),(1013,132506923630800),(1014,1044962122311065775),(1015,1121523864993988761),(1016,9187573055922724602068),(1017,103914385440826),(1018,4353895519991332724758),(1019,963850593868234838),(1020,132504104657056),(1021,1089999767046414422),(1022,1237006),(1023,864771402066083904),(1024,1008886590141939808),(1025,837749804301860987),(1026,1094477526137757862),(1027,123709890822338),(1028,136351656632398),(1029,963875885588340800),(1030,819735405792378934),(1031,9150548936445525671993),(1032,1040432131183337622),(1033,864795036599402524),(1034,963876435008340014),(1035,1117010367815278650),(1036,136905506881720),(1037,103366643826827),(1038,1058448729051627695),(1040,963870381050363954),(1041,1117025761380720704),(1042,1116998272918937664),(1043,1117015865104982112),(1044,963849490866233366),(1045,1085473625686343855),(1046,136905506963634),(1047,1094504467595583658),(1048,136905507012824),(1049,136355549544577),(1050,136355549806721),(1051,122105197422654854925770786),(1052,136354475802753),(1053,132506654916783),(1054,1117015865105063990),(1055,75264598438093461523185876),(1056,136903694680241),(1057,1044962120432017583),(1058,1040432130981970062),(1059,1089997560506671187),(1060,8929061886975671803965),(1061,9150422813660022513722),(1062,15503745190),(1063,783706608773414958),(1064,549505682912428097),(1065,80273610948686),(1066,8634085096041432768608),(1067,136904701329591),(1068,1117019166458519654),(1069,842269899086766219),(1070,106115422879897),(1071,837755302799138894),(1072,106114617491598),(1073,106115154436238),(1074,62129588264977),(1075,1035913683047768091),(1076,132505715417264),(1077,9150422813659485626426),(1078,4722911482202070384665),(1079,517946946456313882),(1080,128104917229738),(1081,117658213859350),(1082,4353949547791886106646),(1083,4058765624810899103782),(1084,2028448957264014187361744988487686),(1085,544971292731105297),(1086,1053944577050624047),(1087,55616491363022193669849224),(1088,4058576456033222402062),(1089,544983387358937113),(1090,614082944101267448821977718844),(1091,846779546028187787),(1092,73753441059932999191552022),(1093,103912439291960),(1094,579425459515887713322801913870),(1095,9150449851754151936057),(1096,132506923622593),(1097,8560329705974532849858),(1098,828762948562706567),(1099,4722911482202070376473),(1100,1053942373665038390),(1101,129207784136843),(1102,129207784038539),(1103,69520318997281091629744175),(1104,66524816007216),(1105,132506923581610),(1106,4353895502947090317359),(1107,1269911),(1108,96216797241383),(1109,576496490391207965),(1110,12483526678),(1111,1058448728581857422),(1112,133605428469948),(1113,1098999263947923512),(1114,134156593750236),(1115,644075223075119146),(1116,36876591447815424003498039),(1117,136355885498585),(1118,531455546046693401),(1119,545000429789265945),(1120,1008885487811026959),(1121,1121515617918664857),(1122,132504104698039),(1123,4464621029226963206169),(1124,96218408689806),(1125,14764843069),(1126,977391632407462054),(1127,117655663566870),(1128,103912439291952),(1129,8596759265629327523896),(1130,134155184119995),(1131,905332938857906342),(1132,5838954521),(1133,1080959577744744497),(1134,1080943079768596527),(1135,9039481123398356893752),(1136,106115422937248),(1137,83568722632727),(1138,38690090871222506590363704),(1139,16175169744),(1140,1103501219409182857),(1141,1121520016837673154),(1142,963849490866233359),(1143,522480784532529207),(1144,58337607564875981765623830),(1145,16712106200),(1146,604188189162989173466075062346),(1147,1080963973643952154),(1148,12953551008),(1149,1085491219483205826),(1150,580990743364321294),(1151,1094477526070509718),(1152,1094477526070542490),(1153,1085496717376848066),(1154,8486466091509342396455),(1155,1121529913986072764),(1156,4888595568657767060404891605811345),(1157,119311374540934),(1158,133603213631638),(1159,1089977225246589098),(1160,67624327675960),(1161,136905573982409),(1162,8154384215269987958920),(1163,12953542816),(1164,5838684185),(1165,1094498968359362743),(1166,8966180598543021744322),(1167,247614305056154502556540813318),(1168,127007620407462),(1169,1099011915513651410),(1170,47832715468825),(1171,70376663900239),(1172,66524816048184),(1173,549504033309442113),(1174,495439944778072081),(1175,132506990739649),(1176,102265050750998),(1177,1121528813870252208),(1178,9150620988538381877358),(1179,6174621755),(1180,8375353296349553287238),(1181,1013429226861772953),(1182,47834057793561),(1183,58830046748701),(1184,136902151200943),(1185,5301813265),(1186,128657893744736),(1187,70376663924843),(1188,576527830432210991),(1189,576527830633791591),(1190,8929066404872709161106),(1191,1099011914909311159),(1192,132506655146167),(1193,869295341517414447),(1194,15503999174),(1195,136904768684209),(1196,4353868498392762998809),(1197,1040428282691068039),(1198,8670987631525918793884),(1199,136905372819672),(1200,4353895520541424082966),(1201,237590),(1202,1058449279075721355),(1203,129757137608891),(1204,73449401725068867697614982),(1205,5838921754),(1206,7933054826979652026503),(1207,136905506873557),(1209,1116976276981882958),(1210,873801142584434822),(1211,66526963687497),(1212,9187577559523492823249),(1213,136351925075995),(1215,127008761061542),(1216,1094477526070608022),(1218,1094478076094898330),(1220,1117010365802012700),(1221,12282175623),(1222,869297544769020057),(1223,106115422724249),(1225,121509458231453),(1226,106115221397657),(1227,73450914385104509913620614),(1228,1099007516795838658),(1229,576527829895536727),(1230,102265051013167),(1231,1117023007769755754),(1232,4464643520833666621462),(1233,65427452133456),(1234,6825871834553210798184),(1235,4464621029227030569039),(1236,1013416031648415897),(1237,1117024663345487984),(1239,1121523865061171353),(1240,1089974476467519658),(1241,1067482318531788994),(1242,6174687291),(1243,116010826260627),(1244,517970587902730319),(1245,74962256289173873105682488),(1246,136901480038550),(1247,136904701657304),(1248,8855220860889174908988),(1249,100617193570454),(1251,8560329705974331408578),(1253,1013429226123526328),(1254,9664061455),(1255,136905507045596),(1256,12482887702),(1257,3691200537),(1258,8375371313497647243346),(1260,70376462598231),(1261,576527830231138359),(1262,75264598406567164418392216),(1263,544999334170386520),(1264,3691225113),(1265,47832514355250),(1266,4243233079294843084879),(1269,1121528814205984976),(1270,62128917282895),(1271,842273746773524627),(1272,1053968771004096598),(1273,133606502310101),(1274,576527830432440399),(1275,1094477525197996179),(1276,117661972979895),(1277,5301837841),(1278,12482633750),(1280,101167352135815),(1281,73449401725068868234485894),(1282,576522879072960529),(1283,1121530462130938039),(1284,134702188167317),(1285,53332220182593),(1286,576527829895405623),(1287,103366643630131),(1290,6936818042712114741386),(1291,8633918497494601515146),(1292,98414478458939),(1293,549497983914860570),(1294,5838921757),(1295,616563962999745065610640253010),(1296,1094498968627724434),(1297,576527830633791575),(1298,544988885588344857),(1299,1085496717980680366),(1300,8965959893569615552647),(1302,62127709175825),(1303,128105386918038),(1304,128654538793103),(1305,8892393607397863071800),(1306,1117019163908300858),(1307,136904768684215),(1308,136904701575351),(1309,127558852591655),(1310,1053945679448522926),(1312,576527830633791543),(1313,1171482),(1314,5838708761),(1315,4058765624810899111983),(1316,5838921742),(1317,132506990739623),(1318,7932924206094562181166),(1319,8892389116998885998786),(1320,101167352135857),(1321,6604483882421463040082),(1322,1094478076094660755),(1323,50583038287901),(1324,70376663965806),(1325,133055471313042),(1327,132506923376816),(1328,9150593986187239162008),(1329,134155184070813),(1330,1117025764669882573),(1331,1022435325195247754),(1332,7158129430352400441490),(1333,133056342990967),(1334,136355684073591),(1335,616564265231199967617458257975),(1336,136904701575321),(1337,1085484072389116098),(1338,1117025764602888380),(1339,8486367065094702366767),(1340,63227824889878),(1341,9150621006130567921774),(1342,576525631207882859),(1343,6752256010987801944112),(1344,1085497816552898754),(1345,576523981604839483),(1346,508965588275159110),(1347,66498742345056558871937164),(1350,4501537042520553046103),(1351,16711876821),(1352,5838675982),(1354,63227824889881),(1355,1116971880411979792),(1356,1117025758159495184),(1357,8966185097194175643860),(1360,1089950282312065105),(1361,133605831155925),(1362,1058449279075868826),(1363,136905574121665),(1364,9187577556774378152130),(1365,5301985306),(1366,5302083601),(1367,1062959476242874525),(1368,1117025764334338265),(1369,136904701575361),(1370,9187564039927376847042),(1371,576522879072960559),(1372,117269494144196338226946082),(1373,8929305058264664997967),(1374,1117025764601946224),(1375,8117414157133615882380),(1376,1094503917571219669),(1377,4543735175809403536546901261418632),(1378,119311374639250),(1379,127558852821167),(1380,132506654998704),(1381,1085463728604979342),(1382,73450914551754191149826242),(1383,127005405601962),(1385,1080990362393010288),(1386,237582),(1387,133056342974542),(1388,752161614132011022),(1389,8596714223584733315110),(1390,58639691477378641496760458),(1391,453136230334535913870138818642),(1392,8892389112597550809232),(1393,873796744135131270),(1394,8966135548799832473746),(1395,2028404386888390116771249403281414),(1396,1040432681274695830),(1397,8634085135073625366571),(1398,127008761372873),(1400,6272586602631016144947),(1401,614082944101267448821977718832),(1402,576527829022908442),(1403,1099001468609331356),(1404,12483256398),(1405,508942495712141337),(1406,8855256872091256479791),(1408,1040455773099180175),(1409,131953878589552),(1410,508942495175229454),(1411,132505111306416),(1412,8486511180284925698087),(1413,1121528813870399654),(1414,544971292999614493),(1415,36876591452328371157786674),(1416,1121528814205796553),(1417,62128917250127),(1418,5301985302),(1419,43434400669721),(1420,11745239175),(1421,48384350765111),(1422,5030631862444568748921137721253946),(1423,127008761110705),(1425,136905574121649),(1426,105557411618831),(1427,508965588275159054),(1428,7158183480145401471146),(1429,136355684122812),(1430,100066027552782),(1431,4516151380933638034257347990114923597803929606),(1432,1035945574924869696),(1433,1094503917638443174),(1434,12416573610),(1436,131951059804241),(1437,594269251760900024081905549337),(1438,9150593952648576835612),(1439,8892375602350840627376),(1440,4169459600052776476686),(1441,1035945572509343772),(1442,1008908581582118970),(1443,132506923630768),(1444,67704347399428008374435882),(1446,8929070911221920907410),(1447,1117021365884346474),(1448,1080969473349263407),(1449,819711762869313590),(1450,85771570864144),(1451,101716638163086),(1452,1058470169796796554),(1453,1058470170803527855),(1454,136902151110816),(1455,134156526633148),(1456,106115422879904),(1457,123709286932626),(1458,1040455770549117063),(1459,8375668589010365948038),(1460,1013426478418247825),(1461,130307766091985),(1462,96768768532615),(1463,100061397237774),(1464,1080949679992791095),(1465,1062964424447901884),(1466,136905573728423),(1467,127558852591801),(1468,123159598211216),(1469,132506990354608),(1470,8634116660276386717862),(1471,128655344214191),(1472,106115422945456),(1473,1121528814205984944),(1474,96768768688143),(1475,103366643605651),(1477,136902151200944),(1478,47832514355238),(1479,134156593750204),(1480,4501537041969656291378),(1481,64683139596477515767930928),(1482,16108044399),(1483,4243246590093725286470),(1484,1094503917571219657),(1485,136904701657263),(1486,576527830432489519),(1487,1040455770481934478),(1488,545000433682071611),(1489,136903694696631),(1490,963886882651439303),(1491,1121502422369714342),(1492,1117015867252736089),(1493,53331817357341),(1494,106115154313361),(1495,106115154436256),(1496,131955691233424),(1497,96768768655499),(1498,106115490054319),(1499,1089973376754573478),(1500,1089973376754573487),(1501,101167352111254),(1502,7969961814928219381895),(1503,8117414157133615890576),(1504,15637799054),(1505,4464643554371925901368),(1506,128658095595687),(1507,58639839069350577686372486),(1508,1117010364996706320),(1510,100059182391311),(1511,1067432284041068560),(1512,66526963761232),(1513,62126769504303),(1514,102264246067216),(1515,136905506619559),(1517,1099011914909589718),(1518,1062978719843827886),(1519,8929093428670436401312),(1520,1008885488952279121),(1521,549502382296875034),(1522,85772310077578),(1523,101167352135855),(1524,100617126535307),(1525,130302598029450),(1526,132503433502890),(1527,8265118742702674083991),(1529,1085496717578084539),(1531,8892389116999019921579),(1532,10470252679),(1534,4746470121423339370177796216602652),(1535,1089995916877168823),(1536,1094478076094898346),(1537,869298093987963025),(1538,1094477526137757831),(1539,544998782669103126),(1540,8634121186418619629703),(1541,106115422945455),(1542,136903694819512),(1543,16108011631),(1544,1121524414548639938),(1545,75263934283242612441890950),(1547,8670987630975357599883),(1548,968376736571383955),(1549,1040432681274720431),(1550,1040432681274704047),(1551,126458870489184),(1552,123708011577497),(1553,1121528813870309527),(1554,100617059246230),(1555,8855121765753380601943),(1556,1035927975088218151),(1557,8855401009271444209752),(1558,495422350444249105),(1559,136905507012792),(1560,486447588594638895),(1561,123152483745867),(1562,15435948079),(1563,136904701427887),(1564,58830046748731),(1565,106115422896298),(1567,837731659608162362),(1569,117657945169943),(1570,8633913996085943459883),(1571,66526963794000),(1572,4543804506497560939118584090755216),(1573,517946396499173414),(1574,136905506914492),(1576,963872585039691799),(1577,117659959230487),(1578,8633895942106760265742),(1579,1040438179503988911),(1581,9150674997644418801715),(1582,1035930178541183023),(1583,495439394686681135),(1584,463918595677175855),(1585,15705358447),(1586,32439284244505),(1587,97318524502158),(1588,576496490458308633),(1589,126456320450662),(1590,968380582781444234),(1591,123151745146895),(1592,1040455773166362759),(1593,123615100178949695544107023),(1594,3154296849),(1595,123157785346062),(1596,133055269232695),(1598,6825840304956765904921),(1599,15704383535),(1601,936836693155233932),(1602,869298093920878737),(1603,1013416031648342161),(1604,106115490046127),(1605,1099011913835569335),(1606,1116988926331936888),(1607,463918595744325646),(1608,96768768458887),(1609,6715299452101279096879),(1610,3154329617),(1611,8375573975480476172391),(1612,1171515),(1613,601697498894834647785387901073),(1614,553978492321456153),(1615,75264635291046463315312792),(1616,136905372598417),(1617,1080963972637327414),(1618,1058442681200550027),(1619,1121530462734844057),(1620,1121529913650503855),(1621,64684468167423723425685638),(1622,100617059180686),(1623,96768768655375),(1624,106114684526745),(1625,100617059221646),(1626,106114617417881),(1627,770182610516664346),(1630,601709890642780653209114591366),(1631,9150548930944343949422),(1633,1053912689468366915),(1635,8929088871188228734998),(1636,132506923622576),(1637,9039449596551362306104),(1638,544997681681260569),(1639,1121529913046384852),(1640,486447588930183215),(1641,4464621029226963279897),(1642,123151745245231),(1643,64684246648837509428469798),(1644,4501523500931586908202),(1645,128655746359360),(1646,16242262139),(1647,16241352782),(1648,8892285516613189861533),(1649,8855256894083166756911),(1650,55616380669045303061651592),(1651,53330676514872),(1652,968376736504135827),(1653,2028448957264014187373290934427658),(1654,123157785346095),(1655,105565599522880),(1656,128657893843040),(1657,133056611442766),(1658,8633940984700238037018),(1659,837753097467387918),(1660,15905710127),(1662,15704481870),(1663,12483518599),(1664,16107036719),(1665,9150404794861318774800),(1666,8892371099301103337666),(1667,132505111437488),(1668,136351925100664),(1669,73148867577753135123136622),(1670,132503433502859),(1672,105563585773582),(1673,126456320352314),(1674,131951865233435),(1675,9150639005139001606187),(1677,101716570980494),(1678,136903694819511),(1679,544757697290689817830759743628),(1680,1094498968694833299),(1682,1089998118584795319),(1683,4243246591743059877958),(1684,9150404799263593209904),(1685,752164363649351735),(1686,1080980472493310064),(1687,133603750527158),(1688,534854175943384603354314457224),(1689,132506923581644),(1691,131957099716687),(1693,136354877857870),(1694,9150666047626010173532),(1696,74961665777177539824697440),(1699,43434400489489),(1700,3959873561),(1701,128655746261056),(1702,126456723005504),(1704,136905372663991),(1705,1117019164310954048),(1706,1116971880478793754),(1707,126456051982414),(1708,1117024664419229808),(1711,65289927079803932852248712),(1712,8966135548799832473751),(1716,14429905049),(1721,131954281291873),(1724,136355549028430),(1725,1117024664687747178),(1726,136354475286606),(1727,74962034901235487602073643),(1728,9150233649832362909775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2004060 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc2205c0cf02b5 0x30dc2228ae90052 0x1b942408a39052a 0xff61fe802f00b6) (w 0x10ca40fc1811759 0xf9c1ea43fd87fa 0xf9e2648a7e87ab 0x139451c890b09a5)) (q (w 0xab440e84b08867 0x95a264cae9037a 0x1c4a1fec3fd0902 0x1b942e282ff0426) (w 0x134e1fe875d00b6 0x25c61fe81eb00b9 0xbb24bec0830e85 0x19dc4be816b01fa))) (q (q (w 0x171417f871312e2 0xff43ae805b0dca 0x1df42c582ec92e3 0x1b942e282ff0e26) (w 0x11b4246458b80b6 0x2e045dc49838732 0x1b942e282ff005e 0x8741fe875d00b6)) (q (w 0x1d742e282ff005e 0x16c372829107fa 0x315c53649878e26 0xbfc0178731130e) (w 0x16c37285c50e26 0x1b924c3c3fd0eba 0x18a24c8c05b0342 0x9d43cf89ad81e2)))) (q (q (q (w 0x19444c882091766 0x1cc402d86e5026a 0x26461ce8a0a826b 0x21024d6c0f31359) (w 0x261c09a89910836 0x21063a183fd0eba 0x1de4113840b0cb1 0x2eec09a87431082)) (q (w 0x1b9414a805b0dca 0x3442f4413580b6 0x102e0de8bb8844f 0x211403787fd15d1) (w 0x16c372813514da 0x29b40d78205037a 0x210602d86e5026a 0x212427f832b155d))) (q (q (w 0x71426484b11086 0x210412b8731055a 0x9e42e282e90592 0x4d453681af04ea) (w 0x21264c3805b0dca 0x26b40ea840b1765 0x95c0d788411092 0x16c372813514da)) (q (w 0xc00480f6826b 0x4d44b886ca9083 0x25c616286fc9093 0x2a61f080a910f1) (w 0x5ac09a897d0d95 0x6457343e1819e 0x7e40fb80ab0092 0x126127816b02d2))))) (q (q (q (q (w 0x93e1fe89a30eb9 0x17a4313835506d5 0x72c0fd8019025e 0x1bf40f682c50eea) (w 0x1734357872f0596 0x93c1cb85310b92 0x261c107820d0106 0x1b2c58a80ab023e)) (q (w 0x17da1b5c2c9026a 0x2ac09485e70242 0xaa44b84121962a 0x48400c81fb0396) (w 0xb241b588371572 0x1abc397876705d2 0x83c04185cd0b8a 0x1b2c58a811f130e))) (q (q (w 0x2a0200cc743026a 0x1cc4535854106b2 0xa2c0698b2e8243 0x185c30283d70242) (w 0x1cbc3b388370be6 0x16c37285cd0d5e 0x1b2c107820d07c2 0x261c13c80ab026a)) (q (w 0x48602e86768157 0x2c5400c80ab050a 0x20c5508397130e 0xe641cd81350d96) (w 0xff43ae824f0e86 0x4d4365808302d2 0x12417540198e86 0x1cbc3b3804985da)))) (q (q (q (w 0x261c2e685c50d5e 0x4d436580ab8106 0xf7a00cc0190e86 0x29b2094c9eb0a26) (w 0x7ee02d86e51aa2 0x1b92107c0190836 0x1d742c5805b0252 0x4a609a86cb07fa)) (q (w 0x6a4270829308a1 0x24cc3be842f0cee 0x84432c83fd0eba 0x8344c381350d96) (w 0x1b9410780190252 0x10bc090405b80b6 0x15c408141218efa 0xff43ae81210253))) (q (q (w 0x84432c80430836 0x4d436580191092 0x7ec398805b130e 0x12200cc0190836) (w 0x134c055405b8106 0x643bc87430d96 0x2ae2e78019826a 0x1d0a090c5d10b9d)) (q (w 0x43c064405b80b6 0x1340b0815f07de 0x43e09c8009058a 0x5f409ac93b093d) (w 0x23c66484ae83f7 0x1de428981ed075a 0x83410882130cb2 0x148c495420f99ba)))))) (q (q (q (q (q (w 0xa2e20d87be849f 0xaa62e983eb0ef9 0x68413883af04e9 0x2344389436b83ae) (w 0xdac106821d0bfa 0x1cc440e81a1166a 0x14a466e81d70b86 0x1cbc3b3805a87af)) (q (w 0x1b2c2e585c30d5e 0x1b2c2e187bb041e 0x83c024405b87ae 0x170c357872f0ece) (w 0x1d0c04183df8b96 0x26a21f0c3d70d96 0x24f4365428f851e 0xa3c33b874307ae))) (q (q (w 0x14a41f0871305b6 0x16c3ae84810ea2 0x124468e880680b7 0xf5e03a8394851f) (w 0xf8611e80b5058d 0x21b21f7c3a10699 0xc7c20343fd8aca 0x10ce0d48432880f)) (q (w 0x1702228c7bb0e11 0x2572269c08f08ea 0x32f22c5cb59110e 0x135444f45e792ea) (w 0x168c1a2844d081e 0x6f42b8802f00ba 0x2aa410681b50442 0x20e42e384eb0a7e)))) (q (q (q (w 0x17de3848d730e06 0xd1413a805d17dd 0x35440da82210ae2 0x17dc29f8aa9052a) (w 0x35cc381883909d6 0x1c246b9878b0e12 0x1e2c41c45f79072 0x17dc2ed85d90eb6)) (q (w 0x168c1a2844c8c0b 0x14fc11081bd00ba 0x2c5c36d461789d6 0x19b439c841104ea) (w 0xbc02e85a30c2e 0x6d411081bd0ae2 0x1c84275853f1552 0x18142ed85d90eb6))) (q (q (w 0x11ea2fbc8390bee 0x1d5a23dc06f0106 0x101418f832309aa 0x3640db841b0b8a) (w 0x14d42cf82950db6 0x230c33687d50e8e 0x17643ad851912f2 0x20e42fb87210e12)) (q (w 0x351c36d46058e72 0x21a46a884730cda 0x10c18e864f0e72 0x20e430f86050ae2) (w 0x1d6c28985190e42 0x18162fb87090bb2 0x185e2758b230a85 0x1c84313c8c308e5))))) (q (q (q (q (w 0x1dc54887468eeb 0xbc2d1864f0872 0x8840de822d063a 0x13ac30b85430ae2) (w 0x1dd433686050e42 0x1c242ec875b0a32 0x10e639c88390bee 0x36418e83e31111)) (q (w 0xa5447986d110d2 0x30bc2b58279037a 0x13ac38185190b8a 0x20e46b985db0bee) (w 0x2a5438940d98872 0x176c383842101b2 0x56c32240d98872 0xc742a183b307c7))) (q (q (w 0x1b442b881bd01aa 0x1c1451b859d0b46 0x189c33380d90faa 0x176c28c870309d6) (w 0x20e42fb84391ae6 0x108627586c481b3 0x108621084911569 0x56c3228b6902ed)) (q (w 0x15c4522868308f2 0x35c382870311e6 0x5de06c84810e0e 0x30c46178b7f0d6d) (w 0x12cc38784e506aa 0x143428b87f305ba 0x273c2b58c4d070a 0x10fc5228683198e)))) (q (q (q (w 0x5dc20d849111d6 0x1204383870301ae 0x19120bbc0d90e0a 0x1fa40be868313f6) (w 0x145c281836f093e 0xc745cb84a30e1e 0x13bc38984af100e 0x2cc4547856b09b2)) (q (w 0x29c447985a30e1a 0x5dc3338449053e 0x120438184850b8e 0x29ca0bbc0d90e0a) (w 0x10e618b831b0752 0x1c4a2edc4e3149d 0x12842ed89f3151a 0x170c2898439011e))) (q (q (w 0x120438387030b8a 0x17de0bb883301b2 0x170c4e3841d0e19 0x1c1c1e387030b8a) (w 0x349a20ec0d90902 0x1364270870d1662 0x15bc38984b1083a 0x36424085c70632)) (q (w 0x17dc38781771066 0xc7c1eb441d8aca 0x6fc116834f0c8a 0xd542e384ed167e) (w 0x1c142b285f70e1e 0x5dc419841d11f6 0x23ec53980d90e06 0x20cc38180d9083a))))))) (q (q (q (q (q (q (w 0x49440943d782ee 0x23d4389441d8262 0x107423383c1078e 0x16fc286870f06aa) (w 0x170c1eb85bb116a 0x1c1424087070b8e 0xf5e0bb883301b2 0xbc322807702d1)) (q (w 0x150c0928221045a 0x201c249868309da 0x1c1438183d708f2 0xf5e0bb883301b2) (w 0x191433380771521 0x884116893b005e 0x1c0c29e85430a32 0x20cc38284810e0e))) (q (q (w 0x3641eb849702ee 0x26e4551871280ef 0x1c3453981ed0966 0x1dc27084ed0382) (w 0x20cc1eb841b092e 0x1204383870302ee 0x152a03bc0d90e0a 0x163a0bbc5c50b86)) (q (w 0xf1c0bb836d0946 0x1084003871d0e52 0xf5e24084eb0f5a 0xc642518d050ee1) (w 0xf1c258857302ee 0x1d4c39a85650a8e 0x201452486e68bef 0xbc4e687dd0dfe)))) (q (q (q (w 0x6d411081bd045a 0xc742768b3f041a 0x267c2fb877d0ade 0x144c1eb87350ea6) (w 0x17642ea84810a32 0x17de2df85650b82 0x128c3b684e5138d 0x1dcc258831702ee)) (q (w 0x1de41e3872d0a36 0x170c50f41778e9e 0x1fd43b646058b8a 0x28dc37180e30c0a) (w 0x145c4758d2d09de 0x15c43bc83c702ee 0x1cb43a0874f189a 0x16fc2b285f71066))) (q (q (w 0x176424085c50b82 0x181606c847900ee 0x2e8c20d8449184d 0x15ac3bc88ef0dc6) (w 0x19d2313c6fb0aca 0x189c47984491232 0x176441986fb0262 0x364240808100ee)) (q (w 0x185c24b88f28c4f 0x38c62d82688d8b 0x6845e286e70c46 0xbc11080eb0332) (w 0x267c3a283551862 0x1dd628685c50d8a 0x1dd437f86ed0841 0x2042ec88b50b76))))) (q (q (q (q (w 0x1dc2ea86270902 0x125c4ab477581b2 0x1e2e275853d0a7e 0xed46aa47ad8b6a) (w 0x17540e085410f7f 0x2edc47786e68fbb 0x6d40de856f0efa 0x1f7429e853f11f6)) (q (w 0x1cd43a286ff0262 0x1dd42b285b50f5a 0x181416e80810c4e 0x11e403b85d50902) (w 0x156c3be460581b2 0x13d41e083c70942 0x884017462788ce 0x13b404185430eeb))) (q (q (w 0x17dc403849302d2 0x17de2ea87450e6a 0x1df63a287bf11cd 0xd542e385c30c4d) (w 0x1df4286899f0b6a 0x1d4c3a281250bee 0x17642ea84810d32 0xd542e18be28bab)) (q (w 0x17542da86c48bef 0x189e06c80770c0a 0x1dc302878b0ba9 0x18da313c62701b2) (w 0x1c64269858f13ca 0x1c005800d0e3a 0x14f440384af09b2 0x17042498b1113d6)))) (q (q (q (w 0x1ca22c7c5470902 0x1364274880713ca 0x144c24885b30b3a 0x17de09285f689d3) (w 0x144c2df856507ad 0xf5e2ea83f10b1e 0x40c3b585f70d21 0xf5c24885b309d2)) (q (w 0x17541f8858f0a26 0x120438e84208207 0xfc638c842087af 0x175431383d70206) (w 0x40e302807701b2 0x11241ebca450ce9 0x13a6240874f11e6 0x23da0bbc51702ed))) (q (q (w 0x34b447584ef146e 0x15942b8856b02ee 0x12043a7872d09d2 0xec14b811a82ef) (w 0x19d4371865702fa 0x291450e8943019e 0xeac24f403b82ce 0x195c4038d2d02fa)) (q (w 0x29144a1803b0cea 0x140c3b9403b8e5a 0x152c1a883550942 0xf1c2e285c308ce) (w 0x13a62b2856b0ef2 0x16ec23884910075 0x1d043a7817709d2 0x40c68a86951066)))))) (q (q (q (q (q (w 0x176406c84810c0a 0xdc41b0403b80ee 0x36626e836c80ef 0x223a081c8a10cb5) (w 0x1ecc39441778d76 0x137647d89ea86c3 0xb12274c36d138d 0x257c258454b88ee)) (q (w 0x163e2758831137e 0x13722eac3970721 0xec2e744dd8252 0x1b6c634866c8bef) (w 0x2dca302c03b0e12 0x23a313c5130f66 0x173a35dc50306de 0xec2c78d511aae))) (q (q (w 0x1dac4af8c628ed7 0x12b4679476b8b1e 0x1cf23b5c76b12be 0x1c123becd011336) (w 0x281c13c87ad85da 0x6436b856d0b42 0x173c2bf858700fa 0x1c64680849716d2)) (q (w 0x7323dfc4810e6e 0x256c19841cd852a 0x340460786bd09aa 0x16fc44587048fbb) (w 0x16a43a1856f11aa 0x6f43ee85cf15f2 0x124c13c81c5036e 0x120403e8bb10632)))) (q (q (q (w 0x2f4c01747dd9af2 0x1c1404a82090fd3 0x1c1204ac2fd0392 0x254114821f0fd2) (w 0x1f745d887410936 0x4942f88688812b 0x38c44181670cd2 0x84c35e81a10dae)) (q (w 0x1c140dc819905da 0x126c04a81b505fa 0x1d1439b8741092e 0x2563ee8d790902) (w 0x16a42f188050e85 0x8a43df870515f2 0x19a23f4cd79041a 0x1c1401c87f38512))) (q (q (w 0xba3fac2fd0392 0x126c3fa821f0fd2 0x322c3a147e98e8a 0xfd457c87f58b52) (w 0xbc08e877d07d2 0xa240d481a10cd2 0x6d417e87050bc6 0x126c04a87e90372)) (q (w 0x2ec42408737092e 0x2563ee8d790e8a 0xfd44e887f50f7d 0xbc08e821307d2) (w 0x9d40cd8669019e 0x1d0438c85e30512 0x6ec6bc87451762 0x71c0e082fd0e0a))))) (q (q (q (q (w 0x126c24b87dd012a 0x66c0378b6e87d3 0xfa43e186bd0412 0x6ec0e082fd0e0a) (w 0x1c6424d87dd012a 0x35e424087370e82 0xfa60eb809a812b 0xfd64e3833d0999)) (q (w 0xde41b784870845 0x6945b489210776 0x2e5460786bd012a 0x173a1b7c7191a02) (w 0x29643a143bb95f2 0x1df667e85ce890f 0xdbc6bc84870956 0x1df23dfc48100fa))) (q (q (w 0x120403e836f1af2 0x1f762f182ec8f87 0xa43bf870507ce 0xcc45b482fd16ca) (w 0x255404a81c105ca 0x12043df83f5068e 0x126c6bc87410e32 0x27340248704868f)) (q (w 0x162c13c802f05f2 0xe142b285b50b22 0x1aec3a1809516d2 0x173c57c8cfd0b52) (w 0x1a8c38b873b0e32 0x126c6bc848100fa 0xd1c39e84db06de 0x2da21f3c7450e82)))) (q (q (q (w 0x1c641538095812a 0x2d641dd459187ce 0x120403e87c3194a 0xf9c106836f1af2) (w 0x184a3bfc5910d7a 0xa64146820918a6 0x86438282fd036e 0x164435e877f0c96)) (q (w 0x126c24083e7041a 0x75c4e843e78e82 0x2ebc6108b3518a6 0x12cc24d82fd0902) (w 0x66a2c8c34707ce 0xbb413c85e30f62 0x1c642c887050432 0xdbc6bc848100fa))) (q (q (w 0x1d041a3873d09b6 0x192c1f384a10e8a 0x20143ee87048b23 0x6640eb8b35084e) (w 0x8342e784bf15f2 0x120403e87190b22 0x1cf426d836f1af2 0x12cc25087450e82)) (q (w 0x12fe1a383e7095e 0x30a447f80cf18e9 0x252c0fc8af90332 0x12fc01782a7139a) (w 0x1cf41b78d790c96 0xd1c1f384af0e8a 0x173a04ac719012a 0x2d82153c48100fa)))))))) (q (q (q (q (q (q (q (w 0x325c2cb43478302 0x1af40eb8ca5040a 0x33f41a387050426 0x1d1426d82a715f2) (w 0xdbe106848100fa 0x84c35e81d7159d 0x2be467e83470e0a 0x120403e85cf041a)) (q (w 0x28a1b7c36f0e7a 0x2eb40e18c530c26 0x1eb424081810a2a 0x1d0404a836f04f2) (w 0x60417e43e79af2 0x24742388a9a897f 0x134a2c8c4ab0902 0x145c1b985630572))) (q (q (w 0x2b345608955174a 0x12ac2c8849f1732 0x2be467e85a90e86 0x35e438c8481054e) (w 0xbb21b9c73d012a 0xdcc0be84d38fe6 0x1d141f384bf0e0a 0xdce3a08d7906de)) (q (w 0x6040be84d30e09 0x127c0e0889287cf 0x120467e84ab0b22 0x120403e85cf0e32) (w 0x1f424380951af2 0xf9c39e8d790902 0x1d146bc874106de 0x2914334437386e6)))) (q (q (q (w 0x11e440386890c3a 0x120439b87190922 0xb6c1758704890f 0x106c2fc44bf8592) (w 0x2bc33444d3893e 0x1a240e38a45038a 0x124423c8471090e 0x16a43a184bf09a6)) (q (w 0xdcc25d85cf15f2 0x1cdc3a0836f07ce 0x35e4240807d0e8a 0x7cc36b436f812a) (w 0x33c06b80e30cd2 0xdce2f1870483e7 0xf9e6458a0d0dad 0x17841418a3b1719))) (q (q (w 0x121e3a286690dae 0x1cf225fc2dd1309 0x246c2b284ab13be 0xa0c1fe44d39916) (w 0xff63a286690dae 0x28822f0c35d0a0d 0x7cc3a145e3826e 0xa9c2fccaf90b52)) (q (w 0x120403e87370806 0x173c2fc8166854f 0x120403e87370bf3 0x1dfe0b98689024a) (w 0x127a3d6ca1d0dad 0xa9e153841b0efe 0x11e434481250bf1 0x17e6240807d0e6e))))) (q (q (q (q (w 0x1dfe3a288a10dad 0x39a153c5f9054d 0x1eb4645823f0b6e 0x1d0c1e084790d12) (w 0x35e404a82a7078e 0x30a073c4810e6e 0x17c0a3814b04a6 0x1c42ee891f0bde)) (q (w 0xcdc56a89d1002a 0x1c6423c88070d12 0xf0c35187170e76 0x11a424087370792) (w 0x192c07386ef0262 0x2541b78669054e 0x1f41dd405f9af2 0x1df2038c4811af2))) (q (q (w 0x1f416e85c10a2e 0x127c38c893b0902 0x7cc0b340c382e6 0x1c40618689024a) (w 0xa9c1e3874300be 0x35e424087370cd2 0x134c1fe405f812a 0x179c2b7800507a6)) (q (w 0x1d0c23c82dd0b7e 0x1cdc38c8cfd0b52 0x234a038c4810e8a 0x12fc36b84870506) (w 0x301c2028743063e 0x1a240388167023e 0x109406b89d1148a 0x1cdc3a0805f01f6)))) (q (q (q (w 0x35e4240807d0e8a 0x165c0d28c1680bf 0x2b7a038c1d70956 0x2c042508613019e) (w 0xf1c0eb8845035e 0xd7c57840958e6e 0x1bc58084a11722 0x75c3a1807d0f6e)) (q (w 0x30e39b86d701c6 0x303c68081a50d79 0x1c43a180950186 0x2e542e5848100fa) (w 0x17c68086bd181e 0x12043e3873680e3 0x2565808b9e80fb 0x1c4377807d0dad))) (q (q (w 0x2ba4149866880fb 0x1f43ca80cf01ae 0x303c35e80710dde 0x120439b805f1a02) (w 0x1c614a8c1a80bf 0x8c403882370dad 0xf1c2bf84a10aa2 0x17c5cd87370e86)) (q (w 0x1c624086ef15f2 0x1f62bf80e310e9 0x1bba061c9190cd1 0x39e240873711de) (w 0x39c2b280e50b41 0x38c240873700be 0x120439b8bb90dae 0xa6c01d40e58e86)))))) (q (q (q (q (q (w 0x3940a3c5cf01f7 0x17c3a080710f0a 0x1cdc3a1857f15f2 0x30a403e40718902) (w 0x1124061407d8dae 0x4c402f807d1746 0x120439b87430dde 0x1a1403ec071005e)) (q (w 0x39c2b286108187 0x1d0c02f80c30dae 0xbc680814700fa 0x1cdc3a1857f00e2) (w 0x1c657c805f0902 0x19a203ec0fb00bd 0x25ac48c86d7052e 0x4c402f84810e6e))) (q (q (w 0x246439b40c38dde 0x39637781310902 0x394334856b194d 0x1c6061807100be) (w 0x1cf42c187850b9d 0x1d04061c4810e6e 0x39e4cc88ea81cb 0x1c6467e856b1062)) (q (w 0x39403e8c2e828f 0x168a072c05f028e 0xb6c14d814b9396 0x35c33441f38076) (w 0x94e20d844914f2 0x1d0c2d481f30185 0x1c402f874101ca 0x13342508a6e8187)))) (q (q (q (w 0xa5c36b80e3080e 0xf1c2bf85a90892 0x39624087370e86 0x1d0c2bf84070999) (w 0x15fc2b289d50e6e 0x16720f9c7370e86 0x19a406b81f304a6 0x1d0c2d483c701ca)) (q (w 0x30c02f84810e6e 0x210c05e8ac481cb 0x100436b831f1916 0x2f620d87371636) (w 0x2e5405e83c107cd 0x1664334808501ae 0x120439b8449088a 0x17c0a380c300e2))) (q (q (w 0x39441880e500fa 0x30bc3a1407d80be 0x1cdc03e85a304a6 0x139403ec05f0902) (w 0xbf401d40bd80be 0x2f43c285cf0382 0x2f603e84990e82 0x1cf436b84c71009)) (q (w 0x2062061c5830b0e 0x1f4061805f017a 0x2f6240873700e2 0x33f42b580e71031) (w 0x10fc41f40c38e32 0x30c05e88190902 0x168205ec07d00be 0x24ac38240c381ce))))) (q (q (q (q (w 0x13940e087851702 0x16a424087370afe 0x1c403e80bd0e86 0x1f40e2874100be) (w 0x5b41fd839480bf 0x1f6446839080e3 0xb6c2c5830f084d 0x18ec317865c817b)) (q (w 0x2b3a072c18102fe 0x46a073c1d70442 0x8408a4147837a 0xc405280a302a2) (w 0x54623d816a8063 0x185a0f9c2d90589 0x94e2b588310516 0x9fc2d184490cd5))) (q (q (w 0x120c27282ed04f2 0x1b643eb860b0b8a 0xa9e01283308517 0xa6c36c8c2f18f1) (w 0xa2c19bc7070fae 0xa2e3eb860b09ca 0x26fa1afc05d0899 0xdbe272871d1126)) (q (w 0x1c1a1c8c4e51061 0x1cdc5ae874f04ba 0x139438e8499167e 0x1d3c109833684bb) (w 0x83412e835f10d2 0xa2c017839109ca 0x182c3eb86d918f2 0x84c129874e84bb)))) (q (q (q (w 0x15b43a38aa70e0e 0x17141c8825d087e 0x139414586d918f2 0x976017860b0fae) (w 0x824012890b1061 0x32a45cd8bc5186e 0x1f5c30584e504ba 0xa2c10686d918f2)) (q (w 0xcfc1538d1a84bb 0x69461b8831185e 0x2adc383428b89ca 0xa2c35f82db0076) (w 0xdba145c0170592 0xa2c29889070956 0xcde12e85ce8517 0x16b43a6851d0241))) (q (q (w 0xa2c12e874d0ea6 0xb940368b808243 0x4cc383406d8956 0xa2c3a986d900da) (w 0x1b635f80170242 0x4ce0d2897f159d 0x484255806d03ae 0x203c04d406d802e)) (q (w 0x109c04dc03b0e0e 0x5c38e81d70a12 0x1c1c01d8af28243 0x8740de825f0517) (w 0x332c3a9425f841a 0xb6c5c5827916be 0x14c412e80171702 0x14c446f8b5e867f))))))) (q (q (q (q (q (q (w 0x1d4c40784db1116 0xcfc383803b04ba 0x1b43a5812104be 0x2cd45eb8204867f) (w 0x15ac4168b5f0572 0x1c1c10c828a86df 0x97c1b7833e8517 0x48600b85310242)) (q (w 0x8740e08c2f0515 0x75c10f864d166a 0x5c03681210966 0x109c5eb809a84bf) (w 0x97c10281b70e3a 0x5c09084b303ae 0x5d4439409b80da 0x97e041805e8243))) (q (q (w 0xa2e1d385d70d8d 0x5ec3458c5312c5 0x5c11482fd05ea 0x263456a868a85eb) (w 0x23b400b816b18a6 0x5aa17ac2f50d7e 0x1745c9433f98a6 0x1221b7c6d90e8e)) (q (w 0x1a943a4836f04be 0x148c29886bf0e36 0xbd438382130076 0x2f4c35f425f8d7e) (w 0x1bd217ac25f04f2 0x5c17a870705b6 0x97c14c8c530242 0x1afa090c2f50e0e)))) (q (q (q (w 0xa64629436f9052 0x1c1c12f812106de 0x29643a8412185ea 0x48404d875084bf) (w 0x9742908a5885eb 0x14742e7436f8076 0x1cda1ddc74d0ff6 0x1eda17ac2f506de)) (q (w 0xcda1b7c16900de 0xcde3a685a70a3a 0x4842e889410ea5 0xbd419b83c3802e) (w 0x5ec13c8cd6866f 0x1b641118c8505ee 0xf2617a812104ba 0x181c17b8c7d0ea5))) (q (q (w 0x1a2c65a866b043a 0x1d2c1e4864d0516 0xcdc090875100da 0xbd400b82db05ea) (w 0xbd416d80168517 0x47c5078268866f 0x1d1c0bf8c5302ce 0x97417a83370516)) (q (w 0xcdc47c80170db2 0x26c090426985ea 0xa2e08f8a428137 0x9a40eb809b121d) (w 0x26e00b812105ea 0x7ac0eb88150409 0x26c0cc80170242 0x8744d282f684d3))))) (q (q (q (q (w 0x1d4c2b285d109b6 0x14c412e882d16be 0x9a403684b30e96 0x874101406d8242) (w 0x5c090806d057a 0x1b6145809b0332 0x97403683c30775 0x22f4335406d84d2)) (q (w 0x87417b82790532 0xb0c118825d0db2 0xb6c00b812100da 0x14744a3406d802e) (w 0x9a6036803b04ba 0x70461788d11361 0x1b4383803b037a 0x5c0eb8205041a))) (q (q (w 0x9a43a6809b0332 0x203c1f4409b8242 0x1c1c134874d0136 0x5c090806d0076) (w 0x75c451406d8e3a 0x19340ad87368137 0xb6c11282fb0302 0x174c21a874718a6)) (q (w 0x5c036874f0076 0x134419e82a68243 0x13840d28ac90412 0x9744fa873684d3) (w 0x1d3c04d87fb0e9a 0x486090801700da 0xec12e89f10b9d 0x2e6c036874f0b4a)))) (q (q (q (w 0x26c3fd81210ea6 0x26e036874f002e 0x26c25880e7095d 0x26e036874f002e) (w 0x4862d282db1655 0x193217ac2811251 0x97412f433790f6 0x26c35f87370a5e)) (q (w 0x2402b8b4c84bf 0x2cac4d8851303c2 0x97c01d85a505b6 0x1b43a780170136) (w 0x1d1c5d48bd08137 0x1274458425f8ea6 0x150c1cb825f167e 0xa6417d85a50e3a))) (q (q (w 0xb6c11582f7038a 0x1b43a780170136 0xec493873684bf 0x88459481d70e9a) (w 0x97c00b825d0e3a 0x185a00bc06d0e9e 0x1d1a1ddc8f30f0e 0x1c74275842104a6)) (q (w 0xec04d88850076 0x1d3c164825f0e0e 0xcda00bc01700da 0x94e38e8a330086) (w 0x83419bc0430a85 0x13b443d82ed0c9a 0x94c28c83c3863a 0x15ac2b78753101e)))))) (q (q (q (q (q (w 0x1b43a786d90e3a 0x97c383803b0136 0xf0a129c0170d7e 0x16f42df837d0e3a) (w 0x2b24482437d8d7e 0x22841cb820d04c6 0x1d1c2af8231091a 0x11a41be847107ca)) (q (w 0x1d4a1bec6bf0b7e 0xdf21ddc71d0776 0x222c2df83bb0502 0x26c12f803b0e0e) (w 0x1b6412e806d0e9e 0x9e43c7880e84bb 0x1b43a7825304ba 0x5e00b825f0136))) (q (q (w 0x1ee2036c0430a89 0x2484153409b8a5a 0x94e5e2883b0412 0x2b41ec804710f1) (w 0x5457a8a57126e 0xce4091816702d2 0x1c4a00ac48d0916 0x5dc17440ad8b52)) (q (w 0x97617185f68247 0x97e1d183a50bc9 0x88c10481b705f9 0x1d404186570d92) (w 0x88e02f806f0076 0x60432b807500bd 0x23e2111c03b0446 0xdf601d833985be)))) (q (q (q (w 0x88c1be8d1502d1 0xe8e1eb869486fb 0x165a1bec37d0eb5 0x88c0b443a58956) (w 0xec1be81791a2a 0xd5449642238eb6 0x7f60fe82be86fb 0x87415fc28d0335)) (q (w 0x9621ddc72d0342 0x2eec0d082790076 0x29f212cc3bb0e22 0x9640eb8773172a) (w 0x2af41dd803b0ef2 0x2eec14a81a111fe 0x33c3098d1a84b3 0x9c4136c25904da))) (q (q (w 0xbac38843bb8342 0x814106821d0076 0x96416483bb04de 0x82c02883ae8777) (w 0xeec16082c504de 0xeee12c83af8e5a 0x9b460d860d0b9d 0xeec01d82b903ae)) (q (w 0x14ec259891a8787 0x7540eb8805035e 0x2af443183c28793 0x9b41e487790b4e) (w 0xeec0eb877304b2 0x8040ff819a8787 0xeec136872d0786 0x9b41008adc8787))))) (q (q (q (q (w 0xf5e12c872d03aa 0x87458f860d0bed 0x169c2588abd0412 0x96413683c90ef2) (w 0xeec1eb81d70ee6 0x18cc0fe85f687af 0xf5c0d781ad0c1a 0x169c55e81d50786)) (q (w 0x96413683c90ef2 0x6b61dd81d70ee6 0x30141e483e10c65 0x342c0fec26d04b2) (w 0x3c407986328777 0xeee5ca83ba81e3 0x75c1f083b70c65 0xec1dd43b784b2))) (q (q (w 0x3c43a7857f076e 0x3c60fe877904b2 0x9643968ae317cd 0xae410141fd84da) (w 0x84138821d0c0e 0x9b412c81fd004e 0x2c3a078c0f1035a 0x7541d741ad8b4e)) (q (w 0x1ba2078c25901e2 0x1ce20fec6ff0502 0x68415f420380b2 0x1e7c5f48649001a) (w 0x96610e828d10c6 0x9b65d988950c91 0x191401d88d10bf9 0x9c411e826d041a)))) (q (q (q (w 0x194453e42bf8342 0xdac42186550c1a 0x1924003802901e6 0x9b411081c1057e) (w 0x201413a823d0cb2 0x9b60d0803b04e2 0x318c32c8a9914f9 0xec5b688ff0992)) (q (w 0x222c65542bf8caa 0xafc3248ce913de 0xa540de81d503ae 0x191413c8293166a) (w 0x68412c826d0076 0x9b6481895e84b3 0xc0c18384f50e4d 0xebe2be8018857f))) (q (q (w 0x24421dbc3c108cd 0x35413f81670556 0xb744b28cdc8557 0x7043f543bb8a52) (w 0x16a41ef43c383da 0x2b21ebccdf0106 0x14a428983d70242 0x337c2d48abb19ba)) (q (w 0x81c0da87b68243 0x2c5401743d783ae 0x1b9405e80e307b3 0x12043a88cdf00b6) (w 0x1b921efc52919ba 0x12043a8805b1492 0x18f21f2ccdf0106 0xbac1068acf095e))))))))) (q (q (q (q (q (q (q (q (w 0x75c4d882c907ae 0x2b402d83e50d96 0x337429485c307be 0xeec1b589b080b7) (w 0x2cd456a869705ba 0x14a466e81d70e62 0xdac03783d686d7 0x337a1b5c52919ba)) (q (w 0xbc10780490106 0x1abc2e585c306d6 0x10a2107c7670e5e 0x19640b4816718e6) (w 0x1a5c0b881750d3e 0x123c22c846d08de 0x1cbc35785c3091a 0x23e402d875d0ece))) (q (q (w 0x14a410780ad05b6 0xdae1ce8cde82e3 0x1de402d875d02e2 0x337410780ad17e6) (w 0x4843ae40ad8a52 0x2b4017846900b6 0x7b41b587788243 0x337402d875d072e)) (q (w 0x16c3ae85c3091a 0x1962056c0ad08d2 0x1de40b883a7043e 0x16c3ae81210442) (w 0x12bc5ac405b815a 0x75c10f8087159e 0x24c08b40ad87ae 0x11dc33e40938232)))) (q (q (q (w 0x108a090c2130b96 0x2c520b8c441088e 0x16a402d420f819e 0xdae2ec8a0480b7) (w 0xd7a1d3c06f0ff9 0x214a1afc4111826 0x8f4067884f162a 0x128c0e080dc8777)) (q (w 0x2d6c10486370b4e 0x213431083af0776 0x186c137826b0462 0x3c185823f0c52) (w 0x173a06ec3a7047a 0x1944306830b80b6 0x12c458f803b0442 0x8fc3db889510c2))) (q (q (w 0x374079879f04de 0x23040b543bb84d6 0x27340b543df85fe 0x2e040e0814a87cb) (w 0xf6402f414b85b6 0x37400380cf0842 0x21543ab43bb8776 0xeec079848287b3)) (q (w 0x15fc00c40dd81ba 0xc2e01d830a81e7 0xeee6a884110ca1 0x195432c81ad0ca5) (w 0x1ce116816b00e6 0x10428c83ad0a89 0x7241a5810b11d2 0xbc1dd80728083))))) (q (q (q (q (w 0x167c2b280410442 0x8fc11884eb1aa2 0x2c001826f019e 0x12c4585826b01ba) (w 0x522020c26f047e 0x141c257835d1206 0x1040ed88a30a26 0x9ac06e800b047e)) (q (w 0x1f5446180f68083 0x3de18d835e80e7 0x42e0928bfd0d2d 0x59c08581250d21) (w 0x258442384028217 0x16c56b810a835b 0x754137820a8217 0xbc067861301ba))) (q (q (w 0x58402e80c884df 0xd762d184ef1326 0xd74039847d021d 0xb140268b5f0ae2) (w 0x2c00189650272 0x1cc18b80f686bb 0x1a42039c00b0006 0x173c1d7824b0622)) (q (w 0x29402d810b00b2 0x2e0401d805d030a 0xe0451c81c1038e 0x7ac067823f0462) (w 0x1594020826f1a02 0x9ac2d18b6b0b42 0x7ac1ae80730a36 0x8f406e804104de)))) (q (q (q (w 0x145c608404184d6 0x168c00585c10082 0x7ac03985a10ae2 0x9ac11e80dd04de) (w 0x3de2eb82fe8083 0xf920c2c8a70589 0x13bc0e3831d122a 0x1040c280530382)) (q (w 0x1cc2d085a30ae2 0x37400580cf047a 0x10613781eb04d6 0x322029c41709ad) (w 0x1340b0815f02e6 0x42a039c139058a 0x12c42408433162a 0x33c11f823103b6))) (q (q (w 0x1cc2b2826f0006 0x37402085bf0ae2 0x3032039c185047a 0x1040398807088a) (w 0x10613580dd0016 0x1ce52d83d50b41 0x33c58a89630d11 0x10602082dd04de)) (q (w 0x37659c8be10eb5 0x29e2085c6510bed 0x1b2c52686bf0d82 0x29d441a896507be) (w 0x8a406780410306 0x17417c82f708b6 0xb6c644828d118a 0x3dc4274185847e)))))) (q (q (q (q (q (w 0x206c5c386331002 0x28040d082db0b4a 0x6141488ba704e6 0x213c4a986348497) (w 0x92c40d8b871002 0xb6c0c28a0104e6 0xa340c282710342 0x66c3d981e2830b)) (q (w 0x6841468bb3040a 0x66a125c185043a 0x6841468bb908ae 0x212a135c5b5043a) (w 0x30fa137cbd10fa6 0x3222188c6fb1096 0x92e0c2824b04d6 0x1d62135c3550ba9))) (q (q (w 0xdc5db435d869a 0x24943464037836a 0xd7e379866d0e8e 0xbfc2eb83a30e9d) (w 0xbc13a841106be 0xb7c5d1824b00ba 0x6142d2803705ee 0x30ac1f5435f8522)) (q (w 0x1d721d1c2ff0bae 0xe8c3368747152a 0x2e8c20d85a5005e 0xe8e125805d030a) (w 0x1f343ae83d90a99 0x129c3a043ad830a 0xebc1d643bb8df6 0x8c41dd80f70eae)))) (q (q (q (w 0x2f741d184110f4e 0x2f5c2b285b517fe 0xdc17b835f16ea 0xbc2d28ba310ae) (w 0x3de14881850496 0x3dc41a82ff19d9 0xd7e0c2824b005e 0x6143798cd5005d)) (q (w 0xd445a43a38496 0x10c5ff856f0906 0x60c11581ed144e 0x1fe402e88c505be) (w 0xbfc2e98735051a 0x92c0c2802f0746 0x35f21d6c35f01ee 0x11bc1d687771872))) (q (q (w 0x1bfc46282df0d32 0xd7c1d182ff0ba6 0x92c0c2802f01ee 0x35fc2e986f281ef) (w 0x16946be41859a2e 0xbfe44c8a2c8497 0x123a1afc55504ed 0x144c37d43a392e6)) (q (w 0xebe0db82f6875b 0x79c2918c2d0c85 0x207c41a41e78df6 0xf7e64a802e87ab) (w 0x1fe4610817910bd 0x8ac07b84810e6e 0xfa602f80f687cf 0x35c39b43e787ce))))) (q (q (q (q (w 0x10413a43eb8cd2 0xfa416d88c48083 0xa447f43e787ce 0x8c51440298056) (w 0xfa666687448047 0x4821fdc4e3167d 0x10413841218106 0x1dcc03686548083)) (q (w 0x1b639482130422 0x1021fec5c30c49 0x9ca0d3c1a7052a 0x8e440244018792) (w 0xb242e184058352 0x2882203c70f19ba 0x244868421882a 0x101c66e84b3142e))) (q (q (w 0x1b417544078576 0x6f40e285b50ade 0x246c25981a9100a 0x170c38784071916) (w 0xb6c01782c919ba 0x101e2e1823880db 0xf8425984211235 0x101c40282730352)) (q (w 0x337403682db0e1e 0x684402406d8592 0xaec59a806d19ba 0xba4387427380da) (w 0x24041e48279051a 0xb240368273121a 0x1d32036ccdd0b86 0xa4c1bf86731232)))) (q (q (q (w 0x6c439484010342 0x1b44c2811f1802 0x16b40368a3d19ba 0xaa401d406d87e6) (w 0x9ce07b803a8363 0x1daa154c56b0ab5 0x169401d43c98b4a 0x100601a8bda87c3)) (q (w 0xea125c24b0075 0x14bc62f43d587aa 0x10861398450880f 0x1372212c5211681) (w 0xdb41fa443381b2 0xc60b7803087eb 0x5c221ac5850c31 0x34041e641718892))) (q (q (w 0x114618c8908879b 0x9a222cc5d90c05 0x171c11a42698442 0x116e6a6868e846b) (w 0x311a1a9c03b06a5 0xec2454487873e 0x12fe01a861c893b 0x131e171803b05d5)) (q (w 0x114221cc3150871 0xc5c27843b38766 0x13261748cda88a3 0x782268c4e50965) (w 0x16b439444d3843a 0x138e5e18cf089bb 0xb2277c06f1191 0xb740a2408d811a))))))) (q (q (q (q (q (q (w 0x18fc1f98a1d0d26 0x14420a2c5ad00da 0x12cc2b183f307a2 0x98c0f7819f0976) (w 0x17242f9823b0bfe 0x1b40a280170a8e 0x5a406d80df19ba 0xb2416982d502ce)) (q (w 0x50c2e182e905da 0x18fc2e485c3096a 0x32ba0cfc06d161a 0x61c08d41ef841a) (w 0x11ec104821f037e 0x174265816900de 0x35420c82670902 0x12cc67e8167019e))) (q (q (w 0x33740a280170ac6 0x1b431f814305c6 0x14420cfc19f0836 0xba41f981430592) (w 0x5c0cf83d10b86 0x50e66e806d028a 0x63c0c587af0d39 0x18fa0a1c06d0286)) (q (w 0x50c0c5c06d0502 0x63e2d686928287 0x337416e8b670ac5 0x4e4161419f87e6) (w 0x5c0cf83d10c6e 0xb7466e806d028a 0x22420f413987e6 0xde4018419f8b5a)))) (q (q (q (w 0x7a44a1831d0caa 0xcc0cf802d065a 0x106c217826701da 0x16b439485c91786) (w 0x33c2018ccfd0346 0x16fc2b280310902 0xf3c0f082c30b82 0x33740368145002e)) (q (w 0xc1f982dd0316 0x50c0c785ad0272 0x63c1f982dd0582 0x51400b80350286) (w 0x2172018c06d19ba 0xb6c161805709a6 0x18fa02bc3f31876 0x15c133806d13a6))) (q (q (w 0x1322018c03119b6 0xfcc2e182c905b6 0x11f457b405784f2 0x1f5421b8057189a) (w 0x12cc2728831185e 0xbc4416856b061e 0x51400b83cf0062 0xfcc3cd8cdd00da)) (q (w 0x13945bb8c2e8063 0xbc40fa826680af 0x5c66e828104fe 0x336c036863f028a) (w 0xba41f9803105b6 0xb6c66d82c90b86 0x88a018c3f30062 0x174432b41399b02))))) (q (q (q (q (w 0x39434541438cb6 0x18ea072c48102f2 0x51631c864d148a 0x1d4072cad501c9) (w 0x5e40bf83e7028a 0x51607b84810302 0xfca0c5cad904e1 0xba036c06d047e)) (q (w 0x5144e6819f975e 0x1fe20f4c145175a 0x51447041f5828a 0x88c0a28bde8447) (w 0x98e1a887888477 0x9fe3268aad0de1 0xf9a11dc28d0475 0xa3611183f31292))) (q (q (w 0x50c09c837d1af5 0x5145d6413987aa 0x15e443287768287 0x26ac0a1827f1792) (w 0x7d42428139051a 0x14bc07b84810446 0x72c131413987ce 0x2f2410a878d145a)) (q (w 0x7d43e789ab0286 0xf9c29780f70902 0x2b5209cc1390476 0x2e84340414383d2) (w 0x7d40a186990d2a 0x4e41f3852f0446 0xce209cc145033e 0x1bfa09cc139028a)))) (q (q (q (w 0xda0a1c6fb0ba2 0xba01bc1390522 0x15ac20641458342 0x67e09c8291176e) (w 0xbc4e687d303cd 0x6040cf81990342 0x4e414882fd1702 0xdc0da8040833f)) (q (w 0x3dc09c8291033e 0x3de619892c806f 0xda0cfc1810649 0x1ca201bc1390b4a) (w 0x193a09cc6ed0b5e 0x3de3ac873901ee 0xd7a0f3cc5d0b9d 0xf5a0f4c2ad036e))) (q (q (w 0x69426b41f5913a 0x85649184ab0826 0x303a0fac1f516b1 0xbc01a8215116a) (w 0x2db433d42238a5e 0x22c2a98bd1004a 0xe5c35d80431782 0x8841e18b470fca)) (q (w 0x12043ab85130ade 0x14ac3b88c0f0e4a 0x8ee111852f005e 0x19d2131c4e1158d) (w 0x2cc0498231117e 0x104c319808b0ac6 0x2ecc3718417081e 0x7045e0819b09ae)))))) (q (q (q (q (q (w 0x173456381a505ca 0x1cb4297802f18e2 0x12ac131877b0a42 0x14bc01785210476) (w 0x24c2b582228127 0x1f841e7831c8127 0xcbc0758bb30a32 0x20ec0d2853f0656)) (q (w 0x1ca4111c4e10442 0xbc0498b9518c6 0x318a049c52f0a4e 0x2e5404987190446) (w 0x32da11dcc7f005e 0x2f045a342638592 0x1bbc64c822104ff 0x2d1a146c0930476))) (q (q (w 0xa340eb822110e2 0x98c417428d8476 0x1bbc13e81310b82 0x172c01a81f5034a) (w 0x85425580930e32 0x24e11d828d181e 0x30d468084ab0fb1 0x24e11d8093005e)) (q (w 0x8562cb889b0589 0x46211dc0f50831 0x7c012802b1a36 0x2ca200fc0ed0832) (w 0x98e0ea85fd036a 0x50409e804b02c5 0x199414486fe8097 0x10bc4128bc2851b)))) (q (q (q (w 0x213410d4291944a 0xb4e0d28ac70382 0x14642708a4b099d 0xcac18e8d3d05ab) (w 0xc9c24089550612 0xc962178b1285c7 0x99c178858919fa 0x18b4576831c84cf)) (q (w 0x2904651435f864e 0x2c5c3a2437d885e 0x19d21eac37d0dce 0xf9e3398669150a) (w 0x1a64206c2dd12d1 0xf54017837d08de 0x99c4aa831f07ce 0x8fc0498481106a))) (q (q (w 0x152416a831c86fb 0xb8c193835f06fa 0xc34184837685ab 0xc9c24082d50626) (w 0x1f04121823f01ea 0xb54169805c85ab 0x75409942d38902 0x1204169880100ba)) (q (w 0x209c4d042d58486 0x19b406a87c10ebe 0x120416986db05aa 0xb4e1ad823f0462) (w 0x255216ac3630705 0xb4c171c5630826 0xd6e09886ee85a7 0x135a1afc1311435))))) (q (q (q (q (w 0xf4420982450352 0x9d21b1c2e305a6 0x14e17281a900a6 0xbc6a083d507cd) (w 0x20d41f981e30266 0xdf62d882b086ef 0x72c1be83110de5 0x13842e082c9105e)) (q (w 0x71c08c837704fa 0x15ac697823109c2 0x71e26b831f099e 0xbc188c9cd03bd) (w 0x103c0e281c686fb 0xd424084cf09ae 0x2dc05980090126 0xb8c169805315ca))) (q (q (w 0x292a05bc3630ab6 0x152418e851909c2 0xc7c1d28376838f 0x694266805d03ba) (w 0x15ac05b81c70376 0x156c19380930902 0x14c57280091a5e 0x19d2029c2d306c6)) (q (w 0x2de37186fb1a92 0x1b6c3368d490de5 0x282469080ca838f 0xb8e1ce80b685a7) (w 0x158a1b1c89b0281 0x270a1bbc3d10486 0x1440a043a5836a 0xf566a486688283)))) (q (q (q (w 0xf9e00280090115 0x2ce06480b31a41 0x32636b89d30cd1 0x107e0a9814d0f55) (w 0x249c2e9835f0dfd 0xcdc1f3443787e6 0xcde110820710e2 0x12162d788cb19a1)) (q (w 0x199436784a90dfd 0xcdc02e802f090a 0x2b94118800903c6 0x34bc21b83c10ac6) (w 0x35f42e744378fb6 0x10de3ed83f3086e 0xd5c3ca897719d5 0x26d4233846b08da))) (q (q (w 0x4c435587630e4e 0x240f1833686af 0xd5c1e08ae503c7 0x1ddc254867300ba) (w 0x10dc39f86e10df2 0xd42408d2f07e6 0xedc57243378126 0x21da0f1cd2f03c6)) (q (w 0xd540f1802f1612 0x1ce43ac86f30262 0xc9c0498481066e 0x14c311856b07e6) (w 0x2734137879683c7 0x17409c804301ee 0x33c1188397005e 0x6ec0e2827504e2)))))))) (q (q (q (q (q (q (w 0x17042a0853f0592 0x27343e98a3481ef 0x102420983b30b9e 0x16d422b855b063a) (w 0x1464017827307e6 0xc9c02985ed01ee 0x4e624080350126 0x9be18e80431a0d)) (q (w 0xd44e68c4903bd 0xcde240805d006e 0x9bc392894b0e69 0x3dc28c8139066e) (w 0x17b402e802f0166 0x14c1938093006a 0x78c240827307e6 0x33c1f2802e81ef))) (q (q (w 0x3dc1d28221045a 0x244c26f40f783c6 0xc9c01a80f70ad6 0x1fc41d2813881ef) (w 0x188c2df8409082a 0xd407b85650ab6 0x84c52340f7864e 0x356451a8d3b169e)) (q (w 0x1dec51286748273 0x108409c824f0eb6 0x354a0f1c03707e6 0x17b410685cf05d6) (w 0x9cc1f981e3005e 0x4e42e741e3806e 0xe942f6802f0842 0x4e601b827307e6)))) (q (q (q (w 0x87c0c48bbf1159 0x33c4fe802f0bda 0xd40f182c90272 0x120407b80530126) (w 0xc9c6b480b3006e 0x6262048ba28273 0x358209cc1390552 0x20d449a41e3882a)) (q (w 0x24c1f98053049f 0x3dc24086230ad6 0x1e4429b40f78272 0x1f6c41a875b0ebe) (w 0x7f60fe86ce8273 0x1b8c38882810ef5 0x1cf4472874484df 0x1a24237801484e7))) (q (q (w 0x9cc13c8373132a 0x2be43a289df12e6 0x1ce439e86ef0e82 0x1f6c38b873b0d46) (w 0x72c2214015906a 0xbdc16485b50a0a 0x123a139c05d043a 0x9cc17186c7167a)) (q (w 0x188c2b28015106a 0x9ce240805301ee 0x106c425817b022d 0xe742438bd10c86) (w 0xb4c13986fb168a 0x159400a81e3064e 0x5ee24080530c46 0x27342b3824d03cd))))) (q (q (q (q (w 0xbdc106821d005e 0x20d43ed82df0d36 0x9cc0bd86fe83c7 0x14c049848103c6) (w 0x231c06a879682f7 0x2dc2b08c6b0d6a 0x5ec13c8299049e 0x5ee240809300a6)) (q (w 0x20d40a785b1049d 0x79e3d186fa829f 0x9363ed8cef0b9d 0x93414086b50b9d) (w 0x16c412e424d8fb6 0x7f4126871504e7 0x159441a87db029e 0x14c049817b0c46))) (q (q (w 0x1454327414f8902 0x4e4141866d1286 0x1d6c3af813111ca 0x53c3ab86db0de6) (w 0x1f6c2408835002a 0x56311856500a6 0x4e603780cf1965 0x33543e98795005e)) (q (w 0x212c3f1414f8de6 0x1e8c37d86e9051a 0x2c4a0bdc037106a 0x5ec39e876d0f26) (w 0x1e4c247417b829e 0x356469d8577073a 0x53e41a814f02f6 0x1f4a0bdccb3005d)))) (q (q (q (w 0x129c01787970272 0x35a40a787450dfe 0x24c00a84810fb2 0x5607b87d900a6) (w 0x5415481890a11 0x1024479401581ee 0x19e207bc56b0552 0x1b9c3bd871515f6)) (q (w 0x1b4445e8666829f 0x1740bb82e90313 0x1f6c2ae823103ea 0xb2402980f7129e) (w 0xd446a85bf0076 0x622126c481002a 0x339c0ac418999ce 0x120401d81770c0a))) (q (q (w 0x45c01c818682b3 0x56402e8b350232 0xb7415c80cb049a 0x16fc46a87db0592) (w 0xd4240855d129e 0x541bb8053064e 0x29a208bc41501ee 0xb1c09d805118ce)) (q (w 0x454044818682b3 0x3c0d18033005a 0xc9c169815903aa 0x1054186801506ee) (w 0x17408b85570826 0x290c016424d8902 0x68c019811f05c7 0x93416e89690586)))))) (w 0x1742098415061a 0x45c2ab80150902 0x49b 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(10,133605831139514),(11,14362787926),(12,16241320050),(13,63225945612343),(15,65289927304993809825431687),(17,1094477526070321287),(20,1094484123408851079),(23,1425454),(24,15704932475),(26,16309264599),(27,1581239),(29,1572993),(32,1121499123901980838),(33,1085484072456175761),(34,508960088569380911),(36,2596420806301637351269552212951054),(37,66497856892333821424468114),(39,74962256289213459215269944),(41,133606166773975),(43,136905507004614),(44,8855491120848356245583),(45,1982587),(46,15033811097),(47,16107970638),(48,544997684231815238),(54,133606367748219),(56,33248670146713332513718286),(57,1121529362283692178),(59,14832722058),(62,70730646913560511880224782),(64,117660630597718),(66,8966176093294126874824),(70,59848248285541806252294279),(71,129758144512204),(73,16309215343),(74,1040455773099253926),(76,66498631687124958158471313),(77,463901001410535466),(83,74962034712074406977085519),(84,16617236399593237087901235419493253126),(85,1089941486756053102),(86,1090000314990715025),(87,65289816507427531120648328),(89,8966135551550356127893),(91,1080966177365360752),(93,123615100178949695544115210),(94,129205569806511),(97,9187577556224152453304),(100,100065759313946),(108,136905372786883),(110,131956428898385),(112,126456051982451),(114,1013416029835616270),(115,1085496718316232879),(117,1053944579198673062),(120,1080966727188471920),(121,16241320023),(123,136905506963671),(125,16711622785),(129,9150233614644098236432),(131,8633940988001188962368),(132,544994385294123063),(133,8929260077250348269678),(135,8117544776917985763467),(139,9003105606939023433939),(144,56523849661879036393562159),(145,74960485185570016955211836),(148,1121528813870317781),(150,14351864157160289263626),(153,127008761045162),(154,68010194857576208979460249),(156,100617058181135),(158,12483526811),(159,544983388030165042),(160,102264984453263),(161,1117024661466521658),(162,12282290222),(163,7969790664947769983112),(164,1121528813870317752),(165,1121520015226921144),(167,74962256118053583631351855),(168,101715966287894),(170,96768767647783),(171,136355683680375),(172,58639802135330034694717586),(173,5301780497),(178,851243555451494426),(184,8929282601297477386393),(187,1116998272919207993),(189,100615381434414),(194,74962034901242087692312619),(196,475423986818720167682787180594),(197,55617340012305129765462030),(199,128653330440220),(200,132503634911407),(203,1819509228529090594),(205,7158165463547868733606),(207,1085491218207932561),(211,136901748514951),(214,73148498120432111843926038),(216,133049564938337),(217,136355146301551),(227,1008908583327432800),(230,1121502972125511855),(239,12483526670),(241,41210936217157393499374095046242705518),(242,1094503917571088582),(243,8855274895287939629166),(244,9039999097833140969622),(246,132506923434160),(247,96218407903247),(248,61026184060954),(249,869297543829495962),(250,129207784399023),(253,68010194857576208979402897),(254,9150449853955188408377),(257,1080992568462934112),(263,10134085679),(266,1058470169864003754),(269,601697498894834647785387901062),(273,73451135926201571194978479),(275,123615100178949695544049670),(281,1085497265589026992),(282,4501505506876257329178),(284,101713416036412),(285,534855084482612888824553029766),(293,132506184589390),(294,73450582442805770254287001),(295,74962256289213461228896366),(297,596757829619418945139095503023),(298,1121528813870391501),(299,136355683942519),(300,842273747377455120),(301,62126769537071),(302,67078129041473),(303,117269494288329120636485649),(304,6752197448794919886874),(305,873801694353678475),(307,9150666053123568525409),(308,1085494518957654191),(309,941312802441256974),(310,1121528814138654914),(311,9150666030035837517881),(313,64878568546363),(317,544988885588303920),(318,74055672636498179599646886),(319,1085496714625147022),(323,8744815161657947283634),(325,1269903),(326,9150422813657874776121),(327,1121520017106026679),(328,5030513005691289278166831859171353),(334,123157785739360),(338,100617126535310),(339,117661167575183),(340,136905506963666),(341,553978492254347289),(342,127008761127095),(343,8966176092743229956249),(351,1053909390396850243),(360,72846488535422377852641425),(361,74055672586947587306913941),(362,71335257424395898367082634),(369,7305658333199625936922),(370,15503999161),(371,74960116115567355575631920),(375,1094498417932353582),(376,136355146326136),(377,1085496716235915452),(378,66524816048183),(383,8633895943755960598545),(389,133053792829550),(392,102265051545647),(402,544997683829006361),(403,133605831139541),(404,12027736550504451858438),(408,117661167575174),(409,126457260597382),(410,126458200121478),(412,12953321629),(415,117659959230478),(416,128108541304966),(417,7416487435122425118868),(418,136903225057464),(419,1013416031581241489),(422,495454788252196878),(425,9150449851752139046976),(428,1085494517279621265),(429,12482887707),(430,70730425084249569537679374),(431,549497983914860603),(432,15839289450),(433,1058470169729523858),(437,62126769537041),(438,15571148995),(439,1058448728514674714),(441,1116998272918601785),(442,13624279181),(443,1094498968694907027),(445,53198639723788536736989320),(446,102266259603600),(447,64986920965243517535568010),(450,1099011914909532372),(451,100617059385494),(452,1013431426757615810),(453,67625804259353),(456,136905507004632),(465,9150269678078552309838),(466,12282372246),(467,1237135),(470,1067482316786237498),(471,106115489988775),(473,72845750544066088493662353),(477,131953878499375),(478,131956429430928),(479,53330676482096),(481,16175161552),(484,136905372663886),(485,136355683164238),(486,1080969473349247018),(487,133605092925618),(489,117661972979858),(490,83568118685751),(491,129205167054990),(492,8634112177563386011744),(494,864776896872423488),(495,11677155345),(496,16712081537),(497,864770298594459670),(498,9664061462),(499,9866182799),(500,9150094010203146412057),(501,117657945358359),(502,119309226336310),(503,4169459615446543245326),(504,136905372737614),(505,15704998011),(506,1044962122311319761),(509,8892344070006086582448),(510,554009278982619191),(512,134156727894237),(514,73450766779624520398938172),(515,43435675926575),(517,1089973376687415471),(518,8965991420966634496134),(526,105565800366107),(527,601697498894816625139333111942),(528,1008911881928704047),(529,74962330098708305973674178),(530,508950193299922958),(531,1058452578013503663),(532,123314123386405014953541657),(537,9187564045975429062872),(538,463901001544753174),(540,16175079629),(552,1117024664621465805),(553,576525629999734809),(554,8855491099955487432747),(555,16376553667),(556,8523269560994420498492),(557,8486367065094702358570),(558,9187573050975391776947),(559,8966171565502290649262),(560,67706967170390784600113296),(569,136905372663961),(571,1269774),(573,101715966287887),(575,96768432914478),(580,8633923006042299809963),(590,105559626580056),(594,1121523314298642585),(595,5302083631),(598,16712098008),(599,16242229475),(600,16242262243),(601,15705358563),(603,132504909906065),(607,2709856361877761168782390677248236135935844497),(611,4362567728),(616,136904903041251),(622,15705071739),(625,579423642769900430453006598200),(627,8264825944947099623471),(628,1044962122311319752),(631,96218408689679),(635,355820107844632593),(638,127005875183766),(647,1121530463339176129),(648,846779546229506194),(650,12953264273),(655,8855473063568490938479),(665,8855491068070053412943),(677,103366643761166),(679,14942159963120948363279),(688,102264782938136),(692,1675405039931916340),(708,131957099815024),(711,136905372786904),(712,8966176092743968465090),(714,74962256072982949050122319),(722,16712081601),(749,8892389113149722820802),(750,14351864145614343323654),(751,36876480744838482845556778),(752,1062978718434410635),(753,73450582433783175621877915),(754,14315123807345938333762),(755,73450914385105060206190726),(756,15089733908562725388294),(757,1842027226665943074),(758,1053944579668443311),(760,65289853400915678606860424),(762,869297544366358674),(763,105561304514670),(765,72846082657520857325502617),(766,846779546028261515),(768,1085492319867273425),(770,8265006136216093720636),(771,136902151209135),(772,3350845),(775,3187015),(778,15052993570294320398402),(781,124804368777350),(783,130307833077937),(784,1035908187906162790),(787,1085496716839944380),(789,8966203116540420317386),(794,1116972981198831736),(795,1053922586415644778),(799,128655075270710),(804,657604719695413264),(808,133056343752823),(816,53332220059677),(834,1089998115900424375),(848,1053948423730757738),(858,102266796204086),(861,129758144512209),(865,1094498968628002933),(866,136905574195425),(870,1058448728716075162),(901,12953297049),(954,16174686254),(959,1116992768381034544),(960,1090003616747094217),(961,508960089509019718),(965,136905372827873),(969,9150621011629736509529),(970,483350),(972,9150666047626010296409),(974,9150593986187708997784),(975,101167351849095),(976,977399330331181209),(978,102816619348115),(979,12282380438),(980,601697498747260694643942219914),(983,544971292731129894),(985,15839617219),(986,100615380738099),(987,1058448728514674830),(989,824229107063062575),(990,828762948495417479),(994,1080949679992873053),(996,819734302320672794),(997,8596759265629327753304),(999,136354878636151),(1000,133056611369071),(1001,483342),(1002,1121515618656944322),(1003,136353804632183),(1004,16175161570),(1005,136354878374007),(1007,864791741755744320),(1008,8965991420966902775942),(1010,1062978716488294539),(1011,3691192334),(1014,1044962122311065775),(1015,1121523864993988761),(1019,963850593868234838),(1022,1237006),(1023,864771402066083904),(1024,1008886590141939808),(1025,837749804301860987),(1026,1094477526137757862),(1027,123709890822338),(1028,136351656632398),(1029,963875885588340800),(1030,819735405792378934),(1032,1040432131183337622),(1035,1117010367815278650),(1037,103366643826827),(1038,1058448729051627695),(1040,963870381050363954),(1041,1117025761380720704),(1043,1117015865104982112),(1045,1085473625686343855),(1046,136905506963634),(1050,136355549806721),(1054,1117015865105063990),(1056,117657945956491),(1057,1044962120432017583),(1064,549505682912428097),(1065,80273610948686),(1067,136904701329591),(1068,1117019166458519654),(1069,842269899086766219),(1072,106114617491598),(1075,1035913683047768091),(1076,132505715417264),(1077,9150422813659485626426),(1079,517946946456313882),(1080,128104917229738),(1086,1053944577050624047),(1087,55616491363022193669849224),(1088,4058576456033222402062),(1091,846779546028187787),(1096,132506923622593),(1099,4722911482202070376473),(1104,66524816007216),(1105,132506923581610),(1106,4353895502947090317359),(1108,96216797241383),(1109,576496490391207965),(1110,12483526678),(1111,1058448728581857422),(1113,1098999263947923512),(1114,134156593750236),(1115,644075223075119146),(1116,36876591447815424003498039),(1117,136355885498585),(1118,531455546046693401),(1119,545000429789265945),(1121,1121515617918664857),(1123,4464621029226963206169),(1126,977391632407462054),(1127,117655663566870),(1130,134155184119995),(1131,905332938857906342),(1132,5838954521),(1133,1080959577744744497),(1134,1080943079768596527),(1137,83568722632727),(1138,38690090871222506590363704),(1139,16175169744),(1141,1121520016837673154),(1143,522480784532529207),(1144,58337607564875981765623830),(1145,16712106200),(1148,12953551008),(1149,1085491219483205826),(1150,580990743364321294),(1151,1094477526070509718),(1153,1085496717376848066),(1155,1121529913986072764),(1158,133603213631638),(1161,136905573982409),(1163,12953542816),(1164,5838684185),(1165,1094498968359362743),(1167,247614305056154502556540813318),(1168,127007620407462),(1170,47832715468825),(1171,70376663900239),(1175,132506990739649),(1176,102265050750998),(1177,1121528813870252208),(1179,6174621755),(1180,8375353296349553287238),(1181,1013429226861772953),(1182,47834057793561),(1183,58830046748701),(1185,5301813265),(1186,128657893744736),(1188,576527830432210991),(1190,8929066404872709161106),(1192,132506655146167),(1194,15503999174),(1196,4353868498392762998809),(1197,1040428282691068039),(1203,129757137608891),(1205,5838921754),(1206,7933054826979652026503),(1207,136905506873557),(1209,1116976276981882958),(1211,66526963687497),(1213,136351925075995),(1216,1094477526070608022),(1217,70375254384717),(1218,1094478076094898330),(1220,1117010365802012700),(1221,12282175623),(1223,106115422724249),(1225,121509458231453),(1227,73450914385104509913620614),(1230,102265051013167),(1235,4464621029227030569039),(1237,1117024663345487984),(1239,1121523865061171353),(1240,1089974476467519658),(1241,1067482318531788994),(1243,116010826260627),(1244,517970587902730319),(1245,74962256289173873105682488),(1246,136901480038550),(1247,136904701657304),(1248,8855220860889174908988),(1254,9664061455),(1255,136905507045596),(1260,70376462598231),(1261,576527830231138359),(1262,75264598406567164418392216),(1263,544999334170386520),(1264,3691225113),(1265,47832514355250),(1269,1121528814205984976),(1270,62128917282895),(1273,133606502310101),(1275,1094477525197996179),(1276,117661972979895),(1278,12482633750),(1281,73449401725068868234485894),(1285,53332220182593),(1286,576527829895405623),(1290,6936818042712114741386),(1292,98414478458939),(1294,5838921757),(1296,1094498968627724434),(1297,576527830633791575),(1298,544988885588344857),(1299,1085496717980680366),(1303,128105386918038),(1304,128654538793103),(1307,136904768684215),(1310,1053945679448522926),(1319,8892389116998885998786),(1320,101167352135857),(1321,6604483882421463040082),(1322,1094478076094660755),(1327,132506923376816),(1328,9150593986187239162008),(1329,134155184070813),(1330,1117025764669882573),(1331,1022435325195247754),(1334,136355684073591),(1336,136904701575321),(1337,1085484072389116098),(1338,1117025764602888380),(1339,8486367065094702366767),(1340,63227824889878),(1341,9150621006130567921774),(1345,576523981604839483),(1347,66498742345056558871937164),(1355,1116971880411979792),(1362,1058449279075868826),(1365,5301985306),(1366,5302083601),(1368,1117025764334338265),(1369,136904701575361),(1375,8117414157133615882380),(1377,4543735175809403536546901261418632),(1379,127558852821167),(1380,132506654998704),(1381,1085463728604979342),(1383,127005405601962),(1385,1080990362393010288),(1386,237582),(1387,133056342974542),(1389,8596714223584733315110),(1392,8892389112597550809232),(1394,8966135548799832473746),(1396,1040432681274695830),(1397,8634085135073625366571),(1404,12483256398),(1406,8855256872091256479791),(1409,131953878589552),(1410,508942495175229454),(1411,132505111306416),(1417,62128917250127),(1418,5301985302),(1419,43434400669721),(1420,11745239175),(1421,48384350765111),(1422,5030631862444568748921137721253946),(1423,127008761110705),(1426,105557411618831),(1427,508965588275159054),(1428,7158183480145401471146),(1430,100066027552782),(1432,1035945574924869696),(1433,1094503917638443174),(1434,12416573610),(1437,594269251760900024081905549337),(1438,9150593952648576835612),(1441,1035945572509343772),(1442,1008908581582118970),(1443,132506923630768),(1444,67704347399428008374435882),(1448,1080969473349263407),(1449,819711762869313590),(1450,85771570864144),(1451,101716638163086),(1455,134156526633148),(1457,123709286932626),(1460,1013426478418247825),(1462,96768768532615),(1464,1080949679992791095),(1468,123159598211216),(1469,132506990354608),(1470,8634116660276386717862),(1471,128655344214191),(1472,106115422945456),(1473,1121528814205984944),(1474,96768768688143),(1475,103366643605651),(1479,134156593750204),(1482,16108044399),(1486,576527830432489519),(1493,53331817357341),(1496,131955691233424),(1497,96768768655499),(1498,106115490054319),(1502,7969961814928219381895),(1503,8117414157133615890576),(1504,15637799054),(1505,4464643554371925901368),(1506,128658095595687),(1507,58639839069350577686372486),(1508,1117010364996706320),(1510,100059182391311),(1511,1067432284041068560),(1512,66526963761232),(1513,62126769504303),(1514,102264246067216),(1518,1062978719843827886),(1520,1008885488952279121),(1522,85772310077578),(1525,130302598029450),(1526,132503433502890),(1529,1085496717578084539),(1531,8892389116999019921579),(1532,10470252679),(1535,1089995916877168823),(1536,1094478076094898346),(1537,869298093987963025),(1538,1094477526137757831),(1540,8634121186418619629703),(1541,106115422945455),(1543,16108011631),(1548,968376736571383955),(1549,1040432681274720431),(1550,1040432681274704047),(1551,126458870489184),(1552,123708011577497),(1553,1121528813870309527),(1554,100617059246230),(1559,136905507012792),(1562,15435948079),(1563,136904701427887),(1565,106115422896298),(1569,117657945169943),(1570,8633913996085943459883),(1572,4543804506497560939118584090755216),(1573,517946396499173414),(1574,136905506914492),(1576,963872585039691799),(1577,117659959230487),(1578,8633895942106760265742),(1584,463918595677175855),(1585,15705358447),(1586,32439284244505),(1587,97318524502158),(1589,126456320450662),(1590,968380582781444234),(1591,123151745146895),(1594,3154296849),(1595,123157785346062),(1599,15704383535),(1601,936836693155233932),(1603,1013416031648342161),(1605,1099011913835569335),(1606,1116988926331936888),(1607,463918595744325646),(1608,96768768458887),(1609,6715299452101279096879),(1610,3154329617),(1612,1171515),(1613,601697498894834647785387901073),(1614,553978492321456153),(1615,75264635291046463315312792),(1616,136905372598417),(1617,1080963972637327414),(1618,1058442681200550027),(1622,100617059180686),(1624,106114684526745),(1625,100617059221646),(1626,106114617417881),(1631,9150548930944343949422),(1633,1053912689468366915),(1636,132506923622576),(1639,1121529913046384852),(1641,4464621029226963279897),(1644,4501523500931586908202),(1645,128655746359360),(1648,8892285516613189861533),(1649,8855256894083166756911),(1650,55616380669045303061651592),(1651,53330676514872),(1654,123157785346095),(1655,105565599522880),(1656,128657893843040),(1658,8633940984700238037018),(1659,837753097467387918),(1660,15905710127),(1663,12483518599),(1664,16107036719),(1665,9150404794861318774800),(1668,136351925100664),(1670,132503433502859),(1672,105563585773582),(1673,126456320352314),(1674,131951865233435),(1675,9150639005139001606187),(1677,101716570980494),(1679,544757697290689817830759743628),(1682,1089998118584795319),(1684,9150404799263593209904),(1685,752164363649351735),(1687,133603750527158),(1688,534854175943384603354314457224),(1689,132506923581644),(1691,131957099716687),(1694,9150666047626010173532),(1700,3959873561),(1701,128655746261056),(1706,1116971880478793754),(1711,65289927079803932852248712),(1716,14429905049),(1726,136354475286606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2004060 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc126898f0be9 0x93608b8557002a 0x7d419bc0310b9d 0x116a1dbc03b06af) (w 0xb24302843799ce 0x339c67a444382ee 0x14141638031023e 0x16d422186050396)) (q (w 0xedc01785110592 0x24c24085f502ee 0x3dc3ed801506ee 0x2cec33343b780a6) (w 0x110e384870d0e2a 0xba064caab0191 0xec3ed80c906ae 0xc741d98c488193))) (q (q (w 0x47c06443578a32 0x1e4a064c2dd0586 0x35541d9cbc311ca 0x2f0a22dc8350fb6) (w 0x13c22d877b0f32 0x6fc046445b8fb6 0x1ce2046c21d036a 0x70c171435d86ba)) (q (w 0x5d404682f7036e 0x47c00780c911f2 0xedc16e82c31036 0xddc0298093049a) (w 0xf0418680f7002a 0x45c2ab8413082a 0x105408b85571302 0xcf41dc408d802a)))) (q (q (q (w 0x14fc2a185190086 0x259c15040c98612 0xc7468d837900ba 0xc241de833d012e) (w 0xa8459a805c812f 0x45e2e089670572 0x174086801f0435 0x4362b180150902)) (q (w 0xc5c28d81db0429 0xd720edc0030666 0x47c22d875b17c2 0x27c4e6818303e6) (w 0x120404b810d0542 0x14c1938093006a 0x156c2b2891b01ee 0x346c017830904f2))) (q (q (w 0xbec1504097802a 0x145c0f0809700ba 0x9418e8d1b0702 0x3240ed87e1065a) (w 0x14c19384810612 0x5448d856301ee 0x1b6a04bc55b0b6a 0x2f940ba845b04ca)) (q (w 0x27e06787db023e 0x9e436d88bd0cd9 0x7ce1328b2c821b 0x4340f9847b1375) (w 0xc741a783bd0132 0x27c16281e10a2e 0x5419380350902 0x33c13c80530fb6))))) (q (q (q (q (w 0x26607b82a111f2 0x10c16289cd08ed 0x2643ec854303c2 0x1c0768b6d005e) (w 0x15942b18231064e 0x156c2da80151236 0x203204cc0970832 0x8c41bb809904ca)) (q (w 0x5448d87db0ac6 0x33c13c805301ee 0x3d204cc0970832 0x26400185fd00ba) (w 0x45c2da80970832 0x6f40db81c50386 0x3dc1bb80350902 0x23448d855b0ac6))) (q (q (w 0x61c0574097802a 0xb7416d821f037e 0x26602e85fd1766 0x214c40681090c6d) (w 0xddc24086351002 0x27e00a891b01ee 0x81c0578087030d 0x6d40dc82dd05b6)) (q (w 0x2c0ea809904c6 0x17407681f5013e 0x5404683270902 0x6243024099812e) (w 0x3b611884810592 0x2f941ab84510a35 0x1d6a084c1e1058a 0x22f433a410d97a6)))) (q (q (q (w 0x1f642218bd30dc6 0xbc07685c10212 0x2e0410481c902ee 0x158c11880350902) (w 0x25c02980f70fb6 0xc19380b3082e 0x740108027000e 0x23448d809901ea)) (q (w 0x432059c01506ee 0x12043ec8443077e 0x5dc017820d00a6 0x99c678410981ee) (w 0x187c1a78a730b9e 0x24c240803b0212 0x14c07b87db064e 0xf92084c0350b82))) (q (q (w 0x105c06781090452 0x26407a801d000e 0x70400a83771236 0x76046802f0166) (w 0x3b616d817701d9 0x246c3ed8563003a 0x14c07b8015011a 0x99c2e7401d8132)) (q (w 0x5dc027c04f00b2 0x2184110821f0076 0x84059801d03ea 0x120404c80f5004e) (w 0x246c3ed83770126 0x14c07b8015011a 0x324410f804e803b 0x1f6c0ed87e1004a)))))) (q (q (q (q (q (w 0xec2e081f50612 0x13b4064402782ee 0xc2428c8221063a 0x13c5da8026809f) (w 0xa4433340278b82 0x5dc3028ce70e2a 0x120401382c905b6 0x15942b18093006a)) (q (w 0x3dc00a891b0ab6 0x7420c809700a6 0x198a013c327011a 0x173a02cc671114a) (w 0x5dc02c88bd0c7e 0x265a02cc7db0076 0xc9c10a851712da 0xd42e08309002a))) (q (q (w 0x27340f0854a8133 0xbdc115822903b6 0x3b42e0809900b2 0x24c01a8027005e) (w 0x246c3ed85630462 0x25c02980f7002a 0x9e046801d0832 0x33c4178827b0c7d)) (q (w 0x82410685cf19b6 0x76c3f0802b004a 0x24c01a85c1009e 0x7d4029891b0fb6) (w 0x9c02e8c0b0076 0x7420c83090902 0x3dc0468563012e 0xcca015c327002a)))) (q (q (q (w 0xb741698343003e 0x1064013805d0056 0x2342ad8097003a 0x5402983270902) (w 0x6e40438ac2803b 0x2b0a00fc205040e 0x27a013c1bf043e 0x9c102801f0346)) (q (w 0xb7416982db0822 0x45c15c8505064e 0x158c48d855b0b6a 0x5407b801d0812) (w 0x110a00fc481006a 0x18141a4853d19ce 0x1204227879d02ee 0x9c00f805c804f))) (q (q (w 0x120416482db0b6a 0x156c07b8053064e 0x7420480151236 0x4ec0058262803f) (w 0xae204809e804f 0x1dea027c4e30b9d 0x13c3a2875f1626 0x14640c3811304f2)) (q (w 0x68c01687a10112 0xec01580070066 0x104420d80930902 0x3dc3ed8565081e) (w 0xb4c0fa80350b82 0xb140ea83270ab6 0x74204891b004e 0x5400f805306ee))))) (q (q (q (q (w 0x13e14c8bb4804f 0x22603781ff0a95 0x72415e811102c1 0xe0427880891652) (w 0x68c01687a10a32 0x221c01580070066 0x14c21d804f004e 0x158c207841101ee)) (q (w 0x7c2e0801d0812 0x9e00a81f5006a 0xc5c28d822110d1 0x12040fa8027089e) (w 0x7407b8015064e 0x9e01a801f0b82 0x5dc3ed8bc3029d 0x1740bb8443021a))) (q (q (w 0x35421a402b805e 0x164c37387710cf2 0x20d401582f704f2 0x1594118841b10d2) (w 0x5448d87db0ab6 0x158c017801f00a6 0x9c02e844f0812 0x7424080f7064e)) (q (w 0x265c45b802c8057 0xbc28d82150396 0x162016c1b5041a 0xac01689030456) (w 0x113c18983170696 0x1704013805d005e 0x158c48d8231003e 0x742048411081e)))) (q (q (q (w 0xc9c04980350902 0x5607b801500a6 0x1b5c33480d513f9 0x1f4c67b86ce803b) (w 0x1b5c1ea86ee803f 0x1b6c3f3866c804f 0xbc041801e8057 0x1bfc6a486e6803f)) (q (w 0x19e42bd825c805b 0x299c3d48276809f 0x5418781a1195a 0x16646b833280a7) (w 0x16420c88cd089d 0x30202cc4810542 0x2c6402c80c508ee 0x1ff410f820900de))) (q (q (w 0x16ec17085550ade 0x13fc03785c1139e 0xd4102820903ae 0x3c1e880530956) (w 0x329400a830f1632 0x231c37f4059843e 0x5dc05b85610556 0x31ac67786b5038e)) (q (w 0x2360748ce48113 0x77a044c089049d 0x13fc1034097811a 0x25c170806f0b82) (w 0xd42408089011a 0xc3c58c800f0126 0x6dc6178b470372 0x5425580590376))))))) (q (q (q (q (q (q (w 0x14e10f8ca500a6 0x75c037847713ed 0x2c640078053115e 0x87c6528015061e) (w 0x1660b78d5e80a7 0x15042a184ff10e1 0x25bc48989b28113 0xc3c01a856b139e)) (q (w 0x340c1744097802a 0x339a04cc2eb0432 0xec04c875b04de 0x191420e89428133) (w 0x26616480990e0a 0x2ab4374409f8b7e 0xefa059c7050c8a 0x1bcc37d81fd0432))) (q (q (w 0x3a63ed80b304e6 0x194c32b8d0311c9 0xb0405980e90cb6 0x1f6c01d84ff0b6a) (w 0x3a62aa85650956 0x27c07480990b81 0x540498035012e 0x201204cc0530902)) (q (w 0x27e0d0881d037a 0xec55680970745 0x9c40e0845c81d3 0x6841878295039a) (w 0x194c669863881db 0x5425580e90cb6 0x1dec3cc8bd081d3 0x3a624080dd01d2)))) (q (q (q (w 0x2cc0748b1d0dfd 0x35a404f829d01da 0x14c00a84ab0132 0x13fc5bd40998902) (w 0xc3c0d08bed0336 0x24c2e740e98442 0x2f4464640f58076 0x3d431584190836)) (q (w 0x2db40128c77006a 0x75c280808b00de 0x12041028bb30412 0x2d1a07ac4ab0fb6) (w 0x88407480f50376 0xe5c02980150132 0x2641108089012e 0x139c36d4053802a))) (q (q (w 0x5dc21b40898e72 0x22657081cb0112 0x15bc04480430785 0x13b417988b50592) (w 0x12ac1878035168e 0xbc240805d002a 0x155445a408980a6 0x6ec0e282710133)) (q (w 0x22400a8035168e 0x6f404c8a508113 0xec1738a768133 0x26428985c10592) (w 0x12ac01a8089041a 0xbc240805d002a 0x19a2044c09700a6 0x338a04cc74107d2))))) (q (q (q (q (w 0x5dc221809917a6 0xbc00a84ab012e 0x224240805300ba 0x2c54067890c81eb) (w 0x3de04187d30df6 0x62c11f84a70519 0x3dc1098bd304f2 0x108404980990106)) (q (w 0x3d4044805d0902 0x25c029802f0902 0x108401d88b280a7 0x15542f6802f04f2) (w 0xe9413b88ff04ea 0x14c25981a9006a 0xeea044c481002a 0x10842df82c9008a))) (q (q (w 0x2014017855519da 0x7040e28bb304e2 0x105c53384d509c2 0xd424081a90112) (w 0x11600a80530966 0x11400e81eb003e 0x199c6a486e8803b 0x103c2d140898da2)) (q (w 0x3d62728099986e 0xec2e7857b0059 0xfcc027402d87e6 0xc94371402d805a) (w 0xb437386db0cc6 0x2dfc07a80270112 0x24c240801d005e 0x11400a80530966)))) (q (q (q (w 0xb640485ce803b 0x40c320404f8076 0x1d4104820d043e 0x2c9c37d408980de) (w 0x2243e986f30df2 0x2ca027c3f3009e 0x13c37487d309de 0x1745bf81a501ea)) (q (w 0x12cc0498481003a 0x76022801500a6 0x13e24e8b130f89 0x13c41388510ebd) (w 0x106420d802d1a22 0xc41e8808d098a 0xe464d800f0392 0xec049848112b6))) (q (q (w 0x2ecc636801d008a 0x694104806f061e 0xb600a80530966 0x1ce2027c18710fd) (w 0x1654413408d891e 0x33c458985888167 0xec04680b30bee 0x54c16140b381ba)) (q (w 0x106408c814d0ab2 0x13c059841b177a 0x22c1f3832f0066 0x2ecc1048c6d005a) (w 0x7402280930902 0xc3c02984b3034a 0x107c0c3402d802a 0x105c207811b0232)))))) (q (q (q (q (q (w 0x6fc10f84d51812 0xc3c240802d0382 0x14c25981a5003a 0x34a41ee402d802a) (w 0x1034101803b1a7a 0x11410681c11812 0x14c25981a5003a 0x12040168015061e)) (q (w 0x120456a8b3c8067 0x10642a980b314c6 0x1bc045832f16da 0x12040198bb30412) (w 0x740228093006a 0x5402984b3034a 0x3543334033805a 0x1032027c16b0da2))) (q (q (w 0x11dc16140f5861e 0x1d6207bcce70592 0x40e68880f71692 0xc40e5806f01ea) (w 0x256c64d8acf0412 0x12840498481043e 0x14c25981a5003a 0xb40bb8015061e)) (q (w 0x106c059402d808a 0x24c240802d0066 0x40a016c053008a 0x186c045803100b2) (w 0x72c037840f0fc2 0x346c5d984d51812 0x7140e182a1166a 0x12040168279037a)))) (q (q (q (w 0x114250830f0126 0x14c25981a5003a 0x103c1c8401d802a 0x7402984b3186e) (w 0xe741c9401d802a 0x197c024402d99c6 0x315410987e70cde 0x13c01d8093073a)) (q (w 0xc0467184810056 0xac0298093005a 0x11400e805d005e 0x1f9c334402b8902) (w 0x174022802b0dae 0x324a015c01d0902 0x1d02016cb250106 0xbc015802d0106))) (q (q (w 0x114240801d00ba 0x88c041802e803b 0x54259830f003a 0x155451e402b80a6) (w 0xce16e8a63005b 0x8340de8c2f1a51 0x120402e84e10076 0xc3c00e8223008a)) (q (w 0x13e02980150966 0x1662ac82430475 0x28f407b82c90c09 0x21a40bb81ab00b2) (w 0x32418e805709aa 0x150c29f8b790a32 0x120402e84e1009e 0xc3c00e8223008a))))) (q (q (q (q (w 0x13e00a80530966 0xb2430280a70311 0x15bc0bb82310b7e 0x12dc18e896f079e) (w 0x3444027822d06b2 0x11401a802b0066 0xc3c00e822300ba 0x120402980150966)) (q (w 0x88c240805d003e 0x12cc022830f003a 0x232015c053002a 0xe5c021896f12e6) (w 0x31d4325822d0a86 0x1ce436b866901aa 0x88c02e802f0056 0x12cc022801d09c2))) (q (q (w 0xc3c240803b00a6 0x35f41d1401d802a 0xb6c016402b8e72 0x7c015402d91aa) (w 0x1741cb802d006e 0x120425982231592 0xc3c2d2822b006a 0x189a015c01d002a)) (q (w 0x8ac1e18a5f05be 0x71402184608067 0x22d45a380330ade 0xc3c01a84810786) (w 0xac00e822b002a 0x2f0403781de8067 0x32d401a8bf3168e 0xcc015848100ba)))) (q (q (q (w 0x2df2015c01d0456 0xad2019c4b3178a 0x12345a284c310ce 0x13e2618c6a808b) (w 0x13c02284c30ead 0xc7418f88d70332 0x154c2b787a10832 0x31b403385bb0706)) (q (w 0x72c0ec84ff0a02 0x12841878093006a 0x145406e83bd196a 0xac41a82f70592) (w 0xcc25580970fb6 0x17410e82991702 0x7401b80150902 0xd3c20a8342808b))) (q (q (w 0xc7406587a10abe 0x1f941e785170b6a 0x68c1f3808b048a 0x81410381bb0372) (w 0xbdc5c08033008a 0xa6410e8cb5077a 0xc3c240805d0a2a 0xac00e8037002a)) (q (w 0x33406780c0808b 0x16ec2aa856f115a 0x77c037820709fe 0x329458c800f07a2) (w 0xbf416f8183027a 0x1204022803505ee 0x541878427043a 0xb7c0ef404f803a)))))))) (q (q (q (q (q (q (q (w 0x82427f806f0b82 0x109c02781b7166a 0x541878035043a 0x2674013404f803a) (w 0x14e00e8037008a 0x9e40b483b312f5 0x2dc0e389cd03c6 0x23e42df81750aca)) (q (w 0x24c01a805305be 0xac2408835008a 0x5425580970fb6 0x13c00e8037005e) (w 0xb6c2aa82868057 0xd401588d512ce 0x822015c01d002a 0x8745e282c30516))) (q (q (w 0x235416d802d0aaa 0x54015801d006a 0xce10e8032805b 0xcc01b801f004d) (w 0x7400a802b005a 0x12c0ae4015808a 0x140c1b8808e803b 0x38c36f401f893e)) (q (w 0xae2e48958804f 0xb637485ab0e25 0x5a019c03f015d 0xfca01ac081006e) (w 0x16c2b584010956 0x3b450e86b4808b 0x1a0402d8015006a 0xc8c377404b9326)))) (q (q (q (w 0x5401a80450dee 0xac35a404580b6 0xd42b08c9f052a 0x172015c05b002a) (w 0x1bcc015844b0096 0x100437688f30922 0x16c4022805b0ad6 0x12f41918af88057)) (q (w 0x12842e485cb18d6 0x230c26c88eb13ba 0xd422b89cf0a2e 0x23cc272859b002a) (w 0x11602d856b0056 0x158435a8c9d19dd 0x145c4618c4d0592 0xa6c2b5845711e6))) (q (q (w 0x11461789cf052a 0xae1f9805b0056 0xffc58d8b53004d 0xac68440278806) (w 0xb746028a02808b 0xaec5f585c08097 0x124424b8b35014a 0x2d405881150226)) (q (w 0x13e0048039026e 0x14e1d5806505a9 0x15e2228345093d 0x13cc28983610bb5) (w 0x303c23a847118c6 0x24ec019880680b3 0x11d423884790532 0x1b8c17f86408067))))) (q (q (q (q (w 0x20623c88ac80cf 0x1ac0048d31019e 0x11c423c806f013a 0x124424a849308ea) (w 0x23a046c47903be 0x12f425083850b66 0x14843c086948127 0x11e43438689100e)) (q (w 0xe343a140978926 0x118c2328ad5078e 0x149c34940a7824a 0x173c0538689012e) (w 0x11e4234805b01e6 0x2624252867e812f 0x149c2e785871686 0x1a24349818f100e))) (q (q (w 0xec23c84810d0e 0x33c0a380a2814f 0x49456a816700de 0x136419180928147) (w 0x16425f8b430d22 0x1a2405388070b22 0x120404b80a30d0e 0x124c23a847108f2)) (q (w 0x23401d8491092a 0x164051868a80b3 0x125424984790902 0x2e1c28840598922) (w 0x1de02a8076811b 0x3438c89430c91 0x2ba049c0070016 0x12542388479037a)))) (q (q (q (w 0x11e468840978922 0x2372051c02f139a 0x9e401d82ed160e 0x2d5c24980a3005e) (w 0x11c424a8491015e 0x25e02c809708f2 0x11c424a8491015d 0x8407c829308f2)) (q (w 0x16404b83e71a62 0x125423884790902 0x4c434040218922 0x1a1c4034059824a) (w 0xe4010409788f2 0x25c09280928147 0x8401f80a3100e 0x8424a80328043))) (q (q (w 0x1a1c50e86d48067 0xdc00b84790066 0x22b2010c4810042 0xdc62988f905b6) (w 0x120423c84950042 0x249c1eb86928067 0x1a2432e893d005e 0x59c03781250d16)) (q (w 0x84240808102d6 0xfe019803b08f2 0xae40eb854314e9 0x8140ef81c5052a) (w 0x684037827504ee 0x1972049c3a51966 0x20c56a868b127a 0x24c01783eb012f)))))) (q (q (q (q (q (w 0x120401f80cf18a6 0xfe23c80210926 0x95c38e828f002d 0xfe01f848101e6) (w 0x246c6678527197d 0xc3438c84dd0e52 0x1972049c03b061e 0x35c62886671156)) (q (w 0x28e01a803b02ce 0x35c32e893f0ce5 0x120401a805f02ce 0x8b41be40a780b2) (w 0x16cc22b83fb0442 0x11c423480a711ce 0xfc010849308ea 0x2e447f40a788f2))) (q (q (w 0x2be64581a907a6 0xb240b382e90839 0x5dc629803b16be 0x12cc05780330042) (w 0x120423880a7070a 0x2c6248803f095a 0xbc059c9cd067d 0x2c41fd8221045a)) (q (w 0x115c1c284b3015e 0x1204010847508e2 0xd4a057c03f014e 0x2c645aa40b199b6) (w 0x2f4c01781d5001e 0x295416280b102b6 0x24c0b3811f1a2a 0x24e5ca8c5302ee)))) (q (q (q (w 0x117c04681a104ed 0x239c02f8093047e 0x29c05785b30b6e 0x124c23884790902) (w 0xfc25680330042 0x1e9428840338922 0x11e42db808d811a 0x24c4fc8c8a8127)) (q (w 0x24e01f84710902 0x11c424089f90abd 0xcd41a740a7807e 0x70c0de81c516da) (w 0x2be0d0827104ee 0x201c057899d005d 0x16cc00f87b30956 0x11e424a8093014e))) (q (q (w 0x17c248803f0902 0x7e24980330786 0xbc0b3813903bd 0x7c11f8059133a) (w 0xf0c02f803f08f2 0x20200fc4930066 0x120400f802118a6 0x16e403b8506807f)) (q (w 0xbc55283d703ae 0xfc0b38b15023e 0xf0c02f801f18a6 0x8424984810066) (w 0x120448c8034803f 0x1f7c405402180b2 0x33c3da8c528067 0xb3c0b380a30566))))) (q (q (q (q (w 0x1584333865d0cca 0x8602c84810042 0x144c258826918c5 0x2541498bfe807f) (w 0x303c0d288ef0dc6 0xd4290803f0ef2 0xbc2df85650902 0xfe00f85c119f2)) (q (w 0x2dfc63186850dad 0x17c3a1851311de 0x15942408035007e 0x170467c802f0b7e) (w 0x1be201fc021003e 0x1bbc2938521075a 0xfe00f85c1007e 0xfc03bc0f30615))) (q (q (w 0xd201fc481006a 0x12bc3ec407780ee 0xb8401f408198c6 0x1bc041847e807f) (w 0x28e5b481fa8127 0x303c01781a504f9 0x87c05040a78a5e 0x97432240a182fa)) (q (w 0xe041f980a11792 0x3134240851706f2 0x17c041802f00ea 0xb842e081df00de) (w 0x286010803f003e 0x33c0718c250c81 0x34ba057c03502ce 0x28405780a3195a)))) (q (q (q (w 0xbc03a80590902 0x77c037805f0106 0x7c17085bf0ade 0x2b1a050c021007e) (w 0x2846078b950956 0x1bc041802f1782 0x28601f805f03be 0x2b1c11082530a85)) (q (w 0x31fc631802f09c2 0x17b469783fa815f 0x15e449340b18442 0x2de38c87350e52) (w 0xbc05b80a30621 0x144c28c856f0162 0xb842e085bf189a 0xec2408035003e))) (q (q (w 0x86050803f0042 0x1b5a01fc3b503f5 0x2860b380e30f92 0x8ac058c51907f5) (w 0x196c4ef86528183 0x2aac01740c98cae 0x3360d280948197 0x1f2206ec4ab17ba)) (q (w 0x22b462980e30a2a 0x120401b8059006a 0x249433440598042 0x17c377822b1842) (w 0x120401a80590d12 0x32b401740218042 0x1bc3688b250c8a 0x3b601b85f680b3))))))) (q (q (q (q (q (q (w 0x3d624088d90069 0x1f4c253806f02f5 0x19a43318795019e 0x5e419c40f581ea) (w 0x6a40f4827481ef 0xbc25580cc8207 0x16ec45a8cf9181e 0x148439680a6819b)) (q (w 0x33402f8c0f01ba 0xf0a084c481003e 0x15bc08487d90c02 0x33600f8481019a) (w 0x334084c0af1729 0x27cc2ed40cd8902 0x238c3ca410d8a26 0x3d6240803501ea))) (q (q (w 0x1bc03a8cad0c85 0x1bbc58a816b005e 0xec0158a0d0d9e 0x3d4240803518a2) (w 0x144c48184328057 0x148437c86fb04aa 0x1bb40158d130a4e 0x2142015c0f50dde)) (q (w 0x29e437e80cd0716 0x21ac37f88170806 0x199401a86e90056 0x3dc24080f518a2) (w 0x84385802b8042 0x1a401c811481eb 0x5740b18009016a 0x22ec18d80c7003a)))) (q (q (q (w 0x19405140b58ae6 0x5cc00f8163177e 0x1352088c0210056 0xf340cc8d170f96) (w 0x40c19887d703f2 0x57c20d810519fe 0xc5c1bc8381093e 0x5cc240851b16a2)) (q (w 0x27340f585650076 0x146447d81348207 0x120401a80b70206 0x15bc2e080f50076) (w 0x5cc5df80cd0b7e 0x40e010801f0056 0xcc41c08cff02bd 0x127c26a851b088e))) (q (q (w 0x3ac30f81c10442 0x1204081802f034a 0x1704010802b02e6 0xabc5724103803e) (w 0x2d8c24081030956 0xac0b98bbf018a 0x7c2df856f0042 0x3d401d8a7b0207)) (q (w 0x16fc05a8481019a 0x7c010802b02e6 0x1a4026850a820b 0x1361b1815f06ea) (w 0x2c0c02684db1271 0x31ac28985170646 0x41457c83f3008a 0x2efc06281030f9e))))) (q (q (q (q (w 0x16fc05a8481006a 0x8401581730b82 0x200c5114045803e 0x1c005800d0e6a) (w 0xd400f85170146 0x3d401d802b0902 0x1a605b80a2809b 0x2740af8abf0281)) (q (w 0x13403483790702 0x15bc06680450072 0x7c2e085bf016a 0xac0b98481006a) (w 0x11607a803b0042 0x7040da82a709a9 0xe1404e80a50966 0xc5c18d83790702))) (q (q (w 0x13401f851a809b 0x7c24085b508ae 0xac01c802102e6 0x1bb450c8562807f) (w 0xe0a026c30f061a 0x194029809d00aa 0x27cc02680a316d2 0x5cc00f83f3007e)) (q (w 0xac01c82c90042 0x1aa40e8891e807f 0x7dc19086f70ec2 0x262c1ca8c61004e) (w 0x1bc01780910022 0x154106821f0836 0x127c04e87cf06a2 0x17c06e8383014a)))) (q (q (q (w 0x10e428b80650756 0x120401a801f06ca 0xe4066802102e6 0x323c63540118056) (w 0x7ec1cb80278b9e 0xac2408035003e 0x17c04180f50076 0x34401804c80a7)) (q (w 0x14a026c0070016 0x214017810d0fae 0x6f40e280f916da 0xfdc08e80b90526) (w 0xc642b780c7022a 0xfc00880a31276 0xac0b9801f0072 0xb24066804d0042))) (q (q (w 0xec01340118902 0x194c4d3865a807f 0xec0f340538742 0x32425086c280ab) (w 0x110402a83a100a6 0xfc1cb849f0836 0xfe4e687cf006a 0xec03a83a1004d)) (q (w 0x82c1f38a20804f 0x8c403081990942 0xad415984c10396 0x196c098832309b6) (w 0x9c3218bd50ca6 0x195a013c7cf006a 0x9c029c6fb155a 0x1ba2013c03f005e)))))) (q (q (q (q (q (w 0xfe03a87d306d6 0x33c07184fd0c81 0x24c633802e80ab 0x1540b6806f0106) (w 0x2f5409882b50396 0xd4029803f0c86 0x7c240805f004e 0x3d4010802b02e6)) (q (w 0x7c2fd4027819a 0xfe010802b02e6 0xbc03a834d10f9 0x1d403e83f504a6) (w 0x14e29a8539072e 0x14c321835f179d 0x282029c3f30a62 0x14c377835b04c2))) (q (q (w 0x4341fb83f30782 0xea42b789f3018e 0x9c01f849711f6 0x7c066804d0022) (w 0xb240158481006a 0x1da008c021008a 0x9e240801101ea 0x2ac40de81bf0be1)) (q (w 0x144c664836d149e 0x9c04080af09c2 0xac0b9801f0902 0x1352013c0110042) (w 0x2c6408e8331038a 0x108c0638bb10072 0x5c40d2849f1242 0x303c680872d005e)))) (q (q (q (w 0x7c2408521172a 0x44010802b02e6 0x16c2e7802700be 0x4407980f50076) (w 0x442008c481006a 0xac0b9801d001a 0x7c2df85710042 0x303c541401d8022)) (q (w 0x1bb44df862108e6 0xc3c003800b0e62 0xc7414f8056804f 0xec00e80c5004e) (w 0x17041bc8c4d01ea 0xac0b98449093e 0x7c2df85710042 0x16d4479401d8022))) (q (q (w 0x1aec53884ae804f 0xe65e0802e806b 0x168c03e806f0106 0x127c1cb829f14e2) (w 0x9c01a8b950892 0x44224849f00be 0x740158173003e 0x112423984810042)) (q (w 0x1124256802b0022 0x42a008c02b0022 0x29c4239814b181e 0x16c0088481053e) (w 0x2c540378038803b 0x17c0208c5302d6 0x12040e284eb0376 0x6dc0a840218022))))) (q (q (q (q (w 0xf22013c5a300be 0x314c0db802702a2 0x12040108a370b46 0x17a00ec4ad003a) (w 0x6dc3628c5302a2 0x11242408599052a 0x30bc06184d08043 0x12042b58ccf08ae)) (q (w 0x5c62981ac804f 0x13940dd86510082 0x10458a81448057 0xd632881ad002e) (w 0xe63fb810f012d 0x35c33b89b90ce1 0x8f40d0802f0072 0x314c4de81a70082))) (q (q (w 0x16d400f8035019e 0x10fc013802b0b3e 0x1204008841b0892 0x145c25840398042) (w 0xe41b684e911d6 0x10fc013802b088a 0x4420d84490042 0x9404540398902)) (q (w 0x82c0568c370bc2 0x10201fc1d7034a 0x25c01740458352 0x23ac258803f009b) (w 0xac222836d09d2 0x132015c41b0892 0xd462980410342 0xe42e082dd0056)))) (q (q (q (w 0x106c008801f0902 0x10fc01080270892 0xe41f8402180be 0x7600e80210f16) (w 0x17c2408513015d 0x8841ef864a8043 0x239c0928cc9076a 0x170416e8689015e)) (q (w 0x120402f80810042 0x3322010c011003e 0x120404080af0442 0x9e010852f005e) (w 0x1b8c4d882dd16e1 0x2e543a780f103ae 0x1484297802f004e 0x8600884810042))) (q (q (w 0x2534078842504b1 0xc7c012861b00a2 0x69456781c109aa 0xf5c257806f07ce) (w 0x9e0eb80ad03ea 0xf404e8499069d 0x84185402b8762 0xd6240801d04ae)) (q (w 0xbc0bf81810165 0xd401b82db11f2 0x17c2408011004e 0xd416d8a74804f) (w 0x9e00e8011004e 0x23e417b849b160d 0x16c2fb80270456 0x84240801d04ae))))))))) (q (q (q (q (q (q (q (q (w 0x9c16d85f6804f 0x120412b805b0022 0x34ca010c01d0042 0x288a013c10d061e) (w 0xec38e873509ba 0x9c05785f6806b 0x4416d84810042 0x18fc1fe82f08073)) (q (w 0x25443e7403d80da 0xf401c403f8fae 0xfc01080270592 0x16201cc481003a) (w 0x59c0718ad51286 0x1c1420e8683007f 0x120401c804d8e0e 0xe600882db05ba))) (q (q (w 0x1f5a028c0af0b9d 0x13401e8051080a 0x120401380390966 0xb741648021003a) (w 0x10e400882db0076 0x1f3c22c89aa804f 0x2c5417740398fae 0x33c11c82710342)) (q (w 0xc5c02f823f0f4e 0x80402782c680a3 0x2c641bd800f0fc2 0x340c017817d10b6) (w 0x9bc0bb821904b6 0x8400e82e905d6 0xb6c01d82dd0592 0x440da81b9004e)))) (q (q (q (w 0x14e0718b2c809f 0xec18a8051009d 0x4401082c905b6 0x14c58a404f804e) (w 0x9ba02ac083002e 0x15e01d82e904b6 0x224029c05302d5 0x17c0278057005e)) (q (w 0xec0138051002e 0x8416482dd05b6 0x13e2408011003a 0x1bc59283d7005d) (w 0x1204027804c80a3 0x13e00882db05ba 0xba01ec03d0b9d 0x8fc04f87a7041e))) (q (q (w 0x1bc029405980be 0x5c02b802f07ae 0x9c027851b00b2 0x8416482dd05b6) (w 0x1662408011003a 0x1ecc01a89550a3d 0x1c184800b001a 0xe401e4007861e)) (q (w 0x2e54240801d000e 0x164164803b004e 0x2e00882db0042 0xac2e781210cad) (w 0x30140148023038a 0xbc0e5805709ee 0x2fe403586cd058e 0x303c02f803b0006))))) (q (q (q (q (w 0x3601d82388007 0x6ec175802b11b5 0x1ac048800d100a 0x120404f87a71082) (w 0xcd401d81230076 0x562001c4810006 0x27040eb83d707ce 0x12ac2aa80030146)) (q (w 0xe418e800b011e 0x1642dd89f3000e 0xb24010801d0902 0xb6c01d801f05ba) (w 0xe02780270022 0x1e18f81e51661 0xb6c16e84810099 0x246a001c0030022))) (q (q (w 0x199a005cc0109fe 0xe5c322889703f6 0x2c3688393084a 0x1c1c01d800516c6) (w 0x1638187050902 0x179c3418125007d 0x29c18e8007000a 0x144c28b80510e22)) (q (w 0x16fc2b785650b82 0x1c1438180110006 0x120400f87070042 0xcc083801d0e2a) (w 0x120401d87070e0a 0x8741d78860800b 0x1e0378083005e 0x17f411883e71429)))) (q (q (q (w 0x9e40db826510c2 0x321c10e80f705ee 0x743eb80110006 0x120401b801701c6) (w 0x4411483468017 0x6f407282f8801b 0x2c51e823111e2 0xc00e87d7000e)) (q (w 0xdc00b80e30022 0x1c6406040078902 0x16fc2b785c100be 0x2e00f80210006) (w 0x3040334007800e 0x15bc2e080070daa 0xc2df800d006e 0x1e005801f0042))) (q (q (w 0xbc4e6803700a5 0x3407b8007017a 0x442408037002e 0x2e11f808c800f) (w 0x3602f848100aa 0x17c0418b0515f9 0x75c0178481002e 0x1c00285130396)) (q (w 0x7c00880030b82 0x8fc2f189848047 0x13fc017800d0046 0x44010848103ae) (w 0x7c00185c10a26 0xb042aa8214801b 0xc2df8011001a 0x119a006c021003e)))))) (q (q (q (q (q (w 0x20c2d6835500e2 0x4fc3704023802e 0x8e00b80230eee 0x2ca410f80a1002d) (w 0x120402f8023005e 0xb1408f82c10462 0xbc011877e804f 0x14641fd820d0442)) (q (w 0xb14118811f004e 0x142b785c10582 0xc2df8109006a 0x84003800d003e) (w 0x8e2408011003a 0x1702013c9270ca9 0x42401a856f0162 0x3400f80030b7e))) (q (q (w 0x120400e8021000e 0x743eb83368053 0xec240800d0212 0x8c00882bd000e) (w 0x75458c800e8057 0x5f40bb8bd28067 0x146c29983811906 0xbc24087d70076)) (q (w 0xf611680288073 0x28c401e803900bd 0x15bc2e08b690066 0x16fc0848035000a) (w 0x74003800d003e 0x8452a80230902 0xce00880030056 0xe63eb8881004d)))) (q (q (q (w 0x273401c83731041 0x88401440398076 0xe8403a807c8053 0x17c2998095004e) (w 0x75400781a30052 0x15540198039005e 0xac1618a550462 0xec3eb80230396)) (q (w 0x16fc0848035000a 0x1c006801f0006 0x1204008801d0042 0x280c0de8b6c800b) (w 0x1e9c22f800b0096 0x42401a8005047e 0x840018007001a 0xe0088481003a))) (q (q (w 0x165c183791265 0x130a003c33b0151 0x16a005c19d0a5a 0x18c42b4400d802a) (w 0x7e07481dc803b 0x8601d85d30d41 0x1962011c0d518e9 0x9e3658c950a2a)) (q (w 0x9c4c781250d2d 0x6402d8b9c804f 0x1962014c6cb0ef2 0xb6c47c81810046) (w 0x1b9401481b10eba 0x1b2c0138677006e 0x1a5c16c8c028053 0x8bc01b86e513c2))))) (q (q (q (q (w 0x8c372402b8cee 0xac32c8677006e 0x9e36580270052 0x9c0d880110eb9) (w 0x1d0c00c89488023 0x46365805b0022 0x66297803b0155 0x123c235839b0c29)) (q (w 0x9e4c184290916 0x16c36580190e85 0x6c405540118022 0x297c313401980b6) (w 0x4611080108053 0x6600180190eb9 0xae3bc85210e85 0x643b7852b0e85))) (q (q (w 0x14843bc87d11992 0xac00880190e86 0x89c21440118032 0xa601481ec8033) (w 0x812015cb351835 0xce0eb81af037a 0x33c007808707c5 0x1c140198ae90f3e)) (q (w 0x6bc3db8703047a 0x3e0eb802b006e 0x71460e402b8816 0xce0d78b330382) (w 0x7c388402b8056 0x1c1441185cf0a42 0x8145d982ad052a 0xcc016802b183a)))) (q (q (q (w 0x1adc0d7803b001e 0x12c4692400f806e 0x2c7c5b6401f801e 0xae415e8a2f178e) (w 0x1fb40d78703003e 0xdc35b800f0962 0x7c1568c1a803f 0xdc35b800f0962)) (q (w 0x3c35b84b10266 0x3434045401f806e 0x1adc0e28843004a 0x88460e4025806e) (w 0x9601b86b7004a 0xae32283ef0e21 0x1c3a016c31f0849 0x940078d4b0056))) (q (q (w 0x1c12012c0370e0a 0x1c440e08843005a 0x6bc01282090c8a 0x82411080370d6e) (w 0xdc35b81af004a 0xdc03a8704804b 0x9601b8645004a 0x9401b821f0d6d)) (q (w 0xa5451187148057 0x904018837f0e0e 0x2ecc4ad87ff1a96 0x7c012802b183a) (w 0xec35b81af001e 0x42007c0370e06 0x554158401f802a 0x1792012c2371896))))))) (q (q (q (q (q (q (w 0x19d2015c46b08da 0x174c2eb86790b4a 0xc625882e4805b 0xce32080750dad) (w 0xd632d80750e89 0x1b6a01cc0030905 0x19b201ec6e30bae 0x175c575402d805a)) (q (w 0xbc0c285a508aa 0x862eb8020807f 0x12e01080030eb1 0xfe0f5803f0075) (w 0xc01f89170075 0xe400a89b0809b 0x72c01d803705b6 0x19940118642809f))) (q (q (w 0x311401f817f0302 0x74c01d8037009e 0xea011c04d0096 0x843ac402d805a) (w 0xfe115803a8043 0x782025c20d11f9 0x264d882490012 0x91c483803b006e)) (q (w 0xdc0018835120e 0xfe01f81eb0076 0xec01b8009048d 0x544f180168013) (w 0xdc2d2883d0012 0xbdc13c823103d6 0x20d2004c03f0076 0xec17b80090536)))) (q (q (q (w 0x1bfa004c003007e 0xac201fc6f30ba6 0x8c400482c90046 0xb6c2d2803f0b86) (w 0x13600180090076 0x2fc2b5850f0551 0x20d416d8245048e 0x134027c03b006e)) (q (w 0x42004c0090006 0x83404d404d99b2 0x14e001824a80a3 0x15639085d30e69) (w 0x216202bc0150071 0x170c27c40598bbe 0x14c01183550b8e 0x8c025405f8042))) (q (q (w 0x1502025c0530106 0x12c04185c704d6 0x14c010805f0a1a 0x122461d404b8006) (w 0x1bec2eb86f280a7 0x1a542eb868c80bf 0x196114803a80c3 0x24029813100bd)) (q (w 0xadc025803b03d6 0x8c2e1805f046e 0x14c02589070022 0xc01d81eb0012) (w 0x12c001803c80a7 0x14c033c03b006e 0x20b42b5850e80a7 0x170c02f804d00d3))))) (q (q (q (q (w 0xb2402580090046 0x19c01d805305b6 0xc41a40098006 0xf92004c0090096) (w 0xf8401e80d500ca 0xc016803b006e 0x8e00181eb00ba 0x35416f82db1261)) (q (w 0xec01b83e1007a 0xbda025c003005a 0x174011804b01f6 0x8e001803b03d6) (w 0x8c41a88910075 0xa2025c0090006 0xec01b883d00a2 0x228c0e5804b10b2))) (q (q (w 0x240018023106a 0x13416d8a26809b 0x20d400481eb0076 0x1a62026c0030046) (w 0x24ba028c68d0ba6 0x144c2e385c515b6 0x21640ce88350012 0xdc0018023107a)) (q (w 0x12c02684a10076 0x89402a82328013 0xec004802f106a 0x4401880588047) (w 0x143459a80570396 0x20ac01480210046 0x171c2e18835044a 0xc01d8009005e)))) (q (q (q (w 0xc62408c428047 0x8c0048607005d 0x1f4c01f40238076 0xec01182db0006) (w 0x9fc41a404b80de 0xc0258009005e 0x10f45e089ae8097 0x5a4016801700de)) (q (w 0xbc01b8c6512d6 0xdc01e803b0012 0x17c16f8061024e 0x1694001802305b6) (w 0x874025802d8076 0x12e01d8009005e 0xec004821d005d 0x9442f5801c809b))) (q (q (w 0x73c1ed84b90b1a 0xac42a8854d031a 0x8c16485c50b86 0x170c11b80250946) (w 0x69442c80210592 0x12c01d82db01d6 0x8c004802f009a 0x49c028401d8006)) (q (w 0xec01182df0006 0x4400a801712d6 0x5601d8037003a 0x13c03481650021) (w 0x8c00a80030b4a 0x184093803b0096 0xb7c00180150b4a 0xf2008c03b0046)))))) (q (q (q (q (q (w 0xec01b883d0b4a 0x5aa008c0110006 0x190c37780750062 0xfc0c8819f1842) (w 0x1b3c10e802d0286 0xdc01182db0022 0x2601d8009005e 0x2449340118b9e)) (q (w 0x1084007870c802b 0x1c1c4058583003b 0x8e366802e8043 0x276a012cc990411) (w 0x15945c7402d8012 0xee2a384b08063 0x123a01ec00905d9 0x24245403f8012))) (q (q (w 0x136004848c8097 0x12ba027c00905d1 0x151c45d40518a8e 0x1562a38a6480a7) (w 0x114a02bc0091985 0x151c4d840598012 0x1862a3865080bf 0x29b2032c0090f75)) (q (w 0x151c56b40678a8e 0x1ae2a383ca80d3 0x922036c54702ad 0x2402440718a8e) (w 0x1d600489d88093 0x2b203bc5470815 0x151c02d407d8a8e 0x1ce2a3807280b7)))) (q (q (q (w 0x42004c009004d 0x149c37c40278afa 0x1b400840818dde 0x1b8400a86d6810b) (w 0x106c234804a802b 0x21e36a83890db6 0xfa044c46f0095 0x106c044408b873e)) (q (w 0x2362078c368113 0x1b6a044c0890cfd 0x2982044c0890902 0xfb403a408f862e) (w 0x2260448075802e 0x212048c3ed0021 0x15fc0484085887a 0x2161f68085002e))) (q (q (w 0x2a1a02cc57f00b1 0x10c423e85c10702 0x16fa04ac2dd0faa 0xb7404a808700a6) (w 0x16400b80890daa 0x21400186db0cc6 0xb24263405380b6 0x1b43ea801680b3)) (q (w 0x16c04886d50afe 0x1b3c5e687d2802f 0x338465140858d66 0x1b6c18b86d50636) (w 0x21416e841b0006 0x52042c0170112 0x1704046851701c2 0x5c044847d05ba))))) (q (q (q (q (w 0xc047844d010a 0x5600b831b062e 0x106c01f839f0dad 0x5bc32080030db6) (w 0x560298089002a 0x14e3e9807b0dad 0x1774004825f0001 0x34c06880530bd2)) (q (w 0xfc3e9879508d6 0x1b4c34e86dd0096 0x1b3c03a843d0cc6 0xc36d81eb002a) (w 0x328a000c0850836 0x4025846900aa 0x5c00186db0836 0x2629086fa8003))) (q (q (w 0x1d12007c421001d 0x1494008401590a2 0x3fc0038100802f 0x38c467400786d2) (w 0x1c5a02ac71b00a7 0x15e279857b00ae 0x15e02b85a50e65 0x13ec0e58b850729)) (q (w 0x149c18383030602 0x22844f5873280eb 0xe3c15f83970a1a 0x1c0427983030602) (w 0x1c6a02bc52700ae 0x2162c08587003e 0x16b403a820d00ad 0xc0c180840680af)))) (q (q (q (w 0x1c5c02b802f00eb 0x2b3c5fb8ac680af 0x884014408789c2 0x1baa044c0570e4e) (w 0x120c00f80e70036 0x22416480570e4e 0x15e20386b88037 0xc0c18087170036)) (q (w 0x6c24080548037 0x16c45c401b810a 0x1c5a044c305060e 0x1614029407580ea) (w 0x7c38d801b0e46 0x2262c2808880a7 0x1c8c04481f50dd5 0x14e00d805300a2))) (q (q (w 0xc04029800b0d71 0x6c3918585060e 0x16142d680168017 0x2c393801b0e46) (w 0x12043c1871e8017 0x2c39583030602 0x2e04280550e2e 0x1c5a00bc01f0071)) (q (w 0x1b4a00dc7230a56 0x15f400d800b01da 0x5c02d8723002e 0xc141838a528037) (w 0x5aa00bc5cd002e 0x33c13c803d03de 0x1c0400b88111836 0x2c36981af006e)))))))) (q (q (q (q (q (w 0x5e00d80750d72 0x1bc3958acb0c8d 0xe3c1ca8783073e 0x6bc38f83030602) (w 0x1ae400586d300a7 0x1c5c00b801b00ea 0x1c5c2e58052802f 0x2c36980170036)) (q (w 0xc0c180871700ae 0x7c01040038006 0x15f400e400b8b02 0x84005801f0da2) (w 0x1ec09781688017 0xc06880ba802f 0x7600f84828037 0xdba00fc0f10df5))) (q (q (w 0x1dd46074021835e 0x18c68f4053986a 0x1f54218847d05ba 0x306431081bb0b46) (w 0x35a414a81a70082 0x49437b86910e4a 0x18403380e10262 0x1f646074041823e)) (q (w 0x8a02ac05118c6 0x17a2011cd370a5e 0xc2f240578006 0x18e00185dc80c3) (w 0x4b203ac0030a9d 0xc02440858006 0x22600184288093 0x62015c0030055)))) (q (q (q (w 0xc00340198006 0x1e01b84208007 0x222007c037001d 0x236505804d08da) (w 0x9a030c06300c1 0xb24027402780b6 0x4c097800280b7 0x59c3f3804b007e)) (q (w 0xe21780d50202 0x4e3a282830cd1 0x1bba047c5750021 0x13942d140098012) (w 0x303c0d280248123 0x2e5456781d70012 0x1440fa4095981e 0x2b1c6314051810e))) (q (q (w 0x13ac5a380978076 0x256240801d012a 0x30d438c800504d9 0x162978c7f1a02) (w 0x160028095005d 0x2560de81c10131 0x146078d01005e 0x52420784d48133)) (q (w 0x6f40da81c100a6 0x307a002c0050132 0x2514297802f010e 0x120439c85210eb6) (w 0x14bc3ad802f0442 0x14e24087390a42 0x8dc3d788a9056d 0x5a403780350066))))) (q (q (q (w 0x1c141b9803c8067 0xce0198704806b 0xcc29089430cad 0x120400e821d043e) (w 0x8840988005001a 0xa8c240801d00ee 0x273402c82d08067 0x198467c81690d12)) (q (w 0xd6c38c8c351a02 0x22fa02cc2a30a5e 0x3c36b8099846e 0x19a44b9874500b2) (w 0xbc02e852f186a 0x120400e820d0066 0x3e02980050b9a 0x1b5c03281f100b1))) (q (w 0x25cc3a2835b0132 0xbc02e852f0cd2 0xce15185cd003a 0xcc0b4806f0549) (w 0x12040028053001e 0x598262 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,119309226369078),(1,36573695829037228316966937),(2,16711868527),(3,123157583757359),(4,131953878491194),(5,123158188187712),(6,1761403),(7,118209379164219),(8,8188248174),(9,1116976275706552375),(10,9150134564593045454913),(11,647179),(12,2028481147634191950828891317288966),(13,1841990940970115082),(14,1835122),(15,1080964527627829306),(16,8671010148974031396890),(17,8855279426377773604943),(18,96768768655419),(19,7718420583),(20,132506923270320),(21,1747451637511462984),(22,67077927714871),(23,1425454),(24,132506923270261),(25,9150593962541430087739),(26,1116998272918601776),(27,1581239),(28,214),(29,15705333875),(30,4362534960),(31,6510280784),(32,1035893342955421723),(33,1085484072456175761),(34,1121523313359126711),(36,33249149680977411427287054),(37,6510313560),(38,6510313552),(39,4362567736),(40,8892389092256585736307),(41,14429315168),(42,15435980911),(43,1841990940500246534),(44,118209781817403),(45,12684107832),(46,15033811097),(47,846779546498056307),(48,247613398103517339262421909510),(49,1751918947952836614),(50,100611824025647),(51,136354877857907),(52,126451824091214),(53,136347428741198),(54,136351656632435),(56,100067571810419),(57,1121512318041210995),(58,1823983689890152463),(59,837770147884556403),(62,1058448728514502771),(64,128655343607866),(66,1751930493898776586),(67,1085496718316142767),(68,15052993577442018426905),(69,53332220174353),(70,15052993577441414357017),(71,67078330409070),(72,136904701575352),(73,96768432398351),(74,1121523315238117551),(75,1053969867898511471),(76,4464643553819619680281),(101,11677589530),(108,136905372786883),(112,126456051982451),(117,1053944579198673062),(148,1121528813870317781),(203,1819509228529090594),(217,136355146301551),(230,1121502972125511855),(282,4501505506876257329178),(378,66524816048183),(404,12027736550504451858438),(416,128108541304966),(429,12482887707),(441,1116998272918601785),(451,100617059385494),(466,12282372246),(467,1237135),(491,129205167054990),(492,8634112177563386011744),(499,9866182799),(611,4362567728),(711,136905372786904),(772,3350845),(775,3187015),(954,16174686254),(970,483350),(987,1058448728514674830),(990,828762948495417479),(994,1080949679992873053),(1001,483342),(1015,1121523864993988761),(1067,136904701329591),(1079,517946946456313882),(1145,16712106200),(1177,1121528813870252208),(1179,6174621755),(1209,1116976276981882958),(1211,66526963687497),(1243,116010826260627),(1247,136904701657304),(1270,62128917282895),(1298,544988885588344857),(1336,136904701575321),(1355,1116971880411979792),(1362,1058449279075868826),(1369,136904701575361),(1380,132506654998704),(1383,127005405601962),(1385,1080990362393010288),(1386,237582),(1417,62128917250127),(1419,43434400669721),(1482,16108044399),(1493,53331817357341),(1505,4464643554371925901368),(1543,16108011631),(1550,1040432681274704047),(1553,1121528813870309527),(1562,15435948079),(1585,15705358447),(1591,123151745146895),(1599,15704383535),(1616,136905372598417),(1624,106114684526745),(1626,106114617417881),(1636,132506923622576),(1660,15905710127),(1664,16107036719),(1673,126456320352314),(1685,752164363649351735),(1701,128655746261056),(1716,14429905049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2004060 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1c4433a8cb10f89 0x1a4c65a86728137 0x26e04d80871a96 0xaa04ec1a501d5) (w 0xa43b286ad010a 0xb2404e801712ee 0x26c140886f04ca 0xa8c2e682370132)) (q (w 0x11bc02a85270a42 0x340198131046a 0x120400e8005001e 0x21c370402980a6) (w 0x21c3bd40858dc6 0x15404280290366 0xcc02c85210a4e 0x740028053001e))) (q (q (w 0x34ac10440298902 0x1b5c1b9816900de 0xf14215806080ab 0x12c0268367008e) (w 0x11bc0b489371756 0x11c65a8688808f 0x1540b380df01b6 0x1d1436b80990cd2)) (q (w 0x4c4014873b0d46 0x74007803300b2 0x14c00285cd0902 0x2e542708096801f) (w 0x303a014cacf03ae 0xa60148c6300a2 0x3c3778481003a 0x34046648c348067)))) (q (q (q (w 0xce019802f18fe 0xcc2978029005d 0x202014c481003a 0xa40048d13010e) (w 0x3c019852f005e 0xce29787748053 0xa2004c0090dde 0xf9c03840338066)) (q (w 0x2e5401183d700fa 0x24240801d0066 0x14bc017800f0052 0x340298235023e) (w 0x8c110801e8047 0xa4290852f005e 0x8840144023801e 0x2f0c1648030808f))) (q (q (w 0x19a44b98a250512 0x11c017805d18fe 0x1d1402985cd0902 0x8c01b8705000a) (w 0x1edc1d383868063 0x340401781af03ae 0x240188c0f172a 0x1d12018c00f0052)) (q (w 0x11e16486d705ea 0xbc023821d0e09 0xbc0eb805f1a02 0x120400e8b951a02) (w 0x1400780290012 0xd2023c0230062 0x8c014820d044a 0xd60238031000a))))) (q (q (q (q (w 0x17433480130005 0x1d1401886d7006a 0x1204011873b0d46 0x17a001c053000a) (w 0x1f1400f81d705ba 0x14bc0178033172a 0x24240801d0a42 0xc029800f0052)) (q (w 0x17c08f8020800b 0x303c5ca81d7154a 0x8842e08cf9005e 0xb742e08cf9005e) (w 0x11a423780050d12 0x3c01480090006 0xe240801d00a6 0x16001800d0021))) (q (q (w 0x1b5c14a80951839 0x74034858100d6 0x65a004c0050902 0x1a8c39d82cd0596) (w 0x442c086d700ca 0x7400680030dde 0x120439c8009005e 0x84c4998740801f)) (q (w 0x2341cb84c7041a 0x34400d8075001e 0x1ac03486a30e76 0x442c086d700ca) (w 0x34001805d0cd2 0x1e42408739003a 0xd6c0b38009005e 0x112007c6ef0fa6)))) (q (q (q (w 0x3e0078013852a 0x7400780270e79 0x52007c4810006 0x74032800f00d6) (w 0xbc39c8003001a 0x1b5a004c4810012 0x120400e8009005a 0x18a004c003001a)) (q (w 0x8b4564400f8256 0x120400e8ca100ce 0x4e0098856802b 0x742ba877b15a6) (w 0x4c329401f8902 0x15f400f8015152e 0x56240801d000a 0x7e4998c230749))) (q (q (w 0x4a200ac3970029 0x7c06c80430862 0x2c4c00a803e8043 0x56004808b0012) (w 0x64304819505ad 0x134069846d0112 0x3f401e804f042e 0x2b5400b87d302d6)) (q (w 0x1e5416b4023873a 0x131c01e828501fa 0x15c09581668053 0x182401481930036) (w 0x1ec237846d0112 0xe74026802300fe 0x6600c81668053 0x1aa4020804d08da)))))) (q (q (q (q (q (w 0xa41068209035e 0x20c03d807f005e 0x15f41ce802300de 0x11b403d80188047) (w 0x4bc00740198726 0xac30783290032 0x34c0b5400f885a 0x142be800f00fe)) (q (w 0x120400e80030012 0x1ac2007c01507f2 0x15f400786a90026 0x120400e80050aea) (w 0x6c0b3400f809a 0x3c1cc8089002e 0x5aa00bc009002a 0x4ac00d805700fe))) (q (q (w 0xe640448017025e 0x5e00a8009001e 0x1ab4354801f0d61 0x8c0078397002e) (w 0x2401b800b002a 0x7400285750afa 0x163c371400f8902 0x145c02d85c0802b)) (q (w 0x15c426a832b063a 0x26fc47981b70076 0x436a846909ca 0x160400780e100da) (w 0x9e4240801d000a 0x400a800913da 0x160400780e100da 0x244240801d000a)))) (q (q (q (w 0x3c000806d01c2 0x120400e80050b02 0x54559800a802b 0x3c070806d0002) (w 0x120400e80050b02 0x15d400987688017 0x160436e857d0ec2 0x120400e800b000a)) (q (w 0x3e01386708017 0xd0420c89b700e5 0xa5c3de87ef087a 0x4c007805d01de) (w 0x2c0018481003a 0x3c0478678801f 0x120400e800d0006 0x198a007cd690016))) (q (q (w 0x29c40704013805a 0x7403685810002 0x3c00980050902 0x7400680030016) (w 0x1dc36d40018902 0x740068003005a 0x92002c0010902 0x1b6c2be8757035e)) (q (w 0x740068003005a 0xc00884810002 0x43798005001a 0x1bcc09880cb0902) (w 0x1624080010012 0x193c01080270ead 0x7410982110eb6 0x401b87090006))))) (q (q (q (w 0x734017400b8902 0x424087210016 0x3e047875e8017 0xc006801d0016) (w 0x122005c4810002 0x1c243aa86a70006 0x4e0008481006e 0x4c01781cd001d)) (q (w 0x1c84001800d003a 0x2e00584810002 0x6bc1aa83d909f5 0x72c0eb82090eb2) (w 0x1bc0418093005e 0xc006801d0016 0x1424080010012 0x1401686da800b))) (q (q (w 0xc0068481003a 0x12400340058002 0x31bc3368b170db6 0x24001802f00ba) (w 0x120400087550d4e 0x1d5a003c005041a 0x74008857d012a 0x1c0028003001a)) (q (w 0x7400784810002 0x12040008003001a 0x72 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h15 h16 h31 h45 h79 h84 h95 h103 h109 h119 h123 h125 h126 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2004060 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1167,(R (R Z2192 u47 47) u171 171),Z3547⟩,⟨Z319,Z1401,(R u127 (R u111 Z2414 111) 127),Z3945⟩,⟨(R (R Z590 u16 16) u140 140),(R u34 (R u1 Z1663 1) 34),Z2745,Z4065⟩,⟨Z823,(R u98 Z1950 98),(R u63 Z3031 63),Z823⟩⟩,⟨⟨(R u65 Z125 65),(R u84 Z1215 84),Z2230,Z3765⟩,⟨Z403,(R Z1443 u90 90),Z2488,Z3987⟩,⟨(R u15 Z620 15),Z1751,(R u63 Z2814 63),Z4086⟩,⟨(R u84 Z948 84),Z2021,(R (R Z3120 u123 123) u128 128),(R u84 Z948 84)⟩⟩,⟨⟨(R Z189 u66 66),Z1277,Z2262,Z3901⟩,⟨Z455,(R (R Z1495 u95 95) u125 125),(R Z2619 u179 179),Z4025⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),(R Z4110 u103 103)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2064,(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨Z275,Z1357,(R (R (R u45 Z2298 45) u47 47) u173 173),Z3922⟩,⟨(R u15 Z530 15),(R (R Z1547 u86 86) u90 90),(R u84 Z2680 84),Z4045⟩,⟨Z722,(R (R Z1900 u103 103) u109 109),(R Z2963 u125 125),Z4141⟩,⟨(R (R Z1072 u81 81) u86 86),(R u34 Z2135 34),Z3319,(R (R Z1072 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1180 u95 95) u119 119),(R u111 Z2197 111),Z3604⟩,⟨Z332,Z1413,(R (R Z2456 u47 47) u176 176),(R Z3949 u103 103)⟩,⟨Z597,(R u98 (R u65 Z1689 65) 98),(R Z2751 u125 125),Z4070⟩,⟨(R Z828 u79 79),Z1962,Z3071,(R Z828 u79 79)⟩⟩,⟨⟨(R u65 Z129 65),(R u84 Z1225 84),Z2236,Z3823⟩,⟨(R u1 Z411 1),Z1455,Z2513,Z4005⟩,⟨(R u15 Z630 15),Z1770,(R u63 Z2821 63),Z4094⟩,⟨(R u84 Z952 84),Z2051,(R u63 (R u45 Z3136 45) 63),(R u84 Z952 84)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1285 u81 81) u90 90),Z2268,Z3905⟩,⟨(R (R Z509 u66 66) u90 90),Z1500,Z2630,Z4030⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1839 98),Z2920,Z4116⟩,⟨(R u84 Z1021 84),(R u45 Z2077 45),(R u63 Z3237 63),(R u84 Z1021 84)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R (R Z1367 u31 31) u155 155),Z2329,(R Z3928 u103 103)⟩,⟨Z542,(R (R (R Z1629 u16 16) u31 31) u160 160),Z2690,Z4050⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1916 34),(R Z2991 u62 62),Z4149⟩,⟨(R u18 Z1087 18),(R u98 Z2152 98),Z3327,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨Z88,Z1190,(R u111 Z2203 111),Z3637⟩,⟨(R (R Z352 u79 79) u103 103),Z1427,(R u111 Z2462 111),Z3955⟩,⟨Z607,(R u34 (R Z1729 u2 2) 34),(R Z2779 u62 62),Z4075⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1982 u47 47) u167 167),(R Z3093 u188 188),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z172,Z1235,Z2252,Z3849⟩,⟨(R u65 Z437 65),(R (R Z1469 u31 31) u157 157),(R (R Z2539 u81 81) u114 114),Z4013⟩,⟨(R u45 (R u15 Z634 15) 45),(R Z1794 u103 103),Z2859,Z4098⟩,⟨Z962,Z2055,(R u63 (R u45 Z3140 45) 63),Z962⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1303 18),(R u45 Z2281 45),Z3910⟩,⟨(R u15 Z513 15),Z1508,(R Z2643 u119 119),Z4035⟩,⟨Z702,Z1852,(R Z2938 u185 185),Z4121⟩,⟨Z1037,Z2106,(R u63 Z3269 63),Z1037⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1389 u95 95) u123 123),(R u126 Z2367 126),Z3934⟩,⟨Z554,Z1646,(R Z2694 u114 114),Z4054⟩,⟨Z815,(R u98 Z1936 98),(R u126 Z3003 126),Z4156⟩,⟨Z1139,(R u98 Z2160 98),Z3424,Z1139⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1202,(R Z2220 u123 123),Z3644⟩,⟨Z395,(R u84 Z1437 84),(R u111 Z2468 111),Z3959⟩,⟨Z615,(R u98 Z1736 98),(R u126 Z2793 126),(R Z4080 u103 103)⟩,⟨Z917,Z2013,Z3113,Z917⟩⟩,⟨⟨(R u84 Z184 84),Z1259,Z2257,Z3895⟩,⟨(R u65 Z447 65),Z1478,(R u34 (R u18 Z2561 18) 34),Z4020⟩,⟨Z652,(R u34 Z1810 34),Z2901,(R Z4105 u103 103)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z2059 u103 103),(R u126 Z3223 126),(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z238 65),Z1344,(R u45 Z2286 45),Z3915⟩,⟨Z522,Z1529,Z2647,Z4039⟩,⟨Z716,(R u45 Z1872 45),Z2958,Z4136⟩,⟨Z1065,(R u34 Z2119 34),(R u63 Z3273 63),Z1065⟩⟩,⟨⟨(R u15 Z314 15),Z1394,(R u126 Z2371 126),Z3938⟩,⟨(R Z564 u79 79),(R (R Z1655 u95 95) u128 128),(R Z2724 u181 181),Z4060⟩,⟨Z819,(R u98 Z1943 98),(R u63 Z3024 63),Z4162⟩,⟨(R (R Z1154 u31 31) u151 151),Z2170,Z3493,(R (R Z1154 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1176 u95 95),(R (R Z2193 u47 47) u171 171),Z3559⟩,⟨(R u15 Z320 15),Z1404,(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3946⟩,⟨Z594,(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z4066⟩,⟨(R Z825 u79 79),Z1955,(R u63 Z3035 63),(R Z825 u79 79)⟩⟩,⟨⟨(R u65 Z126 65),Z1216,Z2231,Z3773⟩,⟨Z404,Z1447,Z2499,(R Z3993 u103 103)⟩,⟨(R u15 Z621 15),Z1763,(R u63 Z2815 63),Z4091⟩,⟨(R u84 Z949 84),Z2026,(R (R Z3122 u123 123) u128 128),(R u84 Z949 84)⟩⟩,⟨⟨(R u1 Z205 1),Z1280,Z2265,Z3902⟩,⟨(R Z483 u2 2),(R (R Z1496 u95 95) u125 125),(R Z2620 u179 179),Z4026⟩,⟨Z671,(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128),(R Z4111 u103 103)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R u45 Z2065 45),(R u63 Z3232 63),(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨Z282,(R (R Z1363 u31 31) u155 155),(R (R (R u45 Z2299 45) u47 47) u173 173),Z3923⟩,⟨(R u15 Z531 15),Z1606,Z2681,Z4046⟩,⟨Z723,(R (R Z1904 u103 103) u109 109),(R (R Z2964 u123 123) u125 125),Z4143⟩,⟨(R (R Z1074 u81 81) u86 86),(R u98 Z2145 98),Z3321,(R (R Z1074 u81 81) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1181 u95 95) u119 119),Z2198,Z3613⟩,⟨(R (R Z348 u79 79) u103 103),(R Z1418 u20 20),(R (R (R Z2458 u16 16) u47 47) u176 176),Z3950⟩,⟨Z600,(R u98 (R u65 Z1692 65) 98),(R (R Z2752 u119 119) u125 125),Z4071⟩,⟨(R u18 (R u1 Z833 1) 18),Z1971,Z3081,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z130 65),(R u84 Z1226 84),Z2240,Z3842⟩,⟨(R u1 Z417 1),Z1457,Z2525,Z4007⟩,⟨(R u45 (R u15 Z631 15) 45),Z1780,(R u63 Z2823 63),Z4095⟩,⟨(R u84 Z953 84),Z2052,(R u63 Z3137 63),(R u84 Z953 84)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1286 u81 81) u90 90),Z2269,(R Z3906 u103 103)⟩,⟨(R (R Z510 u66 66) u90 90),Z1501,Z2636,Z4031⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1840 98),(R Z2933 u185 185),Z4118⟩,⟨Z1023,(R u45 Z2083 45),(R u63 Z3238 63),Z1023⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1370,(R u45 Z2330 45),Z3929⟩,⟨Z546,(R (R (R Z1630 u16 16) u31 31) u160 160),(R u84 Z2691 84),Z4051⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1917 34),(R u126 Z2992 126),Z4153⟩,⟨Z1129,(R u98 Z2154 98),Z3328,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1191,(R u111 Z2207 111),Z3639⟩,⟨Z384,(R u84 Z1428 84),(R u111 Z2463 111),Z3956⟩,⟨Z612,(R u98 Z1730 98),(R u126 Z2781 126),Z4076⟩,⟨(R u18 Z886 18),(R (R Z1983 u47 47) u167 167),(R Z3094 u188 188),(R u18 Z886 18)⟩⟩,⟨⟨(R u84 Z175 84),Z1236,Z2253,Z3854⟩,⟨(R u65 Z440 65),(R (R Z1470 u31 31) u157 157),(R u34 (R u18 Z2551 18) 34),Z4017⟩,⟨(R u45 Z637 45),(R Z1795 u103 103),Z2874,Z4099⟩,⟨Z963,Z2056,(R u126 Z3220 126),Z963⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1305 18),(R u45 Z2283 45),Z3912⟩,⟨(R u15 Z517 15),Z1512,(R Z2644 u123 123),Z4036⟩,⟨Z709,(R u45 Z1854 45),Z2946,Z4122⟩,⟨Z1038,(R Z2112 u109 109),(R u63 Z3270 63),Z1038⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1390 u95 95) u123 123),Z2368,Z3935⟩,⟨Z558,Z1649,Z2700,Z4056⟩,⟨Z816,(R u98 Z1937 98),(R (R Z3015 u90 90) u114 114),Z4158⟩,⟨(R (R Z1150 u31 31) u151 151),(R u98 Z2161 98),Z3488,(R (R Z1150 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1205 u20 20),Z2223,Z3668⟩,⟨Z400,(R u84 Z1438 84),(R u111 Z2470 111),Z3981⟩,⟨Z616,(R u98 Z1739 98),(R (R Z2802 u86 86) u114 114),Z4081⟩,⟨Z934,Z2016,Z3117,Z934⟩⟩,⟨⟨Z185,Z1260,Z2258,Z3896⟩,⟨(R u65 Z449 65),Z1481,Z2594,Z4021⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1812 34),Z2904,(R Z4106 u103 103)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z2060 u103 103),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z239 65),Z1349,(R u45 Z2295 45),Z3916⟩,⟨(R u15 Z524 15),(R u126 Z1530 126),Z2652,Z4041⟩,⟨Z719,Z1875,(R (R Z2959 u123 123) u125 125),Z4137⟩,⟨Z1069,(R u34 Z2125 34),(R u63 Z3274 63),Z1069⟩⟩,⟨⟨(R u15 Z315 15),Z1395,(R u126 Z2374 126),Z3941⟩,⟨Z565,(R (R Z1656 u95 95) u128 128),(R Z2726 u181 181),Z4061⟩,⟨Z820,(R u98 Z1944 98),(R u63 Z3025 63),Z4163⟩,⟨(R (R Z1155 u31 31) u151 151),Z2185,Z3495,(R (R Z1155 u31 31) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1177 u95 95) u119 119),(R (R Z2195 u47 47) u171 171),Z3582⟩,⟨Z323,Z1406,Z2435,Z3947⟩,⟨Z595,(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),(R Z4067 u103 103)⟩,⟨(R Z826 u79 79),Z1959,(R u63 Z3036 63),(R Z826 u79 79)⟩⟩,⟨⟨(R u65 Z127 65),Z1217,Z2233,Z3774⟩,⟨Z405,Z1452,Z2511,Z3995⟩,⟨(R u45 (R u15 Z622 15) 45),Z1764,(R u63 Z2817 63),Z4092⟩,⟨(R u84 Z950 84),Z2029,(R Z3123 u128 128),(R u84 Z950 84)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1282 u81 81) u90 90),Z2266,Z3903⟩,⟨Z486,(R (R Z1497 u95 95) u125 125),Z2623,Z4028⟩,⟨Z681,(R u98 Z1836 98),(R Z2911 u128 128),(R Z4112 u103 103)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R u45 Z2070 45),(R u63 Z3233 63),(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨Z288,(R (R Z1364 u31 31) u155 155),(R (R (R u45 Z2300 45) u47 47) u173 173),Z3924⟩,⟨Z536,Z1617,(R u84 Z2682 84),Z4047⟩,⟨(R u15 Z735 15),Z1905,Z2965,Z4145⟩,⟨(R u18 Z1077 18),(R u98 Z2148 98),Z3324,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,Z2200,Z3632⟩,⟨(R (R Z350 u79 79) u103 103),(R u84 Z1425 84),(R (R (R Z2459 u16 16) u47 47) u176 176),Z3952⟩,⟨Z603,(R u98 (R u65 Z1694 65) 98),Z2753,Z4073⟩,⟨(R u18 (R u1 Z836 1) 18),Z1974,Z3084,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨Z139,(R u84 Z1227 84),Z2241,Z3847⟩,⟨(R u1 Z421 1),Z1464,(R (R Z2537 u81 81) u114 114),Z4009⟩,⟨(R u15 Z632 15),Z1781,(R u63 Z2824 63),Z4096⟩,⟨Z960,Z2053,(R u63 (R u45 Z3138 45) 63),Z960⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1293 18),Z2271,Z3907⟩,⟨(R (R Z511 u66 66) u90 90),Z1502,(R (R Z2641 u119 119) u123 123),Z4032⟩,⟨Z698,(R u98 Z1841 98),(R Z2934 u185 185),Z4119⟩,⟨Z1025,Z2088,(R u63 Z3241 63),Z1025⟩⟩,⟨⟨(R (R Z299 u66 66) u86 86),Z1375,(R u45 Z2331 45),Z3931⟩,⟨Z547,(R (R (R Z1631 u16 16) u31 31) u160 160),(R u84 Z2692 84),Z4052⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z1918 34),Z2994,Z4154⟩,⟨Z1130,(R u98 Z2157 98),Z3385,Z1130⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1192,(R u111 Z2209 111),Z3641⟩,⟨Z386,(R u84 Z1429 84),(R u111 Z2465 111),Z3957⟩,⟨Z613,(R u98 Z1731 98),Z2782,Z4077⟩,⟨(R u18 Z887 18),(R (R Z1984 u47 47) u167 167),(R Z3096 u188 188),(R u18 Z887 18)⟩⟩,⟨⟨Z176,Z1247,Z2254,Z3866⟩,⟨(R u65 Z443 65),(R (R Z1471 u31 31) u157 157),(R u34 (R u18 Z2557 18) 34),Z4018⟩,⟨(R u45 Z638 45),(R Z1798 u103 103),Z2897,Z4100⟩,⟨(R u84 (R u82 Z997 82) 84),Z2057,(R u126 Z3221 126),(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u65 Z233 65),Z1341,(R u45 Z2284 45),Z3913⟩,⟨(R u15 Z518 15),Z1514,(R (R Z2645 u119 119) u123 123),Z4037⟩,⟨Z710,(R u45 Z1866 45),Z2947,Z4133⟩,⟨Z1063,(R Z2115 u109 109),(R u63 Z3271 63),Z1063⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1392 u95 95) u123 123),(R u126 Z2369 126),Z3936⟩,⟨(R Z559 u79 79),(R Z1653 u95 95),(R Z2721 u181 181),Z4057⟩,⟨Z817,(R u98 Z1938 98),(R u63 Z3019 63),Z4159⟩,⟨(R (R Z1151 u31 31) u151 151),(R u98 Z2163 98),Z3489,(R (R Z1151 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u84 Z1213 84),Z2226,Z3697⟩,⟨Z401,Z1439,Z2476,Z3983⟩,⟨Z617,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z2808 63),Z4082⟩,⟨Z935,Z2019,(R (R Z3118 u123 123) u128 128),Z935⟩⟩,⟨⟨(R u84 Z186 84),Z1273,Z2259,Z3898⟩,⟨(R u65 Z450 65),Z1490,(R Z2615 u179 179),(R Z4022 u103 103)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),(R Z4108 u103 103)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z2061 u103 103),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨Z244,Z1350,(R u45 Z2296 45),Z3918⟩,⟨(R u15 Z525 15),(R u126 Z1536 126),Z2678,Z4042⟩,⟨Z720,Z1888,(R (R Z2960 u123 123) u125 125),Z4138⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2132 34),Z3317,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u15 Z317 15),Z1398,(R u126 Z2375 126),Z3943⟩,⟨Z575,(R (R Z1657 u95 95) u128 128),Z2732,Z4062⟩,⟨Z821,(R u98 Z1948 98),(R u63 Z3029 63),Z4165⟩,⟨Z1156,Z2190,Z3496,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1179 u95 95) u119 119),(R (R Z2196 u47 47) u171 171),Z3602⟩,⟨Z329,Z1407,Z2446,Z3948⟩,⟨Z596,(R u34 (R u1 Z1669 1) 34),(R (R Z2750 u119 119) u125 125),Z4068⟩,⟨(R Z827 u79 79),Z1961,(R u63 Z3037 63),(R Z827 u79 79)⟩⟩,⟨⟨(R u65 Z128 65),Z1218,Z2235,Z3817⟩,⟨(R u1 Z408 1),Z1453,Z2512,Z3999⟩,⟨(R u45 Z628 45),Z1765,(R u63 Z2820 63),Z4093⟩,⟨(R u84 Z951 84),Z2031,(R u63 Z3135 63),(R u84 Z951 84)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1283 u81 81) u90 90),Z2267,Z3904⟩,⟨Z498,(R (R Z1499 u95 95) u125 125),Z2624,Z4029⟩,⟨(R (R Z693 u16 16) u142 142),(R u98 Z1837 98),Z2912,Z4115⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u45 Z2076 45),(R u63 Z3234 63),(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),(R (R Z1366 u31 31) u155 155),(R (R (R u45 Z2302 45) u47 47) u173 173),Z3925⟩,⟨Z541,(R (R Z1628 u31 31) u160 160),(R u84 Z2683 84),Z4048⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1906 34),(R Z2990 u62 62),Z4147⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3325,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1184,(R u111 Z2201 111),Z3633⟩,⟨(R (R Z351 u79 79) u103 103),Z1426,(R (R (R Z2460 u16 16) u47 47) u176 176),Z3953⟩,⟨Z604,(R u98 (R u65 Z1695 65) 98),Z2757,Z4074⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1979 u47 47) u167 167),(R Z3092 u188 188),(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z141,Z1228,Z2242,Z3848⟩,⟨(R u65 Z434 65),Z1467,(R (R Z2538 u81 81) u114 114),Z4011⟩,⟨(R u45 (R u15 Z633 15) 45),Z1792,(R u63 Z2826 63),Z4097⟩,⟨Z961,Z2054,(R u63 Z3139 63),Z961⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1299 18),Z2275,Z3909⟩,⟨Z512,Z1503,(R (R Z2642 u119 119) u123 123),Z4034⟩,⟨Z701,Z1850,(R Z2935 u185 185),Z4120⟩,⟨Z1032,Z2093,(R (R u63 (R (R Z3247 u31 31) u47 47) 63) u191 191),Z1032⟩⟩,⟨⟨Z300,Z1381,(R u45 Z2333 45),Z3932⟩,⟨Z548,Z1644,(R u84 Z2693 84),(R Z4053 u103 103)⟩,⟨Z814,(R u98 Z1932 98),(R u126 Z2997 126),Z4155⟩,⟨Z1135,(R u98 Z2158 98),Z3412,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1197,(R u111 Z2214 111),Z3642⟩,⟨Z388,Z1430,(R u111 Z2466 111),Z3958⟩,⟨Z614,(R u98 Z1735 98),(R u126 Z2787 126),(R Z4079 u103 103)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2011,Z3111,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩⟩,⟨⟨(R u84 Z177 84),Z1248,Z2255,Z3868⟩,⟨(R u65 Z446 65),(R (R Z1473 u31 31) u157 157),(R u34 (R u18 Z2560 18) 34),Z4019⟩,⟨Z650,Z1799,Z2898,(R Z4103 u103 103)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z2058 u103 103),(R u126 Z3222 126),(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u65 Z237 65),Z1343,(R u45 Z2285 45),Z3914⟩,⟨(R u15 Z519 15),(R Z1525 u62 62),(R (R Z2646 u119 119) u123 123),(R Z4038 u103 103)⟩,⟨Z713,(R u45 Z1867 45),Z2948,Z4135⟩,⟨Z1064,Z2117,(R u63 Z3272 63),Z1064⟩⟩,⟨⟨Z310,(R (R Z1393 u95 95) u123 123),Z2370,Z3937⟩,⟨(R Z560 u79 79),(R (R Z1654 u95 95) u128 128),(R Z2722 u181 181),Z4059⟩,⟨Z818,(R u98 Z1942 98),(R u63 Z3023 63),Z4160⟩,⟨(R (R Z1153 u31 31) u151 151),Z2166,Z3491,(R (R Z1153 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u84 Z1214 84),Z2229,Z3756⟩,⟨Z402,(R u84 Z1440 84),(R Z2487 u128 128),Z3985⟩,⟨Z618,Z1746,(R u63 Z2811 63),Z4085⟩,⟨(R Z940 u20 20),Z2020,(R (R Z3119 u123 123) u128 128),(R Z940 u20 20)⟩⟩,⟨⟨(R u84 Z187 84),Z1274,Z2261,Z3900⟩,⟨(R u65 Z452 65),(R Z1494 u95 95),(R Z2616 u179 179),Z4023⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),(R Z4109 u103 103)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R Z2062 u103 103),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨Z262,Z1356,(R (R (R u45 Z2297 45) u47 47) u173 173),Z3920⟩,⟨(R u15 Z529 15),(R u126 Z1542 126),Z2679,Z4044⟩,⟨Z721,(R (R Z1899 u103 103) u109 109),(R (R Z2961 u123 123) u125 125),Z4139⟩,⟨(R (R Z1071 u81 81) u86 86),(R u34 Z2134 34),Z3318,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u15 Z318 15),Z1400,(R Z2377 u109 109),Z3944⟩,⟨(R (R Z588 u16 16) u140 140),(R Z1658 u128 128),Z2733,Z4063⟩,⟨Z822,(R u98 Z1949 98),(R u63 Z3030 63),Z822⟩,⟨Z1158,(R (R Z2191 u47 47) u171 171),Z3500,Z1158⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
